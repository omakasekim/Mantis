//! From a specification and bytecode to an answer for every single thing that has to hold.

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;
use std::time::Duration;

use mantis_core::{Counterexample, Failure, Obligation, Outcome};
use num_bigint::BigUint;

use crate::asm::Program;
use crate::block::{FAILS, Judgement, Part, always};
use crate::eval::{Eval, Model, Val};
use crate::exec::{End, Exec, Goal, Kind, Path, Stop};
use crate::fuzz::fuzz_part;
use crate::lang::{Block, Call, File, R as Parsed};
use crate::run::Ending;
use crate::run::Input;
use crate::smt::{Answer, Mode, Script, Solver};
use crate::spec::{Spec, V, show_number, signature};
use crate::term::{Arena, Fun, Node, Sort, T, keccak, low64, mask, pow2, to_bytes};

/// One thing that had to hold, with what the solver was asked.
pub struct Item {
    pub obligation: Obligation,
    /// The questions whose answers prove it; none if it was plain without the solver.
    pub scripts: Vec<String>,
    /// What an agent should know of a failure besides the values.
    pub place: String,
    pub trail: String,
}

#[derive(Default)]
pub struct Report {
    /// Ways that were left out as impossible: where, and what the solver was asked.
    pub branches: Vec<(usize, String)>,
    pub items: Vec<Item>,
    /// Places the analysis cannot get past; then nothing is proved.
    pub refused: Vec<String>,
    /// Whether some run is known to end, so that the claim is not about nothing.
    pub some_run: bool,
    /// Whether anything in it rests on what is assumed about keccak256.
    pub uses_hashes: bool,
}

/// Why nothing could be decided.
pub enum Trouble {
    /// In the specification.
    Spec(crate::lang::Diag),
    /// In an invariant of the candidate.
    Candidate(crate::lang::Diag),
    Broken(Failure),
}

impl From<Failure> for Trouble {
    fn from(f: Failure) -> Self {
        Trouble::Broken(f)
    }
}

/// Terms can be deep, and they are followed by functions that call themselves.
pub fn with_stack<X: Send>(f: impl FnOnce() -> X + Send) -> Result<X, Failure> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(512 << 20)
            .spawn_scoped(s, f)
            .map_err(|e| Failure(format!("cannot start a thread: {e}")))?
            .join()
            .map_err(|_| Failure("the analysis broke down; this is a bug in Mantis".into()))
    })
}

/// Sets up one part of the specification in an arena of its own.
pub fn with_part<X>(file: &File, block: &Block, f: impl FnOnce(&Part) -> Parsed<X>) -> Parsed<X> {
    let a = Arena::new();
    let mut spec = Spec::new(&a, file)?;
    spec.fix_calldata(block);
    spec.translate_defines()?;
    let part = Part::new(&spec, block)?;
    f(&part)
}

/// Runs in revm when a proof has failed and no run shows it yet.
const SEARCH: u64 = 1500;

/// The part of a specification in the words of its author.
pub fn title(b: &Block) -> String {
    match &b.call {
        Call::Function { params, .. } => signature(&b.plain, params),
        Call::Entry => format!("{} (any calldata)", b.plain),
        Call::Otherwise => "every other call".into(),
    }
}

struct Asked {
    outcome: Outcome,
    millis: u64,
    scripts: Vec<String>,
}

/// Checks one part of the specification.
pub fn check_block(file: &File, block: &Block, program: &Program, solver: &Solver) -> Result<Report, Trouble> {
    with_part(file, block, |part| Ok(check_part(part, program, solver))).map_err(Trouble::Spec)?
}

fn check_part(part: &Part, program: &Program, solver: &Solver) -> Result<Report, Trouble> {
    let (a, block) = (part.a, part.block);
    let mut report = Report::default();
    let frame = |s| part.frame(s);
    let scope = [block.name.clone(), block.plain.clone()];
    let mut exec = Exec::new(
        part.spec,
        program,
        part.cx.clone(),
        scope,
        solver,
        part.bounded.clone(),
        &frame,
        part.spec.file.fork,
    );
    exec.run(part.hyps.clone(), part.pre).map_err(|s| match s {
        Stop::Wrong(d) => Trouble::Candidate(d),
        Stop::Broken(f) => Trouble::Broken(f),
    })?;
    let mut goals = std::mem::take(&mut exec.goals);
    let ends = std::mem::take(&mut exec.ends);
    for r in &exec.refused {
        report.refused.push(format!("{}: {}: {}", title(block), program.place(r.pc), r.why));
    }
    for end in &ends {
        goals.extend(at_end(part, program, end, &mut report).map_err(Trouble::Spec)?);
    }
    // The same place can be reached in several ways; each gets a number, in the order of the code.
    let mut seen: BTreeMap<String, u32> = BTreeMap::new();
    for g in &mut goals {
        let n = seen.entry(g.name.clone()).or_default();
        *n += 1;
        if *n > 1 {
            g.name = format!("{} (way {n})", g.name);
        }
    }
    // Where it may fail whatever it is, there is nothing to show when it does. That is said once.
    let failing: Vec<&End> = ends.iter().filter(|e| e.kind != Kind::Success).collect();
    let name = match (always(&block.reverts), always(&block.may_revert)) {
        (true, _) if failing.len() == ends.len() => Some(FAILS),
        (false, true) => Some("it may always fail"),
        _ => None,
    };
    if let (Some(name), Some(e), true) = (name, failing.first(), report.refused.is_empty()) {
        let name = format!("{name} ({} way{})", failing.len(), if failing.len() == 1 { "" } else { "s" });
        goals.push(Goal { name, hyps: vec![], goal: a.bool(true), path: e.path.clone() });
    }
    let start = Path::clone(&match (ends.first(), goals.first()) {
        (Some(e), _) => e.path.clone(),
        (None, Some(g)) => g.path.clone(),
        (None, None) => {
            if report.refused.is_empty() {
                report.refused.push(format!("{}: no run gets anywhere", block.name));
            }
            return Ok(report);
        }
    });
    for d in part.spec.duties.iter().chain(&part.duties) {
        let mut path = start.clone();
        path.conds = d.hyps.clone();
        goals.insert(0, Goal { name: d.name.clone(), hyps: d.hyps.clone(), goal: d.goal, path });
    }
    if a.exhausted() {
        report.refused.push(format!("{}: the values become too large to be followed", block.name));
    }
    let mut found = None;
    let answers = decide(part, &exec, &goals, program, solver, &mut found)?;
    report.branches = std::mem::take(&mut exec.pruned);
    let asked = report.branches.iter().map(|b| &b.1).chain(answers.iter().flat_map(|r| &r.scripts));
    report.uses_hashes = a.trusts_hashes() || asked.into_iter().any(|s| s.contains("keccak_"));
    for (g, r) in goals.iter().zip(answers) {
        report.items.push(Item {
            obligation: Obligation {
                name: format!("{}: {}", title(block), g.name),
                outcome: r.outcome,
                millis: r.millis,
            },
            scripts: r.scripts,
            place: program.place(g.path.pc),
            trail: trail(program, &g.path),
        });
    }
    // Where the solver's values did not show a failure, others may.
    let shown = |i: &Item| matches!(&i.obligation.outcome, Outcome::Refuted(c) if c.confirmed);
    if report.items.iter().any(|i| i.obligation.outcome != Outcome::Proved)
        && !report.items.iter().any(shown)
        && search(part, program, solver, &mut found)?
        && let Some(Some((c, what))) = found
    {
        let of = |i: &&mut Item| i.obligation.outcome != Outcome::Proved && i.obligation.name.contains(&what);
        match report.items.iter_mut().find(of) {
            Some(i) => i.obligation.outcome = Outcome::Refuted(c),
            None => report.items.push(Item {
                obligation: Obligation {
                    name: format!("{}: {what}", title(block)),
                    outcome: Outcome::Refuted(c),
                    millis: 0,
                },
                scripts: vec![],
                place: String::new(),
                trail: String::new(),
            }),
        }
    }
    // Something must be able to happen, or the hypotheses contradict each other and prove anything.
    let mut any_open = false;
    for end in &ends {
        let (s, _) = exec.question(&end.path.conds, a.bool(false), Mode::Open, false);
        match solver.ask(&s, solver.time)? {
            Answer::Sat(_) => {
                report.some_run = true;
                break;
            }
            Answer::Unknown(_) => any_open = true,
            Answer::Unsat => {}
        }
    }
    if !report.some_run && !any_open && report.refused.is_empty() {
        report.refused.push(format!(
            "{}: no run is possible at all, so whatever is said of runs says nothing; is there a call that meets every `requires`?",
            block.name
        ));
    }
    Ok(report)
}

fn trail(program: &Program, p: &Path) -> String {
    let mut out: Vec<String> = vec![];
    for pc in &p.trail {
        let s = program.labels.get(pc).cloned().unwrap_or_else(|| format!("{pc:#x}"));
        if out.last() != Some(&s) {
            out.push(s);
        }
    }
    if out.len() > 24 {
        let rest = out.split_off(out.len() - 12);
        out.truncate(12);
        out.push("...".into());
        out.extend(rest);
    }
    out.join(" > ")
}

fn at_end(part: &Part, program: &Program, end: &End, report: &mut Report) -> Parsed<Vec<Goal>> {
    let p = &end.path;
    let place = program.place(p.pc);
    let success = end.kind == Kind::Success;
    let how = match &end.kind {
        Kind::Success => format!("on return at {place}"),
        Kind::Revert => format!("on revert at {place}"),
        Kind::Halt(why) => format!("at {place}, where {why}"),
    };
    if success && p.logs.is_none() && !part.block.emits_all {
        report.refused.push(format!(
            "{}: {place}: a loop on the way logs events, and what a loop logs is not followed; only `emits anything` allows that",
            part.block.name
        ));
    }
    let all = part.statements(success, p.state, end.ret, p.logs.as_deref())?;
    Ok(all
        .into_iter()
        .map(|(name, goal)| {
            let name =
                if name == FAILS { format!("{name}, so no run returns at {place}") } else { format!("{name}, {how}") };
            Goal { name, hyps: p.conds.clone(), goal, path: p.clone() }
        })
        .collect())
}

/// What a search with random calls has found, once there was one.
type Found = Option<Option<(Counterexample, String)>>;

/// Whether random calls show a failure.
fn search(part: &Part, program: &Program, solver: &Solver, found: &mut Found) -> Result<bool, Trouble> {
    if found.is_none() {
        *found = Some(fuzz_part(part, &program.code, SEARCH, 1, solver.time).map_err(Trouble::Spec)?.found);
    }
    Ok(matches!(found, Some(Some(_))))
}

/// Puts every goal to the solver: first with products left open, then exactly where that did not do.
fn decide(
    part: &Part,
    exec: &Exec,
    goals: &[Goal],
    program: &Program,
    solver: &Solver,
    found: &mut Found,
) -> Result<Vec<Asked>, Trouble> {
    let a = part.a;
    let mut out: Vec<Option<Asked>> = goals.iter().map(|_| None).collect();
    // What the solver found, and whether the question said everything.
    let mut models: BTreeMap<usize, (HashMap<T, BigUint>, bool)> = BTreeMap::new();
    let mut todo: Vec<usize> = vec![];
    for (i, g) in goals.iter().enumerate() {
        if a.as_bool(g.goal) == Some(true) {
            out[i] = Some(Asked { outcome: Outcome::Proved, millis: 0, scripts: vec![] });
        } else {
            todo.push(i);
        }
    }
    let mut spent: BTreeMap<usize, u64> = BTreeMap::new();
    let mut reasons: BTreeMap<usize, String> = BTreeMap::new();
    // Most questions are easy. For the others it pays to look at cases before spending all the time.
    let quick = Duration::from_secs(2);
    // Most need little of what is known, and the rest of it only keeps the solver busy.
    for plain in [true, false] {
        let mut left = vec![];
        for some in todo.chunks(32) {
            let scripts: Vec<Script> =
                some.iter().map(|i| exec.lean_question(&goals[*i].hyps, goals[*i].goal, plain)).collect();
            for (k, (r, ms)) in solver.ask_all(&scripts, solver.time.min(quick)).into_iter().enumerate() {
                let total = spent.entry(some[k]).or_default();
                *total += ms;
                if r? == Answer::Unsat {
                    let scripts = vec![scripts[k].text.clone()];
                    out[some[k]] = Some(Asked { outcome: Outcome::Proved, millis: *total, scripts });
                } else {
                    left.push(some[k]);
                }
            }
        }
        todo = left;
    }
    let mut passes = vec![(Mode::Open, solver.time.min(quick))];
    if solver.time > quick {
        passes.push((Mode::Open, solver.time));
    }
    passes.push((Mode::Exact, solver.time));
    for (n, (mode, mut time)) in passes.into_iter().enumerate() {
        if mode == Mode::Exact && !todo.is_empty() {
            // Multiplying bit by bit is slow. Values that fail in a real run settle a question at once.
            let mut left = vec![];
            for i in todo {
                if let Some((m, whole)) = models.get(&i) {
                    let outcome = explain(part, exec, &goals[i], m.clone(), *whole, program, solver)?;
                    if matches!(&outcome, Outcome::Refuted(c) if c.confirmed) {
                        out[i] = Some(Asked { outcome, millis: spent[&i], scripts: vec![] });
                        continue;
                    }
                }
                left.push(i);
            }
            todo = left;
            let failed = out.iter().flatten().any(|o| o.outcome != Outcome::Proved);
            if failed || (!todo.is_empty() && search(part, program, solver, found)?) {
                // It will be refused in any case; what is left to find out is only how much of it is right.
                time = time.min(Duration::from_secs(5));
            }
        }
        if n == 1 {
            let mut left = vec![];
            for i in todo {
                let start = std::time::Instant::now();
                // Only where there was no answer: values that fit will not go away.
                let done = if models.contains_key(&i) { None } else { by_parts(a, exec, &goals[i], solver)? };
                *spent.entry(i).or_default() += start.elapsed().as_millis() as u64;
                match done {
                    Some(scripts) => {
                        out[i] = Some(Asked { outcome: Outcome::Proved, millis: spent[&i], scripts });
                    }
                    None => left.push(i),
                }
            }
            todo = left;
        }
        let mut next = vec![];
        // Not all at once: scripts of large contracts add up.
        for some in todo.chunks(32) {
            let some: Vec<usize> = some.to_vec();
            // Values were found with products left open: only the exact question can do better.
            let (some, wait): (Vec<usize>, Vec<usize>) =
                some.into_iter().partition(|i| mode == Mode::Exact || !models.contains_key(i));
            next.extend(wait);
            let made: Vec<(Script, bool)> =
                some.iter().map(|i| exec.question(&goals[*i].hyps, goals[*i].goal, mode, true)).collect();
            let open: Vec<bool> = made.iter().map(|m| m.0.open).collect();
            let about: Vec<bool> = made.iter().map(|m| m.1).collect();
            let scripts: Vec<Script> = made.into_iter().map(|m| m.0).collect();
            for (k, (r, ms)) in solver.ask_all(&scripts, time).into_iter().enumerate() {
                let i = some[k];
                let total = spent.entry(i).or_default();
                *total += ms;
                match r? {
                    Answer::Unsat => {
                        let scripts = vec![without_values(&scripts[k].text)];
                        out[i] = Some(Asked { outcome: Outcome::Proved, millis: *total, scripts });
                    }
                    Answer::Sat(m) => {
                        models.insert(i, (m, !about[k] && !open[k]));
                        if open[k] {
                            next.push(i);
                        }
                    }
                    Answer::Unknown(why) => {
                        reasons.insert(i, why);
                        next.push(i);
                    }
                }
            }
        }
        todo = next;
    }
    for (i, g) in goals.iter().enumerate() {
        if out[i].is_some() {
            continue;
        }
        let outcome = match models.remove(&i) {
            Some((m, whole)) => explain(part, exec, g, m, whole, program, solver)?,
            None => Outcome::Unknown(reasons.remove(&i).unwrap_or_else(|| "the solver gave up".into())),
        };
        out[i] = Some(Asked { outcome, millis: spent.get(&i).copied().unwrap_or(0), scripts: vec![] });
    }
    Ok(out.into_iter().flatten().collect())
}

/// Shows something for all numbers below an end: for the last one, and for the others. That is how it grows from
/// one round of a loop to the next.
fn by_last(
    a: &Arena,
    exec: &Exec,
    g: &Goal,
    (level, w, body): (u32, u32, T),
    solver: &Solver,
) -> Result<Option<Vec<String>>, Trouble> {
    let x = a.var("some", Sort::Bv(w));
    let one = a.instantiate(body, &[(level, x)]);
    let below = |t: &T| match &*a.node(*t) {
        Node::Ult(y, end) if *y == x && a.ground(*end) => Some(*end),
        _ => None,
    };
    // The end of the range is a condition for all that is said. Further inside there can be others, such as the
    // length of the list that `x` is an element of.
    let condition = |t: &T| match &*a.node(*t) {
        Node::Not(t) => match &*a.node(*t) {
            Node::And(v) => v.iter().find_map(below),
            _ => below(t),
        },
        _ => None,
    };
    let range = if let Node::Or(v) = &*a.node(one) { v.iter().find_map(condition) } else { None };
    let Some(end) = range.or_else(|| a.reachable(&[one]).iter().find_map(below)) else { return Ok(None) };
    // Whatever this is, `x` is it or is not.
    let last = a.sub(end, a.num(1, w));
    let mut others = g.hyps.clone();
    others.push(a.ne(x, last));
    let scripts = [
        exec.lean_question(&g.hyps, a.instantiate(body, &[(level, last)]), false),
        exec.lean_question(&others, one, false),
    ];
    for (r, _) in solver.ask_all(&scripts, solver.time.min(Duration::from_secs(20))) {
        if r? != Answer::Unsat {
            return Ok(None);
        }
    }
    Ok(Some(scripts.into_iter().map(|s| s.text).collect()))
}

/// Shows each part of a goal that says several things, plainly or in cases.
fn by_parts(a: &Arena, exec: &Exec, g: &Goal, solver: &Solver) -> Result<Option<Vec<String>>, Trouble> {
    let parts = match &*a.node(g.goal) {
        Node::And(v) => v.clone(),
        Node::Forall(level, w, body) => {
            if let Some(proof) = by_last(a, exec, g, (*level, *w, *body), solver)? {
                return Ok(Some(proof));
            }
            return by_cases(a, exec, g, solver);
        }
        _ => return by_cases(a, exec, g, solver),
    };
    let scripts: Vec<Script> = parts.iter().map(|t| exec.question(&g.hyps, *t, Mode::Open, false).0).collect();
    let mut proof = vec![];
    let answers = solver.ask_all(&scripts, solver.time.min(Duration::from_secs(4)));
    for ((t, s), (r, _)) in parts.iter().zip(scripts).zip(answers) {
        match r? {
            Answer::Unsat => proof.push(s.text),
            Answer::Sat(_) => return Ok(None),
            Answer::Unknown(_) => {
                let one = Goal { goal: *t, ..g.clone() };
                match by_cases(a, exec, &one, solver)? {
                    Some(more) => proof.extend(more),
                    None => return Ok(None),
                }
            }
        }
    }
    Ok(Some(proof))
}

/// Shows a goal in cases: slots that may be the same are, or are not. In each case numbers that were cut to a
/// word are first shown not to have been cut, and then taken as they are, so that sums can be compared as sums.
/// Gives all questions that were answered, or nothing if one was not.
fn by_cases(a: &Arena, exec: &Exec, g: &Goal, solver: &Solver) -> Result<Option<Vec<String>>, Trouble> {
    let mut pairs: Vec<(T, T)> = vec![];
    for t in a.reachable(&[g.goal]) {
        if let Node::Select(arr, i) = &*a.node(t)
            && let Node::Store(_, k, _) = &*a.node(*arr)
            && a.ground(*i)
            && a.ground(*k)
            && !pairs.contains(&(*k, *i))
            && !pairs.contains(&(*i, *k))
        {
            pairs.push((*k, *i));
        }
    }
    pairs.truncate(3);
    let time = solver.time.min(Duration::from_secs(20));
    let mut proof = vec![];
    for case in 0..1u32 << pairs.len() {
        let mut hyps = g.hyps.clone();
        let (mut with, mut apart) = (HashMap::new(), vec![]);
        for (n, (k, i)) in pairs.iter().enumerate() {
            if case >> n & 1 == 0 {
                apart.push((*k, *i));
                hyps.push(a.ne(*k, *i));
            } else {
                hyps.push(a.eq(*k, *i));
                with.insert(*i, *k);
            }
        }
        let goal = a.while_apart(&apart, || a.replace(g.goal, &mut with, &[]));
        let mut claims = vec![];
        for t in a.reachable(&[goal]) {
            if let Node::Concat(p) = &*a.node(t)
                && let [zeros, low] = p[..]
                && a.as_u64(zeros) == Some(0)
                && let Node::Lin(terms, c, n) = &*a.node(low)
                && a.ground(t)
            {
                let w = a.width(t);
                // A factor in the upper half is a negative one.
                let part = |t: T, k: &BigUint| {
                    if k.bits() < u64::from(*n) {
                        a.scale(t, k)
                    } else {
                        a.sub(a.num(0, w), a.scale(t, &(pow2(*n) - k)))
                    }
                };
                let whole = terms.iter().fold(part(a.num(1, w), c), |s, (x, k)| a.add(s, part(a.zext(*x, w), k)));
                claims.push((t, whole));
            }
        }
        claims.truncate(8);
        let made: Vec<Script> =
            claims.iter().map(|(t, e)| exec.question(&hyps, a.eq(*t, *e), Mode::Open, false).0).collect();
        let mut with = HashMap::new();
        for ((r, _), (s, (t, e))) in solver.ask_all(&made, time).into_iter().zip(made.iter().zip(&claims)) {
            if r? == Answer::Unsat {
                with.insert(*t, *e);
                proof.push(s.text.clone());
            }
        }
        let goal = a.while_apart(&apart, || a.replace(goal, &mut with, &[]));
        let (s, _) = exec.question(&hyps, goal, Mode::Open, false);
        if solver.ask(&s, time)? != Answer::Unsat {
            return Ok(None);
        }
        proof.push(s.text);
    }
    Ok(Some(proof))
}

/// The question alone, as evidence: after "unsat" there are no values to ask for.
fn without_values(s: &str) -> String {
    s.lines().filter(|l| !l.starts_with("(get-value")).map(|l| format!("{l}\n")).collect()
}

/// Values of all variables from what the solver said, with real hashes where it made some up.
fn fill(part: &Part, values: &HashMap<T, BigUint>) -> Model {
    let a = part.a;
    let env = &part.spec.env;
    let mut m = Model::default();
    for (_, t) in env.named() {
        m.vars.insert(t, Val::Bv(BigUint::default()));
    }
    let mut bytes: HashMap<T, BTreeMap<u64, u8>> = HashMap::new();
    let mut words: HashMap<T, BTreeMap<BigUint, BigUint>> = HashMap::new();
    let put = |m: &mut Model, arr: T, b: &BTreeMap<u64, u8>, size: usize| {
        let mut v = vec![0; size];
        for (k, x) in b {
            if let Some(p) = v.get_mut(*k as usize) {
                *p = *x;
            }
        }
        m.vars.insert(arr, Val::Bytes(Rc::new(v)));
    };
    for (t, v) in values {
        if let Node::Var(_, Sort::Bv(_)) = &*a.node(*t) {
            m.vars.insert(*t, Val::Bv(v.clone()));
        }
    }
    const MOST: usize = 1 << 16;
    let size = match m.vars.get(&env.size) {
        Some(Val::Bv(v)) => low64(v).unwrap_or(0).min(MOST as u64) as usize,
        _ => 0,
    };
    let room = |arr: T| if arr == env.calldata { size } else { MOST };
    bytes.insert(env.calldata, a.known_bytes(env.calldata));
    put(&mut m, env.calldata, &bytes[&env.calldata], size);
    for arr in [part.pre.storage, part.pre.transient] {
        words.insert(arr, BTreeMap::new());
        m.vars.insert(arr, Val::Words(Rc::default()));
    }
    let mut order: Vec<T> = values.keys().copied().collect();
    // Parts come before the whole, so places are known before what is there.
    order.sort();
    for t in order {
        let v = &values[&t];
        match &*a.node(t) {
            Node::Read(arr, off, n) => {
                let Ok(o) = Eval::new(a, &part.spec.defs, &m).bv(*off) else { continue };
                let Some(o) = low64(&o).filter(|o| *o < MOST as u64) else { continue };
                let b = bytes.entry(*arr).or_default();
                for (i, x) in to_bytes(v, *n as usize).into_iter().enumerate() {
                    b.entry(o + i as u64).or_insert(x);
                }
                put(&mut m, *arr, &bytes[arr], room(*arr));
            }
            Node::Select(arr, i) => {
                let mut e = Eval::new(a, &part.spec.defs, &m);
                let Ok(at) = e.bv(*i) else { continue };
                let (mut arr, mut written) = (*arr, false);
                while let Node::Store(below, k, _) = &*a.node(arr) {
                    written |= e.bv(*k).as_ref() == Ok(&at);
                    arr = *below;
                }
                if !written {
                    let w = words.entry(arr).or_default();
                    w.entry(at).or_insert_with(|| v.clone());
                    let w: BTreeMap<_, _> =
                        w.iter().filter(|x| x.1.bits() > 0).map(|(k, v)| (k.clone(), v.clone())).collect();
                    m.vars.insert(arr, Val::Words(Rc::new(w)));
                }
            }
            Node::App(f, args, _) if !matches!(f, Fun::Def(_) | Fun::Exp) => {
                let mut e = Eval::new(a, &part.spec.defs, &m);
                let args: Vec<BigUint> = args.iter().filter_map(|x| e.bv(*x).ok()).collect();
                m.apps.entry((*f, args)).or_insert_with(|| v.clone());
            }
            _ => {}
        }
    }
    // All that lies in a mapping counts in its sum, also under keys that only this question had.
    part.note_hashes(&mut m, &values.keys().copied().collect::<Vec<_>>());
    // Sums count keys the question never looked at. The rest goes to some of them, so that the sum is right.
    for (t, v) in values {
        let Node::MapSum(st, base, key, val, off) = &*a.node(*t) else { continue };
        let mut e = Eval::new(a, &part.spec.defs, &m);
        let (Ok(now), Ok(base)) = (e.bv(*t), e.bv(*base)) else { continue };
        let Some(Val::Words(w)) = m.vars.get(st).cloned() else { continue };
        let (mut w, mut rest) = ((*w).clone(), if *v > now { v - now } else { continue });
        for k in 0..6u32 {
            let part = rest.clone().min(mask(*val));
            rest -= &part;
            let mut input = to_bytes(&(BigUint::from(0x5075_u32 + k) & mask(*key)), 32);
            input.extend(to_bytes(&base, 32));
            let slot = keccak(&input);
            if part.bits() > 0 && !w.contains_key(&slot) {
                w.insert(slot.clone(), part << *off);
                m.preimages.insert(slot, input);
            }
        }
        m.vars.insert(*st, Val::Words(Rc::new(w)));
    }
    m
}

/// The call that a model describes.
fn input_of(part: &Part, m: &Model) -> Input {
    let env = &part.spec.env;
    let mut input = Input { gas: 30_000_000, ..Input::default() };
    for (n, t) in env.named() {
        if let Some(Val::Bv(v)) = m.vars.get(&t)
            && n != "calldata.size"
        {
            input.env.insert(n.into(), v.clone());
        }
    }
    if let Some(Val::Bytes(b)) = m.vars.get(&env.calldata) {
        input.calldata = b.to_vec();
    }
    if let Some(Val::Words(w)) = m.vars.get(&part.pre.storage) {
        input.storage = (**w).clone();
    }
    if let Some(Val::Words(w)) = m.vars.get(&part.pre.transient) {
        input.transient = (**w).clone();
    }
    for ((f, args), v) in &m.apps {
        if let (Fun::Balance, [k]) = (f, &args[..]) {
            input.balances.insert(k.clone(), v.clone());
        }
    }
    input
}

/// Turns the solver's values into a counterexample, and tries it.
fn explain(
    part: &Part,
    exec: &Exec,
    g: &Goal,
    values: HashMap<T, BigUint>,
    whole: bool,
    program: &Program,
    solver: &Solver,
) -> Result<Outcome, Trouble> {
    let a = part.a;
    let mut tries = vec![values];
    let small = a.ule(part.spec.env.size, a.word(1024));
    let size = tries[0].get(&part.spec.env.size).cloned().unwrap_or_default();
    if size > BigUint::from(1024u32) {
        let mut hyps = g.hyps.clone();
        hyps.push(small);
        let (s, _) = exec.question(&hyps, g.goal, Mode::Open, true);
        if let Answer::Sat(m) = solver.ask(&s, solver.time.min(Duration::from_secs(10)))? {
            tries.insert(0, m);
        }
    }
    let mut last = None;
    let mut endless = false;
    for v in tries {
        let mut m = fill(part, &v);
        let mut terms = g.hyps.clone();
        terms.push(g.goal);
        part.note_hashes(&mut m, &terms);
        let input = input_of(part, &m);
        let (judged, out) = part.judge(&program.code, &input, &m.preimages).map_err(Trouble::Spec)?;
        endless |= out.ending == Ending::OutOfGas;
        let mut values = part.describe(&input, &m);
        if let Judgement::Broken(all, how) = judged {
            // A run can break several statements: this one's own, if it is among them.
            let own = all.iter().find(|w| g.name.starts_with(&format!("{w}, ")));
            let what = own.or(all.first()).cloned().unwrap_or_default();
            return Ok(Outcome::Refuted(Counterexample {
                values,
                confirmed: true,
                explanation: format!("run in revm with these values, {how}, but it must hold that {what}"),
            }));
        }
        if g.path.general {
            values.extend(inside(part, program, &g.path, &m));
        }
        last.get_or_insert(values);
    }
    let values = last.unwrap_or_default();
    Ok(if g.path.general {
        Outcome::Refuted(Counterexample {
            values,
            confirmed: false,
            explanation: "the invariants allow a state in which this is false. Either the code is wrong, or the \
                          invariants say too little: they are all that is known after a loop"
                .into(),
        })
    } else if whole {
        Outcome::Refuted(Counterexample {
            values,
            confirmed: false,
            explanation: if endless {
                "a run with these values uses up all of its gas: it may go round in a loop for ever"
            } else {
                "the solver found these values, but a run with them did not show the failure"
            }
            .into(),
        })
    } else {
        Outcome::Unknown(format!(
            "not shown, and not refuted either: the solver knows only some facts about sums, hashes, products and \
             statements about all values, and with these the claim could fail for {}",
            values.iter().take(8).map(|(n, v)| format!("{n} = {v}")).collect::<Vec<_>>().join(", ")
        ))
    })
}

/// What a run looks like at a place inside or behind a loop.
fn inside(part: &Part, program: &Program, p: &Path, m: &Model) -> Vec<(String, String)> {
    let a = part.a;
    let mut e = Eval::new(a, &part.spec.defs, m);
    let mut out = vec![];
    if let Some(cut) = program.cuts.get(&p.pc) {
        let mut cx = part.cx.clone();
        cx.now = p.look();
        cx.entry = Some(p.look());
        for n in &cut.lets {
            let Ok(v) = cx.one_value(&n.what.1, "@let") else { continue };
            cx.names.push((n.what.0.clone(), v.clone()));
            if let V::Num(x) = v
                && let Ok(x) = e.bv(x.t)
            {
                out.push((format!("{} at {}", n.what.0, program.place(p.pc)), show_number(&x)));
            }
        }
    }
    for (i, t) in p.stack.iter().rev().enumerate().take(10) {
        if let Ok(v) = e.bv(*t) {
            out.push((format!("stack[{i}] at {}", program.place(p.pc)), show_number(&v)));
        }
    }
    out
}
