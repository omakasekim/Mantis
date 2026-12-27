//! The specification and the candidate as files, and the answer in the words of `mantis-core`.

use std::collections::BTreeMap;
use std::time::{Duration, Instant};

use mantis_core::{Backend, Candidate, Counterexample, Failure, Limits, Obligation, Outcome, Proof, Task, Trusted};
use mantis_core::{Verdict, sha256};

use crate::about::about_part;
use crate::asm::{Bad, Program, assemble, attach, disassemble, parse_hex};
use crate::facts::HASH_GAP_BITS;
use crate::fuzz::fuzz_part;
use crate::lang::{Block, Call, Diag, File, Kind, parse};
use crate::smt::{Solver, find};
use crate::spec::mentions;
use crate::verify::{Report, Trouble, check_block, title, with_part, with_stack};

/// Runs in revm after every proof, to catch a mistake of our own.
const SELF_TEST: u64 = 60;
const SPEC: &str = ".evmspec";
const ASM: &str = "code.easm";
const HEX: &str = "code.hex";
const NOTES: &str = "code.inv";

/// Checks EVM bytecode with z3 and revm.
#[derive(Clone, Copy, Debug, Default)]
pub struct Evm;

struct Read {
    name: String,
    text: String,
    file: File,
    /// Bytecode the person has fixed.
    code: Option<Vec<u8>>,
}

fn read_spec(task: &Task) -> Result<Read, String> {
    let mut found: Option<(&String, &String)> = None;
    let mut code = None;
    for (path, text) in &task.spec {
        if path.ends_with(SPEC) {
            if let Some((first, _)) = found {
                return Err(format!("there are two specifications, {first} and {path}; one task has one"));
            }
            found = Some((path, text));
        } else if path == HEX {
            code = Some(parse_hex(text).map_err(|d| d.show(path, text))?);
        } else {
            return Err(format!(
                "{path} is not a file this backend knows; a task has one *{SPEC}, and {HEX} if the bytecode is given"
            ));
        }
    }
    let Some((name, text)) = found else {
        return Err(format!("there is no specification; its name must end in {SPEC}"));
    };
    let file = parse(text).map_err(|d| d.show(name, text))?;
    if let Some(c) = &code {
        deployable(c)?;
    }
    Ok(Read { name: name.clone(), text: text.clone(), file, code })
}

fn deployable(code: &[u8]) -> Result<(), String> {
    match code {
        [] => Err("there is no code; an address without code accepts every call and does nothing".into()),
        [0xef, ..] => Err("code that begins with 0xef cannot be put on chain, and may mean something else".into()),
        _ => Ok(()),
    }
}

enum Refused {
    Forbidden(String),
    Wrong(String),
}

/// The code to be checked, its annotations, and the file they are in.
fn read_candidate(read: &Read, c: &Candidate) -> Result<(Program, String), Refused> {
    let get = |n: &str| c.files.get(n);
    for path in c.files.keys() {
        if path.ends_with(SPEC) {
            return Err(Refused::Forbidden(format!("{path}: a candidate cannot bring a specification of its own")));
        }
        if read.code.is_some() && (path == HEX || path == ASM) {
            return Err(Refused::Forbidden(format!(
                "{path}: the bytecode is given in the task and cannot be replaced"
            )));
        }
        if ![ASM, HEX, NOTES].contains(&path.as_str()) {
            return Err(Refused::Wrong(format!(
                "{path} is not a file of a candidate; see the description of the task"
            )));
        }
    }
    let bad = |name: &str, text: &str, b: Bad| match b {
        Bad::Error(d) => Refused::Wrong(d.show(name, text)),
        Bad::Forbidden(w) => Refused::Forbidden(format!("{name}: {w}")),
    };
    let wrong = |s: &str| Refused::Wrong(s.to_string());
    if let Some(text) = get(ASM) {
        if get(HEX).is_some() || get(NOTES).is_some() {
            return Err(wrong("give either code.easm, or code.hex with code.inv, not both"));
        }
        let p = assemble(text).map_err(|b| bad(ASM, text, b))?;
        deployable(&p.code).map_err(Refused::Wrong)?;
        return Ok((p, ASM.into()));
    }
    let code = match (&read.code, get(HEX)) {
        (Some(c), _) => c.clone(),
        (None, Some(text)) => parse_hex(text).map_err(|d| Refused::Wrong(d.show(HEX, text)))?,
        (None, None) => return Err(wrong("there is no code: the candidate needs a file code.easm")),
    };
    deployable(&code).map_err(Refused::Wrong)?;
    let mut p = Program { code, ..Program::default() };
    if let Some(text) = get(NOTES) {
        attach(&mut p, text).map_err(|b| bad(NOTES, text, b))?;
    }
    Ok((p, NOTES.into()))
}

fn solver(limits: &Limits) -> Result<(Solver, Trusted), Failure> {
    let time = limits.time.max(Duration::from_secs(1));
    let solver = Solver { program: find()?, time, memory_mb: limits.memory_mb };
    let z3 = solver.identify()?;
    Ok((solver, z3))
}

fn trusted(z3: Trusted) -> Vec<Trusted> {
    vec![
        z3,
        Trusted {
            what: "mantis-evm: its reading of the specification, of EVM bytecode, and what it asks z3".into(),
            version: env!("CARGO_PKG_VERSION").into(),
            sha256: None,
        },
    ]
}

/// What the claim leaves out.
fn assumptions(file: &File, code: &[u8], hashes: bool) -> Vec<String> {
    let mut v = vec![
        format!(
            "The claim is about this bytecode, SHA-256 {}, run under the rules of the fork {:?}. Whether it is what lies at some address has to be compared.",
            sha256(code),
            file.fork
        ),
        "The call is given enough gas. A run that ends for lack of gas, or at an SSTORE with 2300 gas or less left, changes nothing and is not covered. That there is no endless loop is shown; how much gas is enough is not.".into(),
        "The contract is not called by STATICCALL. In such a call every write and every event makes it fail.".into(),
        "The code comes to no CALL, CREATE or SELFDESTRUCT (this is shown), so nobody can call back into it during a call and the depth of calls does not matter.".into(),
        "\"Storage\" is that of the account in whose name the code runs. Reached by DELEGATECALL, that is the caller's.".into(),
        "Calldata is no longer than 2**32 bytes.".into(),
    ];
    let covered: Vec<String> = file.blocks.iter().map(title).collect();
    let all = file.blocks.iter().any(|b| b.call != Call::Otherwise && matches!(b.call, Call::Entry))
        || file.blocks.iter().any(|b| b.call == Call::Otherwise);
    v.push(if all {
        format!("Covered are {}.", covered.join(", "))
    } else {
        format!("Covered are only calls of {}. Nothing is said about other calldata.", covered.join(", "))
    });
    if file.blocks.iter().any(|b| matches!(b.call, Call::Function { .. })) {
        v.push("A call of a function is one whose calldata has its selector, is long enough for all arguments, and has nothing in the unused bits of an argument.".into());
    }
    for b in &file.blocks {
        if !b.requires.is_empty() {
            let r: Vec<String> = b.requires.iter().map(|e| e.to_string()).collect();
            v.push(format!("Of {} only calls are covered for which: {}.", title(b), r.join(" && ")));
        }
        if b.may_revert.iter().any(|e| e.kind == Kind::Bool(true)) {
            v.push(format!("{} may fail at any time; what is said of it is about calls that succeed.", title(b)));
        }
        if b.modifies_all {
            v.push(format!("{} may change any storage; only `ensures` says something about it.", title(b)));
        }
        if b.emits_all {
            v.push(format!("Nothing is said about the events of {}.", title(b)));
        }
    }
    if !file.invariants.is_empty() {
        v.push("The invariants of the contract are taken to hold before a call and shown to hold after it. That they hold after deployment is not checked.".into());
        if file.invariants.iter().any(|e| mentions(file, e, &["balance", "selfbalance"])) {
            v.push("Where an invariant speaks of the balance of the contract, before a call it means the balance without the value of the call. Between calls that balance can only grow: nothing but this code spends it, so the account has no key of its own and is no proxy for other code.".into());
        }
        if !all || file.blocks.iter().any(|b| !b.requires.is_empty()) {
            v.push("A call that is not covered could break the invariants of the contract, and after it nothing here is known to hold.".into());
        }
    }
    if hashes {
        v.push(format!(
            "keccak256: of the hashes a run or the specification computes, no two of different input are equal, and none has a second input among the keys of a mapping. They are at least 2**{HASH_GAP_BITS} away from each other and from both ends of the 2**256 slots. No exception is known, and to find one is taken to be infeasible."
        ));
    }
    v
}

const AXIOMS: [&str; 2] = ["keccak256.collision_free", "keccak256.far_apart"];

/// The first few failures in full; an agent cannot use more at once.
fn feedback(items: &[&crate::verify::Item], refused: &[String]) -> String {
    let mut s = String::new();
    for r in refused.iter().take(6) {
        s += &format!("cannot be followed: {r}\n");
    }
    for i in items.iter().take(4) {
        s += &format!("\nnot shown: {}\n", i.obligation.name);
        if !i.trail.is_empty() {
            s += &format!("  the way there: {}\n", i.trail);
        }
        match &i.obligation.outcome {
            Outcome::Refuted(c) => {
                s += if c.confirmed {
                    "  counterexample, confirmed by a run:\n"
                } else {
                    "  counterexample, not confirmed:\n"
                };
                for (n, v) in c.values.iter().take(24) {
                    s += &format!("    {n} = {v}\n");
                }
                s += &format!("  {}\n", c.explanation);
            }
            Outcome::Unknown(why) => s += &format!("  {why}\n"),
            Outcome::Proved => {}
        }
    }
    if items.len() > 4 {
        s += &format!("\nand {} more:\n", items.len() - 4);
        for i in items.iter().skip(4).take(12) {
            s += &format!("  {}\n", i.obligation.name);
        }
    }
    s
}

fn rejected(feedback: String) -> Verdict {
    Verdict::Rejected { obligations: vec![], feedback }
}

impl Evm {
    pub fn new() -> Self {
        Evm
    }

    fn decide(&self, task: &Task, candidate: &Candidate, limits: &Limits) -> Result<Verdict, Failure> {
        let (solver, z3) = solver(limits)?;
        let read = match read_spec(task) {
            Ok(r) => r,
            Err(e) => return Err(Failure(format!("the specification cannot be used: {e}"))),
        };
        let (program, notes) = match read_candidate(&read, candidate) {
            Ok(p) => p,
            Err(Refused::Forbidden(what)) => return Ok(Verdict::Forbidden { what }),
            Err(Refused::Wrong(w)) => return Ok(rejected(w)),
        };
        let mut all = vec![];
        for block in &read.file.blocks {
            let report: Report = match check_block(&read.file, block, &program, &solver) {
                Ok(r) => r,
                Err(Trouble::Spec(d)) => {
                    return Err(Failure(format!(
                        "the specification cannot be used: {}",
                        d.show(&read.name, &read.text)
                    )));
                }
                Err(Trouble::Candidate(d)) => {
                    let text = candidate.files.get(&notes).map(String::as_str).unwrap_or("");
                    let in_part =
                        format!("\nwhile checking {}; `@invariant[name]` is for one function only", title(block));
                    return Ok(rejected(d.show(&notes, text) + &in_part));
                }
                Err(Trouble::Broken(f)) => return Err(f),
            };
            all.push((block, report));
        }
        let bad: Vec<_> =
            all.iter().flat_map(|(_, r)| &r.items).filter(|i| i.obligation.outcome != Outcome::Proved).collect();
        let refused: Vec<String> = all.iter().flat_map(|(_, r)| r.refused.clone()).collect();
        if !bad.is_empty() || !refused.is_empty() || all.is_empty() {
            // Real failures first: they are the shortest way to the mistake.
            let mut bad = bad;
            bad.sort_by_key(|i| match &i.obligation.outcome {
                Outcome::Refuted(c) if c.confirmed => 0,
                Outcome::Refuted(_) => 1,
                _ => 2,
            });
            let feedback = feedback(&bad, &refused);
            let mut obligations: Vec<Obligation> = bad.iter().map(|i| i.obligation.clone()).collect();
            obligations.extend(refused.into_iter().map(|r| Obligation {
                name: r,
                outcome: Outcome::Unknown("this cannot be followed".into()),
                millis: 0,
            }));
            obligations.extend(
                all.iter()
                    .flat_map(|(_, r)| &r.items)
                    .filter(|i| i.obligation.outcome == Outcome::Proved)
                    .map(|i| i.obligation.clone()),
            );
            return Ok(Verdict::Rejected { obligations, feedback });
        }
        // Somebody who knows nothing of our terms gets the last word.
        let mut untried = vec![];
        for (block, _) in &all {
            let tried = with_part(&read.file, block, |p| fuzz_part(p, &program.code, SELF_TEST, 1, limits.time))
                .map_err(|d| Failure(d.show(&read.name, &read.text)))?;
            if let Some((c, _)) = tried.found {
                return Err(Failure(format!(
                    "Mantis contradicts itself: everything was proved, but a run in revm fails. Do not use the result, and report this. {}: {:?}",
                    c.explanation, c.values
                )));
            }
            if tried.counted == 0 {
                untried.push(title(block));
            }
        }
        let hashes = all.iter().any(|(_, r)| r.uses_hashes);
        let mut assumptions = assumptions(&read.file, &program.code, hashes);
        for (b, r) in &all {
            if !r.some_run {
                assumptions.push(format!(
                    "For {} the solver could not find a call that meets everything required, nor rule it out; if there is none, the claim about it is empty.",
                    title(b)
                ));
            }
        }
        for name in untried {
            assumptions.push(format!(
                "For {name} no call could be made up that surely meets everything required, so this part of the proof was not compared with runs in revm."
            ));
        }
        let mut evidence = evidence(&all, &program, &read);
        let mut obligations = vec![];
        for (_, r) in all {
            obligations.extend(r.items.into_iter().map(|i| i.obligation));
        }
        evidence.insert("transcript.json".into(), transcript(&obligations));
        Ok(Verdict::Proved(Proof {
            obligations,
            axioms: if hashes { AXIOMS.iter().map(|a| a.to_string()).collect() } else { vec![] },
            assumptions,
            trusted: trusted(z3),
            evidence,
            recheck: vec!["sh".into(), "check.sh".into()],
        }))
    }
}

/// A line of JSON for each obligation; written by hand because only names and numbers are in it.
fn transcript(all: &[Obligation]) -> String {
    let quote = |s: &str| {
        let mut o = String::from("\"");
        for c in s.chars() {
            match c {
                '"' | '\\' => {
                    o.push('\\');
                    o.push(c);
                }
                c if (c as u32) < 32 => o += &format!("\\u{:04x}", c as u32),
                c => o.push(c),
            }
        }
        o + "\""
    };
    let rows: Vec<String> = all
        .iter()
        .map(|o| format!("  {{\"name\": {}, \"outcome\": \"proved\", \"millis\": {}}}", quote(&o.name), o.millis))
        .collect();
    format!("[\n{}\n]\n", rows.join(",\n"))
}

fn evidence(all: &[(&Block, Report)], program: &Program, read: &Read) -> BTreeMap<String, String> {
    let mut files = BTreeMap::new();
    let mut names = vec![];
    for (block, r) in all {
        for (i, (pc, script)) in r.branches.iter().enumerate() {
            let path = format!("smt/{}-way-{:03}.smt2", block.name, i + 1);
            let place = program.place(*pc);
            files.insert(
                path.clone(),
                format!("; one way on from {place} was left out as impossible; right if the answer is unsat\n{script}"),
            );
            names.push(path);
        }
        for (i, item) in r.items.iter().enumerate() {
            let about: String = item.obligation.name.chars().filter(|c| !c.is_control()).collect();
            for (k, script) in item.scripts.iter().enumerate() {
                let path = format!("smt/{}-{:03}-{}.smt2", block.name, i + 1, k + 1);
                let of = item.scripts.len();
                files.insert(
                    path.clone(),
                    format!("; {about}\n; question {} of {of}; proved if every answer is unsat\n{script}", k + 1),
                );
                names.push(path);
            }
        }
    }
    let hex: String = program.code.iter().map(|b| format!("{b:02x}")).collect();
    files.insert("bytecode.hex".into(), format!("{hex}\n"));
    files.insert("bytecode.txt".into(), disassemble(&program.code, read.file.fork));
    files.insert(
        "check.sh".into(),
        "#!/bin/sh\n# Asks z3 every question again. Each must be answered with unsat.\n\
         # MANTIS_Z3 names another z3, MANTIS_MEMORY how many megabytes it may take.\ncd \"$(dirname \"$0\")\" || exit 1\n\
         z3=${MANTIS_Z3:-z3}\nbad=0\ncount=0\nfor f in smt/*.smt2; do\n  [ -e \"$f\" ] || continue\n  count=$((count + 1))\n  \
         r=$(\"$z3\" -T:600 \"-memory:${MANTIS_MEMORY:-4096}\" \"$f\" 2>&1)\n  if [ \"$r\" != unsat ]; then\n    echo \"$f: $r\"\n    bad=$((bad + 1))\n  fi\ndone\n"
            .to_string()
            + &format!(
                "if [ \"$count\" -ne {} ]; then\n  echo \"$count questions, but there should be {}\"\n  exit 1\nfi\n\
                 echo \"$count questions, $bad not answered with unsat\"\n[ \"$bad\" -eq 0 ]\n",
                names.len(),
                names.len()
            ),
    );
    files
}

impl Backend for Evm {
    fn name(&self) -> &'static str {
        "evm"
    }

    fn available(&self) -> Result<Vec<Trusted>, Failure> {
        let s = Solver { program: find()?, time: Duration::from_secs(5), memory_mb: 512 };
        Ok(trusted(s.identify()?))
    }

    fn given_code(&self) -> Option<&'static str> {
        Some(HEX)
    }

    fn check_spec(&self, task: &Task, limits: &Limits) -> Result<Result<Vec<String>, String>, Failure> {
        let read = match read_spec(task) {
            Ok(r) => r,
            Err(e) => return Ok(Err(e)),
        };
        let (solver, _) = solver(limits)?;
        with_stack(|| {
            let (mut warnings, start) = (vec![], Instant::now());
            for (n, b) in read.file.blocks.iter().enumerate() {
                let time = limits.time.saturating_sub(start.elapsed());
                let r = with_part(&read.file, b, |p| Ok(about_part(p, &solver, n == 0, time)));
                match r {
                    Ok(Ok(Ok(w))) => warnings.extend(w),
                    Ok(Err(f)) => return Err(f),
                    Ok(Ok(Err(d))) | Err(d) => return Ok(Err(d.show(&read.name, &read.text))),
                }
            }
            if !read.file.blocks.iter().any(|b| matches!(b.call, Call::Otherwise | Call::Entry)) {
                warnings.push(
                    "Nothing is said about calls of other functions. Add `otherwise reverts` if there are none.".into(),
                );
            }
            Ok(Ok(warnings))
        })?
    }

    fn brief(&self, task: &Task) -> String {
        let read = match read_spec(task) {
            Ok(r) => r,
            Err(e) => return format!("The specification of this task cannot be read: {e}"),
        };
        let mut s = String::from(include_str!("brief.md"));
        if let Some(code) = &read.code {
            s += "\n## The bytecode\n\nIt is given and stays as it is. Answer with one file, `code.inv`, that has the \
                  invariants its loops need, each below the place of a JUMPDEST. There are no instructions in it, and \
                  it may be empty if there are no loops. For example:\n\n```\nat loop = 0x1a\n  @let i = stack[0]\n  \
                  @invariant i <= n\n  @decreases n - i\n```\n\nThe code:\n\n```\n";
            s += &disassemble(code, read.file.fork);
            s += "```\n";
        } else {
            s += "\n## What to answer with\n\nOne file, `code.easm`: the assembly of the whole contract.\n";
        }
        s += &format!("\n## The specification\n\n```\n{}\n```\n", read.text.trim_end());
        if !task.notes.is_empty() {
            s += &format!("\n## Notes\n\n{}\n", task.notes);
        }
        s
    }

    fn spec_guide(&self) -> String {
        include_str!("guide.md").into()
    }

    fn check(&self, task: &Task, candidate: &Candidate, limits: &Limits) -> Result<Verdict, Failure> {
        with_stack(|| self.decide(task, candidate, limits))?
    }

    fn fuzz(
        &self,
        task: &Task,
        candidate: &Candidate,
        runs: u64,
        seed: u64,
        limits: &Limits,
    ) -> Result<Option<Counterexample>, Failure> {
        with_stack(|| {
            let read = read_spec(task).map_err(|e| Failure(format!("the specification cannot be used: {e}")))?;
            let (program, _) = match read_candidate(&read, candidate) {
                Ok(p) => p,
                Err(Refused::Forbidden(w) | Refused::Wrong(w)) => {
                    return Err(Failure(format!("the candidate cannot be run: {w}")));
                }
            };
            let parts = read.file.blocks.len() as u64;
            let (each, start) = (runs.div_ceil(parts.max(1)), Instant::now());
            let mut counted = 0;
            for (n, b) in read.file.blocks.iter().enumerate() {
                let show = |d: Diag| Failure(d.show(&read.name, &read.text));
                // What one part does not use of its time is for the others.
                let time = limits.time.saturating_sub(start.elapsed()) / (parts as u32 - n as u32);
                let t = with_part(&read.file, b, |p| fuzz_part(p, &program.code, each, seed, time)).map_err(show)?;
                if let Some((c, _)) = t.found {
                    return Ok(Some(c));
                }
                counted += t.counted;
            }
            if counted == 0 && runs > 0 {
                let time = if start.elapsed() < limits.time { "" } else { "in time " };
                return Err(Failure(format!(
                    "no call could be made up {time}that meets everything the specification requires, so nothing was tried"
                )));
            }
            Ok(None)
        })?
    }
}
