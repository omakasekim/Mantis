//! Follows every run of the bytecode at once, with terms in place of values.
//!
//! A run is cut where the candidate wrote an invariant. On arrival the invariant must hold; from there one
//! run goes on for all iterations, in which whatever the loop changes has any value the invariant allows. What
//! a loop changes is found by following it: at first nothing is taken to change, and as long as a way back to
//! the cut shows a change that was not allowed for, the loop is followed again with that change allowed.

use std::collections::BTreeMap;
use std::rc::Rc;
use std::time::Duration;

use mantis_core::Failure;
use num_bigint::BigUint;

use crate::asm::{Note, Program};
use crate::facts::{Bounded, Facts, settle};
use crate::lang::{Diag, Fork};
use crate::op;
use crate::smt::{Answer, Mode, Script, Solver, script};
use crate::spec::{Cx, Log, Look, N, Spec, State, less, same};
use crate::term::{Arena, Bin, Fun, Node, Sort, T, pow2};

/// To touch memory beyond this costs more gas than a counter of 64 bits can hold.
pub const MEMORY_END: u64 = 1 << 42;
const STACK: usize = 1024;
const MAX_STEPS: u64 = 400_000;
const MAX_PATHS: usize = 1500;
const MAX_SPLITS: usize = 5000;
const MAX_VISITS: u32 = 2000;
const MAX_FORKS: u32 = 24;
const MAX_NESTING: usize = 24;
const MAX_ROUNDS: usize = 60;
/// Copies up to this length become one value.
const SHORT: u64 = 512;

/// How a run ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Success,
    Revert,
    /// The machine stopped it: all changes are undone, and nothing is returned.
    Halt(&'static str),
}

/// A run up to some place.
#[derive(Clone)]
pub struct Path {
    pub pc: usize,
    pub stack: Vec<T>,
    pub memory: T,
    pub state: State,
    /// `None` after a loop that logs.
    pub logs: Option<Vec<Log>>,
    pub conds: Vec<T>,
    /// Labels and places it came by.
    pub trail: Vec<usize>,
    /// Whether some values stand for any iteration of a loop, so that the run may not be a real one.
    pub general: bool,
    msize: Option<u64>,
    active: Vec<usize>,
    visits: Rc<BTreeMap<usize, u32>>,
    steps: u64,
}

impl Path {
    pub fn look(&self) -> Look {
        Look { state: self.state, stack: Some(Rc::new(self.stack.clone())), memory: Some(self.memory), ret: None }
    }
}

pub struct End {
    pub kind: Kind,
    pub path: Path,
    /// Memory, offset, length.
    pub ret: (T, T, T),
}

/// Something that has to be shown.
#[derive(Clone)]
pub struct Goal {
    pub name: String,
    pub hyps: Vec<T>,
    pub goal: T,
    pub path: Path,
}

/// A place the analysis cannot get past.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub pc: usize,
    pub why: String,
}

struct Loop {
    pc: usize,
    height: usize,
    /// The state every iteration begins with, for the current guess of what changes.
    head: Option<Path>,
    entry: Look,
    measure: Vec<N>,
    stack: Vec<bool>,
    memory: Change,
    storage: bool,
    transient: bool,
    logs: bool,
    grown: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Change {
    /// These ranges of bytes, none at first.
    Ranges(Vec<(u64, u64)>),
    All,
}

pub enum Stop {
    /// The invariants are wrong as a text.
    Wrong(Diag),
    Broken(Failure),
}

impl From<Diag> for Stop {
    fn from(d: Diag) -> Self {
        Stop::Wrong(d)
    }
}

impl From<Failure> for Stop {
    fn from(f: Failure) -> Self {
        Stop::Broken(f)
    }
}

type R<X> = Result<X, Stop>;
/// From, and to but not including.
type Ranges = Vec<(u64, u64)>;

pub struct Exec<'s, 'a> {
    pub a: &'a Arena,
    pub spec: &'s Spec<'a>,
    pub program: &'s Program,
    /// What an expression in an invariant may refer to, before anything of the run is filled in.
    pub cx: Cx<'s, 'a>,
    /// The names under which annotations are meant for this part of the specification.
    pub scope: [String; 2],
    pub solver: &'s Solver,
    pub bounded: Vec<Bounded>,
    /// What `modifies` allows, as a statement about a later state; `None` if anything may change.
    pub frame: &'s dyn Fn(State) -> Option<T>,
    pub ends: Vec<End>,
    pub goals: Vec<Goal>,
    pub refused: Vec<Refusal>,
    pub fork: Fork,
    /// Decides in place of the solver which way a run goes. For tests, which follow one real run.
    pub oracle: Option<&'s dyn Fn(T) -> bool>,
    /// Where a way was left out because the solver says it is impossible, and what it was asked.
    pub pruned: Vec<(usize, String)>,
    targets: Vec<bool>,
    code: T,
    loops: Vec<Loop>,
    steps: u64,
    paths: usize,
    splits: usize,
}

impl<'s, 'a> Exec<'s, 'a> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        spec: &'s Spec<'a>,
        program: &'s Program,
        cx: Cx<'s, 'a>,
        scope: [String; 2],
        solver: &'s Solver,
        bounded: Vec<Bounded>,
        frame: &'s dyn Fn(State) -> Option<T>,
        fork: Fork,
    ) -> Self {
        let a = spec.a;
        Exec {
            a,
            spec,
            program,
            cx,
            scope,
            solver,
            bounded,
            frame,
            ends: vec![],
            goals: vec![],
            refused: vec![],
            fork,
            oracle: None,
            pruned: vec![],
            targets: op::jump_targets(&program.code),
            code: a.data(program.code.clone()),
            loops: vec![],
            steps: 0,
            paths: 0,
            splits: 0,
        }
    }

    /// Follows all runs that begin with these hypotheses in this state.
    pub fn run(&mut self, hyps: Vec<T>, state: State) -> R<()> {
        let start = Path {
            pc: 0,
            stack: vec![],
            memory: self.a.zeros(),
            state,
            logs: Some(vec![]),
            conds: hyps,
            trail: vec![],
            general: false,
            msize: Some(0),
            active: vec![],
            visits: Rc::default(),
            steps: 0,
        };
        self.explore(start, true)
    }

    pub fn question(&self, hyps: &[T], goal: T, mode: Mode, values: bool) -> (Script, bool) {
        let p = Facts { arena: self.a, defs: &self.spec.defs, bounded: &self.bounded }.prepare(hyps, goal);
        let mut all = p.formulas;
        all.extend(p.facts);
        if mode == Mode::Open {
            all.extend(p.products);
        }
        (script(self.a, &settle(self.a, &all), mode, values), p.approximate)
    }

    /// A question that leaves out what is seldom needed: what bytes beyond the end are, and, if `plain`, whatever
    /// is known of all values of something. With less known, `unsat` is as good as ever; `sat` says nothing.
    pub fn lean_question(&self, hyps: &[T], goal: T, plain: bool) -> Script {
        let quantified =
            |t: &T| self.a.reachable(&[*t]).into_iter().any(|x| matches!(&*self.a.node(x), Node::Forall(..)));
        let hyps: Vec<T> = hyps.iter().copied().filter(|h| !(plain && quantified(h))).collect();
        let p = Facts { arena: self.a, defs: &self.spec.defs, bounded: &[] }.prepare(&hyps, goal);
        let mut all = p.formulas;
        all.extend(p.facts);
        all.extend(p.products);
        script(self.a, &settle(self.a, &all), Mode::Open, false)
    }

    fn explore(&mut self, start: Path, mut cut_here: bool) -> R<()> {
        let mut todo = vec![start];
        while let Some(mut p) = todo.pop() {
            self.paths += 1;
            if self.paths > MAX_PATHS {
                self.refuse(p.pc, "there are too many ways through the code from here; cut them with an `@invariant`");
                return Ok(());
            }
            loop {
                if cut_here && self.is_cut(p.pc) {
                    self.arrive(p)?;
                    break;
                }
                cut_here = true;
                match self.step(p)? {
                    Next::On(q) => p = *q,
                    Next::Fork(mut v) => {
                        // The way straight on first, so that names of goals follow the code.
                        v.reverse();
                        todo.extend(v);
                        break;
                    }
                    Next::Done => break,
                }
            }
        }
        Ok(())
    }

    fn refuse(&mut self, pc: usize, why: impl Into<String>) {
        let r = Refusal { pc, why: why.into() };
        if !self.refused.contains(&r) {
            self.refused.push(r);
        }
    }

    // Cuts.

    fn mine<X>(&self, n: &Note<X>) -> bool {
        n.only.as_ref().is_none_or(|o| self.scope.contains(o))
    }

    fn is_cut(&self, pc: usize) -> bool {
        self.program.cuts.get(&pc).is_some_and(|c| {
            c.invariants.iter().any(|n| self.mine(n))
                || c.decreases.iter().any(|n| self.mine(n))
                || c.lets.iter().any(|n| self.mine(n))
        })
    }

    /// The context of the invariants at a place, looking at a state of the run.
    fn at(&self, pc: usize, look: Look, entry: &Look) -> R<Cx<'s, 'a>> {
        let mut cx = self.cx.clone();
        cx.now = look;
        cx.entry = Some(entry.clone());
        for n in self.program.cuts[&pc].lets.iter().filter(|n| self.mine(n)) {
            let v = cx.one_value(&n.what.1, "@let")?;
            cx.names.push((n.what.0.clone(), v));
        }
        Ok(cx)
    }

    fn arrive(&mut self, p: Path) -> R<()> {
        let back = p.active.iter().rev().copied().find(|i| {
            let l = &self.loops[*i];
            l.pc == p.pc && l.height == p.stack.len()
        });
        match back {
            Some(i) => self.come_back(p, i),
            None => self.enter(p),
        }
    }

    fn enter(&mut self, p: Path) -> R<()> {
        if self.loops.len() >= MAX_NESTING {
            self.refuse(p.pc, "loops are nested too deeply here");
            return Ok(());
        }
        let pc = p.pc;
        let entry = p.look();
        let known = self.goals.len();
        if let Err(e) = self.claims(&p, &entry, None) {
            // An invariant may well make no sense for a run that cannot get here.
            if matches!(e, Stop::Wrong(_)) && self.impossible(&p)? {
                self.goals.truncate(known);
                return Ok(());
            }
            return Err(e);
        }
        let id = self.loops.len();
        self.loops.push(Loop {
            pc,
            height: p.stack.len(),
            head: None,
            entry: entry.clone(),
            measure: vec![],
            stack: vec![false; p.stack.len()],
            memory: Change::Ranges(vec![]),
            storage: false,
            transient: false,
            logs: false,
            grown: false,
        });
        let marks = (self.ends.len(), self.goals.len(), self.refused.len(), self.pruned.len());
        let paths = self.paths;
        for round in 0.. {
            if round == MAX_ROUNDS {
                self.refuse(pc, "what this loop changes could not be found out");
                break;
            }
            let head = self.general(&p, id)?;
            let cx = self.at(pc, head.look(), &entry)?;
            let mut head = head;
            for n in self.program.cuts[&pc].invariants.iter().filter(|n| self.mine(n)) {
                head.conds.push(cx.truth(&n.what)?);
            }
            if head.state != p.state
                && let Some(f) = (self.frame)(head.state)
            {
                head.conds.push(f);
            }
            let mut measure = vec![];
            for n in self.program.cuts[&pc].decreases.iter().filter(|n| self.mine(n)) {
                for e in &n.what {
                    measure.push(cx.num(e)?);
                }
            }
            head.active.push(id);
            let l = &mut self.loops[id];
            (l.head, l.measure, l.grown) = (Some(head.clone()), measure, false);
            self.explore(head, false)?;
            if !self.loops[id].grown {
                break;
            }
            self.ends.truncate(marks.0);
            self.goals.truncate(marks.1);
            self.refused.truncate(marks.2);
            self.pruned.truncate(marks.3);
            self.paths = paths;
        }
        self.loops.truncate(id);
        Ok(())
    }

    /// The state of any iteration: new variables for what the loop changes.
    fn general(&self, p: &Path, id: usize) -> R<Path> {
        let (a, l) = (self.a, &self.loops[id]);
        let mut h = p.clone();
        for (i, changed) in l.stack.iter().enumerate() {
            if *changed {
                h.stack[i] = a.var(&format!("stack_{}", l.stack.len() - 1 - i), Sort::Bv(256));
            }
        }
        h.memory = match &l.memory {
            Change::Ranges(r) if r.is_empty() => p.memory,
            Change::Ranges(r) => a.mem_mix(a.var("memory", Sort::Bytes), p.memory, r.clone()),
            Change::All => a.var("memory", Sort::Bytes),
        };
        if l.storage {
            h.state.storage = a.var("storage", Sort::Words);
        }
        if l.transient {
            h.state.transient = a.var("transient", Sort::Words);
        }
        if l.logs {
            h.logs = None;
        }
        h.msize = None;
        h.general |= l.stack.contains(&true) || l.storage || l.transient || l.memory != Change::Ranges(vec![]);
        Ok(h)
    }

    /// What must hold on arrival: the invariants, and that nothing has changed that may not.
    fn claims(&mut self, p: &Path, entry: &Look, back: Option<usize>) -> R<()> {
        let pc = p.pc;
        let cx = self.at(pc, p.look(), entry)?;
        let place = self.program.place(pc);
        let how = if back.is_some() { "is kept" } else { "holds at first" };
        let notes: Vec<_> = self.program.cuts[&pc].invariants.iter().filter(|n| self.mine(n)).cloned().collect();
        for (i, n) in notes.iter().enumerate() {
            let goal = cx.truth(&n.what)?;
            self.goal(format!("invariant {} at {place} {how}: {}", i + 1, n.text), goal, p);
        }
        if p.state != self.cx.pre
            && let Some(f) = (self.frame)(p.state)
        {
            self.goal(format!("only what may change has changed at {place}"), f, p);
        }
        Ok(())
    }

    fn goal(&mut self, name: String, goal: T, p: &Path) {
        self.goals.push(Goal { name, hyps: p.conds.clone(), goal, path: p.clone() });
    }

    fn come_back(&mut self, p: Path, id: usize) -> R<()> {
        let Some(head) = self.loops[id].head.clone() else { return Ok(()) };
        let mut grown = false;
        {
            let a = self.a;
            let l = &mut self.loops[id];
            for (i, changed) in l.stack.iter_mut().enumerate() {
                if !*changed && p.stack[i] != head.stack[i] {
                    *changed = true;
                    grown = true;
                }
            }
            if l.memory != Change::All && p.memory != head.memory {
                let mut ranges = match &l.memory {
                    Change::Ranges(r) => r.clone(),
                    Change::All => vec![],
                };
                match written(a, p.memory, head.memory) {
                    Some(w) => {
                        let old = ranges.clone();
                        ranges.extend(w);
                        ranges = join(ranges);
                        // Growing byte by byte for ever would be a loop of ours.
                        if ranges != old {
                            grown = true;
                            let far = ranges.last().is_some_and(|r| r.1 > MEMORY_END);
                            l.memory = if ranges.len() > 40 || far { Change::All } else { Change::Ranges(ranges) };
                        }
                    }
                    None => {
                        l.memory = Change::All;
                        grown = true;
                    }
                }
            }
            for (was, now, flag) in [
                (head.state.storage, p.state.storage, &mut l.storage),
                (head.state.transient, p.state.transient, &mut l.transient),
            ] {
                if was != now && !*flag {
                    *flag = true;
                    grown = true;
                }
            }
            let count = |x: &Path| x.logs.as_ref().map(|v| v.len());
            if count(&p) != count(&head) && !l.logs {
                l.logs = true;
                grown = true;
            }
            l.grown |= grown;
        }
        if self.loops[id].grown {
            // All of this is done again.
            return Ok(());
        }
        let entry = self.loops[id].entry.clone();
        self.claims(&p, &entry, Some(id))?;
        let cx = self.at(p.pc, p.look(), &entry)?;
        let place = self.program.place(p.pc);
        let old = self.loops[id].measure.clone();
        if old.is_empty() {
            self.refuse(
                p.pc,
                "nothing shows that this loop ends; add `@decreases` and a number that gets smaller each time",
            );
            return Ok(());
        }
        let mut new = vec![];
        for n in self.program.cuts[&p.pc].decreases.iter().filter(|n| self.mine(n)) {
            for e in &n.what {
                new.push(cx.num(e)?);
            }
        }
        let a = self.a;
        let zero = N { t: a.num(0, 1), signed: false };
        let (mut before, mut any) = (vec![], vec![]);
        for (n, o) in new.iter().zip(&old) {
            let mut all: Vec<T> = before.clone();
            all.push(less(a, *n, *o));
            all.push(a.not(less(a, *o, zero)));
            any.push(a.and(&all));
            before.push(same(a, *n, *o));
        }
        self.goal(format!("the loop at {place} ends"), a.or(&any), &p);
        Ok(())
    }

    // Decisions.

    /// Whether no run takes this path, asked with more patience than at a decision.
    fn impossible(&mut self, p: &Path) -> R<bool> {
        let never = self.a.bool(false);
        let scripts = [
            self.lean_question(&p.conds, never, true),
            self.lean_question(&p.conds, never, false),
            self.question(&p.conds, never, Mode::Open, false).0,
        ];
        for ((r, _), s) in self.solver.ask_all(&scripts, self.solver.time).into_iter().zip(&scripts) {
            if r? == Answer::Unsat {
                self.pruned.push((p.pc, s.text.clone()));
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The path with the condition, and with its opposite, each only if it may be possible.
    fn split(&mut self, p: Path, cond: T) -> R<(Option<Path>, Option<Path>)> {
        let a = self.a;
        if let Some(b) = a.as_bool(cond) {
            return Ok(if b { (Some(p), None) } else { (None, Some(p)) });
        }
        self.splits += 1;
        if self.splits > MAX_SPLITS {
            self.refuse(p.pc, "there are too many decisions to follow; cut the runs with an `@invariant`");
            return Ok((None, None));
        }
        let with = |c: T| {
            let mut q = p.clone();
            q.conds.push(c);
            q
        };
        let (yes, no) = (with(cond), with(a.not(cond)));
        if let Some(f) = self.oracle {
            return Ok(if f(cond) { (Some(yes), None) } else { (None, Some(no)) });
        }
        let scripts: Vec<Script> =
            [&yes, &no].iter().map(|q| self.question(&q.conds, a.bool(false), Mode::Open, false).0).collect();
        let time = self.solver.time.min(Duration::from_secs(3));
        let mut out = self.solver.ask_all(&scripts, time).into_iter();
        let mut possible = [true, true];
        for (k, s) in scripts.iter().enumerate() {
            if let Some((r, _)) = out.next()
                && r? == Answer::Unsat
            {
                possible[k] = false;
                // The proof rests on this answer as well.
                self.pruned.push((p.pc, s.text.clone()));
            }
        }
        let (y, n) = (possible[0], possible[1]);
        Ok((y.then_some(yes), n.then_some(no)))
    }

    fn finish(&mut self, path: Path, kind: Kind, ret: Option<(T, T, T)>) {
        let a = self.a;
        let ret = ret.unwrap_or((a.zeros(), a.word(0), a.word(0)));
        self.ends.push(End { kind, path, ret });
    }

    /// Goes on with the runs whose access to memory can be paid for; the others end here.
    fn touch(&mut self, p: Path, off: T, len: T) -> R<Option<Path>> {
        let a = self.a;
        let mut p = p;
        if a.as_u64(len) == Some(0) {
            return Ok(Some(p));
        }
        let end = a.word(MEMORY_END);
        let far = a.and(&[a.ne(len, a.word(0)), a.or(&[a.ult(end, off), a.ult(end, len)])]);
        p.msize = match (p.msize, a.as_u64(off), a.as_u64(len)) {
            (Some(m), Some(o), Some(l)) if o <= MEMORY_END && l <= MEMORY_END => Some(m.max((o + l).div_ceil(32) * 32)),
            _ => None,
        };
        let (bad, good) = self.split(p, far)?;
        if let Some(q) = bad {
            self.finish(q, Kind::Halt("it touches memory so far away that no gas suffices"), None);
        }
        Ok(good)
    }

    fn jump(&mut self, mut p: Path, to: T) -> R<Next> {
        let a = self.a;
        if let Node::Ite(c, x, y) = &*a.node(to) {
            let (yes, no) = self.split(p, *c)?;
            let mut out = vec![];
            for (q, t) in [(yes, *x), (no, *y)] {
                if let Some(q) = q {
                    match self.jump(q, t)? {
                        Next::On(q) => out.push(*q),
                        Next::Fork(v) => out.extend(v),
                        Next::Done => {}
                    }
                }
            }
            return Ok(Next::Fork(out));
        }
        let Some(t) = a.as_const(to) else {
            self.refuse(p.pc, "it is not known where this jump goes");
            return Ok(Next::Done);
        };
        let target = usize::try_from(&t).ok().filter(|t| self.targets.get(*t) == Some(&true));
        let Some(target) = target else {
            self.finish(p, Kind::Halt("it jumps to a place that is no JUMPDEST"), None);
            return Ok(Next::Done);
        };
        p.pc = target;
        Ok(Next::On(Box::new(p)))
    }

    fn step(&mut self, mut p: Path) -> R<Next> {
        let a = self.a;
        let pc = p.pc;
        self.steps += 1;
        p.steps += 1;
        if self.steps > MAX_STEPS * 8 || p.steps > MAX_STEPS {
            self.refuse(pc, "the run is too long to be followed; cut it with an `@invariant`");
            return Ok(Next::Done);
        }
        if a.exhausted() {
            self.refuse(pc, "the values become too large to be followed");
            return Ok(Next::Done);
        }
        let Some(&code) = self.program.code.get(pc) else {
            // Code ends with an unwritten STOP.
            self.finish(p, Kind::Success, None);
            return Ok(Next::Done);
        };
        let Some((name, takes, gives)) = op::info(code, self.fork) else {
            self.finish(p, Kind::Halt("it comes to a byte that is no instruction"), None);
            return Ok(Next::Done);
        };
        if p.stack.len() < takes {
            self.finish(p, Kind::Halt("it takes more from the stack than there is"), None);
            return Ok(Next::Done);
        }
        if p.stack.len() - takes + gives > STACK {
            self.finish(p, Kind::Halt("the stack overflows"), None);
            return Ok(Next::Done);
        }
        let row = (0x80..=0x9f).contains(&code);
        // The first is the top.
        let args: Vec<T> = if row { vec![] } else { (0..takes).filter_map(|_| p.stack.pop()).collect() };
        let env = &self.spec.env;
        let zero = a.word(0);
        let b = |i: usize| args[i];
        let div = |op: Bin, x: T, y: T| a.ite(a.eq(y, zero), zero, a.bin(op, x, y));
        let wide = |t: T| a.zext(t, 256);
        let addr = |t: T| a.extract(159, 0, t);
        let push = |mut p: Path, v: T| {
            p.stack.push(v);
            p.pc += 1;
            Ok(Next::On(Box::new(p)))
        };
        let value = match code {
            0x00 => {
                self.finish(p, Kind::Success, None);
                return Ok(Next::Done);
            }
            0x01 => a.add(b(0), b(1)),
            0x02 => a.mul(b(0), b(1)),
            0x03 => a.sub(b(0), b(1)),
            0x04 => div(Bin::UDiv, b(0), b(1)),
            0x05 => div(Bin::SDiv, b(0), b(1)),
            0x06 => div(Bin::URem, b(0), b(1)),
            0x07 => div(Bin::SRem, b(0), b(1)),
            0x08 => {
                let sum = a.add(a.zext(b(0), 257), a.zext(b(1), 257));
                a.ite(a.eq(b(2), zero), zero, a.extract(255, 0, a.bin(Bin::URem, sum, a.zext(b(2), 257))))
            }
            0x09 => {
                let r = a.bin(Bin::URem, a.prod(b(0), b(1)), a.zext(b(2), 512));
                a.ite(a.eq(b(2), zero), zero, a.extract(255, 0, r))
            }
            0x0a => self.power(b(0), b(1)),
            0x0b => match a.as_u64(b(0)) {
                Some(k) if k < 31 => a.sext(a.extract(8 * k as u32 + 7, 0, b(1)), 256),
                Some(_) => b(1),
                None if a.as_const(b(0)).is_some() => b(1),
                None => {
                    let mut r = b(1);
                    for k in (0..31u32).rev() {
                        let v = a.sext(a.extract(8 * k + 7, 0, b(1)), 256);
                        r = a.ite(a.eq(b(0), a.word(u64::from(k))), v, r);
                    }
                    r
                }
            },
            0x10 => a.flag(a.ult(b(0), b(1))),
            0x11 => a.flag(a.ult(b(1), b(0))),
            0x12 => a.flag(a.slt(b(0), b(1))),
            0x13 => a.flag(a.slt(b(1), b(0))),
            0x14 => a.flag(a.eq(b(0), b(1))),
            0x15 => a.flag(a.eq(b(0), zero)),
            0x16 => a.bin(Bin::And, b(0), b(1)),
            0x17 => a.bin(Bin::Or, b(0), b(1)),
            0x18 => a.bin(Bin::Xor, b(0), b(1)),
            0x19 => a.bvnot(b(0)),
            0x1a => match a.as_const(b(0)) {
                Some(k) if k < BigUint::from(32u8) => {
                    let k = 8 * (31 - k.iter_u32_digits().next().unwrap_or(0));
                    wide(a.extract(k + 7, k, b(1)))
                }
                Some(_) => zero,
                None => {
                    let shift = a.sub(a.word(248), a.scale(b(0), &BigUint::from(8u8)));
                    let v = a.bin(Bin::And, a.bin(Bin::Lshr, b(1), shift), a.word(255));
                    a.ite(a.ult(b(0), a.word(32)), v, zero)
                }
            },
            0x1b => a.bin(Bin::Shl, b(1), b(0)),
            0x1c => a.bin(Bin::Lshr, b(1), b(0)),
            0x1d => a.bin(Bin::Ashr, b(1), b(0)),
            0x1e => {
                // The number of zeros above the highest one, found by halves.
                let (mut x, mut n) = (b(0), zero);
                for k in [128u32, 64, 32, 16, 8, 4, 2, 1] {
                    let empty = a.eq(a.bin(Bin::Lshr, x, a.word(u64::from(256 - k))), zero);
                    n = a.add(n, a.ite(empty, a.word(u64::from(k)), zero));
                    x = a.ite(empty, a.bin(Bin::Shl, x, a.word(u64::from(k))), x);
                }
                a.ite(a.eq(b(0), zero), a.word(256), n)
            }
            0x20 => {
                let Some(q) = self.touch(p, b(0), b(1))? else { return Ok(Next::Done) };
                let v = match a.as_u64(b(1)) {
                    Some(0) => a.keccak(&[]),
                    Some(n) if n <= SHORT => a.keccak(&[a.read(q.memory, b(0), n as u32)]),
                    // The hash of something of unknown length: any value.
                    _ => a.var("hash", Sort::Bv(256)),
                };
                return push(q, v);
            }
            0x30 => wide(env.this),
            0x31 => a.app(Fun::Balance, &[addr(b(0))], 256),
            0x32 => wide(env.origin),
            0x33 => wide(env.caller),
            0x34 => env.callvalue,
            0x35 => env.read(a, b(0), 32),
            0x36 => env.size,
            0x37 => {
                let Some(mut q) = self.touch(p, b(0), b(2))? else { return Ok(Next::Done) };
                if let Some(n) = a.as_u64(b(2)).filter(|n| *n <= SHORT) {
                    if n > 0 {
                        q.memory = a.mem_store(q.memory, b(0), env.read(a, b(1), n as u32));
                    }
                    q.pc += 1;
                    return Ok(Next::On(Box::new(q)));
                }
                let calldata = env.calldata;
                let (near, far) = self.split(q, a.fits(b(1), 64))?;
                return Ok(Next::Fork(
                    [(near, calldata), (far, a.zeros())]
                        .into_iter()
                        .filter_map(|(q, from)| {
                            let mut q = q?;
                            q.memory = a.mem_copy(q.memory, b(0), from, b(1), b(2));
                            q.pc += 1;
                            Some(q)
                        })
                        .collect(),
                ));
            }
            0x38 => a.word(self.program.code.len() as u64),
            0x39 => {
                let Some(q) = self.touch(p, b(0), b(2))? else { return Ok(Next::Done) };
                // Counting on from an offset near the end of all words must not begin again with the code.
                let (near, far) = self.split(q, a.fits(b(1), 64))?;
                return Ok(Next::Fork(
                    [(near, self.code), (far, a.zeros())]
                        .into_iter()
                        .filter_map(|(q, from)| {
                            let mut q = q?;
                            match a.as_u64(b(2)) {
                                Some(0) => {}
                                Some(n) if n <= SHORT => {
                                    q.memory = a.mem_store(q.memory, b(0), a.read(from, b(1), n as u32));
                                }
                                _ => q.memory = a.mem_copy(q.memory, b(0), from, b(1), b(2)),
                            }
                            q.pc += 1;
                            Some(q)
                        })
                        .collect(),
                ));
            }
            0x3a => env.gasprice,
            0x3b => a.app(Fun::ExtCodeSize, &[addr(b(0))], 256),
            // Nothing was called, so there is nothing.
            0x3d => zero,
            0x3e => {
                let none = a.and(&[a.eq(b(1), zero), a.eq(b(2), zero)]);
                let (good, bad) = self.split(p, none)?;
                if let Some(q) = bad {
                    self.finish(q, Kind::Halt("it copies returned data that is not there"), None);
                }
                let Some(mut q) = good else { return Ok(Next::Done) };
                q.pc += 1;
                return Ok(Next::On(Box::new(q)));
            }
            0x3f => a.app(Fun::ExtCodeHash, &[addr(b(0))], 256),
            0x40 => a.app(Fun::BlockHash, &[b(0)], 256),
            0x41 => wide(env.coinbase),
            0x42 => env.timestamp,
            0x43 => env.number,
            0x44 => env.prevrandao,
            0x45 => env.gaslimit,
            0x46 => env.chainid,
            0x47 => a.app(Fun::Balance, &[env.this], 256),
            0x48 => env.basefee,
            0x49 => a.app(Fun::BlobHash, &[b(0)], 256),
            0x4a => env.blobbasefee,
            0x50 | 0x5b => {
                if code == 0x5b {
                    let v = Rc::make_mut(&mut p.visits);
                    let n = v.entry(pc).or_default();
                    *n += 1;
                    if *n > MAX_VISITS {
                        self.refuse(pc, "this loop runs too often to be unrolled; it needs an `@invariant`");
                        return Ok(Next::Done);
                    }
                    if p.trail.len() < 200 {
                        p.trail.push(pc);
                    }
                }
                p.pc += 1;
                return Ok(Next::On(Box::new(p)));
            }
            0x51 => {
                let Some(q) = self.touch(p, b(0), a.word(32))? else { return Ok(Next::Done) };
                let v = a.read(q.memory, b(0), 32);
                return push(q, v);
            }
            0x52 | 0x53 => {
                let n = if code == 0x52 { 32 } else { 1 };
                let Some(mut q) = self.touch(p, b(0), a.word(n))? else { return Ok(Next::Done) };
                q.memory = a.mem_store(q.memory, b(0), a.extract(8 * n as u32 - 1, 0, b(1)));
                q.pc += 1;
                return Ok(Next::On(Box::new(q)));
            }
            0x54 => a.select(p.state.storage, b(0)),
            0x55 | 0x5d => {
                let arr = if code == 0x55 { &mut p.state.storage } else { &mut p.state.transient };
                *arr = a.store(*arr, b(0), b(1));
                p.pc += 1;
                return Ok(Next::On(Box::new(p)));
            }
            0x56 => {
                self.leave(&mut p);
                return self.jump(p, b(0));
            }
            0x57 => {
                if a.as_const(b(1)).is_none() {
                    // Counted apart from places, which are never odd here.
                    let v = Rc::make_mut(&mut p.visits);
                    let n = v.entry(usize::MAX - pc).or_default();
                    *n += 1;
                    if *n > MAX_FORKS {
                        self.refuse(
                            pc,
                            "how often this loop runs is not known; it needs an `@invariant` and `@decreases`",
                        );
                        return Ok(Next::Done);
                    }
                }
                let (stay, go) = self.split(p, a.eq(b(1), zero))?;
                let mut out = vec![];
                if let Some(mut q) = stay {
                    q.pc += 1;
                    out.push(q);
                }
                if let Some(q) = go {
                    match self.jump(q, b(0))? {
                        Next::On(q) => out.push(*q),
                        Next::Fork(v) => out.extend(v),
                        Next::Done => {}
                    }
                }
                if out.len() == 1 {
                    return Ok(Next::On(Box::new(out.remove(0))));
                }
                return Ok(Next::Fork(out));
            }
            0x58 => a.word(pc as u64),
            0x59 => match p.msize {
                Some(m) => a.word(m),
                None => a.var("msize", Sort::Bv(256)),
            },
            0x5a => a.var("gas", Sort::Bv(256)),
            0x5c => a.select(p.state.transient, b(0)),
            0x5e => {
                let Some(q) = self.touch(p, b(0), b(2))? else { return Ok(Next::Done) };
                let Some(mut q) = self.touch(q, b(1), b(2))? else { return Ok(Next::Done) };
                match a.as_u64(b(2)) {
                    Some(0) => {}
                    Some(n) if n <= SHORT => {
                        q.memory = a.mem_store(q.memory, b(0), a.read(q.memory, b(1), n as u32));
                    }
                    _ => q.memory = a.mem_copy(q.memory, b(0), q.memory, b(1), b(2)),
                }
                q.pc += 1;
                return Ok(Next::On(Box::new(q)));
            }
            0x5f => zero,
            0x60..=0x7f => {
                let n = op::push_len(code);
                let bytes: Vec<u8> = (0..n).map(|i| self.program.code.get(pc + 1 + i).copied().unwrap_or(0)).collect();
                p.stack.push(a.big(BigUint::from_bytes_be(&bytes), 256));
                p.pc += 1 + n;
                return Ok(Next::On(Box::new(p)));
            }
            0x80..=0x8f => p.stack[p.stack.len() - takes],
            0x90..=0x9f => {
                let top = p.stack.len() - 1;
                p.stack.swap(top, top + 1 - takes);
                p.pc += 1;
                return Ok(Next::On(Box::new(p)));
            }
            0xa0..=0xa4 => {
                let Some(mut q) = self.touch(p, b(0), b(1))? else { return Ok(Next::Done) };
                let log = Log { topics: args[2..].to_vec(), memory: q.memory, off: b(0), len: b(1) };
                if let Some(v) = &mut q.logs {
                    v.push(log);
                }
                q.pc += 1;
                return Ok(Next::On(Box::new(q)));
            }
            0xf3 | 0xfd => {
                let Some(q) = self.touch(p, b(0), b(1))? else { return Ok(Next::Done) };
                let ret = (q.memory, b(0), b(1));
                self.finish(q, if code == 0xf3 { Kind::Success } else { Kind::Revert }, Some(ret));
                return Ok(Next::Done);
            }
            0xfe => {
                self.finish(p, Kind::Halt("it comes to INVALID"), None);
                return Ok(Next::Done);
            }
            _ => {
                self.refuse(pc, format!("{name} is not modelled, so nothing can be said about runs that reach it"));
                return Ok(Next::Done);
            }
        };
        push(p, value)
    }

    /// A function that returns has left the loops it was in: the place it returns to was on the stack before
    /// they began. The next arrival at such a loop is a new one, not another iteration.
    fn leave(&self, p: &mut Path) {
        let height = p.stack.len();
        p.active.retain(|i| {
            let l = &self.loops[*i];
            l.height <= height || l.stack[height]
        });
    }

    fn power(&self, x: T, y: T) -> T {
        let a = self.a;
        if let (Some(p), Some(q)) = (a.as_const(x), a.as_const(y)) {
            return a.big(p.modpow(&q, &pow2(256)), 256);
        }
        if let Some(n) = a.as_u64(y).filter(|n| *n <= 4) {
            return (0..n).fold(a.word(1), |r, _| a.mul(r, x));
        }
        // A power of a power of two is a shift.
        if let Some(b) = a.as_const(x).filter(|b| b.count_ones() == 1 && b.bits() > 1) {
            let k = BigUint::from(b.bits() - 1);
            let fits = a.fits(y, 9);
            return a.ite(fits, a.bin(Bin::Shl, a.word(1), a.scale(y, &k)), a.word(0));
        }
        a.app(Fun::Exp, &[x, y], 256)
    }
}

enum Next {
    On(Box<Path>),
    Fork(Vec<Path>),
    Done,
}

/// Which bytes may differ between two memories: what was written to either since they were the same. `None` if
/// that is not known.
fn written(a: &Arena, now: T, from: T) -> Option<Ranges> {
    // Each memory below, with what was written above it.
    let chain = |mut m: T| {
        let mut out: Vec<(T, Option<Ranges>)> = vec![(m, Some(vec![]))];
        let mut ranges: Option<Ranges> = Some(vec![]);
        let place = |o: T, l: u64| a.as_u64(o).and_then(|o| Some((o, o.checked_add(l)?)));
        loop {
            let node = a.node(m);
            let (below, new) = match &*node {
                Node::MemStore(below, o, v) => (*below, place(*o, u64::from(a.width(*v) / 8)).map(|r| vec![r])),
                Node::MemCopy(below, d, _, _, l) => (*below, a.as_u64(*l).and_then(|l| place(*d, l)).map(|r| vec![r])),
                // An inner loop; what it changed is what it says.
                Node::MemMix(_, below, r) => (*below, Some(r.clone())),
                _ => return out,
            };
            ranges = match (ranges, new) {
                (Some(mut r), Some(n)) => {
                    r.extend(n);
                    Some(join(r))
                }
                _ => None,
            };
            m = below;
            out.push((m, ranges.clone()));
        }
    };
    let old = chain(from);
    for (m, r) in chain(now) {
        if let Some((_, q)) = old.iter().find(|x| x.0 == m) {
            let (mut r, q) = (r?, q.clone()?);
            r.extend(q);
            return Some(join(r));
        }
    }
    None
}

fn join(mut r: Ranges) -> Ranges {
    r.sort_unstable();
    let mut out: Vec<(u64, u64)> = vec![];
    for (x, y) in r {
        match out.last_mut() {
            Some(l) if x <= l.1 => l.1 = l.1.max(y),
            _ => out.push((x, y)),
        }
    }
    out
}
