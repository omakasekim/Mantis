//! What is said of all runs, tried on real ones: the examples that are right, with calls that are made up. A fact that is
//! false of a single run would contradict what is known of it, and from a contradiction everything can be proved.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use crate::asm::{Program, assemble, parse_hex};
use crate::block::Part;
use crate::eval::{Eval, Model, Val};
use crate::exec::{Exec, Kind};
use crate::facts::Facts;
use crate::fuzz::{MadeUp, calls};
use crate::lang::parse;
use crate::smt::Solver;
use crate::term::{Node, Sort, T, mask};
use crate::verify::{title, with_part, with_stack};

/// Never asked: the values of a call decide which way its run goes.
pub fn no_solver() -> Solver {
    Solver { program: "/nonexistent".into(), time: Duration::from_secs(1), memory_mb: 100 }
}

/// Goes through all parts of all examples, each with its code and some calls that it has to take.
pub fn of_right_code(most: usize, look: impl Fn(&str, &Part, &Program, &[MadeUp]) + Sync) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/evm");
    let read = |folder: &Path| -> BTreeMap<String, String> {
        let files = std::fs::read_dir(folder).unwrap().map(|e| e.unwrap());
        files.map(|e| (e.file_name().into_string().unwrap(), std::fs::read_to_string(e.path()).unwrap())).collect()
    };
    let mut parts = 0;
    for dir in std::fs::read_dir(root).unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_dir()) {
        let (spec, good) = (read(&dir.join("spec")), read(&dir.join("good")));
        let code = match good.get("code.easm") {
            Some(text) => assemble(text).map(|p| p.code).unwrap_or_else(|_| panic!("{}", dir.display())),
            None => parse_hex(good.get("code.hex").or(spec.get("code.hex")).unwrap()).unwrap(),
        };
        // Without its invariants: a real run goes round a loop as often as it does.
        let program = Program { code, ..Program::default() };
        let file = parse(spec.iter().find(|(n, _)| n.ends_with(".evmspec")).unwrap().1).unwrap();
        for b in &file.blocks {
            let name = format!("{}: {}", dir.file_name().unwrap().to_string_lossy(), title(b));
            let each = |p: &Part| {
                look(&name, p, &program, &calls(p, most)?);
                Ok(())
            };
            with_stack(|| with_part(&file, b, each).unwrap()).unwrap();
            parts += 1;
        }
    }
    assert!(parts > 20);
}

/// How many of the formulas and facts of a question are true with these values, and of how many it cannot be told. None
/// may be false, whatever is put in for what stands for "some".
pub fn told(p: &Part, m: &Model, (hyps, goal): (&[T], T), turn: usize, what: impl Fn() -> String) -> [u64; 2] {
    let a = p.a;
    let ready = Facts { arena: a, defs: &p.spec.defs, bounded: &p.bounded }.prepare(hyps, goal);
    let terms = [&ready.formulas[..], &ready.facts, &ready.products].concat();
    let (mut m, mut some) = (m.clone(), BTreeSet::new());
    for (k, t) in a.reachable(&terms).into_iter().enumerate() {
        if let Node::Var(_, Sort::Bv(w)) = &*a.node(t)
            && !m.vars.contains_key(&t)
        {
            // A key that is in use is the most likely to matter.
            let v = &m.samples[(k + turn) % m.samples.len()] & mask(*w);
            m.vars.insert(t, Val::Bv(v));
            some.insert(t);
        }
    }
    p.note_hashes(&mut m, &terms);
    let mut e = Eval::new(a, &p.spec.defs, &m);
    // What is known of a certain value is not true of any.
    let any = |t: &&T| !a.reachable(&[**t]).iter().any(|x| some.contains(x));
    let known = ready.formulas[..hyps.len()].iter().filter(any);
    let mut n = [0; 2];
    for t in known.chain(&ready.facts).chain(&ready.products) {
        match e.truth(*t) {
            Ok(true) => n[0] += 1,
            Ok(false) => panic!("{}: false is {:?}", what(), a.node(*t)),
            Err(_) => n[1] += 1,
        }
    }
    n
}

/// Every fact that is added to a question is true of a run that really happens, and so is every statement of the
/// specification.
#[test]
fn facts_are_true() {
    let [sure, open, ends] = [(); 3].map(|()| AtomicU64::new(0));
    of_right_code(16, |name, p, program, made| {
        let a = p.a;
        for (n, call) in made.iter().enumerate() {
            let unknown = Cell::new(false);
            let decide = |t: T| {
                Eval::new(a, &p.spec.defs, &call.model).truth(t).unwrap_or_else(|_| {
                    unknown.set(true);
                    false
                })
            };
            let (solver, frame) = (no_solver(), |s| p.frame(s));
            let (cx, scope) = (p.cx.clone(), [p.block.name.clone(), p.block.plain.clone()]);
            let bounded = p.bounded.clone();
            let mut exec = Exec::new(p.spec, program, cx, scope, &solver, bounded, &frame, p.spec.file.fork);
            exec.oracle = Some(&decide);
            assert!(exec.run(p.hyps.clone(), p.pre).is_ok() && !unknown.get(), "{name}");
            if exec.refused.iter().any(|r| r.why.contains("needs an `@invariant`")) {
                // A loop with more rounds than can be followed one by one.
                continue;
            }
            let ([], [end]) = (&exec.refused[..], &exec.ends[..]) else {
                let why: Vec<&str> = exec.refused.iter().map(|r| r.why.as_str()).collect();
                panic!("{name}: {} ends, {why:?}, with {:?}", exec.ends.len(), call.input)
            };
            ends.fetch_add(1, Ordering::Relaxed);
            let (state, logs) = (end.path.state, end.path.logs.as_deref());
            for (what, goal) in p.statements(end.kind == Kind::Success, state, end.ret, logs).unwrap() {
                let mut m = call.model.clone();
                p.note_hashes(&mut m, &[goal]);
                let what = || format!("{name}: {what}, with {:?}", call.input);
                assert_ne!(Eval::new(a, &p.spec.defs, &m).truth(goal), Ok(false), "{}", what());
                let [x, y] = told(p, &m, (&end.path.conds, goal), n, what);
                sure.fetch_add(x, Ordering::Relaxed);
                open.fetch_add(y, Ordering::Relaxed);
            }
        }
    });
    let [sure, open, ends] = [sure, open, ends].map(AtomicU64::into_inner);
    println!("{ends} runs, {sure} times something is true, {open} times it could not be told");
    assert!(ends > 200 && sure > 20 * open);
}
