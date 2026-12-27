//! The gate in front of and behind a backend. It holds for every backend, whatever that one checks itself.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::Duration;

use mantis_core::{Backend, Candidate, Failure, Limits, Outcome, Task, Verdict};

use crate::project::Pinned;
use crate::util::{MAX_FILE, MAX_FILES, MAX_TREE};

#[derive(Clone, Copy, Debug)]
pub struct Room {
    pub time: Duration,
    pub memory_mb: u64,
}

/// What a checker of this backend may use, if nobody says otherwise. Aeneas loads Mathlib.
pub fn usual_memory_mb(backend: &str) -> u64 {
    if backend == "aeneas" { 8192 } else { 4096 }
}

/// The file of the specification that has the code, if it is given, so that a candidate brings only the proof.
pub fn given(backend: &dyn Backend, task: &Task) -> Option<&'static str> {
    backend.given_code().filter(|name| task.spec.contains_key(*name))
}

/// Judges a candidate. `Proved` leaves this function only if the backend has said so in this call and
/// nothing in its answer speaks against it.
pub fn check(backend: &dyn Backend, pinned: &Pinned, candidate: &Candidate, room: Room) -> Result<Verdict, Failure> {
    let candidate = match clean(pinned, candidate, given(backend, &pinned.task).is_some()) {
        Ok(c) => c,
        Err(v) => return Ok(*v),
    };
    let work = folder()?;
    let limits = Limits { time: room.time, memory_mb: room.memory_mb, work: work.path().to_path_buf() };
    let verdict = guarded(backend, || backend.check(&pinned.task, &candidate, &limits))?;
    audit(pinned, verdict)
}

/// A folder for temporary files. What a killed Mantis has left there goes with the next one.
pub fn folder() -> Result<mantis_run::Folder, Failure> {
    mantis_run::Folder::new("mantis-").map_err(|e| Failure(format!("cannot make a folder for the check: {e}")))
}

/// A backend that breaks down says nothing about the candidate, however it breaks down.
pub fn guarded<T>(backend: &dyn Backend, f: impl FnOnce() -> Result<T, Failure>) -> Result<T, Failure> {
    catch_unwind(AssertUnwindSafe(f)).unwrap_or_else(|p| {
        let what = p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()));
        Err(Failure(format!("the backend {} broke down: {}", backend.name(), what.unwrap_or_default())))
    })
}

/// A candidate that brings a file of the specification with another text is forbidden, whatever the case of
/// its letters: on some disks `Spec.lean` and `spec.lean` are one file. The same text again does no harm and
/// is left out. A candidate for code that is given may be empty: some code needs nothing beside it to be proved.
pub fn clean(pinned: &Pinned, candidate: &Candidate, given: bool) -> Result<Candidate, Box<Verdict>> {
    let rejected = |feedback: String| Box::new(Verdict::Rejected { obligations: vec![], feedback });
    let mut out = Candidate::default();
    let mut total = 0;
    let mut lower = std::collections::BTreeSet::new();
    for (path, text) in &candidate.files {
        if !mantis_core::safe_path(path) {
            return Err(rejected(format!("{path:?} is no path a file of a candidate may have")));
        }
        total += text.len() as u64;
        if text.len() as u64 > MAX_FILE || total > MAX_TREE || candidate.files.len() > MAX_FILES {
            return Err(rejected("the candidate is too big".into()));
        }
        if !lower.insert(path.to_ascii_lowercase()) {
            return Err(rejected(format!("two files differ only in the case of letters: {path}")));
        }
        if pinned.task.spec.get(path) == Some(text) {
            continue;
        }
        let clash = pinned.task.spec.keys().find(|s| {
            let (s, p) = (s.to_ascii_lowercase(), path.to_ascii_lowercase());
            s == p || s.starts_with(&format!("{p}/")) || p.starts_with(&format!("{s}/"))
        });
        if let Some(s) = clash {
            return Err(Box::new(Verdict::Forbidden {
                what: format!("the candidate brings its own version of {s}, which belongs to the specification"),
            }));
        }
        out.files.insert(path.clone(), text.clone());
    }
    if out.files.is_empty() && !given {
        return Err(rejected("the candidate has no files of its own".into()));
    }
    Ok(out)
}

/// Whether what a backend answers can be what it claims to be.
pub fn audit(pinned: &Pinned, verdict: Verdict) -> Result<Verdict, Failure> {
    let Verdict::Proved(p) = &verdict else { return Ok(verdict) };
    let broken = |m: &str| Err(Failure(format!("the backend {} contradicts itself: {m}", pinned.task.backend)));
    if p.obligations.is_empty() {
        return broken("it calls the candidate proved, but names nothing it has shown");
    }
    if let Some(o) = p.obligations.iter().find(|o| o.outcome != Outcome::Proved) {
        return broken(&format!("it calls the candidate proved, but not {:?}", o.name));
    }
    if p.assumptions.is_empty() {
        return broken("it calls the candidate proved, but does not say what the claim leaves out");
    }
    if p.trusted.is_empty() {
        return broken("it calls the candidate proved, but does not say what has to be trusted");
    }
    let extra = pinned.forbidden_axioms(&p.axioms);
    if !extra.is_empty() {
        return Ok(Verdict::Forbidden {
            what: format!(
                "the proof uses {} that nobody has allowed: {}",
                plural(extra.len(), "axiom"),
                extra.join(", ")
            ),
        });
    }
    Ok(verdict)
}

pub fn plural(n: usize, what: &str) -> String {
    if n == 1 { format!("1 {what}") } else { format!("{n} {what}s") }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mantis_core::{Obligation, Proof, Trusted};

    fn pinned() -> Pinned {
        let spec = [("Spec.lean".to_string(), "s".to_string()), ("lib/a.x".to_string(), "a".to_string())].into();
        Pinned { task: Task { name: "t".into(), backend: "lean".into(), spec, notes: String::new() }, axioms: vec![] }
    }

    fn of(files: &[(&str, &str)]) -> Candidate {
        Candidate { files: files.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect() }
    }

    #[test]
    fn the_specification_cannot_be_replaced() {
        for (p, t) in [("Spec.lean", "t"), ("spec.LEAN", "s"), ("lib", "x"), ("Spec.lean/x", "x"), ("LIB/A.x", "a")] {
            let v = clean(&pinned(), &of(&[(p, t), ("Proof.lean", "p")]), true).unwrap_err();
            assert!(matches!(*v, Verdict::Forbidden { .. }), "{p}");
        }
        let c = clean(&pinned(), &of(&[("Spec.lean", "s"), ("Proof.lean", "p")]), false).unwrap();
        assert_eq!(c, of(&[("Proof.lean", "p")]));
        for bad in [&[][..], &[("Spec.lean", "s")], &[("a", "1"), ("A", "2")], &[("../a", "")]] {
            assert!(matches!(*clean(&pinned(), &of(bad), false).unwrap_err(), Verdict::Rejected { .. }), "{bad:?}");
        }
        assert!(clean(&pinned(), &of(&[("Spec.lean", "s")]), true).unwrap().files.is_empty());
    }

    fn proof() -> Proof {
        Proof {
            obligations: vec![Obligation { name: "o".into(), outcome: Outcome::Proved, millis: 0 }],
            axioms: vec!["propext".into()],
            assumptions: vec!["a".into()],
            trusted: vec![Trusted { what: "k".into(), version: "1".into(), sha256: None }],
            evidence: Default::default(),
            recheck: vec![],
        }
    }

    #[test]
    fn a_proof_that_cannot_be_one_is_none() {
        assert!(matches!(audit(&pinned(), Verdict::Proved(proof())), Ok(Verdict::Proved(_))));
        let changes: [fn(&mut Proof); 5] = [
            |p| p.obligations.clear(),
            |p| p.obligations[0].outcome = Outcome::Unknown("?".into()),
            |p| p.obligations[0].outcome = Outcome::Refuted(Default::default()),
            |p| p.assumptions.clear(),
            |p| p.trusted.clear(),
        ];
        for (i, change) in changes.iter().enumerate() {
            let mut p = proof();
            change(&mut p);
            assert!(audit(&pinned(), Verdict::Proved(p)).is_err(), "{i}");
        }
        for axiom in ["sorryAx", "Lean.ofReduceBool", "mine"] {
            let mut p = proof();
            p.axioms.push(axiom.into());
            assert!(matches!(audit(&pinned(), Verdict::Proved(p)), Ok(Verdict::Forbidden { .. })), "{axiom}");
        }
    }
}
