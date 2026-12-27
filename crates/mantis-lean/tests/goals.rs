//! What an agent sees while it works on a proof, and what a library beside Lean needs.

mod common;

use common::*;
use mantis_core::{Backend, Candidate, Verdict};
use mantis_lean::{At, LeanBackend, Setup};

const SPEC: &str = "structure Spec.Required where\n  twice : Nat → Nat\n  twice_ok : ∀ n m, m = 3 → twice n = n + n\n";
const OPEN: &str = "import Spec\n\ndef Solution.twice (n : Nat) : Nat := 2 * n\n\n\
                    theorem Solution.twice_ok : ∀ n m, m = 3 → Solution.twice n = n + n := by\n  \
                    intro n m h\n  unfold Solution.twice\n  sorry\n";

#[test]
fn goals_and_tactics() {
    if missing() {
        return;
    }
    let (task, c, w) = (spec(SPEC), solution(OPEN), work());
    let s = lean().goal_state(&task, &c, None, &w.limits).unwrap();
    assert_eq!(s.places.len(), 1, "{s}");
    let p = &s.places[0];
    assert_eq!((p.line, p.goals.len()), (8, 1));
    assert_eq!(p.goals[0].target, "2 * n = n + n");
    // `h` and `m` have nothing to do with the target.
    let shown = s.to_string();
    assert!(shown.contains("n : Nat") && !shown.contains("h : m = 3"), "{shown}");

    let s = lean().goal_state(&task, &c, Some(7), &w.limits).unwrap();
    assert!(s.to_string().contains("Solution.twice n = n + n") || s.to_string().contains("twice n = n + n"), "{s}");
    let s = lean().goal_state(&task, &c, Some(1), &w.limits).unwrap();
    assert!(s.places.is_empty() && s.note.contains("no goal"), "{s}");

    let try_it = |at: At, tactic: &str| lean().check_tactic(&task, &c, &at, tactic, &w.limits).unwrap();
    let t = try_it(At::Hole(0), "omega").unwrap();
    assert!(t.closed && t.errors.is_empty() && t.goals.is_empty(), "{t:?}");
    assert!(try_it(At::Line(8), "omega").unwrap().closed);
    let t = try_it(At::Hole(0), "rw [Nat.two_mul]\nskip").unwrap();
    assert!(!t.closed || t.errors.is_empty(), "{t:?}");
    let t = try_it(At::Hole(0), "rw [Nat.add_comm]").unwrap();
    assert!(!t.closed, "{t:?}");
    let t = try_it(At::Hole(0), "exact rfl rfl").unwrap();
    assert!(!t.closed && !t.errors.is_empty(), "{t:?}");
    assert!(!try_it(At::Hole(0), "omega omega )").is_ok_and(|t| t.closed));
    assert!(try_it(At::Hole(7), "omega").unwrap_err().contains("line 8"));
    assert!(try_it(At::Line(2), "omega").unwrap_err().contains("line 8"));
    assert!(try_it(At::Hole(0), "  ").is_err());
    assert!(try_it(At::Hole(0), "native_decide").is_err());
}

#[test]
fn a_library_beside_lean() {
    if missing() {
        return;
    }
    // Compiled with the toolchain itself, as a person would.
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("Extra.lean"), "theorem Extra.three : 1 + 2 = 3 := rfl\naxiom Extra.lie : 1 = 2\n")
        .unwrap();
    let trusted = lean().available().unwrap();
    assert!(!trusted.is_empty());
    let Some(root) = std::env::var_os("MANTIS_LEAN_TOOLCHAIN").or_else(|| std::env::var_os("LEAN_SYSROOT")) else {
        eprintln!("not tested: MANTIS_LEAN_TOOLCHAIN does not say where Lean is");
        return;
    };
    let done = std::process::Command::new(std::path::Path::new(&root).join("bin/lean"))
        .args(["-o", "Extra.olean", "Extra.lean"])
        .current_dir(dir.path())
        .env("LEAN_SYSROOT", &root)
        .status()
        .unwrap();
    assert!(done.success());
    let with = LeanBackend::with(Setup {
        toolchain: Some(root.into()),
        libraries: vec![dir.path().to_path_buf()],
        ..Setup::default()
    });
    assert!(with.available().unwrap().iter().any(|t| t.what.contains("Extra")));
    let claim = "structure Spec.Required where\n  sum : 1 + 2 = 3\n";
    let allowed = task(
        [("Spec.lean", claim), ("lean.json", "{\"imports\": [\"Extra\"]}")].map(|(a, b)| (a.into(), b.into())).into(),
    );
    let good = solution("import Extra\ntheorem Solution.sum : 1 + 2 = 3 := Extra.three\n");
    let ask = |t: &mantis_core::Task, c: &Candidate| with.check(t, c, &work().limits).unwrap();
    let Verdict::Proved(p) = ask(&allowed, &good) else { panic!() };
    assert!(p.assumptions.iter().any(|a| a.contains("Extra")), "{:?}", p.assumptions);
    // Not without the word of the specification, and not with an axiom of the library.
    assert!(matches!(ask(&spec(claim), &good), Verdict::Rejected { .. }));
    let lie = solution("import Extra\ntheorem Solution.sum : 1 + 2 = 3 := by have := Extra.lie; simp at this\n");
    assert!(matches!(ask(&allowed, &lie), Verdict::Forbidden { what } if what.contains("Extra.lie")));
}

#[test]
fn several_at_once() {
    if missing() {
        return;
    }
    let good = OPEN.replace("sorry", "omega");
    let wrong = OPEN.replace("2 * n\n", "3 * n\n");
    std::thread::scope(|s| {
        for i in 0..3 {
            let text = if i == 1 { &wrong } else { &good };
            s.spawn(move || {
                let v = lean().check(&spec(SPEC), &solution(text), &work().limits).unwrap();
                assert_eq!(matches!(v, Verdict::Proved(_)), i != 1, "{v:?}");
            });
        }
    });
}
