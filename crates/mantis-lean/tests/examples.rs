//! Every example in the repository: the good answers are proved, the wrong ones are not.

mod common;

use common::*;
use mantis_core::{Backend, Candidate, Verdict};

#[test]
fn the_examples_come_out_as_they_say() {
    if missing() {
        return;
    }
    let mut names: Vec<_> = std::fs::read_dir(examples()).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    assert!(!names.is_empty());
    for dir in names {
        let name = dir.file_name().unwrap().to_str().unwrap().to_string();
        let task = task(files(&dir.join("spec")));
        let warnings = lean().check_spec(&task, &work().limits).unwrap().unwrap();
        assert_eq!(warnings, Vec::<String>::new(), "{name}");
        assert!(dir.join("ABOUT.txt").exists(), "{name}");
        let mut answers: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).collect();
        answers.sort();
        for a in answers.iter().filter(|a| a.is_dir() && !a.ends_with("spec")) {
            let kind = a.file_name().unwrap().to_str().unwrap();
            let candidate = Candidate { files: files(a) };
            let v = lean().check(&task, &candidate, &work().limits).unwrap();
            let found = lean().fuzz(&task, &candidate, 3000, 1, &work().limits).unwrap();
            match kind {
                "good" => {
                    let Verdict::Proved(p) = &v else { panic!("{name}: {v:?}") };
                    assert!(!p.assumptions.is_empty() && !p.trusted.is_empty() && !p.obligations.is_empty());
                    assert!(
                        p.axioms.iter().all(|a| mantis_lean::STANDARD_AXIOMS.contains(&a.as_str())),
                        "{:?}",
                        p.axioms
                    );
                    assert_eq!(found, None, "{name}");
                }
                _ => {
                    assert!(kind.starts_with("wrong-"), "{name}/{kind}");
                    let Verdict::Rejected { feedback, .. } = &v else { panic!("{name}/{kind}: {v:?}") };
                    println!("--- {name}/{kind}\n{feedback}");
                    let c = found.unwrap_or_else(|| panic!("{name}/{kind}: no counterexample"));
                    assert!(c.confirmed);
                    println!("{c:?}");
                }
            }
        }
    }
}

#[test]
fn a_proof_can_be_checked_again_with_lean_alone() {
    if missing() {
        return;
    }
    let dir = examples().join("sum-list");
    let candidate = Candidate { files: files(&dir.join("good")) };
    let v = lean().check(&task(files(&dir.join("spec"))), &candidate, &work().limits).unwrap();
    let Verdict::Proved(mut p) = v else { panic!("{v:?}") };
    let lean_root = toolchain();
    let run = |evidence: &std::collections::BTreeMap<String, String>| {
        let w = work();
        for (path, text) in evidence {
            let to = w.limits.work.join(path);
            std::fs::create_dir_all(to.parent().unwrap()).unwrap();
            std::fs::write(to, text).unwrap();
        }
        let out = std::process::Command::new(&p.recheck[0])
            .args(&p.recheck[1..])
            .current_dir(&w.limits.work)
            .env("LEAN", lean_root.join("bin/lean"))
            .env("LEAN_SYSROOT", &lean_root)
            .output()
            .unwrap();
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr),
        )
    };
    let (ok, text) = run(&p.evidence);
    assert!(ok && text.contains("The proof holds."), "{text}");
    let s = p.evidence.get_mut("candidate/Solution.lean").unwrap();
    *s = s.replace("by simp [total, go_eq]", "by sorry");
    let (ok, text) = run(&p.evidence);
    assert!(!ok && text.contains("The proof does not hold."), "{text}");
}

/// Where the tests find Lean: as the backend does.
fn toolchain() -> std::path::PathBuf {
    if let Some(p) = std::env::var_os("MANTIS_LEAN_TOOLCHAIN") {
        return p.into();
    }
    let t = std::path::Path::new(&std::env::var_os("HOME").unwrap()).join(".elan/toolchains");
    let mut all: Vec<_> = std::fs::read_dir(t).unwrap().map(|e| e.unwrap().path()).collect();
    all.retain(|p| p.to_str().is_some_and(|s| !s.contains("-rc") && !s.contains("nightly")));
    all.sort();
    all.pop().unwrap()
}
