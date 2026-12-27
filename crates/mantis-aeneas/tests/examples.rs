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
        let warnings = aeneas().check_spec(&task, &work().limits).unwrap().unwrap();
        assert_eq!(warnings, Vec::<String>::new(), "{name}");
        assert!(dir.join("ABOUT.txt").exists(), "{name}");
        let mut answers: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).collect();
        answers.sort();
        for a in answers.iter().filter(|a| a.is_dir() && !a.ends_with("spec")) {
            let kind = a.file_name().unwrap().to_str().unwrap();
            let v = aeneas().check(&task, &Candidate { files: files(a) }, &work().limits).unwrap();
            if kind == "good" {
                let Verdict::Proved(p) = &v else { panic!("{name}: {v:?}") };
                assert!(!p.assumptions.is_empty() && !p.trusted.is_empty() && !p.obligations.is_empty());
                println!("--- {name}: {:?}", p.obligations.iter().map(|o| &o.name).collect::<Vec<_>>());
            } else {
                assert!(kind.starts_with("wrong-"), "{name}/{kind}");
                let Verdict::Rejected { feedback, .. } = &v else { panic!("{name}/{kind}: {v:?}") };
                println!("--- {name}/{kind}\n{feedback}");
            }
        }
    }
}
