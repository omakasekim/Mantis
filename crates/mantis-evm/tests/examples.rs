//! Every example: what is right is proved, what is wrong is refused with a run that shows it.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

use mantis_core::{Backend, Candidate, Limits, Outcome, Task, Verdict};
use mantis_evm::Evm;

fn files(dir: &Path) -> BTreeMap<String, String> {
    std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read_to_string(&p).unwrap()))
        .collect()
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/evm")
}

fn limits() -> Limits {
    Limits { time: Duration::from_secs(60), memory_mb: 3000, work: std::env::temp_dir() }
}

fn example(name: &str) {
    let dir = root().join(name);
    let task = Task { name: name.into(), backend: "evm".into(), spec: files(&dir.join("spec")), notes: String::new() };
    let warnings = Evm.check_spec(&task, &limits()).unwrap().unwrap();
    // `deposit` of the vault is to take whatever is sent.
    assert!(warnings.iter().all(|w| w.starts_with("deposit(address): it must never revert")), "{warnings:?}");
    let mut wrong = 0;
    let mut all: Vec<PathBuf> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).collect();
    all.sort();
    for d in all {
        let kind = d.file_name().unwrap().to_string_lossy().into_owned();
        if !d.is_dir() || kind == "spec" {
            continue;
        }
        let c = Candidate { files: files(&d) };
        let start = std::time::Instant::now();
        let v = Evm.check(&task, &c, &limits()).unwrap();
        println!("{name}/{kind}: {:?}", start.elapsed());
        match v {
            Verdict::Proved(p) => {
                assert!(kind.starts_with("good"), "{kind} was proved");
                assert!(!p.obligations.is_empty() && !p.assumptions.is_empty());
                for o in &p.obligations {
                    println!("{:>6} ms  {}", o.millis, o.name);
                }
                // All other calls have to fail, and that has one line, however many ways there are.
                let others = p.obligations.iter().filter(|o| o.name.starts_with("every other call: it always fails ("));
                assert_eq!(others.count(), 1);
                assert!(p.obligations.iter().all(|o| !o.name.contains("when true")));
                assert_eq!(Evm.fuzz(&task, &c, 600, 5, &limits()).unwrap(), None);
            }
            Verdict::Rejected { obligations, feedback } => {
                println!("{feedback}");
                assert!(kind.starts_with("wrong"), "{kind} was refused");
                // Some mistakes are in the invariants; those do not show in a run.
                let proof_only = kind.starts_with("wrong-proof");
                let shown = obligations.iter().any(|o| matches!(&o.outcome, Outcome::Refuted(c) if c.confirmed));
                assert!(shown != proof_only, "{kind}: confirmed is {shown}");
                wrong += 1;
            }
            Verdict::Forbidden { what } => panic!("{kind}: {what}"),
        }
    }
    assert!(wrong > 0);
}

#[test]
fn transfer() {
    example("transfer");
}

#[test]
fn erc20() {
    example("erc20");
}

#[test]
fn sum() {
    example("sum");
}

#[test]
fn math() {
    example("math");
}

#[test]
fn owner() {
    example("owner");
}

#[test]
fn deployed() {
    example("deployed");
}

#[test]
fn solidity() {
    example("solidity");
}

#[test]
fn largest() {
    example("largest");
}

#[test]
fn vault() {
    example("vault");
}
