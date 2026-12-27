//! Right code with a byte changed. Most of it is wrong then, and must be refused; what is still proved has to
//! stand up to many runs in revm, which know nothing of how we prove things.

use std::collections::BTreeMap;
use std::path::Path;
use std::time::Duration;

use mantis_core::{Backend, Candidate, Limits, Outcome, Task, Verdict};
use mantis_evm::Evm;
use mantis_evm::rng::Rng;

/// The invariants of the one loop, with its place in the code.
fn notes(asm: &str, listing: &str) -> String {
    let lines: Vec<&str> = asm.lines().filter(|l| l.trim_start().starts_with('@')).collect();
    if lines.is_empty() {
        return String::new();
    }
    let at: Vec<&str> = listing.lines().filter(|l| l.trim_start().starts_with("JUMPDEST")).collect();
    let before = asm[..asm.find('@').unwrap()].lines().filter(|l| l.split("//").next().unwrap().contains(':')).count();
    let place = at[before - 1].split("0x").nth(1).unwrap().split_whitespace().next().unwrap();
    format!("at 0x{}\n{}\n", place.trim_start_matches('0'), lines.join("\n"))
}

fn mutants(names: &[&str], seed: u64, each: u64) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/evm");
    let limits = Limits { time: Duration::from_secs(5), memory_mb: 2000, work: std::env::temp_dir() };
    let mut r = Rng::new(seed);
    let (mut same, mut refuted, mut open) = (0, 0, 0);
    for name in names {
        let read = |p: &Path| {
            let e = std::fs::read_dir(p).unwrap().next().unwrap().unwrap();
            (e.file_name().to_string_lossy().into_owned(), std::fs::read_to_string(e.path()).unwrap())
        };
        let spec = BTreeMap::from([read(&root.join(name).join("spec"))]);
        let good = Candidate { files: BTreeMap::from([read(&root.join(name).join("good"))]) };
        let task = Task { name: name.to_string(), backend: "evm".into(), spec, notes: String::new() };
        let Verdict::Proved(p) = Evm.check(&task, &good, &limits).unwrap() else { panic!("{name} is not proved") };
        let hex = p.evidence["bytecode.hex"].trim().to_string();
        let notes = notes(&good.files["code.easm"], &p.evidence["bytecode.txt"]);
        for _ in 0..each {
            let mut code: Vec<u8> =
                (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect();
            let at = r.below(code.len() as u64) as usize;
            // Instructions that do something alike are the mistakes that are hard to see.
            code[at] = match r.below(3) {
                0 => code[at] ^ (1 << r.below(8)),
                1 => code[at].wrapping_add(1),
                _ => {
                    *r.pick(&[0x01, 0x03, 0x10, 0x11, 0x14, 0x15, 0x16, 0x17, 0x50, 0x54, 0x55, 0x5b, 0x5f, 0x80, 0x90])
                }
            };
            let hex: String = code.iter().map(|b| format!("{b:02x}")).collect();
            let mut files = BTreeMap::from([("code.hex".to_string(), hex.clone())]);
            if !notes.is_empty() {
                files.insert("code.inv".into(), notes.clone());
            }
            let c = Candidate { files };
            match Evm.check(&task, &c, &limits).unwrap_or_else(|e| panic!("{name} byte {at}: {e:?}\n{hex}")) {
                Verdict::Proved(_) => {
                    same += 1;
                    let found = Evm.fuzz(&task, &c, 5000, r.draw(), &limits).unwrap();
                    assert_eq!(found, None, "{name} was proved, byte {at}: {hex}");
                }
                Verdict::Rejected { obligations, .. } => {
                    let real = |o: &mantis_core::Obligation| matches!(&o.outcome, Outcome::Refuted(c) if c.confirmed);
                    if obligations.iter().any(real) { refuted += 1 } else { open += 1 }
                }
                Verdict::Forbidden { what } => panic!("{what}"),
            }
        }
    }
    println!("{same} still right, {refuted} refuted by a run, {open} refused without one");
    assert!(refuted > each);
}

#[test]
fn a_changed_byte_is_noticed() {
    mutants(&["transfer", "owner", "math"], 1, 8);
}

/// `MANTIS_EVM_MUTANTS=500 cargo test -p mantis-evm --test mutants -- --ignored --nocapture`
#[test]
#[ignore = "takes as long as it is told"]
fn very_many_changed_bytes() {
    let n = std::env::var("MANTIS_EVM_MUTANTS").ok().and_then(|n| n.parse().ok()).unwrap_or(100);
    mutants(&["transfer", "owner", "math", "largest", "sum", "vault"], std::process::id().into(), n);
}
