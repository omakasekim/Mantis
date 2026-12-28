//! Right code with a byte changed, and right code with another specification than its own. Most of it is wrong then,
//! and must be refused; what is still proved has to stand up to many runs in revm, which know nothing of how we prove
//! things.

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
    let at: Vec<&str> = listing.lines().filter_map(|l| l.strip_prefix('L')?.split(':').next()).collect();
    let before = asm[..asm.find('@').unwrap()].lines().filter(|l| l.split("//").next().unwrap().contains(':')).count();
    format!("at 0x{}\n{}\n", at[before - 1], lines.join("\n"))
}

/// An example that is right: its name, the task and the code.
fn example(name: &str) -> (Task, Candidate) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/evm").join(name);
    let read = |folder: &str| -> BTreeMap<String, String> {
        let all = std::fs::read_dir(root.join(folder)).unwrap().map(|e| e.unwrap());
        all.map(|e| (e.file_name().to_string_lossy().into_owned(), std::fs::read_to_string(e.path()).unwrap()))
            .collect()
    };
    let task = Task { name: name.into(), backend: "evm".into(), spec: read("spec"), notes: String::new() };
    (task, Candidate { files: read("good") })
}

fn limits() -> Limits {
    Limits { time: Duration::from_secs(10), memory_mb: 2000, work: std::env::temp_dir() }
}

/// How many were proved, refuted by a run in revm, and refused without one.
#[derive(Default)]
struct Count {
    proved: u64,
    refuted: u64,
    open: u64,
}

impl Count {
    /// What is proved is run many times. `what` shows the change if that finds a failure.
    fn add(&mut self, task: &Task, c: &Candidate, v: Verdict, seed: u64, what: &str) {
        match v {
            Verdict::Proved(_) => {
                self.proved += 1;
                let found = Evm.fuzz(task, c, 5000, seed, &limits()).unwrap();
                assert_eq!(found, None, "{} was proved with {what}", task.name);
            }
            Verdict::Rejected { obligations, .. } => {
                let real = |o: &mantis_core::Obligation| matches!(&o.outcome, Outcome::Refuted(c) if c.confirmed);
                if obligations.iter().any(real) { self.refuted += 1 } else { self.open += 1 }
            }
            Verdict::Forbidden { what } => panic!("{what}"),
        }
    }

    fn show(&self, name: &str) {
        println!(
            "{name}: {} proved, {} refuted by a run, {} refused without one",
            self.proved, self.refuted, self.open
        );
    }
}

fn changed_bytes(name: &str, r: &mut Rng, each: u64) {
    let (task, good) = example(name);
    let Verdict::Proved(p) = Evm.check(&task, &good, &limits()).unwrap() else { panic!("{name} is not proved") };
    let hex = p.evidence["bytecode.hex"].trim().to_string();
    let notes = match good.files.get("code.easm") {
        Some(asm) => notes(asm, &p.evidence["bytecode.txt"]),
        // What is given as bytes has its notes in a file of their own, if it needs any.
        None => good.files.get("code.inv").cloned().unwrap_or_default(),
    };
    let mut count = Count::default();
    for _ in 0..each {
        let mut code: Vec<u8> =
            (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect();
        let at = r.below(code.len() as u64) as usize;
        // Instructions that do something alike are the mistakes that are hard to see.
        code[at] = match r.below(3) {
            0 => code[at] ^ (1 << r.below(8)),
            1 => code[at].wrapping_add(1),
            _ => *r.pick(&[0x01, 0x03, 0x10, 0x11, 0x14, 0x15, 0x16, 0x17, 0x50, 0x54, 0x55, 0x5b, 0x5f, 0x80, 0x90]),
        };
        let hex: String = code.iter().map(|b| format!("{b:02x}")).collect();
        let what = format!("byte {at} of {hex}");
        let mut files = BTreeMap::from([("code.hex".to_string(), hex)]);
        if !notes.is_empty() {
            files.insert("code.inv".into(), notes.clone());
        }
        let c = Candidate { files };
        let v = Evm.check(&task, &c, &limits()).unwrap_or_else(|e| panic!("{name}, {what}: {e:?}"));
        count.add(&task, &c, v, r.draw(), &what);
    }
    count.show(name);
    assert!(2 * count.refuted > each);
}

/// Signs that can stand for each other, longer ones first.
const SIGNS: [&[&str]; 3] = [&["==>", "&&", "||"], &["==", "!=", "<=", ">=", "<", ">"], &["+", "-", "*", "/", "%"]];

/// The words and signs of a specification and where they begin.
fn words(text: &str) -> Vec<(usize, &str)> {
    let mut out = vec![];
    let mut at = 0;
    while let Some(c) = text[at..].chars().next() {
        let rest = &text[at..];
        let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '.';
        let n = if rest.starts_with("//") {
            rest.find('\n').unwrap_or(rest.len())
        } else if word(c) {
            let n = rest.find(|c| !word(c)).unwrap_or(rest.len());
            out.push((at, &rest[..n]));
            n
        } else if let Some(s) = SIGNS.iter().flat_map(|s| s.iter()).find(|s| rest.starts_with(**s)) {
            out.push((at, &rest[..s.len()]));
            s.len()
        } else {
            c.len_utf8()
        };
        at += n;
    }
    out
}

/// One word or sign replaced by another one, or a line left out.
fn change(text: &str, r: &mut Rng) -> String {
    if r.below(6) == 0 {
        let n = r.below(text.lines().count() as u64) as usize;
        return text.lines().enumerate().filter(|l| l.0 != n).map(|l| format!("{}\n", l.1)).collect();
    }
    let all = words(text);
    let (at, old) = *r.pick(&all);
    let begins = |w: &str, f: fn(&char) -> bool| w.starts_with(|c: char| f(&c));
    let new = if let Some(signs) = SIGNS.iter().find(|s| s.contains(&old)) {
        *r.pick(signs)
    } else if begins(old, char::is_ascii_digit) {
        *r.pick(&["0", "1", "2", "3", "255"])
    } else if old == "old" {
        // What was before the call becomes what is after it.
        ""
    } else {
        let names: Vec<&str> = all.iter().map(|w| w.1).filter(|w| begins(w, char::is_ascii_alphabetic)).collect();
        *r.pick(&names)
    };
    format!("{}{new}{}", &text[..at], &text[at + old.len()..])
}

/// Right code, and another specification than the one it was written for.
fn changed_words(name: &str, r: &mut Rng, each: u64) {
    let (task, good) = example(name);
    let (file, text) = task.spec.first_key_value().unwrap();
    let (mut count, mut tried) = (Count::default(), 0);
    while tried < each {
        let changed = change(text, r);
        let task = Task { spec: BTreeMap::from([(file.clone(), changed.clone())]), ..task.clone() };
        if changed == *text {
            continue;
        }
        let v = match Evm.check(&task, &good, &limits()) {
            // Most changes make no sense.
            Err(e) if e.0.starts_with("the specification cannot be used") => continue,
            v => v.unwrap_or_else(|e| panic!("{e:?}\n{changed}")),
        };
        tried += 1;
        if matches!(v, Verdict::Proved(_)) {
            // The runs read a specification as the proof does. Whether it says this, only a person can tell.
            let n = text.lines().zip(changed.lines()).take_while(|(x, y)| x == y).count();
            let line = |s: &str| s.lines().nth(n).unwrap_or("").trim().to_string();
            println!("{name}, proved: line {}, {:?} instead of {:?}", n + 1, line(&changed), line(text));
        }
        count.add(&task, &good, v, r.draw(), &changed);
    }
    count.show(name);
}

#[test]
fn a_changed_byte_is_noticed() {
    let mut r = Rng::new(1);
    ["transfer", "owner", "math"].iter().for_each(|n| changed_bytes(n, &mut r, 8));
}

#[test]
fn a_changed_specification_is_noticed() {
    let mut r = Rng::new(1);
    ["transfer", "owner", "math"].iter().for_each(|n| changed_words(n, &mut r, 8));
}

/// `MANTIS_EVM_MUTANTS=500 cargo test -p mantis-evm --test mutants -- --ignored --nocapture`, and with
/// `MANTIS_EVM_EXAMPLES=sum,vault` for some examples only.
fn as_told(f: fn(&str, &mut Rng, u64)) {
    let n = std::env::var("MANTIS_EVM_MUTANTS").ok().and_then(|n| n.parse().ok()).unwrap_or(100);
    let names = std::env::var("MANTIS_EVM_EXAMPLES").unwrap_or("largest,sum,vault,transfer,owner,math".into());
    let seed = std::process::id().into();
    println!("seed {seed}");
    names.split(',').for_each(|name| f(name, &mut Rng::new(seed), n));
}

#[test]
#[ignore = "takes as long as it is told"]
fn very_many_changed_bytes() {
    as_told(changed_bytes);
}

#[test]
#[ignore = "takes as long as it is told"]
fn very_many_changed_specifications() {
    as_told(changed_words);
}
