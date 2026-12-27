//! From `program.rs` to `Program.lean`.

use std::path::Path;

use mantis_core::{Failure, Limits};
use mantis_lean::Program;
use mantis_run::{Done, Job};

use crate::tools::{Aeneas, HOW_TO_GET};
use crate::{Files, PROGRAM, Stop, rejected, words};

fn io(path: &Path) -> impl Fn(std::io::Error) -> Failure {
    move |e| Failure(format!("{}: {e}", path.display()))
}

/// Without the colours, which Aeneas also writes into files.
fn plain(bytes: &[u8]) -> String {
    let text = String::from_utf8_lossy(bytes);
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c == '\u{1b}' {
            for c in chars.by_ref() {
                if c.is_ascii_alphabetic() {
                    break;
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn cut(s: &str, most: usize) -> String {
    match s.char_indices().nth(most) {
        Some((i, _)) => format!("{} ...", &s[..i]),
        None => s.trim().into(),
    }
}

/// What a program said when it did not work, for the agent.
fn said(done: &Done, job: &Job) -> String {
    if let Some(s) = done.stopped(job) {
        return s;
    }
    let all = plain(&done.stdout) + &plain(&done.stderr);
    let kept: Vec<&str> = all
        .lines()
        .filter(|l| !l.contains("[Info") && !l.starts_with("note: run with `RUST_BACKTRACE"))
        .map(str::trim_end)
        .collect();
    cut(&kept.join("\n"), 5000)
}

pub fn translate(aeneas: &Aeneas, rust: &str, limits: &Limits) -> Result<Program, Stop> {
    let dir = tempfile::Builder::new()
        .prefix("translate-")
        .tempdir_in(&limits.work)
        .map_err(|e| Failure(format!("{}: {e}", limits.work.display())))?;
    let dir = dir.path().canonicalize().map_err(io(dir.path()))?;
    let source = dir.join(PROGRAM);
    std::fs::write(&source, rust).map_err(io(&source))?;

    let mut job = aeneas.job("charon", &dir);
    let sysroot = format!("--sysroot={}", aeneas.rust.display());
    // The first `--sysroot` keeps Charon from building a standard library of its own; the other is for rustc.
    for a in ["rustc", "--preset=aeneas", "--sysroot=default", "--dest-file", "program.llbc", "--", PROGRAM] {
        job.args.push(a.into());
    }
    for a in ["--crate-type=lib", "--crate-name=program", "--edition=2024", "-Coverflow-checks=on", &sysroot] {
        job.args.push(a.into());
    }
    job.write = vec![dir.clone()];
    job.time = limits.time;
    job.memory_mb = limits.memory_mb;
    let done = mantis_run::run(&job).map_err(Failure)?;
    let llbc = dir.join("program.llbc");
    if !done.ok() || !llbc.is_file() {
        return Err(rejected("Rust and Charon accept the program", "they do not", said(&done, &job)));
    }

    let mut job = aeneas.job("aeneas", &dir);
    for a in ["-backend", "lean", "-use-lean-modules", "false", "-no-progress-bar", "-dest", ".", "program.llbc"] {
        job.args.push(a.into());
    }
    job.write = vec![dir.clone()];
    job.time = limits.time;
    job.memory_mb = limits.memory_mb;
    let done = mantis_run::run(&job).map_err(Failure)?;
    let out = dir.join("Program.lean");
    if !done.ok() || !out.is_file() {
        let why = format!("Aeneas cannot translate the program:\n{}", said(&done, &job));
        return Err(rejected("Aeneas translates the program", "it does not", why));
    }
    let lean = std::fs::read_to_string(&out).map_err(io(&out))?;
    let unknown = unknown(&lean);
    if !unknown.is_empty() {
        let why = format!(
            "Aeneas knows nothing about what the program uses here: {}. Write it without, for example with a loop of \
             your own.",
            unknown.join(", ")
        );
        return Err(rejected("everything in the program has a meaning", "something has none", why));
    }
    let mut origin = Files::new();
    origin.insert("program/how.txt".into(), how(aeneas));
    Ok(Program { lean, origin })
}

/// Translates something that is known to work, so that parts that do not fit together show here and are not taken for
/// a mistake of a candidate.
pub fn try_it(aeneas: &Aeneas) -> Result<(), Failure> {
    let dir = tempfile::Builder::new()
        .prefix("mantis-aeneas-")
        .tempdir()
        .map_err(|e| Failure(format!("no folder for temporary files: {e}")))?;
    let limits = Limits { time: std::time::Duration::from_secs(120), memory_mb: 4096, work: dir.path().to_path_buf() };
    let wrong = |why: &str| Failure(format!("Aeneas does not translate a small program here: {why}. {HOW_TO_GET}"));
    match translate(aeneas, "pub fn one() -> u8 { 1 }\n", &limits) {
        Ok(p) if p.lean.contains("def one : Result Std.U8") => Ok(()),
        Ok(p) => Err(wrong(&format!("this came out: {}", cut(&p.lean, 2000)))),
        Err(Stop::Broken(f)) => Err(f),
        Err(Stop::No(v)) => Err(wrong(&words(&v))),
    }
}

/// What Aeneas has only declared: by an axiom, or with a hole.
fn unknown(lean: &str) -> Vec<String> {
    let mut all = Vec::new();
    let mut comment = "";
    for l in lean.lines() {
        if let Some(c) = l.strip_prefix("/-- [") {
            comment = c.split(']').next().unwrap_or_default();
        }
        let l = l.strip_prefix("noncomputable ").unwrap_or(l);
        if l.starts_with("axiom ") || l.split(|c: char| !(c.is_alphanumeric() || c == '_')).any(|w| w == "sorry") {
            all.push(format!("`{comment}`"));
        }
    }
    all.dedup();
    all
}

fn how(aeneas: &Aeneas) -> String {
    format!(
        "Program.lean was made from candidate/{PROGRAM} with {}:\n\n\
         charon rustc --preset=aeneas --sysroot=default --dest-file program.llbc -- {PROGRAM} \\\n    \
         --crate-type=lib --crate-name=program --edition=2024 -Coverflow-checks=on\n\
         aeneas -backend lean -use-lean-modules false -dest . program.llbc\n\n\
         recheck.sh checks the proof about Program.lean, not that the translation is right. To make it again, run these\n\
         two commands and compare. For recheck.sh, LEAN is the Lean of this release, and MANTIS_LEAN_PATH lists the\n\
         folders with the compiled files of Aeneas, Mathlib and its packages.\n",
        aeneas.version
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn colours_are_left_out() {
        assert_eq!(plain(b"[\x1b[92mInfo\x1b[39m ] x\x1b"), "[Info ] x");
    }

    #[test]
    fn what_has_no_meaning() {
        let l =
            "/-- [program::f]:\n    x -/\ndef f := 1\n\n/-- [core::hint::black_box]:\n  y -/\n@[a]\naxiom z : Nat\n";
        assert_eq!(unknown(l), ["`core::hint::black_box`"]);
        assert_eq!(unknown("/-- [a::b]: -/\ndef x := sorry"), ["`a::b`"]);
        assert!(unknown("def sorry_not := 1").is_empty());
    }
}
