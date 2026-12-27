//! From `program.rs` to `Program.lean`.

use std::path::Path;

use mantis_core::{Failure, Limits};
use mantis_lean::{Mark, Program, Twin};
use mantis_run::{Done, Folder, Job};

use crate::llbc::{self, Json};
use crate::tools::{Aeneas, HOW_TO_GET};
use crate::written::{self, Written};
use crate::{PROGRAM, Stop, rejected, words};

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

/// The most that is read of what Charon says about a program.
const LLBC_BYTES: u64 = 200 << 20;

pub fn translate(aeneas: &Aeneas, rust: &str, limits: &Limits) -> Result<Program, Stop> {
    let dir = tempfile::Builder::new()
        .prefix("translate-")
        .tempdir_in(&limits.work)
        .map_err(|e| Failure(format!("{}: {e}", limits.work.display())))?;
    let dir = dir.path().canonicalize().map_err(io(dir.path()))?;
    let source = dir.join(PROGRAM);
    std::fs::write(&source, rust).map_err(io(&source))?;
    let llbc = charon(aeneas, &dir, limits)?;

    let read = Json::read(&llbc).map_err(|e| match &*e {
        llbc::DEEP => rejected("the size of the program", "something is too deep", format!("The program: {e}.")),
        _ => Stop::Broken(Failure(format!("what Charon wrote cannot be read: {e}"))),
    })?;
    let mark = Mark::of(rust);
    let other = llbc::renamed(&llbc, &read, &mark)
        .map_err(|e| Failure(format!("what Charon wrote is not as expected: {e}")))?;
    let first = lean(aeneas, &dir, "first", &llbc, limits)?;
    // What a panic says is not in the translation, and so it may be anything.
    if let Some(t) = llbc::unwritable(&read, first.contains("toStr")) {
        let why = format!(
            "The program has the text or character `{t}`. Aeneas does not write it into the Lean file in a way that Lean \
             reads as the same. Quotes, backslashes, line ends and what is not ASCII cannot stand in texts."
        );
        return Err(rejected("the texts in the program", "one cannot be written in Lean", why));
    }
    let first = definitions(&first)?;
    let second = definitions(&lean(aeneas, &dir, "second", &other, limits)?)?;
    Ok(Program {
        twin: Twin { names: pairs(&first.names, &second.names, &mark)?, lean: second.lean, mark },
        lean: first.lean,
        origin: [("program/how.txt".to_string(), how(aeneas))].into(),
    })
}

/// What Charon says about the program.
fn charon(aeneas: &Aeneas, dir: &Path, limits: &Limits) -> Result<String, Stop> {
    let mut job = aeneas.job("charon", dir);
    let sysroot = format!("--sysroot={}", aeneas.rust.display());
    // The first `--sysroot` keeps Charon from building a standard library of its own; the other is for rustc.
    // Without `dedup`, each name is written out in each place, where it can be given another one.
    for a in ["rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", "--no-doc-comments"] {
        job.args.push(a.into());
    }
    for a in ["--dest-file", "program.llbc", "--", PROGRAM] {
        job.args.push(a.into());
    }
    for a in ["--crate-type=lib", "--crate-name=program", "--edition=2024", "-Coverflow-checks=on", &sysroot] {
        job.args.push(a.into());
    }
    let done = start(job, dir, limits)?;
    let file = dir.join("program.llbc");
    if !done.0.ok() || !file.is_file() {
        return Err(rejected("Rust and Charon accept the program", "they do not", said(&done.0, &done.1)));
    }
    let size = file.metadata().map_err(io(&file))?.len();
    if size > LLBC_BYTES {
        return Err(rejected("the size of the program", "it is too large", "The program is too large.".to_string()));
    }
    Ok(std::fs::read_to_string(&file).map_err(io(&file))?)
}

fn start(mut job: Job, dir: &Path, limits: &Limits) -> Result<(Done, Job), Failure> {
    job.write = vec![dir.to_path_buf()];
    job.time = limits.time;
    job.memory_mb = limits.memory_mb;
    Ok((mantis_run::run(&job).map_err(Failure)?, job))
}

/// What Aeneas makes of it.
fn lean(aeneas: &Aeneas, dir: &Path, name: &str, llbc: &str, limits: &Limits) -> Result<String, Stop> {
    let dir = dir.join(name);
    std::fs::create_dir(&dir).map_err(io(&dir))?;
    let from = dir.join("program.llbc");
    std::fs::write(&from, llbc).map_err(io(&from))?;
    let mut job = aeneas.job("aeneas", &dir);
    for a in ["-backend", "lean", "-use-lean-modules", "false", "-no-progress-bar", "-dest", ".", "program.llbc"] {
        job.args.push(a.into());
    }
    let (done, job) = start(job, &dir, limits)?;
    let out = dir.join("Program.lean");
    if !done.ok() || !out.is_file() {
        let why = format!("Aeneas cannot translate the program:\n{}", said(&done, &job));
        return Err(rejected("Aeneas translates the program", "it does not", why));
    }
    Ok(std::fs::read_to_string(&out).map_err(io(&out))?)
}

/// The same with nothing in it but definitions.
fn definitions(lean: &str) -> Result<Written, Stop> {
    let unknown = unknown(lean);
    if !unknown.is_empty() {
        let why = format!(
            "Aeneas knows nothing about what the program uses here: {}. Write it without, for example with a loop of \
             your own.",
            unknown.join(", ")
        );
        return Err(rejected("everything in the program has a meaning", "something has none", why));
    }
    written::look(lean).map_err(|why| {
        let why = format!(
            "The translated program is not what Aeneas writes for a program: {why}. If it is a name in the program, \
             choose another one."
        );
        rejected("the translated program has definitions only", "there is something else in it", why)
    })
}

/// Which definition of the one text is which of the other.
fn pairs(first: &[String], second: &[String], mark: &Mark) -> Result<Vec<(String, String)>, Stop> {
    // A name that is a word of Lean stands in `«»` in the one text and is no such word in the other.
    let plain = |n: &str| n.replace(['«', '»'], "");
    let mut all: Vec<(String, String)> = second.iter().map(|n| (mark.remove(&plain(n)), plain(n))).collect();
    all.sort();
    let mut known: Vec<String> = first.iter().map(|n| plain(n)).collect();
    known.sort();
    if all.iter().map(|(a, _)| a).ne(&known) {
        let why = "Translated with other names, the program has other definitions. Two things in it may have one name: \
                   rename one of them.";
        return Err(rejected("Lean takes every name in the program for what it is", "that is not sure", why));
    }
    Ok(all)
}

/// Translates something that is known to work, so that parts that do not fit together show here and are not taken for
/// a mistake of a candidate.
pub fn try_it(aeneas: &Aeneas) -> Result<(), Failure> {
    let dir = Folder::new("mantis-aeneas-").map_err(|e| Failure(format!("no folder for temporary files: {e}")))?;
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
         charon rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast --no-doc-comments \\\n    \
         --dest-file program.llbc -- {PROGRAM} \\\n    \
         --crate-type=lib --crate-name=program --edition=2024 -Coverflow-checks=on\n\
         aeneas -backend lean -use-lean-modules false -dest . program.llbc\n\n\
         One thing in it is from Mantis: at a definition whose name has a dot stands `_root_.program.` before the name,\n\
         so that Lean looks for the names in it where Aeneas means them.\n\n\
         Mantis translated the program twice, the second time with other names for everything that the program names\n\
         itself, and Lean made the same of both. So no name in the program hides another one that is meant.\n\n\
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
    fn the_same_definitions_in_both() {
        let m = Mark::of("");
        let ask = |first: &[&str], second: &[String]| {
            let first: Vec<String> = first.iter().map(|n| n.to_string()).collect();
            pairs(&first, second, &m).ok()
        };
        let (one, two) = (m.with(1), m.with(2));
        let second = [format!("P{one}.f{two}_loop"), format!("end{two}")];
        let found = ask(&["«end»", "P.f_loop"], &second).unwrap();
        assert_eq!(found, [("P.f_loop".into(), second[0].clone()), ("end".into(), second[1].clone())]);
        assert!(ask(&["end"], &second).is_none());
        assert!(ask(&["end", "P.g_loop"], &second).is_none());
        assert!(ask(&["end", "P.f_loop", "x"], &second).is_none());
        // In the first text there cannot be two definitions with one name.
        assert!(ask(&["f"], &[format!("f{one}"), format!("f{two}")]).is_none());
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
