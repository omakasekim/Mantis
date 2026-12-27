//! The bundle: a proof with everything somebody else needs to check it, and the check that believes none of
//! it.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;
use std::time::Duration;

use mantis_core::{Backend, Candidate, Limits, Proof, Task, Trusted, Verdict, hash_files, sha256};
use serde::{Deserialize, Serialize};

use crate::log::EVENTS;
use crate::project::{Approval, Pinned};
use crate::report::Report;
use crate::util::{Files, read_tree, write_tree};
use crate::verify::{self, Room};

pub const MANIFEST: &str = "manifest.json";
const FORMAT: u32 = 1;

/// The audit of a proof. It has no times and nothing that depends on the computer but the versions and
/// hashes of the tools, so the same proof checked by the same tools gives the same bytes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub mantis_bundle: u32,
    /// The version of Mantis that made it.
    pub mantis: String,
    pub name: String,
    pub backend: String,
    pub notes: String,
    /// Axioms that the approved task allows beside those that the backend itself is built on.
    pub allowed_axioms: Vec<String>,
    /// `Pinned::hash`: what a person approved.
    pub task_hash: String,
    pub candidate_hash: String,
    /// Everything that was shown, by name.
    pub obligations: Vec<String>,
    /// Every axiom the proof uses.
    pub axioms: Vec<String>,
    /// Places where a proof is missing. Always empty: Mantis makes no bundle of anything else.
    pub unproved: Vec<String>,
    pub assumptions: Vec<String>,
    /// The trusted base, with versions and hashes.
    pub trusted: Vec<Trusted>,
    /// A command that checks the files in `evidence` without Mantis.
    pub recheck: Vec<String>,
    /// SHA-256 of every other file of the bundle.
    pub files: BTreeMap<String, String>,
}

fn names(p: &Proof) -> Vec<String> {
    p.obligations.iter().map(|o| o.name.clone()).collect()
}

/// What goes into the bundle beside the proof.
pub struct Extra<'a> {
    pub approval: Option<&'a Approval>,
    pub report: &'a Report,
    /// `verify::given`
    pub given: Option<&'a str>,
    /// The files of the transcript.
    pub transcript: Files,
}

fn put(files: &mut Files, folder: &str, from: &Files) {
    files.extend(from.iter().map(|(p, t)| (format!("{folder}/{p}"), t.clone())));
}

/// All files of a bundle for a proof that a backend has just given.
pub fn make(pinned: &Pinned, candidate: &Candidate, proof: &Proof, extra: Extra) -> Result<Files, String> {
    let mut files = Files::new();
    put(&mut files, "spec", &pinned.task.spec);
    put(&mut files, "candidate", &candidate.files);
    put(&mut files, "evidence", &proof.evidence);
    put(&mut files, "transcript", &extra.transcript);
    if let Some(a) = extra.approval {
        files.insert("approval.json".into(), serde_json::to_string_pretty(a).expect("plain data") + "\n");
    }
    files.insert("report.md".into(), extra.report.markdown());
    files.insert("report.html".into(), extra.report.html());
    files.insert("README.md".into(), readme(pinned, proof, extra.given));
    if let Some(p) = files.keys().find(|p| !mantis_core::safe_path(p)) {
        return Err(format!("the backend gave evidence with the name {p:?}, which cannot be written"));
    }
    let manifest = Manifest {
        mantis_bundle: FORMAT,
        mantis: env!("CARGO_PKG_VERSION").into(),
        name: pinned.task.name.clone(),
        backend: pinned.task.backend.clone(),
        notes: pinned.task.notes.clone(),
        allowed_axioms: pinned.axioms.clone(),
        task_hash: pinned.hash(),
        candidate_hash: hash_files(&candidate.files),
        obligations: names(proof),
        axioms: proof.axioms.clone(),
        unproved: vec![],
        assumptions: proof.assumptions.clone(),
        trusted: proof.trusted.clone(),
        recheck: proof.recheck.clone(),
        files: files.iter().map(|(p, t)| (p.clone(), sha256(t.as_bytes()))).collect(),
    };
    files.insert(MANIFEST.into(), serde_json::to_string_pretty(&manifest).expect("plain data") + "\n");
    Ok(files)
}

/// Whether nothing is at `to` that must stay.
pub fn may_write(to: &Path, replace: bool) -> Result<(), String> {
    if to.symlink_metadata().is_ok() {
        if !to.join(MANIFEST).is_file() {
            return Err(format!("{} is there already and is no bundle", to.display()));
        }
        if !replace {
            return Err(format!("{} is there already; --force replaces it", to.display()));
        }
    }
    Ok(())
}

/// Writes a bundle so that there is never half of one at `to`.
pub fn write(to: &Path, files: &Files, replace: bool) -> Result<(), String> {
    let say = |e: std::io::Error| format!("cannot write {}: {e}", to.display());
    may_write(to, replace)?;
    let folder = match to.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    std::fs::create_dir_all(folder).map_err(say)?;
    let new = tempfile::Builder::new().prefix(".bundle-").tempdir_in(folder).map_err(say)?;
    let inner = new.path().join("new");
    write_tree(&inner, files)?;
    if to.exists() {
        std::fs::rename(to, new.path().join("old")).map_err(say)?;
    }
    std::fs::rename(&inner, to).map_err(say)
}

/// The transcript of a run as files of a bundle.
pub fn transcript(run: &Path) -> Result<Files, String> {
    let all = read_tree(run, true)?;
    Ok(all.into_iter().filter(|(p, _)| p == EVENTS || p.starts_with("blobs/")).collect())
}

fn quoted(argv: &[String]) -> String {
    let word = |a: &String| {
        let bare = !a.is_empty() && a.chars().all(|c| c.is_ascii_alphanumeric() || "/._-=+:,@".contains(c));
        if bare { a.clone() } else { format!("'{}'", a.replace('\'', "'\\''")) }
    };
    argv.iter().map(word).collect::<Vec<_>>().join(" ")
}

fn readme(pinned: &Pinned, proof: &Proof, given: Option<&str>) -> String {
    let claim = match given {
        None => "the files in `candidate` meet the specification in `spec`".to_string(),
        Some(code) => format!(
            "the code in `spec/{code}` does what the rest of `spec` says. If the proof needs something beside it, that is in \
             `candidate`"
        ),
    };
    let own = if proof.recheck.is_empty() {
        "This backend gives no evidence that can be checked without Mantis.".to_string()
    } else {
        format!(
            "In the folder `evidence`:\n\n    {}\n\nThis trusts that Mantis has put the question to the checker correctly.",
            quoted(&proof.recheck)
        )
    };
    let list = |v: &[String]| v.iter().map(|a| format!("- {}\n", crate::util::line(a, 2000))).collect::<String>();
    format!(
        "# A proof to check\n\nThis folder claims that {claim}. Do not \
         believe it: check it.\n\n1. Read the files in `spec`. They are the claim, and no program can tell you whether they say \
         what you want.\n2. Run Mantis, your own copy, with the hash of the task that you have read or that you approved \
         earlier:\n\n       mantis recheck --task-hash {} .\n\n   It takes nothing from this folder but the specification and the \
         candidate, and has your own checker decide anew.\n\nThe claim leaves out:\n\n{}\n## Without Mantis\n\n{own}\n\n## What \
         is here\n\n- `manifest.json`: the audit: hashes, obligations, axioms, assumptions, the tools that were trusted\n- \
         `spec`, `candidate`: the claim and what it is about\n- `evidence`: what the checker was given\n- `report.md`, \
         `report.html`: for reading\n- `approval.json`: who approved the specification, and when\n- `transcript`: what the agents \
         were asked and answered, if it was included\n",
        pinned.hash(),
        list(&proof.assumptions),
    )
}

/// What a recheck has found.
#[derive(Debug, Serialize)]
pub struct Recheck {
    /// The bundle is what it says and its candidate is proved, here and now.
    pub proved: bool,
    /// The person has said which task they expect, and it is this one.
    pub expected: bool,
    pub task_hash: String,
    /// What is wrong. Not empty means that `proved` is false.
    pub problems: Vec<String>,
    /// What differs without being wrong, such as another version of a solver.
    pub notes: Vec<String>,
    #[serde(skip)]
    pub proof: Option<Proof>,
    #[serde(skip)]
    pub pinned: Pinned,
}

/// What the person who checks brings along.
#[derive(Default)]
pub struct Expect {
    pub task_hash: Option<String>,
    /// Their own copy of the specification.
    pub spec: Option<Files>,
    /// For one checker, if not the usual.
    pub memory_mb: Option<u64>,
}

/// Checks a bundle. The manifest is only compared with what is found, and never the reason for anything.
/// `Err`: it could not be checked.
pub fn recheck(from: &Path, backends: &[Arc<dyn Backend>], expect: &Expect, time: Duration) -> Result<Recheck, String> {
    // Links and odd names are refused here, before anything is looked at.
    let mut files = read_tree(from, false)?;
    let text = files.remove(MANIFEST).ok_or_else(|| format!("{} has no {MANIFEST}", from.display()))?;
    let m: Manifest = serde_json::from_str(&text).map_err(|e| format!("{MANIFEST}: {e}"))?;
    if m.mantis_bundle != FORMAT {
        return Err(format!("the bundle has format {}, and this Mantis knows {FORMAT}", m.mantis_bundle));
    }
    let mut problems = Vec::new();
    let mut notes = Vec::new();
    for (p, t) in &files {
        match m.files.get(p) {
            None => problems.push(format!("{p} is not in the manifest")),
            Some(h) if *h != sha256(t.as_bytes()) => problems.push(format!("{p} is not the file the manifest names")),
            Some(_) => {}
        }
    }
    problems.extend(m.files.keys().filter(|p| !files.contains_key(*p)).map(|p| format!("{p} is missing")));

    let below = |folder: &str| -> Files {
        let strip = |(p, t): (&String, &String)| Some((p.strip_prefix(folder)?.to_string(), t.clone()));
        files.iter().filter_map(strip).collect()
    };
    let task = Task { name: m.name.clone(), backend: m.backend.clone(), spec: below("spec/"), notes: m.notes.clone() };
    let pinned = Pinned { task, axioms: m.allowed_axioms.clone() };
    let candidate = Candidate { files: below("candidate/") };
    let task_hash = pinned.hash();
    if task_hash != m.task_hash {
        problems.push("the manifest names another task than the one in the bundle".into());
    }
    if hash_files(&candidate.files) != m.candidate_hash {
        problems.push("the manifest names another candidate than the one in the bundle".into());
    }
    let mut expected = false;
    if let Some(h) = &expect.task_hash {
        expected = h.eq_ignore_ascii_case(&task_hash);
        if !expected {
            problems.push(format!("the bundle is about the task {task_hash}, not about the one you expect"));
        }
    }
    if let Some(own) = &expect.spec {
        let same = *own == pinned.task.spec;
        if !same {
            let all = own.keys().chain(pinned.task.spec.keys());
            let mut other: Vec<&str> =
                all.filter(|p| own.get(*p) != pinned.task.spec.get(*p)).map(String::as_str).collect();
            other.sort_unstable();
            other.dedup();
            problems.push(format!("the specification is not yours; it differs in {}", other.join(", ")));
        }
        // Axioms are part of the claim, and a folder of files does not tell which ones somebody accepts.
        if same && !pinned.axioms.is_empty() && expect.task_hash.is_none() {
            problems.push(format!(
                "the task allows axioms beside your specification: {}. If you accept them, say so with --task-hash",
                pinned.axioms.join(", ")
            ));
        }
        expected = same && (expect.task_hash.is_none() || expected);
    }

    let backend = backends
        .iter()
        .find(|b| b.name() == m.backend)
        .ok_or_else(|| format!("the bundle needs the backend {:?}, which this Mantis does not have", m.backend))?;
    let room = Room { time, memory_mb: expect.memory_mb.unwrap_or_else(|| verify::usual_memory_mb(&m.backend)) };
    let mut proof = None;
    // A precondition that nothing meets is what somebody would hide in a bundle.
    let work = verify::folder().map_err(|f| f.0)?;
    let limits = Limits { time: room.time, memory_mb: room.memory_mb, work: work.path().into() };
    let verdict = match verify::guarded(backend.as_ref(), || backend.check_spec(&pinned.task, &limits)) {
        Err(f) => Err(f),
        Ok(Err(why)) => {
            problems.push(format!("the specification cannot be used: {why}"));
            return Ok(Recheck { proved: false, expected, task_hash, problems, notes, proof, pinned });
        }
        Ok(Ok(warnings)) => {
            notes.extend(warnings.into_iter().map(|w| format!("the specification: {w}")));
            verify::check(backend.as_ref(), &pinned, &candidate, room)
        }
    };
    let verdict = match verdict {
        Ok(v) => v,
        Err(f) if problems.is_empty() => return Err(f.0),
        Err(f) => {
            problems.push(format!("and the proof could not be checked: {}", f.0));
            return Ok(Recheck { proved: false, expected, task_hash, problems, notes, proof, pinned });
        }
    };
    match verdict {
        Verdict::Rejected { obligations, feedback } => {
            problems.push(format!(
                "the checker rejects the candidate. {}{}",
                if obligations.is_empty() {
                    String::new()
                } else {
                    crate::prompt::obligations(&obligations, &feedback)
                },
                feedback.trim()
            ));
        }
        Verdict::Forbidden { what } => problems.push(format!("the candidate tries what is forbidden: {what}")),
        Verdict::Proved(p) => {
            let other = |here: &[String], there: &[String]| -> Vec<String> {
                here.iter().filter(|x| !there.contains(x)).cloned().collect()
            };
            let silent = other(&p.axioms, &m.axioms);
            if !silent.is_empty() {
                problems.push(format!("the manifest keeps silent about axioms: {}", silent.join("; ")));
            }
            // Another version of a checker, or another system, may count and exclude other things. What holds
            // is what was found here, and that is what is shown.
            for (what, here, there) in [
                ("axioms", &p.axioms, &m.axioms),
                ("obligations", &names(&p), &m.obligations),
                ("assumptions", &p.assumptions, &m.assumptions),
            ] {
                let more = other(there, here);
                if !more.is_empty() {
                    notes.push(format!("the bundle names {what} that this check does not have: {}", more.join("; ")));
                }
                let less = other(here, there);
                if !less.is_empty() && what != "axioms" {
                    notes.push(format!("this check has {what} that the bundle does not name: {}", less.join("; ")));
                }
            }
            for t in &p.trusted {
                let was = m.trusted.iter().find(|x| x.what == t.what);
                if was != Some(t) {
                    let before = was.map_or("nothing".into(), line_of);
                    notes.push(format!("{}: checked here with {}, the bundle names {before}", t.what, line_of(t)));
                }
            }
            proof = Some(p);
        }
    }
    if !m.unproved.is_empty() {
        problems.push("the manifest itself names places without a proof".into());
    }
    Ok(Recheck { proved: problems.is_empty(), expected, task_hash, problems, notes, proof, pinned })
}

fn line_of(t: &Trusted) -> String {
    let hash = t.sha256.as_deref().and_then(|h| h.get(..12)).map_or(String::new(), |h| format!(" ({h})"));
    format!("{}{hash}", t.version)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commands_are_quoted() {
        assert_eq!(quoted(&["z3".into(), "a b".into(), "it's".into(), "$(x)".into()]), "z3 'a b' 'it'\\''s' '$(x)'");
    }
}
