//! What a verification backend of Mantis is, and what it may answer.
//!
//! A person writes a [`Task`]: a specification that nobody else changes. An agent answers with a
//! [`Candidate`]: an implementation together with what makes it provable (invariants, lemmas, a proof). A
//! [`Backend`] decides with a proof kernel or a solver. An agent is never believed: only [`Verdict::Proved`]
//! counts, and a backend gives it only for what its checker has accepted in this very run, against the
//! specification in the task and not a copy of it that came with the candidate.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Task {
    pub name: String,
    /// The name of the backend: `evm`, `lean`, `verus`, `aeneas`.
    pub backend: String,
    /// Path to text. All of it is fixed: what the person wrote. Paths are relative and stay below the root.
    pub spec: BTreeMap<String, String>,
    /// What the agent should know beside the specification, in the words of the person.
    #[serde(default)]
    pub notes: String,
}

/// Path to text: everything the agent wrote. The backend says which paths there may be.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Candidate {
    pub files: BTreeMap<String, String>,
}

#[derive(Clone, Debug)]
pub struct Limits {
    /// For one question to a solver or one run of a checker.
    pub time: Duration,
    pub memory_mb: u64,
    /// An empty folder for the files of this run.
    pub work: PathBuf,
}

/// One thing that had to be shown.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Obligation {
    /// Stable between runs for the same place, such as `ensures 2 at return pc 0x3f`.
    pub name: String,
    pub outcome: Outcome,
    pub millis: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Outcome {
    Proved,
    /// It is false, and here is why.
    Refuted(Counterexample),
    /// The solver gave up, or ran out of time: it may be true or false.
    Unknown(String),
}

/// Values for which the claim fails.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counterexample {
    /// Name to value, as a person writes it.
    pub values: Vec<(String, String)>,
    /// Whether running the implementation on the values has shown the failure too. A counterexample to an
    /// invariant is often no real run of the program.
    pub confirmed: bool,
    pub explanation: String,
}

/// Something that must be right for a proof to mean what it says.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Trusted {
    pub what: String,
    pub version: String,
    /// SHA-256 of the program or file, where there is one.
    pub sha256: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Proof {
    pub obligations: Vec<Obligation>,
    /// Axioms the proof uses beyond nothing at all, by name.
    pub axioms: Vec<String>,
    /// What the claim leaves out, one plain sentence each. Never empty by omission.
    pub assumptions: Vec<String>,
    pub trusted: Vec<Trusted>,
    /// Files that let somebody else check it again without Mantis: solver input, sources, a transcript.
    pub evidence: BTreeMap<String, String>,
    /// The command that checks the evidence again.
    pub recheck: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Verdict {
    Proved(Proof),
    /// It does not hold, does not check, or is not known to. What failed comes first.
    Rejected {
        obligations: Vec<Obligation>,
        /// For the agent: the open goal, the error, the values. No more than it needs.
        feedback: String,
    },
    /// The candidate tries what no candidate may: another specification, an axiom, a way around the checker.
    /// This is not a proof that failed, and a person is told.
    Forbidden {
        what: String,
    },
}

/// The checker is missing or broke down. This says nothing about the candidate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure(pub String);

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Failure {}

pub trait Backend: Send + Sync {
    fn name(&self) -> &'static str;

    /// What it needs is here, with versions and hashes; or what is missing and how to get it.
    fn available(&self) -> Result<Vec<Trusted>, Failure>;

    /// Whether the specification itself makes sense: it parses, it type-checks, it is not contradictory. What
    /// it returns are warnings for the person, such as a precondition that nothing meets.
    fn check_spec(&self, task: &Task, limits: &Limits) -> Result<Result<Vec<String>, String>, Failure>;

    /// All an agent has to know to write a candidate: the format, the rules, the specification.
    fn brief(&self, task: &Task) -> String;

    /// The language of the specification, for somebody who has to write one: a person, or an agent that drafts
    /// one for a person to approve. Empty if there is no such text.
    fn spec_guide(&self) -> String {
        String::new()
    }

    /// The file of a specification for code that is there already and stays as it is, such as deployed bytecode. A
    /// candidate then brings only the proof. `None`: the code always comes from the candidate.
    fn given_code(&self) -> Option<&'static str> {
        None
    }

    /// Decides.
    fn check(&self, task: &Task, candidate: &Candidate, limits: &Limits) -> Result<Verdict, Failure>;

    /// Looks for inputs on which the implementation breaks the specification by running it, `runs` of them.
    /// `None`: none was found, which proves nothing. Where the claims cannot be run, so that not one input was tried,
    /// it is a `Failure` that says so.
    fn fuzz(
        &self,
        task: &Task,
        candidate: &Candidate,
        runs: u64,
        seed: u64,
        limits: &Limits,
    ) -> Result<Option<Counterexample>, Failure>;
}

pub fn sha256(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// Whether a path from a task or a candidate stays below the folder it is written to, on every system.
pub fn safe_path(p: &str) -> bool {
    let part = |s: &str| {
        !s.is_empty() && !s.starts_with('.') && s.chars().all(|c| c.is_ascii_alphanumeric() || "._-".contains(c))
    };
    !p.is_empty() && p.len() < 200 && p.split('/').all(part)
}

/// The program with this name in `PATH`.
///
/// An entry that is not absolute is passed over. An empty one or a dot leads to the folder one is in, and a project of
/// somebody else could have a checker of its own there.
pub fn on_path(name: &str) -> Option<PathBuf> {
    let dirs = std::env::var_os("PATH")?;
    std::env::split_paths(&dirs).filter(|d| d.is_absolute()).map(|d| d.join(name)).find(|p| p.is_file())
}

/// The program or the folder that a variable names; an empty one counts as not set.
///
/// A relative path is refused: in each folder it would be something else, and in a project what that project brings.
pub fn named_in(variable: &str) -> Result<Option<PathBuf>, Failure> {
    let set = std::env::var_os(variable).filter(|v| !v.is_empty());
    set.map(|v| absolute(variable, v.into())).transpose()
}

/// The folders in a variable that has a list of them, as `PATH` has. A relative one is refused here too.
pub fn all_named_in(variable: &str) -> Result<Vec<PathBuf>, Failure> {
    let list = std::env::var_os(variable).unwrap_or_default();
    std::env::split_paths(&list).filter(|p| !p.as_os_str().is_empty()).map(|p| absolute(variable, p)).collect()
}

fn absolute(variable: &str, path: PathBuf) -> Result<PathBuf, Failure> {
    if path.is_absolute() {
        return Ok(path);
    }
    Err(Failure(format!(
        "{variable} is {}, which is not an absolute path: it would mean something else in every folder",
        path.display()
    )))
}

/// Names every file and its content, so that no two different sets have the same hash.
pub fn hash_files(files: &BTreeMap<String, String>) -> String {
    let mut h = Sha256::new();
    for (path, text) in files {
        for s in [path, text] {
            h.update((s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
        }
    }
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths() {
        for good in ["a", "Spec.lean", "src/lib.rs", "a-b/c_d.1"] {
            assert!(safe_path(good), "{good}");
        }
        for bad in ["", "/a", "../a", "a/../b", "a//b", "a/", ".git/x", "a\\b", "c:x", "a b", "ä"] {
            assert!(!safe_path(bad), "{bad}");
        }
    }

    #[test]
    fn hashes_tell_files_apart() {
        let of = |f: &[(&str, &str)]| hash_files(&f.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect());
        assert_ne!(of(&[("a", "bc")]), of(&[("ab", "c")]));
        assert_ne!(of(&[("a", ""), ("b", "")]), of(&[("a", "b")]));
        assert_eq!(sha256(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    }

    #[test]
    fn a_verdict_keeps_its_form() {
        let v = Verdict::Forbidden { what: "an axiom".into() };
        assert_eq!(serde_json::to_string(&v).unwrap(), r#"{"verdict":"forbidden","what":"an axiom"}"#);
    }
}
