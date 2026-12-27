//! `lean.json`, the part of a specification that says what a candidate may build on.

use mantis_core::Task;
use serde::{Deserialize, Serialize};

pub const FILE: &str = "lean.json";
pub const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct Options {
    /// Axioms beside the three that Lean itself is built on.
    pub axioms: Vec<String>,
    /// Whether a definition may be one that cannot be run, made with the axiom of choice for example.
    pub noncomputable: bool,
    /// Modules that may be imported beside `Init` and `Std`, with everything below them. They have to be compiled
    /// for the same toolchain and stand in a folder of `MANTIS_LEAN_PATH`.
    pub imports: Vec<String>,
}

impl Options {
    pub fn of(task: &Task) -> Result<Options, String> {
        let Some(text) = task.spec.get(FILE) else { return Ok(Options::default()) };
        let o: Options = serde_json::from_str(text).map_err(|e| format!("{FILE}: {e}"))?;
        // serde would also take a list with the values in order.
        if !text.trim_start().starts_with('{') {
            return Err(format!("{FILE}: this is not a JSON object"));
        }
        let name = |s: &String| {
            !s.is_empty()
                && s.chars().all(|c| c.is_alphanumeric() || "_.'".contains(c))
                && !s.split('.').any(str::is_empty)
        };
        if let Some(bad) = o.axioms.iter().chain(&o.imports).find(|s| !name(s)) {
            return Err(format!("{FILE}: `{bad}` is not a name"));
        }
        Ok(o)
    }

    pub fn may_import(&self, module: &str) -> bool {
        let below = |root: &str| module == root || module.strip_prefix(root).is_some_and(|r| r.starts_with('.'));
        below("Init") || below("Std") || self.imports.iter().any(|r| below(r))
    }

    pub fn all_axioms(&self) -> Vec<String> {
        let mut all: Vec<String> = STANDARD_AXIOMS.iter().map(|s| s.to_string()).collect();
        for a in &self.axioms {
            if !all.contains(a) {
                all.push(a.clone());
            }
        }
        all
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_may_be_imported() {
        let o = Options { imports: vec!["Mathlib".into()], ..Options::default() };
        for good in ["Init", "Std.Data.HashMap", "Mathlib", "Mathlib.Data.Nat.Basic"] {
            assert!(o.may_import(good), "{good}");
        }
        for bad in ["Lean", "Lean.Elab", "Stdx", "MathlibX", "Lake"] {
            assert!(!o.may_import(bad), "{bad}");
        }
    }

    #[test]
    fn a_file_that_is_wrong_is_refused() {
        let of = |t: &str| {
            Options::of(&Task {
                name: String::new(),
                backend: "lean".into(),
                spec: [(FILE.to_string(), t.to_string())].into(),
                notes: String::new(),
            })
        };
        assert!(of("{}").is_ok());
        for bad in ["", "[]", r#"{"axiom":[]}"#, r#"{"axioms":["a b"]}"#, r#"{"imports":["A..B"]}"#] {
            assert!(of(bad).is_err(), "{bad}");
        }
    }
}
