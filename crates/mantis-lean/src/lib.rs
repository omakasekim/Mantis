//! Proofs in Lean 4.
//!
//! A specification is `Spec.lean`, which defines `structure Spec.Required`: a field for each function that is
//! asked for and for each claim about them. A candidate is `Solution.lean` with a definition or theorem
//! `Solution.x` for each field `x`. The specification is compiled first and on its own. What is compiled from the
//! candidate is written out as text and given, declaration by declaration, to the kernel of Lean in a fresh
//! process which has loaded nothing but the library; the claim itself is put together there. docs/lean.md has the
//! argument why a false claim does not pass, and what has to be trusted.

mod check;
mod fuzz;
mod messages;
mod options;
mod probe;
mod text;
mod toolchain;

use std::sync::OnceLock;

use mantis_core::{Backend, Candidate, Counterexample, Failure, Limits, Task, Trusted, Verdict};

pub use fuzz::Searched;
pub use options::{Options, STANDARD_AXIOMS};
pub use probe::{At, Goal, GoalState, Place, Tried};
pub use toolchain::HOW_TO_GET;

/// Lean is looked for when it is first needed.
#[derive(Default)]
pub struct LeanBackend {
    tools: OnceLock<Result<check::Tools, Failure>>,
}

impl LeanBackend {
    pub fn new() -> LeanBackend {
        LeanBackend::default()
    }

    fn tools(&self) -> Result<&check::Tools, Failure> {
        self.tools.get_or_init(check::Tools::new).as_ref().map_err(Clone::clone)
    }

    /// The goals in Solution.lean: at a line, or at its errors and holes.
    pub fn goal_state(
        &self,
        task: &Task,
        candidate: &Candidate,
        line: Option<u32>,
        limits: &Limits,
    ) -> Result<GoalState, Failure> {
        self.tools()?.goal_state(task, candidate, line, limits)
    }

    /// Tries a tactic in the place of a `sorry`. The inner error is for the agent.
    pub fn check_tactic(
        &self,
        task: &Task,
        candidate: &Candidate,
        at: &At,
        tactic: &str,
        limits: &Limits,
    ) -> Result<Result<Tried, String>, Failure> {
        self.tools()?.check_tactic(task, candidate, at, tactic, limits)
    }

    /// Like `fuzz`, but says for each claim how far it was tested.
    pub fn search(
        &self,
        task: &Task,
        candidate: &Candidate,
        runs: u64,
        seed: u64,
        limits: &Limits,
    ) -> Result<Vec<Searched>, Failure> {
        self.tools()?.search(task, candidate, runs, seed, limits)
    }
}

impl Backend for LeanBackend {
    fn name(&self) -> &'static str {
        "lean"
    }

    fn available(&self) -> Result<Vec<Trusted>, Failure> {
        self.tools()?.trusted()
    }

    fn check_spec(&self, task: &Task, limits: &Limits) -> Result<Result<Vec<String>, String>, Failure> {
        self.tools()?.vet(task, limits)
    }

    fn brief(&self, task: &Task) -> String {
        let mut s = include_str!("brief.md").to_string();
        if let Ok(o) = Options::of(task) {
            if !o.imports.is_empty() {
                s += &format!("\nYou may also import: {} and what is below.\n", o.imports.join(", "));
            }
            if !o.axioms.is_empty() {
                s += &format!("\nThese axioms are allowed too: {}.\n", o.axioms.join(", "));
            }
        }
        for (path, text) in &task.spec {
            s += &format!("\n`{path}`, which you cannot change:\n\n```lean\n{}\n```\n", text.trim_end());
        }
        s
    }

    fn spec_guide(&self) -> String {
        include_str!("guide.md").into()
    }

    fn check(&self, task: &Task, candidate: &Candidate, limits: &Limits) -> Result<Verdict, Failure> {
        self.tools()?.check(task, candidate, limits)
    }

    fn fuzz(
        &self,
        task: &Task,
        candidate: &Candidate,
        runs: u64,
        seed: u64,
        limits: &Limits,
    ) -> Result<Option<Counterexample>, Failure> {
        Ok(self.search(task, candidate, runs, seed, limits)?.into_iter().find_map(|s| s.fails))
    }
}
