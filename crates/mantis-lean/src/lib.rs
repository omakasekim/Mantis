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
mod twin;

use std::path::Path;
use std::sync::OnceLock;

use mantis_core::{Backend, Candidate, Counterexample, Failure, Limits, Task, Trusted, Verdict};

pub use check::{Asked, Known, Program, Setup};
pub use fuzz::Searched;
pub use options::{Options, STANDARD_AXIOMS};
pub use probe::{At, Goal, GoalState, Place, Tried};
pub use text::without_comments;
pub use toolchain::HOW_TO_GET;
pub use twin::{Mark, Twin};

/// Lean is looked for when it is first needed.
#[derive(Default)]
pub struct LeanBackend {
    setup: Setup,
    tools: OnceLock<Result<check::Tools, Failure>>,
}

impl LeanBackend {
    pub fn new() -> LeanBackend {
        LeanBackend::default()
    }

    pub fn with(setup: Setup) -> LeanBackend {
        LeanBackend { setup, ..LeanBackend::default() }
    }

    fn tools(&self) -> Result<&check::Tools, Failure> {
        self.tools.get_or_init(|| check::Tools::new(self.setup.clone())).as_ref().map_err(Clone::clone)
    }

    /// The folder of the Lean that is used.
    pub fn toolchain(&self) -> Result<&Path, Failure> {
        Ok(&self.tools()?.lean.root)
    }

    /// The goals in Solution.lean: at a line, or at its errors and holes.
    pub fn goal_state(
        &self,
        task: &Task,
        candidate: &Candidate,
        line: Option<u32>,
        limits: &Limits,
    ) -> Result<GoalState, Failure> {
        self.tools()?.goal_state(task, candidate, None, line, limits)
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
        self.tools()?.check_tactic(task, candidate, None, at, tactic, limits)
    }

    /// Checks claims about a translated program. The functions `Spec.Required` asks for are those of the program:
    /// `Solution.f` is `program.f`, and the candidate proves the claims.
    pub fn check_program(
        &self,
        task: &Task,
        candidate: &Candidate,
        program: &Program,
        limits: &Limits,
    ) -> Result<Verdict, Failure> {
        self.tools()?.check(task, candidate, Some(program), limits)
    }

    /// `goal_state` for claims about a translated program.
    pub fn program_goal_state(
        &self,
        task: &Task,
        candidate: &Candidate,
        program: &Program,
        line: Option<u32>,
        limits: &Limits,
    ) -> Result<GoalState, Failure> {
        self.tools()?.goal_state(task, candidate, Some(program), line, limits)
    }

    /// `check_tactic` for claims about a translated program.
    pub fn program_check_tactic(
        &self,
        task: &Task,
        candidate: &Candidate,
        program: &Program,
        at: &At,
        tactic: &str,
        limits: &Limits,
    ) -> Result<Result<Tried, String>, Failure> {
        self.tools()?.check_tactic(task, candidate, Some(program), at, tactic, limits)
    }

    /// What `Spec.Required` asks for: names, and whether each is a claim. The inner error is about the text.
    pub fn asked(&self, task: &Task, limits: &Limits) -> Result<Result<Vec<Asked>, String>, Failure> {
        Ok(self.tools()?.spec(task, limits)?.map(|s| s.fields.clone()))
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
        self.tools()?.check(task, candidate, None, limits)
    }

    fn fuzz(
        &self,
        task: &Task,
        candidate: &Candidate,
        runs: u64,
        seed: u64,
        limits: &Limits,
    ) -> Result<Option<Counterexample>, Failure> {
        let all = self.search(task, candidate, runs, seed, limits)?;
        if !all.iter().any(|s| s.fails.is_some() || s.held > 0) {
            let what = match all.iter().filter(|s| s.tested).map(|s| &*s.claim).collect::<Vec<_>>() {
                t if t.is_empty() => "these claims cannot be run, so nothing was tried".to_string(),
                t => format!("no input was found that meets the preconditions of {}", t.join(", ")),
            };
            return Err(Failure(format!("{what}. `check` says what is wrong with the candidate, if something is.")));
        }
        Ok(all.into_iter().find_map(|s| s.fails))
    }
}
