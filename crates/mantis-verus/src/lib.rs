//! Proofs about Rust with Verus.
//!
//! A specification is `spec.rs`, which defines `pub trait Required`: a function for each thing that is asked for,
//! with `requires` and `ensures`. A candidate is `solution.rs`, which implements that trait for a type
//! `Solution`. Verus proves for each function of an implementation what the trait says about it, and an
//! implementation can neither ask for more nor promise less. So the specification is never compared as text: it
//! is a module of its own, in a crate whose root is written here. docs/verus.md has the argument and what has to
//! be trusted.

mod check;
mod text;
mod tools;

use std::sync::OnceLock;

use mantis_core::{Backend, Candidate, Counterexample, Failure, Limits, Task, Trusted, Verdict};

pub use tools::{HOW_TO_GET, TESTED};

/// Verus is looked for when it is first needed.
#[derive(Default)]
pub struct VerusBackend {
    tools: OnceLock<Result<tools::Verus, Failure>>,
}

impl VerusBackend {
    pub fn new() -> VerusBackend {
        VerusBackend::default()
    }

    fn tools(&self) -> Result<&tools::Verus, Failure> {
        self.tools.get_or_init(tools::find).as_ref().map_err(Clone::clone)
    }
}

impl Backend for VerusBackend {
    fn name(&self) -> &'static str {
        "verus"
    }

    fn available(&self) -> Result<Vec<Trusted>, Failure> {
        Ok(self.tools()?.trusted.clone())
    }

    fn check_spec(&self, task: &Task, limits: &Limits) -> Result<Result<Vec<String>, String>, Failure> {
        check::check_spec(self.tools()?, task, limits)
    }

    fn brief(&self, task: &Task) -> String {
        let mut s = include_str!("brief.md").to_string();
        for (path, text) in &task.spec {
            s += &format!("\n`{path}`, which you cannot change:\n\n```rust\n{}\n```\n", text.trim_end());
        }
        s
    }

    fn spec_guide(&self) -> String {
        include_str!("guide.md").into()
    }

    fn check(&self, task: &Task, candidate: &Candidate, limits: &Limits) -> Result<Verdict, Failure> {
        check::check(self.tools()?, task, candidate, limits, true)
    }

    fn fuzz(
        &self,
        _task: &Task,
        _candidate: &Candidate,
        _runs: u64,
        _seed: u64,
        _limits: &Limits,
    ) -> Result<Option<Counterexample>, Failure> {
        Err(Failure("these claims cannot be run, so nothing was tried: a specification of Verus talks about mathematical values, which have no program".into()))
    }
}
