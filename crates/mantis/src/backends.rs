//! The backends of the release, and their looks into a proof.

use std::sync::Arc;

use mantis_core::{Candidate, Failure, Limits, Task};
use mantis_lean::{At, LeanBackend};
use mantis_verus::VerusBackend;
use serde_json::Value;

use crate::cli::{Goals, Spot, Tools};

pub fn all() -> Tools {
    // One for the whole process: it prepares its helpers once.
    let lean = Arc::new(LeanBackend::new());
    Tools { backends: vec![Arc::new(mantis_evm::Evm), lean.clone(), Arc::new(VerusBackend::new())], goals: vec![lean] }
}

impl Goals for LeanBackend {
    fn backends(&self) -> &'static [&'static str] {
        &["lean"]
    }

    fn goal_state(&self, task: &Task, c: &Candidate, line: Option<u32>, limits: &Limits) -> Result<Value, Failure> {
        let s = LeanBackend::goal_state(self, task, c, line, limits)?;
        Ok(serde_json::json!({"text": s.to_string(), "places": s.places, "note": s.note}))
    }

    fn check_tactic(
        &self,
        task: &Task,
        c: &Candidate,
        at: Spot,
        tactic: &str,
        limits: &Limits,
    ) -> Result<Result<Value, String>, Failure> {
        let at = match at {
            Spot::Line(l) => At::Line(l),
            Spot::Hole(h) => At::Hole(h as usize - 1),
        };
        let tried = LeanBackend::check_tactic(self, task, c, &at, tactic, limits)?;
        Ok(tried.map(|t| serde_json::to_value(t).expect("plain data")))
    }
}
