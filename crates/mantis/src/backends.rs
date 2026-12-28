//! The backends of the release, and their looks into a proof.

use std::sync::Arc;

use mantis_aeneas::AeneasBackend;
use mantis_core::{Candidate, Failure, Limits, Task};
use mantis_lean::{At, GoalState, LeanBackend, Tried};
use mantis_verus::VerusBackend;
use serde_json::Value;

use crate::cli::{Goals, Spot, Tools, user};

pub fn all() -> Tools {
    // One of each for the whole process: they prepare their helpers once.
    let lean = Arc::new(LeanBackend::new());
    let aeneas = Arc::new(AeneasBackend::new());
    Tools {
        backends: vec![Arc::new(mantis_evm::Evm), Arc::new(VerusBackend::new()), lean.clone(), aeneas.clone()],
        goals: vec![lean, aeneas],
        user: user(),
    }
}

fn goals_as_json(s: GoalState) -> Value {
    serde_json::json!({"text": s.to_string(), "places": s.places, "note": s.note})
}

fn at(spot: Spot) -> At {
    match spot {
        Spot::Line(l) => At::Line(l),
        Spot::Hole(h) => At::Hole((h as usize).saturating_sub(1)),
    }
}

fn tried_as_json(t: Result<Tried, String>) -> Result<Value, String> {
    t.map(|t| serde_json::to_value(t).expect("plain data"))
}

impl Goals for LeanBackend {
    fn backends(&self) -> &'static [&'static str] {
        &["lean"]
    }

    fn goal_state(&self, task: &Task, c: &Candidate, line: Option<u32>, limits: &Limits) -> Result<Value, Failure> {
        LeanBackend::goal_state(self, task, c, line, limits).map(goals_as_json)
    }

    fn check_tactic(
        &self,
        task: &Task,
        c: &Candidate,
        spot: Spot,
        tactic: &str,
        limits: &Limits,
    ) -> Result<Result<Value, String>, Failure> {
        LeanBackend::check_tactic(self, task, c, &at(spot), tactic, limits).map(tried_as_json)
    }
}

impl Goals for AeneasBackend {
    fn backends(&self) -> &'static [&'static str] {
        &["aeneas"]
    }

    fn goal_state(&self, task: &Task, c: &Candidate, line: Option<u32>, limits: &Limits) -> Result<Value, Failure> {
        AeneasBackend::goal_state(self, task, c, line, limits).map(goals_as_json)
    }

    fn check_tactic(
        &self,
        task: &Task,
        c: &Candidate,
        spot: Spot,
        tactic: &str,
        limits: &Limits,
    ) -> Result<Result<Value, String>, Failure> {
        AeneasBackend::check_tactic(self, task, c, &at(spot), tactic, limits).map(tried_as_json)
    }
}
