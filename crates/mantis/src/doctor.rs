//! `mantis doctor`: what is here, what is missing, and how to get it.

use std::sync::Arc;

use mantis_core::Backend;
use serde::Serialize;

use crate::guard;
use crate::project::{CONFIG, Project, home};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum State {
    Ok,
    /// Missing, but not needed for this project.
    Optional,
    Missing,
}

#[derive(Debug, Serialize)]
pub struct Finding {
    pub state: State,
    pub what: String,
    pub detail: String,
}

/// Looks at everything. With a project, what that project needs has to be there; without one, at least one
/// backend.
pub fn look(backends: &[Arc<dyn Backend>], project: Option<&Result<Project, String>>) -> Vec<Finding> {
    let mut out = Vec::new();
    let mut add = |state, what: &str, detail: String| out.push(Finding { state, what: what.into(), detail });
    let opened = project.and_then(|p| p.as_ref().ok());
    let needed = opened.map(|p| p.config.task.backend.as_str());
    // Side by side: some have a library of a gigabyte to hash.
    let found: Vec<_> = std::thread::scope(|s| {
        let asked: Vec<_> = backends.iter().map(|b| (b.name(), s.spawn(|| b.available()))).collect();
        let gone = |_| Err(mantis_core::Failure("the look at it ended in the middle".into()));
        asked.into_iter().map(|(n, t)| (n, t.join().unwrap_or_else(gone))).collect()
    });
    let any = found.iter().any(|f| f.1.is_ok());
    for (name, a) in &found {
        match a {
            Ok(t) => {
                add(State::Ok, &format!("backend {name}"), short(t));
            }
            Err(f) => {
                let must = needed.map_or(!any, |n| n == *name);
                add(if must { State::Missing } else { State::Optional }, &format!("backend {name}"), f.0.clone());
            }
        }
    }
    if let Some(n) = needed.filter(|n| !backends.iter().any(|b| b.name() == *n)) {
        let names: Vec<&str> = backends.iter().map(|b| b.name()).collect();
        add(
            State::Missing,
            &format!("backend {n}"),
            format!("there is no such backend; there are {}", names.join(", ")),
        );
    }
    match guard::kind() {
        Ok(k) => add(State::Ok, "protection", format!("agents cannot write to the project ({k})")),
        Err(why) => add(
            State::Optional,
            "protection",
            format!(
                "{why}: agents can write to the project. A run notices a changed specification, but install it to rule that \
                 out"
            ),
        ),
    }
    match project {
        None => {}
        Some(Err(e)) => add(State::Missing, "project", e.clone()),
        Some(Ok(p)) => {
            match p.approved_task() {
                Ok(t) => add(State::Ok, "specification", format!("approved, {}", &t.hash()[..16])),
                Err(e) => add(State::Missing, "specification", e),
            }
            if p.config.agent.is_empty() {
                add(State::Optional, "agents", format!("{CONFIG} names no [[agent]]; `mantis prove` needs one"));
            }
            for a in &p.config.agent {
                let what = format!("agent {}", a.name);
                if guard::on_path(&a.command[0]) {
                    add(State::Ok, &what, format!("{} is there", a.command[0]));
                } else {
                    add(State::Missing, &what, format!("the program {} is not there", a.command[0]));
                }
            }
        }
    }
    let store = match opened {
        Some(p) => p.lemma_store(),
        None => home().map(|h| h.join("lemmas.db")),
    };
    match store {
        None => add(State::Ok, "lemmas", "switched off".into()),
        Some(p) if !p.exists() => add(State::Ok, "lemmas", "none yet; the first proof adds its lemmas".into()),
        Some(p) => match mantis_lemmas::Store::open(&p).and_then(|s| s.len()) {
            Ok(n) => add(State::Ok, "lemmas", format!("{n} in {}", p.display())),
            Err(e) => add(State::Missing, "lemmas", format!("{}: {e}", p.display())),
        },
    }
    out
}

/// One line for each version; the complete list is in every result.
fn short(all: &[mantis_core::Trusted]) -> String {
    let mut by: Vec<(&str, &str, usize)> = Vec::new();
    for t in all {
        match by.iter_mut().find(|b| b.1 == t.version) {
            Some(b) => b.2 += 1,
            None => by.push((&t.what, &t.version, 0)),
        }
    }
    let one = |(what, version, more): (&str, &str, usize)| {
        let more = if more == 0 { String::new() } else { format!(" and {more} of its files") };
        crate::util::line(&format!("{what}{more} [{version}]"), 400)
    };
    by.into_iter().map(one).collect::<Vec<_>>().join("\n")
}
