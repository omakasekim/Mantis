//! Runs the implementation of a candidate to find an input on which a claim is false.

use mantis_core::{Candidate, Counterexample, Failure, Limits, Task};
use serde::Deserialize;

use crate::check::{Stop, Tools, write};
use crate::messages;
use crate::text::Modules;

#[derive(Deserialize)]
struct Line {
    name: String,
    tested: bool,
    #[serde(default)]
    held: u64,
    #[serde(default)]
    skipped: u64,
    #[serde(default)]
    fails: Option<Vec<(String, String)>>,
}

/// What a search came to for one claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Searched {
    pub claim: String,
    /// Whether the claim can be run at all: it says something decidable about values that can be made up.
    pub tested: bool,
    pub held: u64,
    /// Inputs that a precondition leaves out.
    pub skipped: u64,
    pub fails: Option<Counterexample>,
}

impl Tools {
    pub fn search(
        &self,
        task: &Task,
        candidate: &Candidate,
        runs: u64,
        seed: u64,
        limits: &Limits,
    ) -> Result<Vec<Searched>, Failure> {
        self.need_fuzz()?;
        let spec = self.spec(task, limits)?.map_err(|e| Failure(format!("the specification is not usable: {e}")))?;
        let (files, modules) = match self.prepare(&spec, candidate) {
            Ok(x) => x,
            Err(Stop::Broken(f)) => return Err(f),
            // What may not even be looked at is not run.
            Err(Stop::No(_)) => return Ok(Vec::new()),
        };
        let folder = tempfile::Builder::new()
            .prefix("search-")
            .tempdir_in(&limits.work)
            .map_err(|e| Failure(format!("{}: {e}", limits.work.display())))?;
        let (source, compiled) = (folder.path().join("from"), folder.path().join("to"));
        std::fs::create_dir_all(&compiled).map_err(|e| Failure(e.to_string()))?;
        for (path, content) in &files {
            write(&source.join(path), content)?;
        }
        let mut before = Modules { order: modules.order, outside: modules.outside };
        before.order.retain(|(m, _)| m != "Solution");
        if self.compile(&source, &compiled, &spec.see(), &before, limits)?.is_err() {
            return Ok(Vec::new());
        }
        let path = source.join("Solution.lean");
        let path = path.to_str().ok_or_else(|| Failure("the work folder has a name that is not text".into()))?;
        let (runs, seed) = (runs.clamp(1, 1_000_000).to_string(), (seed % (1 << 31)).to_string());
        let mut job = self.program(
            "FuzzMain.lean",
            &super::check::see(&compiled, &spec),
            &["search", path, &runs, &seed],
            limits,
        );
        job.read.push(source.clone());
        job.output_bytes = 16 << 20;
        let done = self.start(&job)?;
        let text = String::from_utf8_lossy(&done.stdout).into_owned();
        // A run that was cut off still counts as far as it came.
        let lines: Vec<Line> = text.lines().filter_map(|l| serde_json::from_str(l).ok()).collect();
        if lines.is_empty() && !done.ok() && done.stopped(&job).is_none() {
            let why = messages::cut(&String::from_utf8_lossy(&done.stderr), 800);
            return Err(Failure(format!("the search for a counterexample did not run: {why}")));
        }
        Ok(lines
            .into_iter()
            .filter(|l| spec.fields.iter().any(|f| f.name == l.name))
            .map(|l| Searched {
                fails: l.fails.map(|values| Counterexample {
                    values,
                    confirmed: true,
                    explanation: format!(
                        "`{}` is false for these values: the definitions of the candidate were run on them.",
                        l.name
                    ),
                }),
                claim: l.name,
                tested: l.tested,
                held: l.held,
                skipped: l.skipped,
            })
            .collect())
    }

    /// Warnings about a specification that asks for less than it seems to.
    pub fn vet(&self, task: &Task, limits: &Limits) -> Result<Result<Vec<String>, String>, Failure> {
        self.need_fuzz()?;
        let spec = match self.spec(task, limits)? {
            Ok(s) => s,
            Err(e) => return Ok(Err(e)),
        };
        let mut warnings: Vec<String> = spec
            .messages
            .iter()
            .filter(|m| m.severity == "warning")
            .take(10)
            .map(|m| format!("{}:{}: {}", m.path, m.line, messages::cut(&m.text, 300)))
            .collect();
        let job = self.program("FuzzMain.lean", &spec.see(), &["vet"], limits);
        let done = self.start(&job)?;
        let text = String::from_utf8_lossy(&done.stdout).into_owned();
        match text.lines().last().and_then(|l| serde_json::from_str::<Vec<String>>(l).ok()) {
            Some(w) => warnings.extend(w),
            None => warnings.push(format!(
                "whether its claims say anything was not looked at: {}",
                done.stopped(&job).unwrap_or_else(|| "the program for it did not run".into())
            )),
        }
        if !spec.options.axioms.is_empty() {
            warnings.push(format!("lean.json allows more axioms than Lean has: {}", spec.options.axioms.join(", ")));
        }
        Ok(Ok(warnings))
    }
}
