//! Shows an agent the goal it is at, and what a tactic makes of it. Nothing here counts as a proof.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use mantis_core::{Candidate, Failure, Limits, Task};
use serde::{Deserialize, Serialize};

use crate::check::{Program, Spec, Stop, Tools, write};
use crate::messages::{self, Message};
use crate::text::{self, Modules};

/// What somebody has to know to prove a goal.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Goal {
    /// The case, if it has a name.
    pub name: String,
    /// The hypotheses that have to do with the target, as `name : type`.
    pub hyps: Vec<String>,
    /// The names of the others.
    pub omitted: Vec<String>,
    pub target: String,
    /// The definitions of the specification and the candidate that the goal speaks of.
    pub uses: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Place {
    #[serde(default)]
    pub file: String,
    pub line: u32,
    pub column: u32,
    /// `error`, `tactic` or `term` for a `sorry`, `state`, or `after` for what a tactic leaves.
    pub kind: String,
    #[serde(default)]
    pub message: String,
    pub goals: Vec<Goal>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct GoalState {
    pub places: Vec<Place>,
    /// What there is to say when there is no goal to show.
    pub note: String,
}

impl std::fmt::Display for Goal {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        if !self.name.is_empty() {
            writeln!(f, "case {}", self.name)?;
        }
        for h in &self.hyps {
            writeln!(f, "{h}")?;
        }
        writeln!(f, "⊢ {}", self.target)?;
        if !self.omitted.is_empty() {
            writeln!(f, "(also there, without a link to the target: {})", self.omitted.join(", "))?;
        }
        if !self.uses.is_empty() {
            writeln!(f, "where")?;
            for u in &self.uses {
                for l in u.lines() {
                    writeln!(f, "  {l}")?;
                }
            }
        }
        Ok(())
    }
}

impl std::fmt::Display for GoalState {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        if !self.note.is_empty() {
            writeln!(f, "{}", self.note)?;
        }
        for p in &self.places {
            let what = match &*p.kind {
                "error" => "error",
                "tactic" | "term" => "open: `sorry`",
                "after" => "after the tactic",
                _ => "goal",
            };
            writeln!(f, "{}:{}:{}: {what}", p.file, p.line, p.column)?;
            if !p.message.is_empty() {
                // The goals follow below, and shorter.
                let text = if p.goals.is_empty() { &p.message } else { before_goals(&p.message) };
                writeln!(f, "{}", messages::cut(text, 1200))?;
            }
            for g in &p.goals {
                writeln!(f, "{g}")?;
            }
        }
        Ok(())
    }
}

/// A message up to where Lean prints the first goal: hypotheses and all.
fn before_goals(m: &str) -> &str {
    let Some(turnstile) = m.find('⊢') else { return m };
    let head = &m[..turnstile];
    let cut = head.find("\ncase ").or_else(|| {
        // The hypotheses are the lines above the turnstile that have the form `a b : t`.
        let mut at = head.len();
        for l in head.lines().rev() {
            let names = l.split(" : ").next().unwrap_or_default();
            if !l.is_empty() && (l.starts_with(' ') || (l.contains(" : ") && !names.contains([',', '`', '(']))) {
                at = at.saturating_sub(l.len() + 1);
            } else {
                break;
            }
        }
        Some(at)
    });
    head.get(..cut.unwrap_or(head.len())).unwrap_or(head).trim_end()
}

/// Where a tactic is to be tried.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum At {
    /// In place of the n-th `sorry` of Solution.lean, counted from 0.
    Hole(usize),
    /// In place of the first `sorry` in this line of Solution.lean.
    Line(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Tried {
    /// No error, and no goal left at this place. This is not a proof of the claim: only `check` is.
    pub closed: bool,
    pub errors: Vec<Place>,
    /// What is left to do.
    pub goals: Vec<Goal>,
}

impl Tools {
    fn probe(
        &self,
        spec: &Spec,
        source: &Path,
        compiled: &Path,
        file: &str,
        args: &[&str],
        limits: &Limits,
    ) -> Result<Vec<Place>, Failure> {
        self.need_probe()?;
        let path = source.join(file);
        let path = path.to_str().ok_or_else(|| Failure("the work folder has a name that is not text".into()))?;
        let module = text::module_of(file).unwrap_or_else(|| "Solution".into());
        let mut all = vec![path, &*module];
        all.extend(args);
        let mut job = self.program("ProbeMain.lean", &super::check::see(compiled, spec), &all, limits);
        job.read.push(source.to_path_buf());
        let done = self.start(&job)?;
        if !done.ok() {
            let why = done.stopped(&job).unwrap_or_else(|| messages::cut(&String::from_utf8_lossy(&done.stderr), 800));
            return Err(Failure(format!("the goals cannot be shown: {why}")));
        }
        // The code of the candidate may print too; the answer is the last line.
        let text = String::from_utf8_lossy(&done.stdout).into_owned();
        let last = text.lines().last().unwrap_or_default();
        let mut places: Vec<Place> =
            serde_json::from_str(last).map_err(|e| Failure(format!("the goals cannot be read: {e}")))?;
        for p in &mut places {
            p.file = file.into();
        }
        Ok(places)
    }

    /// The goal at the first error, when the messages do not show it in short.
    pub fn goal_of_failure(
        &self,
        spec: &Spec,
        source: &Path,
        compiled: &Path,
        all: &[Message],
        limits: &Limits,
    ) -> Option<String> {
        let file = &all.iter().find(|m| m.is_error())?.path;
        let places = self.probe(spec, source, compiled, file, &["errors"], limits).ok()?;
        let p = places.into_iter().find(|p| p.goals.iter().any(|g| !g.omitted.is_empty() || !g.uses.is_empty()))?;
        let mut s = format!("\nThe goal at {}:{}:{}, only with what has to do with it:\n", p.file, p.line, p.column);
        for g in p.goals.iter().take(2) {
            let _ = writeln!(s, "{g}");
        }
        Some(messages::cut(&s, 5000) + "\n")
    }

    pub fn goals_at_holes(
        &self,
        spec: &Spec,
        source: &Path,
        compiled: &Path,
        files: &BTreeMap<String, String>,
        limits: &Limits,
    ) -> String {
        for (file, _) in files.iter().filter(|(_, t)| text::has_word(t, "sorry") || text::has_word(t, "admit")) {
            if let Ok(places) = self.probe(spec, source, compiled, file, &["holes"], limits) {
                let more = places.len().saturating_sub(4);
                let s = GoalState { places: places.into_iter().take(4).collect(), note: String::new() };
                let mut s = messages::cut(&s.to_string(), 8000) + "\n";
                if more > 0 {
                    let _ = writeln!(s, "{more} more places are open.");
                }
                return s;
            }
        }
        String::new()
    }

    fn after_program(
        &self,
        spec: &Spec,
        program: Option<&Program>,
        limits: &Limits,
    ) -> Result<Result<Spec, String>, Failure> {
        match program.map(|p| self.with_program(spec, p, limits)) {
            None => Ok(Ok(spec.clone())),
            Some(Ok(s)) => Ok(Ok(s)),
            Some(Err(Stop::Broken(f))) => Err(f),
            Some(Err(Stop::No(v))) => Ok(Err(why(&v))),
        }
    }

    /// Lays the files down for the probe and compiles all but Solution.lean.
    fn lay_down(&self, spec: &Spec, candidate: &Candidate, limits: &Limits) -> Result<Result<Laid, String>, Failure> {
        let (files, modules) = match self.prepare(spec, candidate) {
            Ok(x) => x,
            Err(Stop::Broken(f)) => return Err(f),
            Err(Stop::No(v)) => return Ok(Err(why(&v))),
        };
        let folder = tempfile::Builder::new()
            .prefix("goals-")
            .tempdir_in(&limits.work)
            .map_err(|e| Failure(format!("{}: {e}", limits.work.display())))?;
        let (source, compiled) = (folder.path().join("from"), folder.path().join("to"));
        std::fs::create_dir_all(&compiled).map_err(|e| Failure(e.to_string()))?;
        for (path, content) in &files {
            write(&source.join(path), content)?;
        }
        let mut before = Modules { order: modules.order, outside: modules.outside };
        before.order.retain(|(m, _)| m != "Solution");
        if let Err((m, w)) = self.compile(&source, &compiled, &spec.see(), &before, limits)? {
            return Ok(Err(messages::errors(&m, &w, 4000)));
        }
        Ok(Ok(Laid { folder, files }))
    }

    /// The goals that are open in Solution.lean: in a line, or where there are errors and holes.
    pub fn goal_state(
        &self,
        task: &Task,
        candidate: &Candidate,
        program: Option<&Program>,
        line: Option<u32>,
        limits: &Limits,
    ) -> Result<GoalState, Failure> {
        let note = |note: String| Ok(GoalState { places: Vec::new(), note });
        let spec = match self.spec(task, limits)? {
            Ok(s) => s,
            Err(e) => return note(format!("The specification is not usable: {e}")),
        };
        let spec = match self.after_program(&spec, program, limits)? {
            Ok(s) => s,
            Err(e) => return note(e),
        };
        let laid = match self.lay_down(&spec, candidate, limits)? {
            Ok(l) => l,
            Err(e) => return note(e),
        };
        let (source, compiled) = (laid.folder.path().join("from"), laid.folder.path().join("to"));
        let ask = |args: &[&str]| self.probe(&spec, &source, &compiled, "Solution.lean", args, limits);
        let places = match line {
            Some(n) => ask(&["line", &n.to_string()])?,
            None => {
                let mut p = ask(&["errors"])?;
                p.extend(ask(&["holes"])?);
                p
            }
        };
        let text = match (places.is_empty(), line) {
            (false, _) => "",
            (true, Some(_)) => "No tactic stands in this line, so there is no goal to show.",
            (true, None) => {
                "No error and no `sorry` in Solution.lean. Whether it proves the claim, only a check can say."
            }
        };
        Ok(GoalState { places, note: text.into() })
    }

    /// Puts a tactic in the place of a `sorry` and says what is left. The candidate is not changed.
    pub fn check_tactic(
        &self,
        task: &Task,
        candidate: &Candidate,
        program: Option<&Program>,
        at: &At,
        tactic: &str,
        limits: &Limits,
    ) -> Result<Result<Tried, String>, Failure> {
        let spec = match self.spec(task, limits)? {
            Ok(s) => s,
            Err(e) => return Ok(Err(format!("The specification is not usable: {e}"))),
        };
        let spec = match self.after_program(&spec, program, limits)? {
            Ok(s) => s,
            Err(e) => return Ok(Err(e)),
        };
        let tactic = text::without_comments(tactic);
        if let Err(text::Refusal::Forbidden(w) | text::Refusal::Refused(w)) = text::look("the tactic", &tactic) {
            return Ok(Err(w));
        }
        if tactic.trim().is_empty() {
            return Ok(Err("the tactic is empty".into()));
        }
        let laid = match self.lay_down(&spec, candidate, limits)? {
            Ok(l) => l,
            Err(e) => return Ok(Err(e)),
        };
        let (source, compiled) = (laid.folder.path().join("from"), laid.folder.path().join("to"));
        let holes = self.probe(&spec, &source, &compiled, "Solution.lean", &["holes"], limits)?;
        let hole = match at {
            At::Hole(n) => holes.get(*n),
            At::Line(l) => holes.iter().find(|h| h.line == *l),
        };
        let Some(hole) = hole else {
            let lines: Vec<String> = holes.iter().map(|h| h.line.to_string()).collect();
            return Ok(Err(match lines[..] {
                [] => "there is no `sorry` in Solution.lean to put a tactic into".into(),
                _ => format!("there is no `sorry` at this place; there is one in line {}", lines.join(", ")),
            }));
        };
        let text = &laid.files["Solution.lean"];
        let Some((new, last)) = put(text, hole, &tactic) else {
            return Ok(Err("the `sorry` was not found again in the text".into()));
        };
        write(&source.join("Solution.lean"), &new)?;
        let (first, last, column) = (hole.line.to_string(), last.to_string(), hole.column.to_string());
        let errors = self.probe(&spec, &source, &compiled, "Solution.lean", &["within", &first, &last], limits)?;
        let after = self.probe(&spec, &source, &compiled, "Solution.lean", &["after", &first, &column], limits)?;
        let goals: Vec<Goal> = if hole.kind == "tactic" {
            after.iter().flat_map(|p| p.goals.clone()).collect()
        } else {
            errors.iter().filter(|e| e.message.starts_with("unsolved goals")).flat_map(|e| e.goals.clone()).collect()
        };
        // A tactic that did not parse leaves no trace at its place.
        let seen = hole.kind == "term" || !after.is_empty();
        Ok(Ok(Tried { closed: errors.is_empty() && goals.is_empty() && seen, errors, goals }))
    }
}

struct Laid {
    folder: tempfile::TempDir,
    files: BTreeMap<String, String>,
}

fn why(v: &mantis_core::Verdict) -> String {
    match v {
        mantis_core::Verdict::Forbidden { what } => what.clone(),
        mantis_core::Verdict::Rejected { feedback, .. } => feedback.clone(),
        mantis_core::Verdict::Proved(_) => String::new(),
    }
}

/// The text with the tactic in the place of a `sorry` (or `admit`), and the last line it takes.
fn put(text: &str, hole: &Place, tactic: &str) -> Option<(String, u32)> {
    let mut lines: Vec<String> = text.split('\n').map(String::from).collect();
    let line = lines.get_mut(hole.line.checked_sub(1)? as usize)?;
    let start = line.char_indices().map(|(i, _)| i).chain([line.len()]).nth(hole.column as usize)?;
    let word = ["sorry", "admit"].into_iter().find(|w| line[start..].starts_with(w))?;
    let open = if hole.kind == "term" { "(by " } else { "(" };
    // Lines of a tactic block begin in one column.
    let pad = " ".repeat(hole.column as usize + open.len());
    let mut body = String::new();
    let lines_in: Vec<&str> = tactic.trim_end().lines().skip_while(|l| l.trim().is_empty()).collect();
    let indent = lines_in.first().map_or(0, |l| l.len() - l.trim_start().len());
    for (i, l) in lines_in.iter().enumerate() {
        let own = l.len() - l.trim_start().len();
        if i > 0 {
            body += "\n";
            body += &pad;
        }
        body += l.get(indent.min(own)..).unwrap_or(l);
    }
    let last = hole.line + lines_in.len().saturating_sub(1) as u32;
    let new = format!("{}{open}{body}){}", &line[..start], &line[start + word.len()..]);
    *line = new;
    Some((lines.join("\n"), last))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tactic_goes_into_its_place() {
        let hole = |line, column, kind: &str| Place {
            file: String::new(),
            line,
            column,
            kind: kind.into(),
            message: String::new(),
            goals: Vec::new(),
        };
        let t = "a\n  · sorry; b\nc := sorry";
        assert_eq!(
            put(t, &hole(2, 4, "tactic"), "  x\n    y\n  z\n").unwrap(),
            ("a\n  · (x\n       y\n     z); b\nc := sorry".into(), 4)
        );
        assert_eq!(put(t, &hole(3, 5, "term"), "x").unwrap(), ("a\n  · sorry; b\nc := (by x)".into(), 3));
        for bad in [hole(0, 0, "term"), hole(9, 0, "term"), hole(1, 0, "term"), hole(2, 90, "term")] {
            assert_eq!(put(t, &bad, "x"), None);
        }
    }

    #[test]
    fn a_message_without_its_goals() {
        assert_eq!(before_goals("Tactic `x` failed: no\n\ncase a\nh : b\n⊢ c"), "Tactic `x` failed: no");
        assert_eq!(before_goals("unsolved goals\na b : Nat\nh : a = b\n⊢ c"), "unsolved goals");
        assert_eq!(before_goals("no goal here"), "no goal here");
        assert_eq!(before_goals("⊢"), "");
    }
}
