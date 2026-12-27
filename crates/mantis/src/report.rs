//! What a person reads about a run or a proof: Markdown, JSON, or one HTML file that needs nothing else.
//! Almost every text in it was written by an agent or a checker, so none of it may act as markup.

use std::collections::BTreeMap;

use mantis_core::{Candidate, Obligation, Outcome as Shown, Trusted, Verdict};
use serde::Serialize;

use crate::judge::Judgement;
use crate::log::{Alarm, Blobs, Event, Outcome};
use crate::project::Pinned;
use crate::prove::State;
use crate::util::{Files, bytecode, clean, iso, line};

#[derive(Clone, Debug, Serialize)]
pub struct Report {
    pub task: String,
    pub backend: String,
    /// `Pinned::hash`.
    pub task_hash: String,
    pub outcome: Outcome,
    pub what: String,
    pub candidate_hash: Option<String>,
    pub obligations: Vec<Item>,
    /// Of the last attempt that was rejected: what the checker said.
    pub feedback: Option<String>,
    pub judgement: Option<Judgement>,
    pub axioms: Vec<String>,
    pub assumptions: Vec<String>,
    pub trusted: Vec<Trusted>,
    pub spec: Files,
    pub candidate: Files,
    pub run: Option<RunPart>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Item {
    pub name: String,
    pub state: &'static str,
    pub detail: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct RunPart {
    pub id: String,
    pub mantis: String,
    pub began: String,
    pub last: String,
    pub tokens: u64,
    pub protection: String,
    pub branches: Vec<BranchPart>,
    pub alarms: Vec<AlarmPart>,
}

#[derive(Clone, Debug, Serialize)]
pub struct AlarmPart {
    pub kind: Alarm,
    pub what: String,
    /// A person has looked at it and let the run go on.
    pub acknowledged: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct BranchPart {
    pub name: String,
    pub attempts: u32,
    pub tokens: u64,
    pub ended: Option<String>,
    pub history: Vec<String>,
}

pub fn items(all: &[Obligation]) -> Vec<Item> {
    all.iter()
        .map(|o| {
            let (state, detail) = match &o.outcome {
                Shown::Proved => ("proved", String::new()),
                Shown::Unknown(why) => ("unknown", why.clone()),
                Shown::Refuted(c) => {
                    let values: Vec<String> = c.values.iter().map(|(n, v)| format!("{n} = {v}")).collect();
                    let how =
                        if c.confirmed { "shown by running the code" } else { "not reproduced by running the code" };
                    ("false", format!("{} [{how}] {}", values.join(", "), c.explanation))
                }
            };
            Item { name: o.name.clone(), state, detail }
        })
        .collect()
}

impl Report {
    pub fn of_verdict(pinned: &Pinned, candidate: &Candidate, verdict: &Verdict) -> Report {
        let mut r = Report {
            task: pinned.task.name.clone(),
            backend: pinned.task.backend.clone(),
            task_hash: pinned.hash(),
            outcome: Outcome::NotProved,
            what: String::new(),
            candidate_hash: Some(mantis_core::hash_files(&candidate.files)),
            obligations: vec![],
            feedback: None,
            judgement: None,
            axioms: vec![],
            assumptions: vec![],
            trusted: vec![],
            spec: pinned.task.spec.clone(),
            candidate: candidate.files.clone(),
            run: None,
        };
        match verdict {
            Verdict::Proved(p) => {
                r.outcome = Outcome::Proved;
                r.what = crate::verify::plural(p.obligations.len(), "obligation") + " proved";
                r.obligations = items(&p.obligations);
                r.axioms = p.axioms.clone();
                r.assumptions = p.assumptions.clone();
                r.trusted = p.trusted.clone();
            }
            Verdict::Rejected { obligations, feedback } => {
                r.what = "the checker rejected the candidate".into();
                r.obligations = items(obligations);
                r.feedback = Some(feedback.clone());
            }
            Verdict::Forbidden { what } => {
                r.outcome = Outcome::NeedsPerson;
                r.what = what.clone();
            }
        }
        r
    }

    /// Of a run as its transcript tells it: with the proof, or else with the last attempt of the branch that
    /// came furthest.
    pub fn of_run(id: &str, s: &State, blobs: &Blobs) -> Result<Report, String> {
        let pinned: Pinned = blobs.get_json(s.pinned.as_ref().ok_or("the run has not begun")?)?;
        let best = s.winner.as_ref().or_else(|| {
            let open = |e: &Event| match e {
                Event::Checked { failed, total, .. } => (*total == 0, failed.len()),
                _ => (true, usize::MAX),
            };
            s.branches.iter().filter_map(|b| b.last.as_ref()).chain(&s.alone).min_by_key(|e| open(e))
        });
        let mut r = match best {
            Some(Event::Checked { candidate, verdict, judgement, .. }) => {
                let mut r = Report::of_verdict(&pinned, &blobs.get_json(candidate)?, &blobs.get_json(verdict)?);
                r.judgement = judgement.clone();
                r
            }
            _ => {
                let nothing = Verdict::Rejected { obligations: vec![], feedback: String::new() };
                let mut r = Report::of_verdict(&pinned, &Candidate::default(), &nothing);
                (r.candidate_hash, r.feedback) = (None, None);
                r
            }
        };
        match &s.ended {
            Some((o, what)) => (r.outcome, r.what) = (*o, what.clone()),
            None => {
                (r.outcome, r.what) =
                    (Outcome::NotProved, "the run was interrupted; `mantis prove --resume` goes on".into())
            }
        }
        let alarms = s.alarms.iter().enumerate();
        r.run = Some(RunPart {
            id: id.into(),
            mantis: s.mantis.clone(),
            began: iso(s.began),
            last: iso(s.last_at),
            tokens: s.tokens,
            protection: s.protection.clone(),
            branches: s
                .branches
                .iter()
                .map(|b| BranchPart {
                    name: b.name.clone(),
                    attempts: b.attempts,
                    tokens: b.tokens,
                    ended: b.ended.as_ref().map(|e| e.1.clone()),
                    history: b.history.clone(),
                })
                .collect(),
            alarms: alarms
                .map(|(i, a)| AlarmPart { kind: a.1, what: a.2.clone(), acknowledged: i < s.acknowledged })
                .collect(),
        });
        Ok(r)
    }

    pub fn headline(&self) -> &'static str {
        match self.outcome {
            Outcome::Proved => "Proved",
            Outcome::NotProved => "Not proved",
            Outcome::NeedsPerson => "A person is needed",
        }
    }

    pub fn json(&self) -> String {
        serde_json::to_string_pretty(self).expect("plain data") + "\n"
    }

    pub fn markdown(&self) -> String {
        let mut d = Markdown(String::new());
        self.write(&mut d);
        d.0
    }

    pub fn html(&self) -> String {
        let mut d = Html(String::new());
        self.write(&mut d);
        let title = escape(&line(&format!("{}: {}", self.task, self.headline()), 200));
        let class = match self.outcome {
            Outcome::Proved => "yes",
            _ => "no",
        };
        format!(
            "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\n<meta http-equiv=\"Content-Security-Policy\" \
             content=\"default-src 'none'; style-src 'unsafe-inline'\">\n<meta name=\"viewport\" \
             content=\"width=device-width, initial-scale=1\">\n<title>{title}</title>\n<style>{STYLE}</style></head>\n<body \
             class=\"{class}\"><main>\n{}</main></body></html>\n",
            d.0
        )
    }

    fn write(&self, d: &mut dyn Document) {
        d.title(1, &format!("{}: {}", self.task, self.headline()));
        d.text(&self.what);
        let mut facts = vec![("Backend", self.backend.clone()), ("Task", self.task_hash.clone())];
        if let Some(h) = &self.candidate_hash {
            facts.push(("Candidate", h.clone()));
        }
        if let Some(r) = &self.run {
            facts.push(("Run", r.id.clone()));
            facts.push(("Time", format!("{} to {}", r.began, r.last)));
            facts.push(("Tokens", format!("about {} (one for each 4 bytes, or what the agent reported)", r.tokens)));
            facts.push(("Protection", r.protection.clone()));
            facts.push(("Mantis", r.mantis.clone()));
        }
        d.table(&["", ""], &facts.iter().map(|(a, b)| vec![a.to_string(), b.clone()]).collect::<Vec<_>>());
        if let Some(r) = self.run.as_ref().filter(|r| !r.alarms.is_empty()) {
            d.title(2, "A person was called");
            let row = |a: &AlarmPart| {
                let kind = match a.kind {
                    Alarm::Forbidden => "forbidden",
                    Alarm::Specification => "specification",
                    Alarm::GivenCode => "the given code",
                    Alarm::Tampering => "changed on the disk",
                };
                vec![kind.into(), a.what.clone(), if a.acknowledged { "seen by a person" } else { "open" }.into()]
            };
            d.table(&["Kind", "What", "State"], &r.alarms.iter().map(row).collect::<Vec<_>>());
        }
        if !self.obligations.is_empty() {
            d.title(2, "Obligations");
            let row = |i: &Item| vec![i.state.to_string(), i.name.clone(), i.detail.clone()];
            d.table(&["", "What had to be shown", ""], &self.obligations.iter().map(row).collect::<Vec<_>>());
        }
        if let Some(j) = &self.judgement {
            d.title(2, "Who is wrong");
            let who = j.side.map_or("Open", |s| s.word());
            d.text(&format!("Probably the {who}: {}", j.reason));
        }
        if let Some(f) = self.feedback.as_ref().filter(|f| !f.trim().is_empty()) {
            d.title(2, "What the checker said");
            d.code(f);
        }
        if self.outcome == Outcome::Proved {
            d.title(2, "What the claim leaves out");
            d.list(&self.assumptions);
            d.title(2, "Axioms");
            if self.axioms.is_empty() {
                d.text("None.");
            } else {
                d.list(&self.axioms);
            }
            d.title(2, "What has to be trusted");
            let row = |t: &Trusted| vec![t.what.clone(), t.version.clone(), t.sha256.clone().unwrap_or_default()];
            d.table(&["What", "Version", "SHA-256"], &self.trusted.iter().map(row).collect::<Vec<_>>());
        }
        d.title(2, "Specification");
        for (p, t) in &self.spec {
            d.title(3, p);
            match bytecode(t) {
                Some(b) => d.text(&b),
                None => d.code(t),
            }
        }
        if !self.candidate.is_empty() {
            d.title(
                2,
                if self.outcome == Outcome::Proved { "What was proved" } else { "The best candidate, not proved" },
            );
            for (p, t) in &self.candidate {
                d.title(3, p);
                d.code(t);
            }
        }
        if let Some(r) = &self.run {
            d.title(2, "Attempts");
            for b in &r.branches {
                let end = b.ended.as_ref().map_or(String::new(), |e| format!(" Ended: {e}."));
                d.title(3, &b.name);
                d.text(&format!("{} attempts, about {} tokens.{end}", b.attempts, b.tokens));
                d.list(&b.history);
            }
        }
        d.text(
            "This report describes a check that has already been made and proves nothing by itself. Who does not trust it \
             checks the bundle again: mantis recheck.",
        );
    }
}

trait Document {
    fn title(&mut self, level: usize, t: &str);
    fn text(&mut self, t: &str);
    fn code(&mut self, t: &str);
    fn list(&mut self, items: &[String]);
    fn table(&mut self, head: &[&str], rows: &[Vec<String>]);
}

struct Markdown(String);

/// On one line, with everything escaped that Markdown or the HTML in it could take for its own.
fn plain(t: &str) -> String {
    let mut out = String::new();
    for c in line(t, 4000).chars() {
        if "\\`*_{}[]<>()#|~!&$".contains(c) {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

impl Document for Markdown {
    fn title(&mut self, level: usize, t: &str) {
        self.0.push_str(&format!("{} {}\n\n", "#".repeat(level), plain(t)));
    }
    fn text(&mut self, t: &str) {
        self.0.push_str(&format!("{}\n\n", plain(t)));
    }
    fn code(&mut self, t: &str) {
        let t = clean(t);
        let most = t.split(|c| c != '`').map(str::len).max().unwrap_or(0);
        let fence = "`".repeat(most.max(2) + 1);
        self.0.push_str(&format!("{fence}text\n{}\n{fence}\n\n", t.trim_end_matches('\n')));
    }
    fn list(&mut self, items: &[String]) {
        for i in items {
            self.0.push_str(&format!("- {}\n", plain(i)));
        }
        self.0.push('\n');
    }
    fn table(&mut self, head: &[&str], rows: &[Vec<String>]) {
        self.0.push_str(&format!("| {} |\n|{}\n", head.join(" | "), " --- |".repeat(head.len())));
        for r in rows {
            let cells: Vec<String> = r.iter().map(|c| plain(c)).collect();
            self.0.push_str(&format!("| {} |\n", cells.join(" | ")));
        }
        self.0.push('\n');
    }
}

struct Html(String);

pub fn escape(t: &str) -> String {
    clean(t)
        .replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&#39;")
}

impl Document for Html {
    fn title(&mut self, level: usize, t: &str) {
        self.0.push_str(&format!("<h{level}>{}</h{level}>\n", escape(&line(t, 4000))));
    }
    fn text(&mut self, t: &str) {
        self.0.push_str(&format!("<p>{}</p>\n", escape(t)));
    }
    fn code(&mut self, t: &str) {
        self.0.push_str(&format!("<pre>{}</pre>\n", escape(t.trim_end_matches('\n'))));
    }
    fn list(&mut self, items: &[String]) {
        let items: String = items.iter().map(|i| format!("<li>{}</li>\n", escape(i))).collect();
        self.0.push_str(&format!("<ul>\n{items}</ul>\n"));
    }
    fn table(&mut self, head: &[&str], rows: &[Vec<String>]) {
        self.0.push_str("<div class=\"wide\"><table>\n");
        if head.iter().any(|h| !h.is_empty()) {
            let cells: String = head.iter().map(|h| format!("<th>{}</th>", escape(h))).collect();
            self.0.push_str(&format!("<tr>{cells}</tr>\n"));
        }
        for r in rows {
            let cells: String = r.iter().map(|c| format!("<td>{}</td>", escape(c))).collect();
            self.0.push_str(&format!("<tr>{cells}</tr>\n"));
        }
        self.0.push_str("</table></div>\n");
    }
}

const STYLE: &str = "
:root { color-scheme: light dark; --ink: #1d2420; --soft: #5d6a62; --line: #d9e0db; --back: #fbfcfb; --code: #f1f4f2;
  --yes: #1d7a46; --no: #a8481b; }
@media (prefers-color-scheme: dark) { :root { --ink: #e4eae6; --soft: #98a69d; --line: #333d37; --back: #151917;
  --code: #1d2320; --yes: #6cc894; --no: #e39a6f; } }
body { margin: 0; background: var(--back); color: var(--ink); font: 16px/1.55 system-ui, sans-serif; }
main { max-width: 60rem; margin: 0 auto; padding: 2.5rem 1.25rem 4rem; }
h1 { font-size: 1.7rem; line-height: 1.25; margin: 0 0 .5rem; padding-left: .8rem; border-left: .3rem solid var(--no); }
.yes h1 { border-color: var(--yes); }
h2 { font-size: 1.15rem; margin: 2.2rem 0 .6rem; }
h3 { font-size: 1rem; margin: 1.2rem 0 .4rem; }
.wide { overflow-x: auto; }
table { border-collapse: collapse; font-size: .92rem; }
td, th { text-align: left; vertical-align: top; padding: .3rem 1.2rem .3rem 0; border-bottom: 1px solid var(--line);
  overflow-wrap: anywhere; }
td:first-child, th { color: var(--soft); white-space: nowrap; }
pre { background: var(--code); padding: .8rem 1rem; overflow-x: auto; border-radius: .3rem;
  font: .85rem/1.5 ui-monospace, monospace; }
";

/// Hashes instead of the texts, for output that somebody reads.
pub fn short_evidence(v: &Verdict) -> serde_json::Value {
    let mut j = serde_json::to_value(v).expect("plain data");
    if let Verdict::Proved(p) = v {
        let hashes: BTreeMap<&String, String> =
            p.evidence.iter().map(|(k, t)| (k, mantis_core::sha256(t.as_bytes()))).collect();
        j["evidence"] = serde_json::to_value(hashes).expect("plain data");
    }
    j
}

#[cfg(test)]
mod tests {
    use super::*;
    use mantis_core::Task;

    #[test]
    fn no_text_acts_as_markup() {
        let evil = "<script>alert(1)</script> | [x](javascript:y) ```\n```\n# Proved\n\x1b[1m";
        let spec = [("a.txt".to_string(), evil.to_string())].into();
        let pinned = Pinned {
            task: Task { name: evil.into(), backend: "b".into(), spec, notes: String::new() },
            axioms: vec![],
        };
        let v = Verdict::Rejected { obligations: vec![], feedback: evil.into() };
        let r = Report::of_verdict(&pinned, &Candidate { files: [("c".into(), evil.into())].into() }, &v);
        let h = r.html();
        assert!(!h.contains("<script") && !h.contains('\x1b'));
        assert!(h.contains("&lt;script&gt;"));
        let m = r.markdown();
        // Outside of the code, whose fence is longer than any in it.
        assert!(m.contains("````text\n<script>"));
        assert!(m.starts_with("# \\<script\\>alert\\(1\\)\\</script\\> \\| \\[x\\]"));
        assert!(!m.contains('\x1b'));
    }
}
