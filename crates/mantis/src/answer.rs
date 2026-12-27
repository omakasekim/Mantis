//! What an agent answers: files in a form that a language model can write without escaping anything.
//!
//! The form is described in docs/AGENTS.md and is a contract with programs we do not know. A model wraps its
//! answer in prose and code fences, repeats itself and is cut off in the middle, so reading is lenient about
//! everything around the files and strict about the files themselves.

use mantis_core::safe_path;
use serde::{Deserialize, Serialize};

use crate::util::{Files, MAX_FILE};

/// Who is wrong when a counterexample is found.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Side {
    Implementation,
    /// The code may be right, but an invariant or lemma is false or too weak.
    Proof,
    Specification,
}

impl Side {
    pub fn word(self) -> &'static str {
        match self {
            Side::Implementation => "implementation",
            Side::Proof => "proof",
            Side::Specification => "specification",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fault {
    pub side: Side,
    #[serde(default)]
    pub reason: String,
}

/// Also the form of an answer in JSON (schemas/answer.schema.json).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Answer {
    /// Whole files, all that the candidate has.
    #[serde(default)]
    pub files: Files,
    /// Files that stay as they were in the last candidate of this branch.
    #[serde(default)]
    pub keep: Vec<String>,
    #[serde(default)]
    pub fault: Option<Fault>,
    /// The agent finds no way.
    #[serde(default)]
    pub give_up: Option<String>,
    /// Tokens the agent has used for this answer. Believed only if it is more than Mantis counts.
    #[serde(default)]
    pub tokens: u64,
}

enum Mark<'a> {
    File(&'a str),
    Keep(&'a str),
    Fault(&'a str),
    GiveUp(&'a str),
    End,
}

/// A line of the form, with the decoration that models like to add around it.
fn mark(line: &str) -> Option<Mark<'_>> {
    let l = line.trim_matches(|c: char| c.is_whitespace() || "*`#>".contains(c));
    let l = l.strip_prefix("===")?.trim_end_matches('=').trim();
    let (word, rest) = l.split_once(':').unwrap_or((l, ""));
    let rest = rest.trim();
    match word.trim().to_ascii_lowercase().as_str() {
        "file" => Some(Mark::File(rest)),
        "keep" => Some(Mark::Keep(rest)),
        "fault" => Some(Mark::Fault(rest)),
        "give up" | "give-up" => Some(Mark::GiveUp(rest)),
        "end" | "end file" => Some(Mark::End),
        _ => None,
    }
}

fn path(p: &str) -> Result<String, String> {
    let p = p.trim_matches(|c: char| c.is_whitespace() || "`\"'*".contains(c));
    let p = p.strip_prefix("./").unwrap_or(p);
    if safe_path(p) { Ok(p.to_string()) } else { Err(format!("{p:?} is no path a file of a candidate may have")) }
}

/// The text without a code fence around the whole of it. `None`: a fence is open and not closed.
fn unfence(lines: &[&str]) -> Option<String> {
    let first = lines.iter().position(|l| !l.trim().is_empty());
    let last = lines.iter().rposition(|l| !l.trim().is_empty());
    let (Some(a), Some(b)) = (first, last) else { return Some(String::new()) };
    let ticks = lines[a].trim_start().chars().take_while(|c| *c == '`').count();
    let lines = if ticks < 3 {
        lines
    } else if a < b && lines[b].trim() == "`".repeat(ticks) {
        &lines[a + 1..b]
    } else {
        return None;
    };
    let mut s = lines.join("\n");
    if !s.is_empty() && !s.ends_with('\n') {
        s.push('\n');
    }
    Some(s)
}

/// Puts the file that is being read into the answer. `cut`: it did not end with `=== end`.
fn close(open: &mut Option<(String, Vec<&str>)>, a: &mut Answer, cut: bool) -> Result<(), String> {
    let Some((p, lines)) = open.take() else { return Ok(()) };
    // A closed fence says where the text ends as well as `=== end` does.
    let fenced = lines.iter().find(|l| !l.trim().is_empty()).is_some_and(|l| l.trim_start().starts_with("```"));
    let body = match unfence(&lines) {
        Some(b) if !cut || fenced => b,
        _ => return Err(format!("the file {p} has no proper end: the answer seems to be cut off")),
    };
    if body.len() as u64 > MAX_FILE {
        return Err(format!("the file {p} is longer than {MAX_FILE} bytes"));
    }
    // A model that corrects itself writes a file again: the last one counts.
    a.files.insert(p, body);
    Ok(())
}

/// Reads an answer in the form that the prompt describes.
pub fn read(text: &str) -> Result<Answer, String> {
    let text = text.replace("\r\n", "\n");
    let mut a = Answer::default();
    let mut open: Option<(String, Vec<&str>)> = None;
    let mut seen = false;
    for line in text.lines() {
        let m = mark(line);
        if let Some((_, lines)) = &mut open {
            // Inside a file only a line that is plainly ours counts.
            if m.is_none() || !line.starts_with("===") {
                lines.push(line);
                continue;
            }
        }
        let Some(m) = m else { continue };
        close(&mut open, &mut a, !matches!(m, Mark::End))?;
        match m {
            Mark::End => continue,
            Mark::File(p) => open = Some((path(p)?, Vec::new())),
            Mark::Keep(p) => a.keep.push(path(p)?),
            Mark::Fault(t) => {
                let word: String = t.chars().take_while(|c| c.is_ascii_alphabetic()).collect();
                let side = match word.to_ascii_lowercase().as_str() {
                    "implementation" | "code" => Side::Implementation,
                    "proof" | "invariant" | "lemma" => Side::Proof,
                    "specification" | "spec" => Side::Specification,
                    _ => return Err("`=== fault:` needs one of implementation, proof, specification".into()),
                };
                let reason = t[word.len()..].trim_start_matches([':', ' ', '-', ',']).to_string();
                a.fault = Some(Fault { side, reason });
            }
            Mark::GiveUp(t) => a.give_up = Some(t.to_string()),
        }
        seen = true;
    }
    close(&mut open, &mut a, true)?;
    if !seen {
        return Err("there is no line `=== file: path` in the answer".into());
    }
    whole(a)
}

/// Reads an answer in JSON, with whatever is written around the object. The last object that is one counts.
pub fn read_json(text: &str) -> Result<Answer, String> {
    let mut why = "there is no JSON object with \"files\" in the answer".to_string();
    let mut found = None;
    let mut from = 0;
    // Each try reads to its error, so their number is limited.
    for _ in 0..200 {
        let Some(at) = text[from..].find('{').map(|p| p + from) else { break };
        let mut all = serde_json::Deserializer::from_str(&text[at..]).into_iter::<serde_json::Value>();
        match all.next() {
            Some(Ok(v)) => {
                from = at + all.byte_offset();
                if ["files", "keep", "fault", "give_up"].iter().any(|k| v.get(k).is_some()) {
                    match serde_json::from_value::<Answer>(v) {
                        Ok(a) => found = Some(a),
                        Err(e) => why = format!("the JSON object is not an answer: {e}"),
                    }
                }
            }
            _ => from = at + 1,
        }
    }
    let a = found.ok_or(why)?;
    if let Some(p) = a.files.keys().chain(&a.keep).find(|p| !safe_path(p)) {
        return Err(format!("{p:?} is no path a file of a candidate may have"));
    }
    whole(a)
}

fn whole(a: Answer) -> Result<Answer, String> {
    if a.is_empty() && a.give_up.is_none() && a.fault.is_none() {
        return Err(NO_FILE.into());
    }
    Ok(a)
}

pub const NO_FILE: &str = "there is no file in the answer";

impl Answer {
    /// Whether it brings no candidate. Who blames what no agent can change has said all there is to say without one.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty() && self.keep.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn files(a: &Answer) -> Vec<(&str, &str)> {
        a.files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect()
    }

    #[test]
    fn plain() {
        let a = read("=== file: a.rs\nfn a() {}\n\n=== b\n=== end\n=== keep: src/b.rs\n=== fault: proof: too weak")
            .unwrap();
        assert_eq!(files(&a), [("a.rs", "fn a() {}\n\n=== b\n")]);
        assert_eq!(a.keep, ["src/b.rs"]);
        assert_eq!(a.fault, Some(Fault { side: Side::Proof, reason: "too weak".into() }));
    }

    #[test]
    fn as_a_model_writes_it() {
        let t = "Sure! Here is my **solution**:\r\n\r\n```\r\n=== file: `Proof.lean` ===\r\n```lean\r\ntheorem x := by\r\n  omega\r\n```\r\n=== end\r\n```\r\nLet me know!";
        assert_eq!(files(&read(t).unwrap()), [("Proof.lean", "theorem x := by\n  omega\n")]);
        // Fences inside a file stay.
        let t = "**=== file: a.md**\ntext\n```\ncode\n```\n=== end";
        assert_eq!(files(&read(t).unwrap()), [("a.md", "text\n```\ncode\n```\n")]);
        // No `=== end`, but the fence is closed.
        let t = "=== file: a\n```\nx\n```\n=== file: b\n```\ny\n```\n";
        assert_eq!(files(&read(t).unwrap()), [("a", "x\n"), ("b", "y\n")]);
    }

    #[test]
    fn the_last_version_counts() {
        let t = "=== file: a\n1\n=== end\nNo, wait.\n=== file: a\n2\n=== end";
        assert_eq!(files(&read(t).unwrap()), [("a", "2\n")]);
    }

    #[test]
    fn a_cut_answer_is_none() {
        for t in ["=== file: a\nfn a() {", "=== file: a\n```rust\nfn a() {", "=== file: a\n```rust\nfn a() {\n=== end"]
        {
            assert!(read(t).unwrap_err().contains("cut off"), "{t}");
        }
    }

    #[test]
    fn what_is_no_answer() {
        assert!(read("I cannot do that.").unwrap_err().contains("no line"));
        assert!(read("=== end").unwrap_err().contains("no line"));
        assert!(read_json("{\"files\": {}}").unwrap_err().contains("no file"));
        assert!(read("=== fault: implementation: x").unwrap().is_empty());
        assert!(read("=== fault: nobody").is_err());
        assert!(read("=== fault: specification: contradictory").unwrap().files.is_empty());
        assert_eq!(read("=== give up: too hard").unwrap().give_up.unwrap(), "too hard");
        for p in ["../x", "/etc/passwd", "a/../b", "", ".git/config", "a b"] {
            assert!(read(&format!("=== file: {p}\nx\n=== end")).is_err(), "{p}");
        }
    }

    #[test]
    fn json_with_prose() {
        let t = "I use {braces}. ```json\n{\"files\": {\"a\": \"x\\n\"}, \"tokens\": 7}\n``` done {";
        let a = read_json(t).unwrap();
        assert_eq!((files(&a), a.tokens), (vec![("a", "x\n")], 7));
        assert!(read_json("{\"files\": {\"../a\": \"\"}}").is_err());
        assert!(read_json("{\"files\": {}, \"spec\": {}}").unwrap_err().contains("spec"));
        assert!(read_json("nothing").is_err());
        assert!(read_json(&"{".repeat(100_000)).is_err());
    }
}
