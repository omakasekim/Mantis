//! What Lean says about a file, made short enough for an agent to read.

use serde::Deserialize;

#[derive(Clone, Debug)]
pub struct Message {
    pub path: String,
    pub line: u64,
    pub column: u64,
    pub severity: String,
    pub text: String,
    /// The line of the file that it is about. A model cannot count lines.
    pub source: String,
}

impl Message {
    pub fn is_error(&self) -> bool {
        self.severity == "error"
    }
}

#[derive(Deserialize)]
struct Place {
    line: u64,
    column: u64,
}

#[derive(Deserialize)]
struct Raw {
    severity: String,
    data: String,
    pos: Place,
}

pub fn parse(path: &str, file: &str, stdout: &[u8]) -> Vec<Message> {
    let lines: Vec<&str> = file.lines().collect();
    let line = |n: u64| usize::try_from(n).ok().and_then(|n| lines.get(n.checked_sub(1)?)).map(|l| l.trim());
    let raw = String::from_utf8_lossy(stdout);
    raw.lines()
        .filter_map(|l| serde_json::from_str::<Raw>(l).ok())
        .map(|r| Message {
            path: path.into(),
            line: r.pos.line,
            column: r.pos.column,
            severity: r.severity,
            text: r.data,
            source: line(r.pos.line).map(|l| cut(l, 160)).unwrap_or_default(),
        })
        .collect()
}

/// At most `n` characters, and a word that says so if there were more.
pub fn cut(s: &str, n: usize) -> String {
    match s.char_indices().nth(n) {
        None => s.trim_end().to_string(),
        Some((at, _)) => format!("{} ... (cut)", s[..at].trim_end()),
    }
}

/// Without the long lists of names that Lean offers as hints.
fn short(text: &str) -> String {
    let mut out = String::new();
    let mut bullets = 0;
    for l in text.lines() {
        if l.trim_start().starts_with("• ") {
            bullets += 1;
            if bullets > 4 {
                continue;
            }
        }
        if l.starts_with("Note: This linter can be disabled") {
            continue;
        }
        out += l;
        out += "\n";
    }
    if bullets > 4 {
        out += &format!("  and {} more\n", bullets - 4);
    }
    out
}

/// The first errors, `limit` characters at most. `why` is what is known beside the messages.
pub fn errors(all: &[Message], why: &str, limit: usize) -> String {
    let errors: Vec<&Message> = all.iter().filter(|m| m.is_error()).collect();
    let mut out = String::new();
    if !why.is_empty() {
        out += &format!("Lean did not finish: {why}\n");
    }
    for (i, m) in errors.iter().enumerate() {
        let mut one = format!("{}:{}:{}: {}\n", m.path, m.line, m.column, cut(&short(&m.text), 1500));
        if !m.source.is_empty() {
            one += &format!("  in the line: {}\n", m.source);
        }
        if i > 0 && (i >= 4 || out.len() + one.len() > limit) {
            out += &format!("{} more errors after these.\n", errors.len() - i);
            break;
        }
        out += &one;
    }
    out
}

pub fn all(all: &[Message]) -> String {
    let mut out = String::new();
    for m in all {
        out += &format!("{}:{}:{}: {}: {}\n", m.path, m.line, m.column, m.severity, cut(&m.text, 4000));
        if out.len() > 200_000 {
            out += "(cut)\n";
            break;
        }
    }
    if out.is_empty() { "Lean had nothing to say.\n".into() } else { out }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_hints_and_long_texts_are_cut() {
        let hint = (0..90).map(|i| format!("  • `X{i}`\n")).collect::<String>();
        let m = Message {
            path: "S.lean".into(),
            line: 1,
            column: 2,
            severity: "error".into(),
            text: hint,
            source: String::new(),
        };
        let e = errors(&vec![m; 9], "", 5000);
        assert!(e.contains("and 86 more") && e.contains("5 more errors") && !e.contains("X7"), "{e}");
        let said = br#"{"severity":"error","data":"no goals","pos":{"line":2,"column":0}}
{"severity":"error","data":"end","pos":{"line":9,"column":0}}"#;
        let e = errors(&parse("S.lean", "a\n  simp; rfl\n", said), "", 5000);
        assert_eq!(e, "S.lean:2:0: no goals\n  in the line: simp; rfl\nS.lean:9:0: end\n");
        assert_eq!(cut("äöü", 3), "äöü");
        assert_eq!(cut("äöüß", 3), "äöü ... (cut)");
    }
}
