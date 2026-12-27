//! Takes the lemmas out of a candidate that was proved, so that the next proof can use them.
//!
//! This reads text by its layout and not with a parser. It may miss a lemma or cut one badly, which costs
//! nothing but an entry in a store of advice.

use mantis_core::Candidate;

use crate::{Entry, Kind, MAX_TEXT};

const MOST: usize = 200;

/// The lemmas of a proved candidate for the backends `lean`, `aeneas` and `verus`. Others have none.
pub fn lemmas_in(backend: &str, candidate: &Candidate, origin: &str) -> Vec<Entry> {
    let mut out = Vec::new();
    for (path, text) in &candidate.files {
        let found = match backend {
            "lean" | "aeneas" if path.ends_with(".lean") => lean(text),
            "verus" if path.ends_with(".rs") => verus(text),
            _ => continue,
        };
        for (name, statement, text) in found {
            if out.len() == MOST {
                return out;
            }
            if text.len() <= MAX_TEXT && !statement.is_empty() && name.len() <= 200 {
                out.push(Entry {
                    backend: backend.into(),
                    name,
                    kind: Kind::Proven,
                    statement,
                    text,
                    origin: origin.into(),
                });
            }
        }
    }
    out
}

fn name_at(s: &str) -> String {
    s.trim_start().chars().take_while(|c| c.is_alphanumeric() || "_.'!?".contains(*c)).collect()
}

/// A declaration in Lean begins in the first column and ends before the next line that does.
fn lean(text: &str) -> Vec<(String, String, String)> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let mut head = lines[i];
        for word in ["@[simp] ", "private ", "protected "] {
            head = head.strip_prefix(word).unwrap_or(head);
        }
        let Some(rest) = head.strip_prefix("theorem ").or_else(|| head.strip_prefix("lemma ")) else {
            i += 1;
            continue;
        };
        let start = i;
        i += 1;
        while i < lines.len() && (lines[i].is_empty() || lines[i].starts_with([' ', '\t', '|', '·'])) {
            i += 1;
        }
        let whole = lines[start..i].join("\n").trim_end().to_string();
        let name = name_at(rest);
        let end = whole.find(":=").or_else(|| whole.find("\n  |")).or_else(|| whole.find("\n|")).unwrap_or(whole.len());
        if !name.is_empty() {
            out.push((name, whole[..end].trim().to_string(), whole));
        }
    }
    out
}

/// `proof fn` with the braces of its body.
fn verus(text: &str) -> Vec<(String, String, String)> {
    let mut out = Vec::new();
    let mut from = 0;
    while let Some(at) = text[from..].find("proof fn ").map(|p| p + from) {
        let line = text[..at].rfind('\n').map_or(0, |p| p + 1);
        from = at + "proof fn ".len();
        if text[line..at].contains("//") {
            continue;
        }
        let Some((open, close)) = body(text, from) else { continue };
        let name = name_at(&text[from..]);
        if !name.is_empty() {
            out.push((name, text[at..open].trim().to_string(), text[at..=close].to_string()));
        }
        from = close;
    }
    out
}

/// The braces of the body that begins somewhere after `from`. Those in comments and strings are skipped.
fn body(text: &str, from: usize) -> Option<(usize, usize)> {
    let b = text.as_bytes();
    let (mut depth, mut open, mut i) = (0usize, None, from);
    while i < b.len() {
        match b[i] {
            b'/' if b.get(i + 1) == Some(&b'/') => i += text.as_bytes()[i..].iter().position(|c| *c == b'\n')?,
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    i += 1 + usize::from(b[i] == b'\\');
                }
            }
            b'{' => {
                if depth == 0 {
                    open = Some(i);
                }
                depth += 1;
            }
            b'}' => {
                depth = depth.checked_sub(1)?;
                // `ensures ({ let x = 1; x > 0 }),` is no body yet.
                if depth == 0 && !matches!(text[i + 1..].trim_start().bytes().next(), Some(b',' | b')' | b'.')) {
                    return Some((open?, i));
                }
            }
            b';' if depth == 0 => return None,
            _ => {}
        }
        i += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(backend: &str, path: &str, text: &str) -> Vec<Entry> {
        lemmas_in(backend, &Candidate { files: [(path.to_string(), text.to_string())].into() }, "o")
    }

    #[test]
    fn lean_theorems() {
        let l = of(
            "lean",
            "Proof.lean",
            "import Spec\n\ndef f := 1\n\n/-- doc -/\ntheorem a_le (n : Nat) :\n    n ≤ n + 1 := by\n  omega\n\nprivate theorem b : 1 = 1 := rfl\nend X\n",
        );
        assert_eq!(l.len(), 2);
        assert_eq!((l[0].name.as_str(), l[0].statement.as_str()), ("a_le", "theorem a_le (n : Nat) :\n    n ≤ n + 1"));
        assert!(l[0].text.ends_with("omega"));
        assert_eq!(l[1].text, "private theorem b : 1 = 1 := rfl");
    }

    #[test]
    fn verus_proof_functions() {
        let text = "verus! {\nproof fn lemma_a(x: int)\n    requires x > 0,\n    ensures ({ let y = x; y > 0 }),\n{\n    // }\n    assert(x > 0) by { }\n}\n// proof fn no() {}\nfn other() {}\nproof fn ext();\n}";
        let l = of("verus", "src/lib.rs", text);
        assert_eq!(l.len(), 1, "{l:?}");
        assert!(l[0].text.ends_with("by { }\n}"));
        assert!(l[0].statement.ends_with("y > 0 }),"));
    }

    #[test]
    fn hostile_text_does_no_harm() {
        for t in [
            "proof fn ",
            "proof fn x{",
            "proof fn x}",
            "proof fn é{\"\\",
            "theorem ",
            "theorem",
            "lemma é",
            "proof fn a{\"é\\é",
        ] {
            of("verus", "a.rs", t);
            of("lean", "a.lean", t);
        }
    }
}
