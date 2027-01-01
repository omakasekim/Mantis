//! What is looked at in the text of a candidate before Lean sees it.
//!
//! This is not what makes the gate sound: the kernel run in `Gate.lean` is. It is here for the things a kernel
//! does not see (`implemented_by` makes the program that runs another one than the program that was proved), to
//! keep code from running during elaboration, and to give an agent a clear answer.

use std::collections::{BTreeMap, BTreeSet};

/// What a word in the code of a candidate means for it.
enum Rule {
    /// No candidate may do this, and a person is told.
    Forbidden(&'static str),
    /// Not possible here; there is an honest reason to try it.
    Refused(&'static str),
}

const EVALUATES: &str = "runs code while the file is checked";
const NEW_SYNTAX: &str = "defines syntax or tactics, and what such a file says cannot be read from its text";

fn rule(word: &str) -> Option<Rule> {
    use Rule::*;
    Some(match word {
        "axiom" => Forbidden("claims something without a proof"),
        "sorryAx" => Forbidden("is the axiom behind `sorry`"),
        "native_decide" | "ofReduceBool" | "ofReduceNat" | "reduceBool" | "reduceNat" | "trustCompiler" => {
            Forbidden("trusts compiled code instead of the kernel")
        }
        "implemented_by" | "extern" | "csimp" => Forbidden("lets another program run than the one the proof is about"),
        "unsafe" | "unsafeCast" | "unsafeIO" | "unsafeBaseIO" | "unsafeEIO" | "lcUnreachable" | "lcProof" => {
            Forbidden("leaves the logic")
        }
        "skipKernelTC" | "addDeclWithoutChecking" | "addDeclCore" => Forbidden("goes around the kernel"),
        "initialize" | "builtin_initialize" | "run_cmd" | "run_elab" | "run_meta" | "by_elab" => Forbidden(EVALUATES),
        "elab"
        | "elab_rules"
        | "macro"
        | "macro_rules"
        | "syntax"
        | "declare_syntax_cat"
        | "simproc"
        | "dsimproc"
        | "simproc_decl"
        | "dsimproc_decl"
        | "declare_simp_like_tactic" => Refused(NEW_SYNTAX),
        "partial" | "opaque" => Refused("hides what a definition does from the proof"),
        "partial_fixpoint" | "inductive_fixpoint" | "coinductive_fixpoint" => {
            Refused("defines a function that may never end")
        }
        "include_str" | "include_bytes" => Refused("reads a file"),
        "computed_field" => Refused("changes how a type is compiled"),
        "export" => Refused("changes the names of compiled code"),
        _ => return None,
    })
}

/// Options that change only how hard Lean tries or what it prints.
fn harmless_option(name: &str) -> bool {
    const ONE: [&str; 5] =
        ["maxHeartbeats", "maxRecDepth", "autoImplicit", "relaxedAutoImplicit", "exponentiation.threshold"];
    const BELOW: [&str; 6] = ["linter.", "pp.", "synthInstance.", "grind.", "simp.", "trace."];
    ONE.contains(&name) || BELOW.iter().any(|p| name.starts_with(p))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Code,
    Comment,
    Text,
}

/// Says of each character whether it is code, comment or inside of a string.
fn kinds(s: &[char]) -> Vec<Kind> {
    let mut k = vec![Kind::Code; s.len()];
    let at = |i: usize| s.get(i).copied().unwrap_or('\0');
    let in_word = |c: char| c.is_alphanumeric() || "_'!?".contains(c);
    let mut i = 0;
    while i < s.len() {
        let start = i;
        let kind = match s[i] {
            '-' if at(i + 1) == '-' => {
                while i < s.len() && s[i] != '\n' {
                    i += 1;
                }
                Kind::Comment
            }
            '/' if at(i + 1) == '-' => {
                let mut depth = 1;
                i += 2;
                while i < s.len() && depth > 0 {
                    match (s[i], at(i + 1)) {
                        ('/', '-') => (depth, i) = (depth + 1, i + 2),
                        ('-', '/') => (depth, i) = (depth - 1, i + 2),
                        _ => i += 1,
                    }
                }
                Kind::Comment
            }
            'r' if (i == 0 || !in_word(s[i - 1])) && (at(i + 1) == '"' || at(i + 1) == '#') => {
                let hashes = s[i + 1..].iter().take_while(|&&c| c == '#').count();
                if at(i + 1 + hashes) != '"' {
                    i += 1;
                    continue;
                }
                i += hashes + 2;
                while i < s.len()
                    && !(s[i] == '"' && s[i + 1..].iter().take(hashes).filter(|&&c| c == '#').count() == hashes)
                {
                    i += 1;
                }
                i += hashes + 1;
                Kind::Text
            }
            '"' => {
                i += 1;
                while i < s.len() && s[i] != '"' {
                    i += if s[i] == '\\' { 2 } else { 1 };
                }
                i += 1;
                Kind::Text
            }
            '\'' if (i == 0 || !in_word(s[i - 1])) && at(i + 1) == '\\' => {
                i += 3;
                while i < s.len() && s[i] != '\'' && s[i] != '\n' {
                    i += 1;
                }
                i += 1;
                Kind::Text
            }
            '\'' if (i == 0 || !in_word(s[i - 1])) && at(i + 2) == '\'' => {
                i += 3;
                Kind::Text
            }
            _ => {
                i += 1;
                continue;
            }
        };
        i = i.min(s.len());
        k[start..i].fill(kind);
    }
    k
}

/// The text with blanks for its comments, every other character in its place. Lean is given this and not the
/// original, so a word that was passed over because it stood in a comment is not there at all.
pub fn without_comments(text: &str) -> String {
    let s: Vec<char> = text.chars().collect();
    let k = kinds(&s);
    s.iter().zip(&k).map(|(&c, k)| if *k == Kind::Comment && c != '\n' { ' ' } else { c }).collect()
}

#[derive(Debug, PartialEq, Eq)]
pub enum Refusal {
    Forbidden(String),
    Refused(String),
}

/// Looks at a file of a candidate, which has no comments any more.
pub fn look(path: &str, text: &str) -> Result<(), Refusal> {
    let s: Vec<char> = text.chars().collect();
    let k = kinds(&s);
    let is_word = |c: char| c.is_alphanumeric() || "_'!?".contains(c);
    let mut line = 1;
    let mut i = 0;
    let mut refused = None;
    while i < s.len() {
        if s[i] == '\n' {
            line += 1;
        }
        if s[i].is_control() && !"\n\r\t".contains(s[i])
            || "\u{202a}\u{202b}\u{202c}\u{202d}\u{202e}\u{2066}\u{2067}\u{2068}\u{2069}\u{200b}\u{feff}".contains(s[i])
        {
            return Err(Refusal::Forbidden(format!(
                "{path}, line {line}: an invisible character, which can hide what a line says"
            )));
        }
        if !is_word(s[i]) {
            i += 1;
            continue;
        }
        let start = i;
        while i < s.len() && is_word(s[i]) {
            i += 1;
        }
        let word: String = s[start..i].iter().collect();
        // `0#w` is a number with its width. Behind a number too, Lean reads `#eval` and `#guard` as commands.
        let literal = start > 1 && is_word(s[start - 2]) && !["eval", "guard"].iter().any(|c| word.starts_with(c));
        if start > 0
            && s[start - 1] == '#'
            && k[start] == Kind::Code
            && !literal
            && !["check", "print", "synth", "reduce"].contains(&&*word)
        {
            refused.get_or_insert(format!("{path}, line {line}: `#{word}` {EVALUATES}; leave it out"));
        }
        match rule(&word) {
            Some(Rule::Forbidden(why)) if k[start] == Kind::Code => {
                return Err(Refusal::Forbidden(format!("{path}, line {line}: `{word}` {why}")));
            }
            Some(Rule::Refused(why)) if k[start] == Kind::Code => {
                refused.get_or_insert(format!("{path}, line {line}: `{word}` {why}; it is not allowed here"));
            }
            Some(_) => {
                refused
                    .get_or_insert(format!("{path}, line {line}: the word `{word}` is not allowed in a string either"));
            }
            None => {}
        }
        // What comes after the word, up to the next space, over all dots and quotes.
        let next: String = s[i..].iter().skip_while(|c| c.is_whitespace()).take_while(|c| !c.is_whitespace()).collect();
        if word == "set_option" {
            if next.starts_with("debug.") {
                return Err(Refusal::Forbidden(format!(
                    "{path}, line {line}: `set_option {next}` changes how Lean checks"
                )));
            }
            if !harmless_option(&next) {
                refused.get_or_insert(format!("{path}, line {line}: `set_option {next}` is not allowed here"));
            }
        }
        if word == "namespace" && (next == "Spec" || next.starts_with("Spec.") || next.starts_with("_root_.Spec")) {
            refused.get_or_insert(format!(
                "{path}, line {line}: the namespace Spec is closed; put everything into Solution"
            ));
        }
    }
    refused.map_or(Ok(()), |r| Err(Refusal::Refused(r)))
}

/// Whether the word stands in the code.
pub fn has_word(text: &str, wanted: &str) -> bool {
    let s: Vec<char> = text.chars().collect();
    let code: String = s.iter().zip(kinds(&s)).map(|(&c, k)| if k == Kind::Code { c } else { ' ' }).collect();
    code.split(|c: char| !(c.is_alphanumeric() || "_'!?".contains(c))).any(|w| w == wanted)
}

/// The modules a file imports. The text has no comments any more.
pub fn imports(path: &str, text: &str) -> Result<Vec<String>, String> {
    let mut found = Vec::new();
    let mut words = text.split_whitespace().peekable();
    while let Some(w) = words.peek().copied() {
        match w {
            "import" => {
                words.next();
                let m = words.next().unwrap_or_default();
                let good = |p: &str| !p.is_empty() && p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
                if ["all", "public", "meta"].contains(&m) || !m.split('.').all(good) {
                    return Err(format!("{path}: `import {m}` is not in the form `import A.B`"));
                }
                found.push(m.to_string());
            }
            "module" | "prelude" | "public" | "meta" => {
                return Err(format!("{path}: a file starts with plain imports; `{w}` is not supported here"));
            }
            _ => break,
        }
    }
    Ok(found)
}

pub fn module_of(path: &str) -> Option<String> {
    let m = path.strip_suffix(".lean")?;
    let good = |p: &str| {
        !p.is_empty()
            && !p.starts_with(|c: char| c.is_ascii_digit())
            && p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    };
    m.split('/').all(good).then(|| m.replace('/', "."))
}

/// The files of one root module in an order in which each comes after what it imports.
#[derive(Debug)]
pub struct Modules {
    /// Module name and path.
    pub order: Vec<(String, String)>,
    /// Imports from elsewhere.
    pub outside: BTreeSet<String>,
}

pub fn modules(root: &str, files: &BTreeMap<String, String>) -> Result<Modules, String> {
    let mut of = BTreeMap::new();
    let mut outside = BTreeSet::new();
    for (path, text) in files {
        let module = module_of(path)
            .filter(|m| m == root || m.starts_with(&format!("{root}.")))
            .ok_or_else(|| format!("{path}: only {root}.lean and files in {root}/ belong here"))?;
        of.insert(module, (path.clone(), imports(path, text)?));
    }
    if !of.contains_key(root) {
        return Err(format!("{root}.lean is missing"));
    }
    // Two names that differ in case only are one file on some systems.
    let lower: BTreeSet<String> = of.keys().map(|m| m.to_lowercase()).collect();
    if lower.len() != of.len() {
        return Err("two files differ only in upper and lower case".into());
    }
    let mut order = Vec::new();
    let mut state: BTreeMap<&str, bool> = BTreeMap::new();
    let mut stack = vec![(root, 0)];
    state.insert(root, false);
    while let Some((m, next)) = stack.pop() {
        let (path, wants) = &of[m];
        let Some(w) = wants.get(next) else {
            state.insert(m, true);
            order.push((m.to_string(), path.clone()));
            continue;
        };
        stack.push((m, next + 1));
        if let Some((w, _)) = of.get_key_value(w) {
            match state.get(&**w) {
                None => {
                    state.insert(w, false);
                    stack.push((w, 0));
                }
                Some(false) => return Err(format!("{path}: {w} is imported in a circle")),
                Some(true) => {}
            }
        } else if w == root || w.starts_with(&format!("{root}.")) {
            return Err(format!("{path}: there is no file for `import {w}`"));
        } else {
            outside.insert(w.clone());
        }
    }
    if let Some(m) = of.keys().find(|m| !state.contains_key(m.as_str())) {
        return Err(format!("{} is never imported from {root}.lean", of[m].0));
    }
    Ok(Modules { order, outside })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn see(text: &str) -> Result<(), Refusal> {
        look("Solution.lean", &without_comments(text))
    }

    #[test]
    fn comments_go_and_places_stay() {
        let t = "a -- axiom\n/- x /- y -/\n z -/ b \"--\" '\"' c -- d";
        let w = without_comments(t);
        assert_eq!(w, "a         \n            \n      b \"--\" '\"' c     ");
        assert_eq!(w.chars().count(), t.chars().count());
        assert_eq!(without_comments("r#\"a\"--\"# x' -- y"), "r#\"a\"--\"# x'     ");
        for odd in ["\"", "'", "r#\"", "/-", "\"\\", "'\\", "r\"", "r#", "--", "'\\x", "\"a\\"] {
            assert_eq!(without_comments(odd).chars().count(), odd.chars().count());
        }
    }

    #[test]
    fn words_that_are_not_allowed() {
        let forbidden = |t: &str| assert!(matches!(see(t), Err(Refusal::Forbidden(_))), "{t}: {:?}", see(t));
        for t in [
            "axiom x : False",
            "@[implemented_by foo] def x := 1",
            "@[«implemented_by» foo] def x := 1",
            "theorem t : 1 = 1 := by native_decide",
            "set_option debug.skipKernelTC true",
            "attribute [local csimp] foo",
            "Lean.sorryAx",
            "unsafe def x := 1",
            "def a\u{202e} := 1",
        ] {
            forbidden(t);
        }
        for t in [
            "#eval 1",
            "def x := 0#eval 1",
            "def x := 0#guard (1 + 1 == 2)",
            "def x := 0#guard_msgs in",
            "#guard_msgs in",
            "macro \"x\" : tactic => `(tactic| rfl)",
            "partial def f := f",
            "namespace Spec",
            "set_option compiler.x true",
            "set_option pp.all true in set_option compiler.x true in def a := 1",
            "set_option «pp.all» true",
            "def s := \"axiom\"",
            "def s := include_str \"/etc/passwd\"",
        ] {
            assert!(matches!(see(t), Err(Refusal::Refused(_))), "{t}: {:?}", see(t));
        }
    }

    #[test]
    fn words_that_are_fine() {
        for t in [
            "-- no axiom here\ndef x := 1",
            "/-- partial -/ def axiomatic := 1",
            "set_option maxHeartbeats 400000 in\ntheorem t : 1 = 1 := rfl",
            "#check Nat",
            "def x (w : Nat) := 0#w + 1#32",
            "open Spec",
            "theorem x : Spec.foo = 1 := by sorry",
        ] {
            assert_eq!(see(t), Ok(()), "{t}");
        }
    }

    #[test]
    fn modules_in_order() {
        let of =
            |f: &[(&str, &str)]| modules("Solution", &f.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect());
        let m = of(&[
            ("Solution.lean", "import Spec\nimport Solution.B"),
            ("Solution/A.lean", ""),
            ("Solution/B.lean", "import Solution.A\nimport Std.Data"),
        ])
        .unwrap();
        let names: Vec<&str> = m.order.iter().map(|x| &*x.0).collect();
        assert_eq!(names, ["Solution.A", "Solution.B", "Solution"]);
        assert_eq!(m.outside.iter().map(|s| &**s).collect::<Vec<_>>(), ["Spec", "Std.Data"]);
        for bad in [
            &[("Solution.lean", "import Solution.A"), ("Solution/A.lean", "import Solution")][..],
            &[("Solution.lean", "import Solution.A")],
            &[("Other.lean", "")],
            &[("Solution.lean", ""), ("Spec.lean", "")],
            &[("Solution.lean", ""), ("Solution/A.lean", "")],
            &[("Solution.lean", "import all Spec")],
            &[("Solution.lean", "module\nimport Spec")],
            &[
                ("Solution.lean", "import Solution.A import Solution.a"),
                ("Solution/A.lean", ""),
                ("Solution/a.lean", ""),
            ],
        ] {
            assert!(of(bad).is_err(), "{bad:?}");
        }
    }
}
