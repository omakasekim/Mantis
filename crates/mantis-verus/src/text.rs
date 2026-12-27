//! What is looked at in the text of a candidate and of a specification, token by token.
//!
//! Verus is run with `--no-cheating`, which refuses most of this by itself. The list here is made the other way
//! round where that is possible: only attributes that are known to be harmless pass. And everything has to stand
//! inside of `verus! { }`, because Verus does not look at what stands outside.

use std::str::FromStr;

use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};

#[derive(Debug, PartialEq, Eq)]
pub enum Refusal {
    Forbidden(String),
    Refused(String),
}

fn forbidden_word(w: &str) -> Option<&'static str> {
    Some(match w {
        "assume"
        | "assume_"
        | "assume_new"
        | "assume_new_fallback"
        | "admit"
        | "admit_"
        | "axiom"
        | "proof_from_false" => "claims something without a proof",
        "assume_specification"
        | "external_fn_specification"
        | "external_type_specification"
        | "external_trait_specification"
        | "external_trait_extension" => "claims something about code nobody has looked at",
        "external" | "external_body" | "external_fn" | "external_derive" => "keeps code from being looked at",
        "unsafe" | "transmute" | "asm" | "global_asm" => "leaves what Verus knows about Rust",
        "inline_air_stmt" | "no_mangle" | "export_name" | "link_section" => "goes around the verifier",
        _ => return None,
    })
}

fn refused_word(w: &str) -> Option<&'static str> {
    Some(match w {
        // Verus itself proposes the first of these when a loop has no `decreases`, so it is no sign of bad will.
        "exec_allows_no_decreases_clause" | "assume_termination" => "lets a function run for ever",
        "macro_rules" => "makes code that cannot be read from the text",
        "include" | "include_str" | "include_bytes" | "env" | "option_env" => "reads something from outside",
        "cfg" | "cfg_attr" => "lets the program that is verified differ from the one that is compiled",
        "global" => "claims something about the machine",
        "extern" => "brings in code from elsewhere",
        "uninterp" => "names something without saying what it is",
        "static" | "thread_local" => "is state that outlives a call",
        // Who takes the same lock twice waits for ever. vstd says of its lock only what holds after the waiting, so
        // that such a function meets any specification.
        "rwlock" | "RwLock" => "can wait for ever, which Verus does not notice",
        _ => return None,
    })
}

/// Attributes of Verus that change how a proof is looked for, or make a claim smaller and never larger.
const VERIFIER: [&str; 9] = [
    "loop_isolation",
    "rlimit",
    "spinoff_prover",
    "inline",
    "opaque",
    "reject_recursive_types",
    "type_invariant",
    "allow_in_spec",
    "auto_reveal_strictness",
];

const ATTRIBUTES: [&str; 8] = ["derive", "allow", "inline", "trigger", "auto", "doc", "must_use", "via_fn"];

const DERIVES: [&str; 7] = ["Clone", "Copy", "PartialEq", "Eq", "Structural", "StructuralEq", "Debug"];

pub struct Tokens {
    pub top: Vec<TokenTree>,
}

fn line(t: &TokenTree) -> usize {
    t.span().start().line
}

fn word(t: &TokenTree) -> Option<String> {
    match t {
        TokenTree::Ident(i) => Some(i.to_string().trim_start_matches("r#").to_string()),
        _ => None,
    }
}

fn is(t: Option<&TokenTree>, c: char) -> bool {
    matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == c)
}

/// Groups in groups, without recursion that a hostile file could make too deep.
fn depth_ok(text: &str) -> bool {
    let (mut depth, mut most) = (0usize, 0usize);
    for c in text.bytes() {
        match c {
            b'(' | b'[' | b'{' => {
                depth += 1;
                most = most.max(depth);
            }
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    most < 400
}

pub fn read(path: &str, text: &str) -> Result<Tokens, Refusal> {
    let bad = |c: char| {
        (c.is_control() && !"\n\r\t".contains(c))
            || ('\u{202a}'..='\u{202e}').contains(&c)
            || ('\u{2066}'..='\u{2069}').contains(&c)
            || c == '\u{200b}'
    };
    if text.contains(bad) {
        return Err(Refusal::Forbidden(format!("{path}: an invisible character, which can hide what a line says")));
    }
    if !depth_ok(text) {
        return Err(Refusal::Refused(format!("{path}: brackets are nested too deeply")));
    }
    let tokens = TokenStream::from_str(text).map_err(|e| {
        let at = e.span().start();
        Refusal::Refused(format!("{path}, line {}: this is not Rust: {e}", at.line))
    })?;
    Ok(Tokens { top: tokens.into_iter().collect() })
}

/// The content of `verus! { }`. Beside it there may be only `use`, and in the beginning attributes of the file.
pub fn body(path: &str, tokens: &Tokens) -> Result<Group, Refusal> {
    let t = &tokens.top;
    let mut found: Option<Group> = None;
    let mut i = 0;
    while i < t.len() {
        match word(&t[i]).as_deref() {
            Some("use") => {
                while i < t.len() && !is(t.get(i), ';') {
                    i += 1;
                }
                i += 1;
            }
            Some("verus") if is(t.get(i + 1), '!') => match t.get(i + 2) {
                Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace && found.is_none() => {
                    found = Some(g.clone());
                    i += 3;
                }
                _ => {
                    return Err(Refusal::Refused(format!(
                        "{path}, line {}: there has to be one `verus! {{ }}`",
                        line(&t[i])
                    )));
                }
            },
            _ => {
                return Err(Refusal::Refused(format!(
                    "{path}, line {}: only `use` may stand outside of `verus! {{ }}`: Verus does not look at the rest",
                    line(&t[i])
                )));
            }
        }
    }
    found.ok_or_else(|| Refusal::Refused(format!("{path}: there is no `verus! {{ }}` in it")))
}

/// Looks at every token. `spec` is for the text of a person, which may do a little more.
pub fn look(path: &str, tokens: &Tokens) -> Result<(), Refusal> {
    let mut refused = None;
    let mut todo = vec![tokens.top.clone()];
    while let Some(list) = todo.pop() {
        for (i, t) in list.iter().enumerate() {
            if let TokenTree::Group(g) = t {
                let inside: Vec<TokenTree> = g.stream().into_iter().collect();
                let hash = is(i.checked_sub(1).and_then(|j| list.get(j)), '#')
                    || (is(i.checked_sub(1).and_then(|j| list.get(j)), '!')
                        && is(i.checked_sub(2).and_then(|j| list.get(j)), '#'));
                if g.delimiter() == Delimiter::Bracket
                    && hash
                    && let Err(e) = attribute(path, &inside)
                {
                    match e {
                        Refusal::Forbidden(_) => return Err(e),
                        Refusal::Refused(w) => _ = refused.get_or_insert(w),
                    }
                }
                todo.push(inside);
                continue;
            }
            let Some(w) = word(t) else { continue };
            if let Some(why) = forbidden_word(&w) {
                return Err(Refusal::Forbidden(format!("{path}, line {}: `{w}` {why}", line(t))));
            }
            let lifetime = w == "static" && is(i.checked_sub(1).and_then(|j| list.get(j)), '\'');
            if let Some(why) = refused_word(&w)
                && !lifetime
            {
                refused.get_or_insert(format!("{path}, line {}: `{w}` {why}; it is not allowed here", line(t)));
            }
            // It runs where the text does not say so. Verus does not see that a `drop` which makes a value of its own
            // type never ends.
            if w == "Drop" && matches!(list.get(i + 1).and_then(word).as_deref(), Some("for" | "as")) {
                refused.get_or_insert(format!(
                    "{path}, line {}: `Drop` is not allowed here, because Verus does not see whether what it does ends",
                    line(t)
                ));
            }
            // `mod x;` would read another file.
            if w == "mod" && is(list.get(i + 2), ';') {
                refused.get_or_insert(format!("{path}, line {}: everything has to be in this one file", line(t)));
            }
        }
    }
    refused.map_or(Ok(()), |r| Err(Refusal::Refused(r)))
}

fn attribute(path: &str, inside: &[TokenTree]) -> Result<(), Refusal> {
    let Some(first) = inside.first() else { return Ok(()) };
    let name = word(first).unwrap_or_default();
    let no = |what: &str| {
        Err(Refusal::Refused(format!("{path}, line {}: the attribute `{what}` is not allowed here", line(first))))
    };
    if name == "verifier" {
        let second = inside.get(3).and_then(word).unwrap_or_default();
        if is(inside.get(1), ':') && is(inside.get(2), ':') && VERIFIER.contains(&&*second) {
            return Ok(());
        }
        // `external_body` and its like are found by their name wherever they stand.
        let text: String = inside.iter().map(|t| t.to_string()).collect();
        return no(&text);
    }
    if name == "derive"
        && let Some(TokenTree::Group(g)) = inside.get(1)
        && let Some(bad) = g.stream().into_iter().filter_map(|t| word(&t)).find(|w| !DERIVES.contains(&&**w))
    {
        return no(&format!("derive({bad})"));
    }
    let path_follows = is(inside.get(1), ':');
    if ATTRIBUTES.contains(&&*name) && !path_follows { Ok(()) } else { no(&name) }
}

/// A function that the trait of the specification asks for.
#[derive(Clone, Debug)]
pub struct Method {
    pub name: String,
    /// `spec`, `proof` or `exec`.
    pub mode: String,
    pub params: String,
    /// `r: u64`, or nothing.
    pub returns: Option<(String, String)>,
    pub requires: Option<String>,
    pub ensures: Option<String>,
    pub generic: bool,
}

fn text(t: &[TokenTree]) -> String {
    t.iter().cloned().collect::<TokenStream>().to_string()
}

const CLAUSES: [&str; 11] = [
    "requires",
    "ensures",
    "recommends",
    "decreases",
    "no_unwind",
    "opens_invariants",
    "returns",
    "when",
    "via",
    "default_ensures",
    "invariant",
];

/// The functions of `pub trait Required` in the body of a specification.
pub fn required(path: &str, body: &Group) -> Result<Vec<Method>, String> {
    let t: Vec<TokenTree> = body.stream().into_iter().collect();
    let at = (0..t.len())
        .find(|&i| {
            word(&t[i]).as_deref() == Some("trait") && t.get(i + 1).and_then(word).as_deref() == Some("Required")
        })
        .ok_or_else(|| {
            format!("{path} has to define `pub trait Required`, with a function for each thing that is asked for")
        })?;
    if at == 0 || word(&t[at - 1]).as_deref() != Some("pub") {
        return Err(format!("{path}: the trait Required has to be `pub`"));
    }
    if (0..t.len()).filter(|&i| word(&t[i]).as_deref() == Some("impl")).any(|i| {
        t[i..]
            .iter()
            .take_while(|x| !matches!(x, TokenTree::Group(g) if g.delimiter() == Delimiter::Brace))
            .any(|x| word(x).as_deref() == Some("Required"))
    }) {
        return Err(format!("{path}: the specification must not implement Required itself"));
    }
    let Some(TokenTree::Group(g)) = t.get(at + 2) else {
        return Err(format!("{path}: the trait Required has no parameters and no traits above it"));
    };
    let t: Vec<TokenTree> = g.stream().into_iter().collect();
    let mut all = Vec::new();
    let mut i = 0;
    let mut mode = "exec";
    while i < t.len() {
        let w = word(&t[i]);
        match w.as_deref() {
            Some("spec") => mode = "spec",
            Some("proof") => mode = "proof",
            Some("fn") => {
                let start = i;
                // It ends with a semicolon, or with its body.
                let end = (i..t.len()).find(|&j| is(t.get(j), ';') || is_body(&t, start, j)).unwrap_or(t.len());
                let m = method(&t[start..end], mode)
                    .ok_or_else(|| format!("{path}, line {}: this function cannot be read", line(&t[start])))?;
                if matches!(t.get(end), Some(TokenTree::Group(_))) {
                    return Err(format!(
                        "{path}, line {}: `{}` has a body in the trait, which a candidate could replace. Put it in front of the trait \
                         and leave only what a candidate has to give",
                        line(&t[start]),
                        m.name
                    ));
                }
                if t[start..end].iter().any(|x| word(x).as_deref() == Some("default_ensures")) {
                    return Err(format!(
                        "{path}, line {}: `default_ensures` binds no candidate; use `ensures`",
                        line(&t[start])
                    ));
                }
                all.push(m);
                mode = "exec";
                i = end;
            }
            Some("type" | "const") => {
                return Err(format!("{path}, line {}: Required may have functions only", line(&t[i])));
            }
            _ => {}
        }
        i += 1;
    }
    if !all.iter().any(|m| m.mode != "spec") {
        return Err(format!("{path}: the trait Required asks for nothing"));
    }
    Ok(all)
}

/// Whether the block at `j` is the body of the function that starts at `start`: a block that no clause and no
/// operator leads to, after the parameters.
fn is_body(t: &[TokenTree], start: usize, j: usize) -> bool {
    let TokenTree::Group(g) = &t[j] else { return false };
    if g.delimiter() != Delimiter::Brace || j <= start + 2 {
        return false;
    }
    // `match x { }`, `if c { } else { }` in a clause: what comes after a body is the next function or nothing.
    matches!(
        t.get(j + 1).and_then(word).as_deref(),
        None | Some("fn" | "spec" | "proof" | "open" | "closed" | "pub" | "exec")
    ) && !is(t.get(j + 1), ',')
        && !is(t.get(j + 1), ';')
        && !matches!(t.get(j + 1), Some(TokenTree::Punct(p)) if "=&|<>+-.*/".contains(p.as_char()))
}

fn method(t: &[TokenTree], mode: &str) -> Option<Method> {
    let name = word(t.get(1)?)?;
    let params_at =
        t.iter().position(|x| matches!(x, TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis))?;
    let TokenTree::Group(params) = &t[params_at] else { return None };
    let clause = |i: usize| t.get(i).and_then(word).filter(|w| CLAUSES.contains(&&**w));
    let first_clause = (params_at + 1..t.len()).find(|&i| clause(i).is_some()).unwrap_or(t.len());
    let mut returns = None;
    if is(t.get(params_at + 1), '-') && is(t.get(params_at + 2), '>') {
        let r = &t[params_at + 3..first_clause];
        returns = Some(match r {
            [TokenTree::Group(g)] if g.delimiter() == Delimiter::Parenthesis => {
                let inside: Vec<TokenTree> = g.stream().into_iter().collect();
                if is(inside.get(1), ':') && !is(inside.get(2), ':') {
                    (inside[0].to_string(), text(&inside[2..]))
                } else {
                    ("_result".into(), text(r))
                }
            }
            _ => ("_result".into(), text(r)),
        });
    }
    let part = |which: &str| {
        let a = (first_clause..t.len()).find(|&i| clause(i).as_deref() == Some(which))?;
        let b = (a + 1..t.len()).find(|&i| clause(i).is_some()).unwrap_or(t.len());
        Some(text(&t[a + 1..b]).trim().trim_end_matches(',').to_string()).filter(|s| !s.is_empty())
    };
    Some(Method {
        name,
        mode: mode.into(),
        params: params.stream().to_string(),
        returns,
        requires: part("requires"),
        ensures: part("ensures"),
        generic: is(t.get(2), '<'),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn see(text: &str) -> Result<(), Refusal> {
        let t = read("solution.rs", text)?;
        body("solution.rs", &t)?;
        look("solution.rs", &t)
    }

    #[test]
    fn what_is_refused() {
        for t in [
            "verus! { fn f() { assume(false); } }",
            "verus! { fn f() { proof { admit(); } } }",
            "verus! { fn f() { r#assume(false); } }",
            "verus! { #[verifier::external_body] fn f() {} }",
            "verus! { #[verifier(external_body)] fn f() {} }",
            "verus! { #![verifier::external] }",
            "verus! { broadcast axiom fn f() ensures false; }",
            "verus! { fn f() { unsafe { } } }",
            "verus! { fn f()\u{202e} { } }",
        ] {
            assert!(matches!(see(t), Err(Refusal::Forbidden(_))), "{t}: {:?}", see(t));
        }
        for t in [
            "",
            "verus! { #[verifier::exec_allows_no_decreases_clause] fn f() { } }",
            "fn f() {}",
            "verus! { } verus! { }",
            "verus! { } impl Required for Solution { }",
            "verus! { #[cfg(verus_only)] fn f() {} }",
            "verus! { #[cfg_attr(all(), x)] fn f() {} }",
            "verus! { #[verifier::accept_recursive_types(T)] struct S<T>(T); }",
            "verus! { #[verus::internal(x)] fn f() {} }",
            "verus! { #[path = \"x\"] mod a; }",
            "verus! { global size_of usize == 4; }",
            "verus! { fn f() { include!(\"x\"); } }",
            "verus! { #[derive(Hash)] struct S; }",
            "verus! { fn f( }",
            "macro_rules! a { () => { } } verus! { }",
            "verus! { impl core::ops::Drop for S { fn drop(&mut self) { } } }",
            "verus! { impl r#Drop for S { fn drop(&mut self) { } } }",
            "use core::ops::Drop as D; verus! { }",
            "use vstd::r#rwlock as l; verus! { }",
        ] {
            assert!(matches!(see(t), Err(Refusal::Refused(_))), "{t}: {:?}", see(t));
        }
        let deep = format!("verus! {{ {}{} }}", "(".repeat(100_000), ")".repeat(100_000));
        assert!(matches!(see(&deep), Err(Refusal::Refused(_))));
    }

    #[test]
    fn what_passes() {
        for t in [
            "use vstd::prelude::*;\nverus! { // assume\n #[verifier::loop_isolation(false)] fn f(x: &'static str) { let s = \"assume\"; } }",
            "verus! { #[derive(Clone, Copy)] pub struct S { a: u8 } mod x { use super::*; } }",
        ] {
            assert_eq!(see(t), Ok(()), "{t}");
        }
    }

    fn methods(text: &str) -> Result<Vec<Method>, String> {
        let t = read("spec.rs", text).unwrap();
        required("spec.rs", &body("spec.rs", &t).unwrap())
    }

    #[test]
    fn the_trait_is_read() {
        let m = methods(
            "verus! { pub open spec fn a(x: int) -> int { x } pub trait Required { spec fn s(&self) -> int; \
             fn f(a: u8, b: &[u8]) -> (r: u8) requires a < 3, b.len() > 0, ensures match r { 0 => true, _ => r == a }, r < 3; \
             proof fn p(n: nat) ensures n >= 0; fn g(); } }",
        )
        .unwrap();
        let names: Vec<_> = m.iter().map(|m| (&*m.name, &*m.mode)).collect();
        assert_eq!(names, [("s", "spec"), ("f", "exec"), ("p", "proof"), ("g", "exec")]);
        assert_eq!(m[1].returns.as_ref().unwrap().0, "r");
        assert!(
            m[1].requires.as_ref().unwrap().contains("a < 3") && m[1].ensures.as_ref().unwrap().contains("match r")
        );
        for bad in [
            "verus! { }",
            "verus! { trait Required { fn f(); } }",
            "verus! { pub trait Required { } }",
            "verus! { pub trait Required { spec fn s() -> int; } }",
            "verus! { pub trait Required { spec fn s() -> bool { true } fn f() -> (r: u8) ensures Self::s(); } }",
            "verus! { pub trait Required { fn f() -> (r: u8) ensures r == 1; open spec fn s() -> bool { true } } }",
            "verus! { pub trait Required { fn f() -> (r: u8) default_ensures r == 1; } }",
            "verus! { pub trait Required { type T; fn f(); } }",
            "verus! { pub trait Required: Sized { fn f(); } }",
            "verus! { pub trait Required { fn f(); } impl Required for u8 { fn f() {} } }",
        ] {
            assert!(methods(bad).is_err(), "{bad}");
        }
    }
}
