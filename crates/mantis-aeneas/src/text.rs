//! What is looked at in the text of the Rust program, token by token, before it is translated.
//!
//! The claim is about what Aeneas made of the program. So everything is refused with which a program could be one
//! thing to Aeneas and another to the compiler, and what Aeneas is known to pass over.

use std::str::FromStr;

use proc_macro2::{Delimiter, TokenStream, TokenTree};

const ATTRIBUTES: [&str; 6] = ["derive", "inline", "must_use", "allow", "doc", "non_exhaustive"];

/// No honest program has these; the rest is refused with a hint.
fn forbidden(w: &str) -> bool {
    ["charon", "aeneas"].contains(&w)
}

fn refused(w: &str) -> Option<&'static str> {
    Some(match w {
        "unsafe" | "asm" | "global_asm" | "naked_asm" | "extern" => "Aeneas can only speak about safe Rust",
        "cfg" | "cfg_attr" | "cfg_select" => {
            "the program that is translated could differ from the one that is compiled"
        }
        "debug_assert" | "debug_assert_eq" | "debug_assert_ne" => "it is there in some builds only; use `assert!`",
        "include" | "include_str" | "include_bytes" | "env" | "option_env" => "it reads something from outside",
        "macro_rules" | "macro" => "code that a macro makes cannot be read from the text",
        "Drop" => "Aeneas leaves out what a type does when it is dropped",
        "static" | "thread_local" => "state that outlives a call is not in the translation",
        "no_mangle" | "export_name" | "link_section" => "it goes around the compiler",
        "async" | "await" => "Aeneas does not translate it",
        _ => return None,
    })
}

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

/// The outer error is for what no honest candidate writes.
pub fn look(path: &str, text: &str) -> Result<Result<(), String>, String> {
    let hidden = |c: char| {
        (c.is_control() && !"\n\r\t".contains(c))
            || ('\u{202a}'..='\u{202e}').contains(&c)
            || ('\u{2066}'..='\u{2069}').contains(&c)
            || c == '\u{200b}'
    };
    if text.contains(hidden) {
        return Err(format!("{path}: an invisible character, which can hide what a line says"));
    }
    // Texts and comments may come out in the Lean file; these begin and end a comment there.
    for mark in ["-/", "/-"] {
        if let Some(at) = text.find(mark) {
            let line = text[..at].matches('\n').count() + 1;
            return Ok(Err(format!("{path}, line {line}: `{mark}` may not stand here, not even in a comment")));
        }
    }
    if !depth_ok(text) {
        return Ok(Err(format!("{path}: brackets are nested too deeply")));
    }
    let tokens = match TokenStream::from_str(text) {
        Ok(t) => t,
        Err(e) => return Ok(Err(format!("{path}, line {}: this is not Rust: {e}", e.span().start().line))),
    };
    walk(path, tokens)
}

fn walk(path: &str, tokens: TokenStream) -> Result<Result<(), String>, String> {
    let all: Vec<TokenTree> = tokens.into_iter().collect();
    for (i, t) in all.iter().enumerate() {
        let at = format!("{path}, line {}", t.span().start().line);
        match t {
            TokenTree::Ident(id) => {
                let w = id.to_string();
                if forbidden(w.trim_start_matches("r#")) {
                    return Err(format!("{at}: `{w}` gives orders to the translator"));
                }
                if w.starts_with("r#") || !w.is_ascii() {
                    return Ok(Err(format!("{at}: `{w}`: names are written in plain letters, digits and `_`")));
                }
                if let Some(why) = refused(&w) {
                    return Ok(Err(format!("{at}: `{w}` cannot be used: {why}")));
                }
            }
            TokenTree::Punct(p) if p.as_char() == '#' => {
                let inner = matches!(all.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!');
                let Some(TokenTree::Group(g)) = all.get(i + 1 + usize::from(inner)) else { continue };
                if g.delimiter() != Delimiter::Bracket {
                    continue;
                }
                let name = match g.stream().into_iter().next() {
                    Some(TokenTree::Ident(id)) => id.to_string(),
                    _ => String::new(),
                };
                if forbidden(&name) || name == "verify" {
                    return Err(format!("{at}: the attribute `{name}` gives orders to the translator"));
                }
                if !ATTRIBUTES.contains(&&*name) {
                    return Ok(Err(format!(
                        "{at}: `{name}` cannot be used as an attribute; allowed are {}",
                        ATTRIBUTES.join(", ")
                    )));
                }
            }
            TokenTree::Literal(l) => {
                let s = l.to_string();
                let text = s.contains(['"', '\'']);
                if text && !s.chars().all(|c| c.is_ascii_graphic() || c == ' ') {
                    return Ok(Err(format!("{at}: a text may only have plain ASCII characters")));
                }
                if text
                    && s.trim_matches(['b', 'c']).get(1..s.len().saturating_sub(1)).is_some_and(|b| b.contains('\\'))
                {
                    return Ok(Err(format!("{at}: a text may not have `\\` in it")));
                }
            }
            TokenTree::Group(g) => {
                if let Err(e) = walk(path, g.stream())? {
                    return Ok(Err(e));
                }
            }
            TokenTree::Punct(_) => {}
        }
    }
    Ok(Ok(()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_passes() {
        for good in [
            "",
            "/// Adds.\n#[inline] pub fn f(a: u8) -> u8 { a.wrapping_add(1) }",
            "#![allow(dead_code)]\n#[derive(Clone, Copy)] pub struct P { pub x: u8 }",
            "pub fn f() { assert!(1 < 2, \"no\"); }",
            "pub fn f<'a>(x: &'a [u8]) -> &'a [u8] { x }",
            "pub fn f() -> char { 'x' }",
        ] {
            assert_eq!(look("program.rs", good), Ok(Ok(())), "{good}");
        }
    }

    #[test]
    fn what_does_not() {
        for bad in [
            "#[charon::opaque] fn f() {}",
            "#[aeneas::rename(\"g\")] fn f() {}",
            "#[allow(dead_code, charon::opaque)] fn f() {}",
            "fn f() { let \u{202e}x = 1; }",
        ] {
            assert!(look("program.rs", bad).is_err(), "{bad}");
        }
        for bad in [
            "fn f() { unsafe { } }",
            "#[cfg(test)] fn f() {}",
            "fn f() -> bool { cfg!(debug_assertions) }",
            "#[cfg_attr(a, b)] fn f() {}",
            "fn f() { debug_assert!(false); }",
            "struct S; impl Drop for S { fn drop(&mut self) { loop {} } }",
            "macro_rules! m { () => {} }",
            "#[rustfmt::skip] fn f() {}",
            "#[repr(C)] struct S;",
            "/// -/ axiom x : False /-\nfn f() {}",
            "// -/\nfn f() {}",
            "fn r#fn() {}",
            "fn größe() {}",
            "fn f() -> &'static str { \"a\\\"b\" }",
            "fn f() -> &'static str { \"\u{e4}\" }",
            "static X: u8 = 1;",
            "fn f( {",
        ] {
            assert!(matches!(look("program.rs", bad), Ok(Err(_))), "{bad}");
        }
        assert!(matches!(look("program.rs", &"(".repeat(100_000)), Ok(Err(_))));
    }
}
