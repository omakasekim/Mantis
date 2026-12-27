//! A second translation of a program, with other names.
//!
//! A name of the program can hide another one from Lean, one of the library or a second one of the program: a method
//! `ok` the `ok` of the translation, a variable the module of the same name. Then the text means something else than
//! the translator meant. In the second text the names are such that nothing else has them, so nothing is hidden there.
//! What Lean makes of the two texts has to be the same, but for these names.

use mantis_core::sha256;

#[derive(Clone, Debug)]
pub struct Twin {
    pub lean: String,
    /// Each definition below `program`: its name in the first text, and in this one.
    pub names: Vec<(String, String)>,
    pub mark: Mark,
}

/// What a name in the second text has more than in the first: something that depends on the whole program, so that no
/// text in the program can have it, a number, and `q`. The letters after digits are needed: Aeneas calls a variable that
/// has no name by the first letters of the words in the name of its type, `ok` for an `OpenKey`. For Aeneas a letter
/// after a digit begins a word, so this name is another one as well.
#[derive(Clone, Debug)]
pub struct Mark(String);

impl Mark {
    pub fn of(program: &str) -> Mark {
        // The digit in front stays as it is where a translator writes `my_name` as `MyName`.
        Mark(format!("0zq{}n", &sha256(program.as_bytes())[..20]))
    }

    pub fn with(&self, number: usize) -> String {
        format!("{}{number}q", self.0)
    }

    /// The text with the names of the first.
    pub fn remove(&self, text: &str) -> String {
        let mut parts = text.split(&self.0);
        let mut out = parts.next().unwrap_or_default().to_string();
        for p in parts {
            let rest = p.trim_start_matches(|c: char| c.is_ascii_digit());
            out += rest.strip_prefix('q').unwrap_or(rest);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_mark_goes_again() {
        let m = Mark::of("fn f() {}");
        assert_ne!(m.with(1), Mark::of("fn g() {}").with(1));
        let text = format!("P{}.ok{}1 and x", m.with(3), m.with(14));
        assert_eq!(m.remove(&text), "P.ok1 and x");
        assert_eq!(m.remove("plain"), "plain");
        assert_eq!(m.remove(&m.0), "");
    }
}
