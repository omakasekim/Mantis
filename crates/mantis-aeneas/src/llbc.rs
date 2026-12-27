//! What Charon says about a program, where Mantis looks at it before Aeneas does.
//!
//! Aeneas writes the texts of a program into a Lean file and does not escape their quotes, so what follows one would be
//! Lean. Therefore a text passes only if Lean reads it as the same text.

/// Programs of the usual kind come to 60. This is not so deep that going through it needs much stack.
const DEEPEST: usize = 400;
/// Why `Json::read` can fail because of the program.
pub const DEEP: &str = "it is nested too deeply";
/// What Aeneas does not write: the source, and comments and attributes.
const NOT_WRITTEN: [&str; 3] = ["contents", "source_text", "attributes"];

/// JSON, with each part as it stands in the file.
#[derive(Debug)]
pub struct Json<'a> {
    kind: Kind<'a>,
}

#[derive(Debug)]
enum Kind<'a> {
    /// A number, `true`, `false` or `null`.
    Plain,
    /// What stands between the quotes, as it stands there.
    Text(&'a str),
    List(Vec<Json<'a>>),
    Object(Vec<(&'a str, Json<'a>)>),
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Reader<'a> {
    fn next(&mut self) -> Option<u8> {
        while let Some(b' ' | b'\n' | b'\r' | b'\t') = self.text.as_bytes().get(self.at) {
            self.at += 1;
        }
        self.text.as_bytes().get(self.at).copied()
    }

    fn take(&mut self, wanted: u8) -> Result<(), String> {
        if self.next() != Some(wanted) {
            return Err(format!("`{}` is missing at {}", char::from(wanted), self.at));
        }
        self.at += 1;
        Ok(())
    }

    fn string(&mut self) -> Result<&'a str, String> {
        self.take(b'"')?;
        let from = self.at;
        loop {
            match self.text.as_bytes().get(self.at) {
                Some(b'"') => break,
                Some(b'\\') => self.at += 2,
                Some(_) => self.at += 1,
                None => return Err("a text has no end".into()),
            }
        }
        self.at += 1;
        Ok(&self.text[from..self.at - 1])
    }

    fn value(&mut self, depth: usize) -> Result<Json<'a>, String> {
        if depth > DEEPEST {
            return Err(DEEP.into());
        }
        let first = self.next();
        let kind = match first {
            Some(b'"') => Kind::Text(self.string()?),
            Some(b'[') => {
                self.at += 1;
                let mut all = Vec::new();
                while self.next() != Some(b']') {
                    if !all.is_empty() {
                        self.take(b',')?;
                    }
                    all.push(self.value(depth + 1)?);
                }
                self.at += 1;
                Kind::List(all)
            }
            Some(b'{') => {
                self.at += 1;
                let mut all = Vec::new();
                while self.next() != Some(b'}') {
                    if !all.is_empty() {
                        self.take(b',')?;
                        self.next();
                    }
                    let key = self.string()?;
                    self.take(b':')?;
                    all.push((key, self.value(depth + 1)?));
                }
                self.at += 1;
                Kind::Object(all)
            }
            Some(_) => {
                let rest = &self.text.as_bytes()[self.at..];
                let long = rest.iter().take_while(|b| b.is_ascii_alphanumeric() || b"+-.".contains(b)).count();
                if long == 0 {
                    return Err(format!("something that is not JSON at {}", self.at));
                }
                self.at += long;
                Kind::Plain
            }
            None => return Err("the end is missing".into()),
        };
        Ok(Json { kind })
    }
}

impl<'a> Json<'a> {
    pub fn read(text: &'a str) -> Result<Json<'a>, String> {
        let mut r = Reader { text, at: 0 };
        let j = r.value(0)?;
        match r.next() {
            None => Ok(j),
            Some(_) => Err(format!("something follows after the end, at {}", r.at)),
        }
    }
}

/// The first character that Lean would not read as what it is in the program, or text, if there are `texts` in the
/// Lean file.
pub fn unwritable(j: &Json, texts: bool) -> Option<String> {
    find(j, "", texts)
}

fn find(j: &Json, key: &str, texts: bool) -> Option<String> {
    match &j.kind {
        Kind::Plain => None,
        Kind::Text(t) => {
            // A quote, a backslash and a control character have a backslash before them in JSON.
            let fine = match key {
                "Char" => *t == "\\\"" || *t == "\\n" || (*t != "'" && !t.contains('\\') && t.is_ascii()),
                _ => !texts || (!t.contains('\\') && t.is_ascii()),
            };
            (!fine).then(|| t.to_string())
        }
        Kind::List(all) => all.iter().find_map(|x| find(x, key, texts)),
        Kind::Object(all) => all.iter().filter(|(k, _)| !NOT_WRITTEN.contains(k)).find_map(|(k, v)| find(v, k, texts)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_is_read() {
        let t = r#" {"a": [1, -2.5e3, "x\"y", null], "b" : {"c":true} , "d":[], "e":{}} "#;
        let j = Json::read(t).unwrap();
        let Kind::Object(all) = &j.kind else { panic!("{j:?}") };
        assert_eq!(all.iter().map(|(k, _)| *k).collect::<Vec<_>>(), ["a", "b", "d", "e"]);
        let Kind::List(a) = &all[0].1.kind else { panic!("{j:?}") };
        assert!(matches!(a[..], [_, _, Json { kind: Kind::Text("x\\\"y") }, Json { kind: Kind::Plain }]), "{a:?}");
        for bad in ["", "{", "[1", "[1 2]", "{\"a\"}", "{\"a\":}", "\"a", "\"a\\", "[1] 2", "{,}", "@", "{1:2}"] {
            assert!(Json::read(bad).is_err(), "{bad}");
        }
        assert_eq!(Json::read(&"[".repeat(1_000_000)).unwrap_err(), DEEP);
    }

    #[test]
    fn texts_that_lean_reads_differently() {
        let say = |t: &str| unwritable(&Json::read(t).unwrap(), true);
        for fine in [
            r#"{"Str":"plain text / with - all [of] 'it' {x}"}"#,
            r#"{"contents":"a \"b\"","source_text":"\\","attributes":[{"DocComment":"\"-/"}]}"#,
            r#"[{"Char":"a"},{"Char":"\""},{"Char":"\n"}]"#,
        ] {
            assert_eq!(say(fine), None, "{fine}");
        }
        for bad in [
            r#"{"kind":{"Str":"a\"b"}}"#,
            r#"[[{"Str":"a\\b"}]]"#,
            r#"{"Str":"a\nb"}"#,
            r#"{"Str":"ä"}"#,
            r#"{"Char":"'"}"#,
            r#"{"Char":"\\"}"#,
            r#"{"Char":"ä"}"#,
            r#"{"Something":{"new":"\u0000"}}"#,
        ] {
            assert!(say(bad).is_some(), "{bad}");
            assert_eq!(unwritable(&Json::read(bad).unwrap(), false).is_some(), bad.contains("Char"), "{bad}");
        }
    }
}
