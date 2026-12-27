//! What Charon says about a program, where Mantis looks at it before Aeneas does.
//!
//! Aeneas writes the texts and the names of a program into a Lean file. It does not escape the quotes of a text, so
//! what follows one would be Lean. And Lean may take a name for another one that is nearer to it, such as a method
//! `ok` for the `ok` of the translation, or a variable for the module of the same name. Therefore a text passes only
//! if Lean reads it as the same text, and there is a second file for Aeneas, in which every name that the program
//! chose is one that nothing else has. `mantis-lean` compares what Lean made of the two.

use std::collections::BTreeMap;

use mantis_lean::Mark;

/// Programs of the usual kind come to 60. This is not so deep that going through it needs much stack.
const DEEPEST: usize = 400;
/// Why `Json::read` can fail because of the program.
pub const DEEP: &str = "it is nested too deeply";
/// What Aeneas does not write: the source, and comments and attributes.
const NOT_WRITTEN: [&str; 3] = ["contents", "source_text", "attributes"];

/// JSON with the places of its parts, because Aeneas reads the fields of an object in the order they have.
#[derive(Debug)]
pub struct Json<'a> {
    /// Where it begins in the file, and the text of it.
    from: usize,
    raw: &'a str,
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
        let from = self.at;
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
                let rest = &self.text.as_bytes()[from..];
                let long = rest.iter().take_while(|b| b.is_ascii_alphanumeric() || b"+-.".contains(b)).count();
                if long == 0 {
                    return Err(format!("something that is not JSON at {from}"));
                }
                self.at += long;
                Kind::Plain
            }
            None => return Err("the end is missing".into()),
        };
        Ok(Json { from, raw: &self.text[from..self.at], kind })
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

    fn get(&self, key: &str) -> Option<&Json<'a>> {
        match &self.kind {
            Kind::Object(all) => all.iter().find(|(k, _)| *k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    fn list(&self) -> &[Json<'a>] {
        match &self.kind {
            Kind::List(all) => all,
            _ => &[],
        }
    }

    fn text(&self) -> Option<&'a str> {
        match self.kind {
            Kind::Text(t) => Some(t),
            _ => None,
        }
    }

    fn number(&self) -> Option<usize> {
        self.raw.parse().ok()
    }

    /// Charon can name a part once and refer to it later. It is asked not to, and then says so at each such part.
    fn bare(&self) -> &Json<'a> {
        self.get("Untagged").unwrap_or(self)
    }

    /// The items of one kind. Those that were left out are nothing here.
    fn items(&self, kind: &str) -> impl Iterator<Item = Option<&Json<'a>>> {
        self.get("translated").and_then(|t| t.get(kind)).map_or(&[][..], |k| k.list()).iter().map(|x| x.get("Ok"))
    }
}

fn is_local(item: &Json) -> bool {
    item.get("item_meta").and_then(|m| m.get("is_local")).is_some_and(|l| l.raw == "true")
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

/// The line of a `Clone` that the program wrote itself. `vec![x; 3]` clones `x` twice in Rust and three times in
/// Aeneas's library, and it is not the only one that counts in another way. With what `derive` makes that is no
/// difference.
pub fn own_clone(j: &Json) -> Result<Option<usize>, String> {
    let traits: Vec<Option<&Json>> = j.items("trait_decls").collect();
    for i in j.items("trait_impls").flatten().filter(|i| is_local(i)) {
        let found = || {
            let meta = i.get("item_meta")?;
            let of = traits.get(i.get("impl_trait")?.get("id")?.number()?).copied().flatten()?;
            let clone = of.get("item_meta")?.get("lang_item")?.text() == Some("Clone");
            let derived = meta.get("attr_info")?.get("attributes")?.raw.contains("\"AutomaticallyDerived\"");
            // The compiler has one for each function and closure that is copied.
            let builtin = i.get("src")?.text() == Some("Builtin");
            let line = meta.get("span")?.bare().get("data")?.get("beg")?.get("line")?.number()?;
            Some((clone && !derived && !builtin).then_some(line))
        };
        match found() {
            Some(None) => {}
            Some(line) => return Ok(line),
            None => return Err("it does not say which trait something implements".into()),
        }
    }
    Ok(None)
}

const KINDS: [&str; 5] = ["type_decls", "fun_decls", "global_decls", "trait_decls", "trait_impls"];

/// The same file, but every name that the program chose has a mark and a number after it. Names that come from
/// elsewhere stay: those of Rust's library, and of the functions of its traits.
pub fn renamed(text: &str, j: &Json, mark: &Mark) -> Result<String, String> {
    let mut n = Names { mark, numbers: BTreeMap::new(), last: 0, edits: Vec::new(), traits: Vec::new() };
    if KINDS.iter().any(|k| j.get("translated").and_then(|t| t.get(k)).is_none()) {
        return Err("it does not have the parts that it should have".into());
    }
    let own: Vec<bool> = j.items("trait_decls").map(|t| t.is_some_and(is_local)).collect();
    // Which trait an `impl` in the path of a function belongs to: its number, if it is one of the program.
    for i in j.items("trait_impls") {
        let t = i.and_then(|i| i.get("impl_trait")).and_then(|t| t.get("id")).and_then(Json::number);
        n.traits.push(t.filter(|t| own.get(*t) == Some(&true)));
    }
    let translated = j.get("translated").ok_or("there is no program in it")?;
    let Kind::Object(parts) = &translated.kind else { return Err("the program in it is no object".into()) };
    for (kind, part) in parts {
        if !KINDS.contains(kind) {
            // Paths can stand in other parts too, but there are no variables.
            n.walk(part, false);
            continue;
        }
        for (i, item) in part.list().iter().enumerate() {
            let local = item.get("Ok").is_some_and(is_local);
            if *kind == "trait_decls" && local {
                n.own_trait(item, i);
            } else {
                n.walk(item, local);
            }
        }
    }
    for (i, t) in translated.get("assoc_item_names").map_or(&[][..], |a| a.list()).iter().enumerate() {
        if own.get(i) == Some(&true) {
            for part in ["methods", "consts", "types"] {
                for name in t.get(part).map_or(&[][..], |p| p.list()) {
                    n.of_trait(name, i);
                }
            }
        }
    }
    n.edits.sort();
    n.edits.dedup();
    let mut out = String::with_capacity(text.len() + n.edits.len() * 32);
    let mut from = 0;
    for (at, what) in &n.edits {
        out += &text[from..*at];
        out += what;
        from = *at;
    }
    Ok(out + &text[from..])
}

struct Names<'m> {
    mark: &'m Mark,
    /// The number of each name that stands in more than one place.
    numbers: BTreeMap<String, usize>,
    last: usize,
    edits: Vec<(usize, String)>,
    /// For each `impl` of a trait, the trait if it is one of the program.
    traits: Vec<Option<usize>>,
}

impl Names<'_> {
    fn put(&mut self, name: &Json, number: usize) {
        self.edits.push((name.from + name.raw.len() - 1, self.mark.with(number)));
    }

    fn number(&mut self, key: String) -> usize {
        let next = self.last + 1;
        let n = *self.numbers.entry(key).or_insert(next);
        self.last = self.last.max(n);
        n
    }

    /// A name that only stands here: of a variable, a field, a case or a parameter. The language chose `self`, and
    /// Charon the names `_0`, `_1` and so on. A lifetime is no name in Lean, and it can be a part of a type, which has to be
    /// the same wherever it stands.
    fn single(&mut self, name: &Json) {
        let given = |t: &str| {
            t == "self"
                || t == "Self"
                || t.starts_with('\'')
                || t.strip_prefix('_').is_some_and(|r| !r.is_empty() && r.bytes().all(|b| b.is_ascii_digit()))
        };
        if name.text().is_some_and(|t| !given(t)) {
            self.last += 1;
            self.put(name, self.last);
        }
    }

    fn of_trait(&mut self, name: &Json, which: usize) {
        if let Some(t) = name.text() {
            let n = self.number(format!("trait {which} {t}"));
            self.put(name, n);
        }
    }

    /// The names of what a trait of the program has: the functions, constants and types that it asks for.
    fn own_trait(&mut self, item: &Json, which: usize) {
        let Some(Kind::Object(parts)) = item.get("Ok").map(|t| &t.kind) else { return };
        for (key, part) in parts {
            if !["methods", "consts", "types"].contains(key) {
                self.walk(part, true);
                continue;
            }
            for x in part.list() {
                let names = [x.get("name"), x.get("skip_binder").and_then(|s| s.get("name"))];
                for n in names.into_iter().flatten() {
                    self.of_trait(n, which);
                }
                self.walk_but(x, true, true);
            }
        }
    }

    fn walk(&mut self, j: &Json, local: bool) {
        self.walk_but(j, local, false);
    }

    /// `done`: the name of this part, or of what is directly bound in it, has its number already.
    fn walk_but(&mut self, j: &Json, local: bool, done: bool) {
        match &j.kind {
            Kind::Plain | Kind::Text(_) => {}
            Kind::List(all) => all.iter().for_each(|x| self.walk(x, local)),
            Kind::Object(all) => {
                if j.get("parent").is_some() && j.get("elem").is_some() {
                    self.path(j);
                    return;
                }
                for (k, v) in all {
                    if *k == "name" && matches!(v.kind, Kind::Text(_)) {
                        if local && !done {
                            self.single(v);
                        }
                    } else if *k == "DynTrait" {
                        // Here Charon has chosen the name of what is bound. The paths in it are those of items.
                        self.walk(v, false);
                    } else if !NOT_WRITTEN.contains(k) {
                        self.walk_but(v, local, done && *k == "skip_binder");
                    }
                }
            }
        }
    }

    /// Numbers the names in the path of an item, if it is one of the program, and gives the path as a text.
    fn path(&mut self, j: &Json) -> Option<String> {
        let j = j.bare();
        let (parent, elem) = (j.get("parent")?, j.get("elem")?);
        let ident = elem.get("Ident").map(Json::list).and_then(|i| Some((i.first()?, i.get(1)?)));
        if parent.raw == "null" {
            return ident.filter(|(name, _)| name.text() == Some("program")).map(|_| "program".into());
        }
        let above = self.path(parent)?;
        let Some((name, which)) = ident else { return Some(format!("{above}::{}", elem.raw)) };
        let text = name.text()?;
        let of = parent.bare().get("elem").and_then(|e| e.get("Impl")).and_then(|i| i.get("Trait"));
        if let Some(i) = of {
            let i = i.get("impl_id").and_then(Json::number)?;
            // A trait that is not of the program has named its functions.
            if let Some(t) = self.traits.get(i).copied().flatten() {
                self.of_trait(name, t);
            }
            return Some(format!("{above}::{text}"));
        }
        let place = format!("{above}::{text}#{}", which.raw);
        let n = self.number(place.clone());
        self.put(name, n);
        Some(place)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_is_read() {
        let t = r#" {"a": [1, -2.5e3, "x\"y", null], "b" : {"c":true} , "d":[], "e":{}} "#;
        let j = Json::read(t).unwrap();
        assert_eq!(j.get("a").unwrap().list().len(), 4);
        assert_eq!(j.get("a").unwrap().list()[2].text(), Some("x\\\"y"));
        assert_eq!(j.get("a").unwrap().list()[0].number(), Some(1));
        assert_eq!(j.get("b").unwrap().raw, "{\"c\":true}");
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

    const PROGRAM: &str = r#"{"translated":{"assoc_item_names":[{"types":[],"methods":["clone"],"consts":[]},{"types":["Out"],"methods":["run"],"consts":["MAX"]}],
"type_decls":[{"Ok":{"item_meta":{"name":{"Untagged":{"parent":{"Untagged":{"parent":null,"elem":{"Ident":["program",0]}}},"elem":{"Ident":["P",0]}}},"is_local":true,"source_text":"P \"P\""},"kind":{"Struct":[{"name":"ok"},{"name":null},{"name":"_0"}]}}},{"Err":{"name":{"Untagged":{"parent":null,"elem":{"Ident":["core",0]}}}}}],
"fun_decls":[{"Ok":{"item_meta":{"name":{"Untagged":{"parent":{"Untagged":{"parent":{"Untagged":{"parent":null,"elem":{"Ident":["program",0]}}},"elem":{"Impl":{"Trait":{"impl_id":0}}}}},"elem":{"Ident":["clone",0]}}},"is_local":true},"generics":{"regions":[{"name":"'a"}]},"locals":[{"name":"self"},{"name":"P"},{"name":null,"ty":{"DynTrait":{"binder":{"params":{"types":[{"name":"_dyn"}]},"of":{"parent":{"Untagged":{"parent":null,"elem":{"Ident":["program",0]}}},"elem":{"Ident":["P",0]}}}}}}]}},
{"Ok":{"item_meta":{"name":{"Untagged":{"parent":{"Untagged":{"parent":{"Untagged":{"parent":null,"elem":{"Ident":["program",0]}}},"elem":{"Impl":{"Trait":{"impl_id":1}}}}},"elem":{"Ident":["run",0]}}},"is_local":true}}},
{"Ok":{"item_meta":{"name":{"Untagged":{"parent":{"Untagged":{"parent":null,"elem":{"Ident":["core",0]}}},"elem":{"Ident":["run",0]}}},"is_local":false},"locals":[{"name":"x"}]}}],
"global_decls":[],
"trait_decls":[{"Ok":{"item_meta":{"is_local":false},"methods":[{"skip_binder":{"name":"clone"}}]}},{"Ok":{"item_meta":{"is_local":true},"generics":{"types":[{"name":"Self"},{"name":"T"}]},"methods":[{"params":{"types":[{"name":"U"}]},"skip_binder":{"name":"run"}}],"consts":[{"name":"MAX"}]}}],
"trait_impls":[{"Ok":{"impl_trait":{"id":0}}},{"Ok":{"impl_trait":{"id":1}}}]}}"#;

    #[test]
    fn every_name_of_the_program_is_another() {
        let j = Json::read(PROGRAM).unwrap();
        let mark = Mark::of(PROGRAM);
        let new = renamed(PROGRAM, &j, &mark).unwrap();
        assert!(Json::read(&new).is_ok());
        assert_eq!(mark.remove(&new), PROGRAM);
        // The type `P` has one name wherever it stands, and the variable `P` another.
        let begin = mark.with(0);
        let begin = begin.trim_end_matches("0q");
        let numbers = |w: &str| {
            let mut all: Vec<&str> =
                new.split(&format!("\"{w}{begin}")).skip(1).map(|r| &r[..r.find('q').unwrap_or_default()]).collect();
            all.sort_unstable();
            all.dedup();
            all.len()
        };
        assert_eq!((numbers("P"), numbers("ok"), numbers("T"), numbers("U")), (2, 1, 1, 1));
        // A trait and what implements it agree. What Rust's library named stays as it is.
        assert_eq!((numbers("run"), numbers("MAX"), numbers("Out")), (1, 1, 1));
        for kept in ["clone", "core", "program", "self", "Self", "x", "_0", "'a", "_dyn"] {
            assert_eq!(numbers(kept), 0, "{kept}");
        }
        assert_eq!(new.matches(&format!("\"P{begin}")).count(), 3);
        assert!(new.contains(r#""elem":{"Ident":["core",0]}}},"elem":{"Ident":["run",0]}"#), "{new}");
        assert!(new.contains(r#""source_text":"P \"P\"""#));
    }

    #[test]
    fn a_clone_of_its_own() {
        let ask = |local: bool, lang: &str, made: &str, src: &str| {
            let t = format!(
                r#"{{"translated":{{"trait_decls":[null,{{"Ok":{{"item_meta":{{"lang_item":{lang}}}}}}}],"trait_impls":[{{"Ok":{{"impl_trait":{{"id":1}},"src":{src},"item_meta":{{"is_local":{local},"attr_info":{{"attributes":[{made}]}},"span":{{"Untagged":{{"data":{{"beg":{{"line":7}}}}}}}}}}}}}}]}}}}"#
            );
            own_clone(&Json::read(&t).unwrap())
        };
        assert_eq!(ask(true, "\"Clone\"", "", "\"Normal\""), Ok(Some(7)));
        assert_eq!(ask(true, "\"Clone\"", "", r#"{"Closure":{}}"#), Ok(Some(7)));
        assert_eq!(ask(true, "\"Clone\"", "", "\"Builtin\""), Ok(None));
        assert_eq!(ask(true, "\"Clone\"", r#"{"Builtin":"AutomaticallyDerived"}"#, "\"Normal\""), Ok(None));
        assert_eq!(ask(true, "\"PartialEq\"", "", "\"Normal\""), Ok(None));
        assert_eq!(ask(true, "null", "", "\"Normal\""), Ok(None));
        assert_eq!(ask(false, "\"Clone\"", "", "\"Normal\""), Ok(None));
        let unknown = r#"{"translated":{"trait_decls":[],"trait_impls":[{"Ok":{"item_meta":{"is_local":true}}}]}}"#;
        assert!(own_clone(&Json::read(unknown).unwrap()).is_err());
    }

    #[test]
    fn other_files_are_no_reason_to_go_on() {
        for bad in ["{}", "[]", "{\"translated\":{\"type_decls\":[]}}"] {
            assert!(renamed(bad, &Json::read(bad).unwrap(), &Mark::of(bad)).is_err(), "{bad}");
        }
    }
}
