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
        self.all(kind).iter().map(|x| x.get("Ok"))
    }

    fn all(&self, kind: &str) -> &[Json<'a>] {
        self.get("translated").and_then(|t| t.get(kind)).map_or(&[], |k| k.list())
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

/// The first call in which a change can get lost: its line, and what is wrong with it.
///
/// Aeneas translates a function once, as it is written. What the function may change through a borrow in its
/// parameters is one more result of it, and `fn give<T>(x: T) -> (u32, u32)` has none. For the call `give(&mut s)`,
/// Aeneas reads this with `&mut u32` in the place of `T`, and expects the new `s` as one more result. Lean sees nothing
/// wrong in that: it takes the second half of the pair for `s`. So whatever is called, its type arguments hold no such
/// borrow.
pub fn change_lost(j: &Json) -> Result<Option<(usize, String)>, String> {
    if j.get("has_errors").is_none_or(|e| e.raw != "false") {
        return Err("it does not say that there were no errors".into());
    }
    let types: Vec<Option<&Json>> = j.items("type_decls").collect();
    let mut b = Borrows { file: j, found: vec![None; types.len()], types, functions: j.items("fun_decls").collect() };
    for f in j.all("fun_decls") {
        let Some(f) = f.get("Ok") else {
            match f.get("Err").and_then(|e| e.get("reason")).and_then(Json::text) {
                Some("NotUsed" | "Removed" | "Excluded") => continue,
                _ => return Err("it leaves out a function and does not say why".into()),
            }
        };
        let body = f.get("body").ok_or("a function has no body, not even an empty one")?;
        let place = f.get("item_meta").and_then(|m| m.get("span")).and_then(|s| s.bare().get("data"));
        let place = place.ok_or("it does not say where a function stands")?;
        if let Some(found) = b.first_call(body, place)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// How deep a type can be before it counts as one that nobody can read.
const DEEPEST_TYPE: usize = 64;

struct Borrows<'j, 'a> {
    file: &'j Json<'a>,
    types: Vec<Option<&'j Json<'a>>>,
    functions: Vec<Option<&'j Json<'a>>>,
    /// For each type, whether something can be changed through its lifetimes, once that was asked.
    found: Vec<Option<bool>>,
}

impl<'j, 'a> Borrows<'j, 'a> {
    /// `place` is where the function stands that all this is in.
    fn first_call(&mut self, j: &'j Json<'a>, place: &Json) -> Result<Option<(usize, String)>, String> {
        let parts = match &j.kind {
            Kind::Plain | Kind::Text(_) => return Ok(None),
            Kind::List(all) => {
                for x in all {
                    if let Some(found) = self.first_call(x, place)? {
                        return Ok(Some(found));
                    }
                }
                return Ok(None);
            }
            Kind::Object(parts) => parts,
        };
        if let Some(call) = j.get("kind").and_then(|k| k.get("Call")) {
            let called = call.get("call").and_then(|c| c.get("func")).ok_or("a call does not say of what")?;
            if let Some(why) = self.wrong(called) {
                // What a macro of the library makes stands in a file of the library.
                let of = |at: &Json| Some((at.get("file_id")?.number()?, at.get("beg")?.get("line")?.number()?));
                let here = of(place).ok_or("it does not say where a function stands")?;
                let span = j.get("span").and_then(|s| s.bare().get("data")).and_then(of);
                return Ok(Some((span.filter(|(file, _)| *file == here.0).unwrap_or(here).1, why)));
            }
        }
        for (_, x) in parts {
            if let Some(found) = self.first_call(x, place)? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    fn wrong(&mut self, called: &Json) -> Option<String> {
        let Some(known) = called.get("Regular") else {
            return Some(
                "a function is called through a pointer (`fn(..) -> ..`), and the translation does not say which one it \
                 is. Call it by its name."
                    .into(),
            );
        };
        let clear = known.get("generics").is_some_and(|g| g.get("types").is_some());
        if clear && (!self.within(known) || self.gives_itself(known)) {
            return None;
        }
        let name = self.name(known).map_or("a function".into(), |n| format!("`{n}`"));
        Some(format!(
            "what {name} gets here in the place of a type parameter can change something else: it is a `&mut`, holds \
             one, or is a closure that changes what is outside of it. Aeneas can lose such a change. Instead of \
             `v.get_mut(i).unwrap()` and `v.get_mut(i)?` write `match v.get_mut(i) {{ Some(x) => .., None => .. }}`. \
             Instead of an adapter after `iter_mut()`, or a closure that changes something, write a loop with an index. \
             Instead of a generic function of your own write one for this type."
        ))
    }

    /// Whether a type argument in this part of the file holds something that can be changed through it. That is also
    /// where a trait is named, and in the types that belong to it: Charon makes parameters of them.
    fn within(&mut self, j: &Json) -> bool {
        match &j.kind {
            Kind::Plain | Kind::Text(_) => false,
            Kind::List(all) => all.iter().any(|x| self.within(x)),
            Kind::Object(parts) => parts.iter().any(|(k, v)| match &v.kind {
                Kind::List(all) if *k == "types" => all.iter().any(|t| self.holds(t, 0) || self.within(t)),
                _ => *k == "types" || self.within(v),
            }),
        }
    }

    /// Whether something can be changed through a value of this type. What is not known here counts as a yes.
    fn holds(&mut self, ty: &Json, depth: usize) -> bool {
        let ty = ty.bare();
        if ty.text() == Some("Never") {
            return false;
        }
        let Kind::Object(parts) = &ty.kind else { return true };
        let ([(kind, of)], true) = (&parts[..], depth < DEEPEST_TYPE) else { return true };
        match *kind {
            "Scalar" | "TypeVar" => false,
            "Ref" => match of.list() {
                [_, to, how] if how.text() == Some("Shared") => self.holds(to, depth + 1),
                _ => true,
            },
            "Slice" | "Array" => of.list().first().is_none_or(|of| self.holds(of, depth + 1)),
            "Adt" => {
                let types = match of.get("generics").and_then(|g| g.get("types")).map(|t| &t.kind) {
                    Some(Kind::List(types)) => types,
                    _ => return true,
                };
                of.get("id").and_then(Json::number).is_none_or(|id| self.by_lifetimes(id, depth))
                    || types.iter().any(|t| self.holds(t, depth + 1))
            }
            // The type of a function. Nothing is in it, and `within` looks at the types that it was asked for with.
            "FnDef" => false,
            _ => true,
        }
    }

    /// Whether something can be changed through the lifetimes of a type. Charon says so, but not for a closure. There,
    /// what the closure takes with it says so.
    fn by_lifetimes(&mut self, id: usize, depth: usize) -> bool {
        match self.found.get(id) {
            Some(Some(known)) => return *known,
            Some(None) => {}
            None => return true,
        }
        // Until it is known. So a type that has itself in it comes to an end, and to a yes.
        self.found[id] = Some(true);
        let known = self.types[id].is_none_or(|t| {
            let Some(Kind::List(lifetimes)) = t.get("generics").and_then(|g| g.get("regions")).map(|r| &r.kind) else {
                return true;
            };
            if lifetimes.iter().all(|l| l.get("mutability").and_then(Json::text) == Some("Shared")) {
                return false;
            }
            let fields = t.get("src").and_then(|s| s.get("Closure")).and(t.get("kind")).and_then(|k| k.get("Struct"));
            let Some(Kind::List(fields)) = fields.map(|f| &f.kind) else { return true };
            fields.iter().any(|f| f.get("ty").is_none_or(|ty| self.holds(ty, depth + 1)))
        });
        self.found[id] = Some(known);
        known
    }

    /// `for x in s.iter_mut()` asks an iterator for an iterator, and it gives itself. Aeneas leaves this call out.
    fn gives_itself(&mut self, known: &Json) -> bool {
        let function = known.get("kind").and_then(|k| k.get("Fun")).and_then(Json::number);
        let function = function.and_then(|f| self.functions.get(f).copied().flatten());
        let iterator = known.get("generics").and_then(|g| g.get("types")).and_then(|t| t.list().first());
        let iterator = iterator.and_then(|i| i.bare().get("Adt"));
        let ty = iterator.and_then(|i| i.get("id")).and_then(Json::number);
        let ty = ty.and_then(|t| self.types.get(t).copied().flatten());
        let (Some(function), Some(iterator), Some(ty)) = (function, iterator, ty) else { return false };
        !is_local(function)
            && path(function).is_some_and(|p| p == ["core", "iter", "traits", "collect", "", "into_iter"])
            && path(ty).is_some_and(|p| p == ["core", "slice", "iter", "IterMut"])
            && iterator.get("generics").is_some_and(|g| !self.within(g))
    }

    fn name(&self, known: &Json) -> Option<&'a str> {
        let kind = known.get("kind")?;
        if let Some(f) = kind.get("Fun") {
            return path(self.functions.get(f.number()?).copied()??)?.pop();
        }
        let [of, method] = kind.get("Trait")?.list() else { return None };
        let of = of.bare().get("trait_decl_ref")?.get("id")?.number()?;
        let names = self.file.get("translated")?.get("assoc_item_names")?.list().get(of)?.get("methods")?;
        names.list().get(method.number()?)?.text()
    }
}

/// The path of an item. What has no name of its own in it, such as an `impl`, is an empty text.
fn path<'a>(item: &Json<'a>) -> Option<Vec<&'a str>> {
    let mut all = Vec::new();
    let mut at = item.get("item_meta")?.get("name")?.bare();
    loop {
        all.push(at.get("elem")?.get("Ident").and_then(|i| i.list().first()?.text()).unwrap_or_default());
        let parent = at.get("parent")?;
        if parent.raw == "null" {
            break;
        }
        at = parent.bare();
    }
    all.reverse();
    Some(all)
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

    /// Types as Charon writes them. The numbers are those of the types in `ask`.
    const NUMBER: &str = r#"{"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}"#;
    fn borrow(of: &str, how: &str) -> String {
        format!(r#"{{"Untagged":{{"Ref":[{{"Body":3}},{of},"{how}"]}}}}"#)
    }
    fn adt(id: &str, types: &str) -> String {
        format!(
            r#"{{"Untagged":{{"Adt":{{"id":{id},"generics":{{"regions":[],"types":[{types}],"const_generics":[],"trait_refs":[]}},"builtin":null}}}}}}"#
        )
    }
    fn call(kind: &str, types: &str) -> String {
        format!(
            r#"{{"Regular":{{"kind":{kind},"generics":{{"regions":[],"types":[{types}],"const_generics":[],"trait_refs":[]}}}}}}"#
        )
    }

    /// A program in which `func` is called: in line 7 of file 0, or in a file of the library.
    fn program(func: &str, file: usize) -> String {
        let name = |path: &[&str]| {
            path.iter().fold("null".to_string(), |parent, n| {
                let elem =
                    if n.is_empty() { r#"{"Impl":{"Trait":4}}"#.into() } else { format!(r#"{{"Ident":["{n}",0]}}"#) };
                format!(r#"{{"Untagged":{{"parent":{parent},"elem":{elem}}}}}"#)
            })
        };
        let place = |file: usize, line: usize| {
            format!(
                r#"{{"Untagged":{{"data":{{"file_id":{file},"beg":{{"line":{line},"col":4}}}},"generated_from_span":null}}}}"#
            )
        };
        let meta = |path: &[&str], line: usize| {
            let (local, span) = (path[0] == "program", place(0, line));
            format!(r#""item_meta":{{"name":{},"span":{span},"is_local":{local}}}"#, name(path))
        };
        let ty = |path: &[&str], lifetimes: &[&str], src: &str, fields: &str| {
            let lifetimes: Vec<String> = lifetimes.iter().map(|m| format!(r#"{{"mutability":"{m}"}}"#)).collect();
            let (meta, lifetimes) = (meta(path, 1), lifetimes.join(","));
            format!(
                r#"{{"Ok":{{{meta},"generics":{{"regions":[{lifetimes}]}},"src":{src},"kind":{{"Struct":[{fields}]}}}}}}"#
            )
        };
        let field = |ty: &str| format!(r#"{{"name":null,"ty":{ty}}}"#);
        let types = [
            ty(&["program", "Holder"], &["Shared", "Mutable"], r#""Normal""#, ""),
            ty(&["program", "Shows"], &["Shared"], r#""Normal""#, ""),
            ty(&["program", "one", ""], &["Unknown"], r#"{"Closure":{}}"#, &field(&borrow(NUMBER, "Shared"))),
            ty(&["program", "one", ""], &["Unknown"], r#"{"Closure":{}}"#, &field(&borrow(NUMBER, "Mut"))),
            r#"{"Err":{"name":null,"reason":"NotUsed"}}"#.to_string(),
            ty(&["program", "Odd"], &["Unknown"], r#""Normal""#, &field(NUMBER)),
            ty(&["core", "slice", "iter", "IterMut"], &["Mutable"], r#""Normal""#, ""),
            ty(&["program", "one", ""], &["Unknown"], r#"{"Closure":{}}"#, &field(&adt("7", ""))),
        ];
        let function =
            |path: &[&str], line: usize, body: &str| format!(r#"{{"Ok":{{{},"body":{body}}}}}"#, meta(path, line));
        let statement =
            format!(r#"{{"span":{},"id":1,"kind":{{"Call":{{"call":{{"func":{func},"args":[]}}}}}}}}"#, place(file, 7));
        let body = format!(
            r#"{{"Structured":{{"body":{{"statements":[{{"kind":{{"Loop":{{"statements":[{statement}]}}}}}}]}}}}}}"#
        );
        let functions = [
            function(&["program", "give"], 1, r#""Opaque""#),
            function(&["core", "iter", "traits", "collect", "", "into_iter"], 1, r#""Opaque""#),
            function(&["program", "iter", "traits", "collect", "", "into_iter"], 1, r#""Opaque""#),
            r#"{"Err":{"name":null,"reason":"NotUsed"}}"#.to_string(),
            function(&["program", "one"], 5, &body),
        ];
        format!(
            r#"{{"translated":{{"assoc_item_names":[{{"types":[],"methods":["a","give"],"consts":[]}}],"type_decls":[{}],"fun_decls":[{}]}},"has_errors":false}}"#,
            types.join(","),
            functions.join(",")
        )
    }

    fn lost(program: &str) -> Result<Option<(usize, String)>, String> {
        change_lost(&Json::read(program).unwrap())
    }

    #[test]
    fn a_change_that_can_get_lost() {
        let ask = |types: &str| lost(&program(&call(r#"{"Fun":0}"#, types), 0)).unwrap();
        let changed = borrow(NUMBER, "Mut");
        let list = |of: &str| format!(r#"{{"Untagged":{{"Slice":[{of},null]}}}}"#);
        let array = |of: &str| format!(r#"{{"Untagged":{{"Array":[{of},{{"kind":{{"Var":{{"Free":0}}}}}},null]}}}}"#);
        let itself = |types: &str| {
            let call = call(r#"{"Fun":0}"#, types).replace("Regular", "FnDef");
            format!(r#"{{"Untagged":{call}}}"#)
        };
        for fine in [
            "",
            NUMBER,
            r#"{"Untagged":"Never"}"#,
            r#"{"Untagged":{"TypeVar":{"Free":0}}}"#,
            &borrow(NUMBER, "Shared"),
            &list(NUMBER),
            &array(&borrow(NUMBER, "Shared")),
            &adt("1", NUMBER),
            &adt("2", ""),
            &itself(NUMBER),
        ] {
            assert_eq!(ask(fine), None, "{fine}");
        }
        let deep = (0..DEEPEST_TYPE).fold(NUMBER.to_string(), |t, _| borrow(&t, "Shared"));
        for wrong in [
            &*changed,
            &format!("{NUMBER},{changed}"),
            &borrow(&changed, "Shared"),
            &list(&changed),
            &array(&changed),
            &adt("0", ""),
            &adt("1", &changed),
            &adt("1", &adt("1", &adt("0", ""))),
            &adt("2", &changed),
            &adt("3", ""),
            &adt("4", ""),
            &adt("5", ""),
            &adt("6", NUMBER),
            &adt("7", ""),
            &adt("8", ""),
            &adt("null", ""),
            &itself(&changed),
            &adt("1", &itself(&changed)),
            &deep,
            // What nobody can see through, and what is not known here.
            r#"{"Untagged":{"RawPtr":[{"Untagged":"Never"},"Mut"]}}"#,
            r#"{"Untagged":{"TraitType":[5,0]}}"#,
            r#"{"Untagged":{"DynTrait":{}}}"#,
            r#"{"Untagged":{"FnPtr":{"skip_binder":{"inputs":[]}}}}"#,
            r#"{"Untagged":{"Ref":[{"Body":3}]}}"#,
            r#"{"Untagged":{"Slice":[]}}"#,
            r#"{"Untagged":{"Adt":{"id":1}}}"#,
            r#"{"Untagged":{"Scalar":"Bool","Ref":[]}}"#,
            r#"{"Untagged":"Error"}"#,
            "{}",
            "null",
        ] {
            let (line, why) = ask(wrong).unwrap_or_else(|| panic!("{wrong}"));
            assert!(
                line == 7 && why.starts_with("what `give` gets here in the place of a type parameter can"),
                "{why}"
            );
        }
    }

    #[test]
    fn a_change_that_can_get_lost_in_a_call_of_any_kind() {
        let changed = borrow(NUMBER, "Mut");
        // A method of a trait, for a type and with a type that belongs to it.
        let method = |of: &str, types: &str| {
            let of = format!(
                r#"{{"Untagged":{{"kind":"Self","trait_decl_ref":{{"id":0,"generics":{{"types":[{of}]}}}}}}}}"#
            );
            call(&format!(r#"{{"Trait":[{of},1]}}"#), types)
        };
        assert_eq!(lost(&program(&method(NUMBER, NUMBER), 0)), Ok(None));
        for func in [method(&changed, ""), method(NUMBER, &changed), method(&format!("{NUMBER},{changed}"), NUMBER)] {
            let (line, why) = lost(&program(&func, 0)).unwrap().unwrap();
            assert!(line == 7 && why.starts_with("what `give` gets"), "{why}");
        }
        // What a macro of the library makes is in the line of the function.
        assert_eq!(lost(&program(&call(r#"{"Fun":0}"#, &changed), 1)).unwrap().unwrap().0, 5);
        // A bound for another type.
        let bound = call(r#"{"Fun":0}"#, "")
            .replace(r#""trait_refs":[]"#, &format!(r#""trait_refs":[{{"types":[{changed}]}}]"#));
        assert!(lost(&program(&bound, 0)).unwrap().is_some());

        let given =
            |function: &str, first: &str| lost(&program(&call(function, &format!("{first},{changed}")), 0)).unwrap();
        assert_eq!(given(r#"{"Fun":1}"#, &adt("6", NUMBER)), None);
        assert!(given(r#"{"Fun":1}"#, &adt("6", &changed)).is_some());
        assert!(given(r#"{"Fun":1}"#, &adt("0", NUMBER)).is_some());
        assert!(given(r#"{"Fun":1}"#, &changed).is_some());
        assert!(given(r#"{"Fun":2}"#, &adt("6", NUMBER)).is_some());

        let (_, why) = lost(&program(r#"{"Dynamic":[{"Move":{}},{"regions":[]}]}"#, 0)).unwrap().unwrap();
        assert!(why.contains("through a pointer"), "{why}");
        for unclear in
            [r#"{"Regular":{"kind":{"Fun":0}}}"#, r#"{"Regular":{"kind":{"Fun":0},"generics":{"types":3}}}"#, "{}"]
        {
            assert!(lost(&program(unclear, 0)).unwrap().is_some(), "{unclear}");
        }
        let whole = program(&call(r#"{"Fun":0}"#, NUMBER), 0);
        for (part, other) in [
            (r#""has_errors":false"#, r#""has_errors":true"#),
            (r#","has_errors":false"#, ""),
            (r#""func":"#, r#""function":"#),
            (r#""body":"Opaque""#, r#""other":1"#),
            (r#""reason":"NotUsed"}},{"Ok""#, r#""reason":"Error"}},{"Ok""#),
        ] {
            assert!(whole.contains(part), "{part}");
            let functions = whole.find("\"fun_decls\"").unwrap();
            let (types, rest) = if part.contains("reason") { whole.split_at(functions) } else { ("", &*whole) };
            assert!(lost(&format!("{types}{}", rest.replacen(part, other, 1))).is_err(), "{part}");
        }
    }

    #[test]
    fn other_files_are_no_reason_to_go_on() {
        for bad in ["{}", "[]", "{\"translated\":{\"type_decls\":[]}}"] {
            assert!(renamed(bad, &Json::read(bad).unwrap(), &Mark::of(bad)).is_err(), "{bad}");
        }
    }
}
