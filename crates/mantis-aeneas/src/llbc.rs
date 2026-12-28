//! What Charon says about a program, where Mantis looks at it before Aeneas does.
//!
//! Aeneas writes the texts and the names of a program into a Lean file. It does not escape the quotes of a text, so
//! what follows one would be Lean. And Lean may take a name for another one that is nearer to it, such as a method
//! `ok` for the `ok` of the translation, or a variable for the module of the same name. Therefore a text passes only
//! if Lean reads it as the same text, and there is a second file for Aeneas, in which every name that the program
//! chose is one that nothing else has. `mantis-lean` compares what Lean made of the two.
//!
//! What a program changes through a borrow can get lost in the translation, or be taken for something else that it
//! changes. [`change_lost`] refuses the programs in which that could be.

use std::collections::{BTreeMap, BTreeSet};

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

/// The first place in which a change can get lost, or be taken for another one: its line, and what is wrong with it.
///
/// Aeneas translates a function once, as it is written. What the function may change through a borrow in its
/// parameters is one more result of it, and `fn give<T>(x: T) -> (u32, u32)` has none. For the call `give(&mut s)`,
/// Aeneas reads this with `&mut u32` in the place of `T`, and expects the new `s` as one more result. Lean sees nothing
/// wrong in that: it takes the second half of the pair for `s`. So whatever is called, its type arguments hold no such
/// borrow.
///
/// If a function changes several things, all of them are results, and [`Head::order`] is the order they come in. Aeneas
/// works it out more than once: for the function, for each call of it, and for a method also from what the trait says.
/// Two numbers have the same type in Lean, which sees nothing wrong if one is taken for the other. So the order has to be
/// the same every time.
pub fn change_lost(j: &Json) -> Result<Option<(usize, String)>, String> {
    if j.get("has_errors").is_none_or(|e| e.raw != "false") {
        return Err("it does not say that there were no errors".into());
    }
    let types: Vec<Option<&Json>> = j.items("type_decls").collect();
    let impls: Vec<Option<&Json>> = j.items("trait_impls").collect();
    let mut b = Borrows {
        file: j,
        found: vec![None; types.len()],
        found_impl: vec![None; impls.len()],
        types,
        impls,
        functions: j.items("fun_decls").collect(),
        traits: j.items("trait_decls").collect(),
    };
    for i in j.items("trait_impls").flatten().filter(|i| is_local(i)) {
        if let Some(found) = b.another_order(i)? {
            return Ok(Some(found));
        }
    }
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
    traits: Vec<Option<&'j Json<'a>>>,
    impls: Vec<Option<&'j Json<'a>>>,
    /// For each type, whether something can be changed through its lifetimes, once that was asked.
    found: Vec<Option<bool>>,
    /// For each `impl` of a trait, whether something can be changed through a type that belongs to it.
    found_impl: Vec<Option<bool>>,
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

    fn wrong(&mut self, called: &Json<'a>) -> Option<String> {
        let Some(known) = called.get("Regular") else {
            return Some(
                "a function is called through a pointer (`fn(..) -> ..`), and the translation does not say which one it \
                 is. Call it by its name."
                    .into(),
            );
        };
        let clear = known.get("generics").is_some_and(|g| g.get("types").is_some());
        let name = self.name(known).map_or("a function".into(), |n| format!("`{n}`"));
        if clear && (!self.within(known) || self.gives_itself(known)) {
            return (!self.each_its_own(known)).then(|| {
                format!(
                    "{name} changes more than one thing, and in this call one lifetime stands in two places, or it is \
                     `'static`. Aeneas orders the changed values by the lifetimes, and could take one of them for \
                     another. Leave out the lifetimes that are written here: `f(x, y)` instead of `f::<'a, &'a T>(x, y)`."
                )
            });
        }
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
                _ => *k == "types" || *k == "TraitImpl" && self.by_impl(v) || self.within(v),
            }),
        }
    }

    /// Whether something can be changed through a type that belongs to this `impl`, or to one that it rests on. In a trait
    /// that has itself in the bounds of such a type, or if the type has parameters of its own, Charon cannot make a
    /// parameter of it. Then it does not stand in the call.
    fn by_impl(&mut self, of: &Json) -> bool {
        let Some(first) = of.get("id").and_then(Json::number) else { return true };
        let (mut all, mut seen) = (vec![first], BTreeSet::from([first]));
        let mut next = 0;
        while let Some(n) = all.get(next).copied() {
            next += 1;
            let found = match self.found_impl.get(n) {
                Some(Some(known)) => *known,
                Some(None) => {
                    let mut others = Vec::new();
                    let clear = self.rests_on(n, &mut others).is_some();
                    all.extend(others.into_iter().filter(|o| seen.insert(*o)));
                    !clear
                }
                None => true,
            };
            if found {
                if let Some(known) = self.found_impl.get_mut(first) {
                    *known = Some(true);
                }
                return true;
            }
        }
        // Then there is nothing in any of them.
        for n in all {
            self.found_impl[n] = Some(false);
        }
        false
    }

    /// Adds the numbers of the `impl`s that this one rests on. None if something can be changed through a type that belongs
    /// to it, or if that cannot be read.
    fn rests_on(&mut self, n: usize, others: &mut Vec<usize>) -> Option<()> {
        let i = self.impls[n]?;
        let Kind::List(types) = &i.get("types")?.kind else { return None };
        // A type that nobody uses is left out.
        for ty in types.iter().filter(|t| t.raw != "null") {
            if self.holds(ty.get("skip_binder")?.get("value")?, 0) {
                return None;
            }
            impls_in(ty, others)?;
        }
        impls_in(i.get("implied_trait_refs")?, others)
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

    /// A method of a trait whose changed values come in another order from this `impl` than from the trait.
    fn another_order(&mut self, i: &'j Json<'a>) -> Result<Option<(usize, String)>, String> {
        let odd = || "it does not say how something implements a trait".to_string();
        let of = i.get("impl_trait").ok_or_else(odd)?;
        // What Rust makes for a closure. If that changes something, the trait does not know what, and nobody can call it
        // through the trait: the type of the closure stands in each such call.
        if i.get("src").and_then(Json::text) != Some("Normal") && self.within(of) {
            return Ok(None);
        }
        let of = of.get("id").and_then(Json::number).and_then(|t| self.traits.get(t).copied().flatten());
        let asked = of.and_then(|t| t.get("methods")).ok_or_else(odd)?.list();
        for (k, method) in i.get("methods").ok_or_else(odd)?.list().iter().enumerate() {
            let asks = asked.get(k).ok_or_else(odd)?;
            // A method of a trait of Rust's library that nobody uses.
            if method.raw == "null" && asks.raw == "null" {
                continue;
            }
            let function = method.get("skip_binder").and_then(|m| m.get("id")).and_then(Json::number);
            let function = function.and_then(|f| self.functions.get(f).copied().flatten()).ok_or_else(odd)?;
            let one = of.and_then(|of| self.head(Some(of), asks));
            let other = self.head(None, function);
            if let (Some(one), Some(other)) = (one, other) {
                let same = || one.order().is_some_and(|o| other.order() == Some(o));
                if !one.several() && !other.several() || same() {
                    continue;
                }
            }
            let line = function.get("item_meta").and_then(|m| m.get("span")).and_then(|s| s.bare().get("data"));
            let line = line.and_then(|d| d.get("beg")?.get("line")?.number()).ok_or_else(odd)?;
            let name = path(function).and_then(|mut p| p.pop()).unwrap_or_default();
            return Ok(Some((
                line,
                format!(
                    "`{name}` changes more than one thing. Aeneas orders the changed values by the lifetimes, and this \
                     `impl` does not give the same order as the trait, so one of them could be taken for another. Let a \
                     `&mut` to something that has a lifetime of the `impl` stand before the others. List the lifetimes \
                     after `impl` in the order in which the trait gets them, and give the method the same bounds as in the \
                     trait. Or give a new value back as a result instead of changing it."
                ),
            )));
        }
        Ok(None)
    }

    /// Whether the changed values of a call come in the order in which the function gives them. Aeneas works the order out
    /// again with what stands in the call. Charon gives a number of its own to each lifetime there, unless the program says
    /// which one it is. Then one can stand for two of the function's, or be in a type that is given to it, and there it can
    /// live longer than others that the function knows nothing about.
    fn each_its_own(&mut self, known: &Json<'a>) -> bool {
        let of = known.get("kind").and_then(|k| k.get("Trait")).map(|t| t.list());
        let of = of.and_then(|t| t.first()).and_then(|t| t.bare().get("trait_decl_ref"));
        let given = [of.and_then(|of| of.get("generics")), known.get("generics")];
        let mut own: Vec<&str> = Vec::new();
        let mut shared = false;
        for lifetime in given.iter().flatten().filter_map(|g| g.get("regions")).flat_map(|r| r.list()) {
            match lifetime.text() {
                Some("Erased") => {}
                Some(_) => shared = true,
                None if own.contains(&lifetime.raw) => shared = true,
                None => own.push(lifetime.raw),
            }
        }
        if !shared && !given.iter().flatten().filter_map(|g| g.get("types")).any(|types| names_one(types, &own)) {
            return true;
        }
        // Then it is all right only if there is one thing that it changes, or none.
        let head = match known.get("kind").map(|k| (k.get("Fun"), k.get("Trait"))) {
            Some((Some(f), _)) => {
                let function = f.number().and_then(|f| self.functions.get(f).copied().flatten());
                function.and_then(|f| self.head(None, f))
            }
            Some((_, Some(method))) => {
                let number = of.and_then(|of| of.get("id")).and_then(Json::number);
                let asks = number.and_then(|t| self.traits.get(t).copied().flatten());
                let method = method.list().get(1).and_then(Json::number);
                let method = asks.zip(method).and_then(|(asks, m)| asks.get("methods")?.list().get(m));
                asks.zip(method).and_then(|(asks, method)| self.head(Some(asks), method))
            }
            _ => None,
        };
        head.is_some_and(|h| !h.several())
    }

    /// The head of a function, or of a method as `asks`, a trait, wants it. None if it cannot be read.
    fn head(&mut self, asks: Option<&Json<'a>>, f: &Json<'a>) -> Option<Head> {
        let (signature, bound) = match asks {
            Some(_) => (f.get("skip_binder")?.get("signature")?, f.get("params")?),
            None => (f.get("signature")?, f.get("generics")?),
        };
        let numbered = |generics: &Json| {
            let all = generics.get("regions")?.list();
            all.iter().enumerate().all(|(k, r)| r.get("index").and_then(Json::number) == Some(k)).then_some(all.len())
        };
        let outside = asks.map(|t| t.get("generics"));
        let (free, bound_here) = match outside {
            Some(outside) => (numbered(outside?)?, numbered(bound)?),
            None => (numbered(bound)?, 0),
        };
        let mut head = Head { free, bound: bound_here, changes: Vec::new(), shorter: Vec::new(), left: LONGEST_HEAD };
        let inputs = signature.get("inputs")?.list();
        for ty in inputs.iter().chain(signature.get("output")) {
            self.changes(ty, &mut head, 0)?;
        }
        if !head.several() {
            return Some(head);
        }
        let all = free + bound_here;
        if all >= MOST_LIFETIMES {
            return None;
        }
        head.shorter = vec![0; all];
        // `'static` is the last one, and lives longer than all the others.
        head.shorter.push((1 << all) - 1);
        for condition in [outside.flatten(), Some(bound)].into_iter().flatten().filter_map(|g| g.get("outlives")) {
            for (long, short) in conditions(condition)? {
                if long.get("Llo").is_none() {
                    let (long, short) = (head.number(long, 1)?, head.number(short, 1)?);
                    head.shorter[long] |= 1 << short;
                }
            }
        }
        for ty in signature.get("output").into_iter().chain(inputs) {
            self.lives_longer(ty, 0, &mut head, 0)?;
        }
        Some(head)
    }

    /// Adds what can be changed through a value of this type. What cannot be read counts as one more thing.
    fn changes(&mut self, ty: &Json<'a>, head: &mut Head, depth: usize) -> Option<()> {
        head.step(depth)?;
        let ty = ty.bare();
        if ty.text() == Some("Never") {
            return Some(());
        }
        let Kind::Object(parts) = &ty.kind else { return None };
        let [(kind, of)] = &parts[..] else { return None };
        match *kind {
            "Scalar" | "TypeVar" | "FnDef" => {}
            "Ref" => {
                let [lifetime, to, how] = of.list() else { return None };
                if how.text() != Some("Shared") {
                    head.changes.push(head.number(lifetime, 0));
                    self.changes(to, head, depth + 1)?;
                }
            }
            "Slice" | "Array" => self.changes(of.list().first()?, head, depth + 1)?,
            "Adt" => {
                let given = of.get("generics")?;
                let id = of.get("id")?.number()?;
                if self.by_lifetimes(id, depth) {
                    let own = self.types.get(id).copied().flatten()?.get("generics")?.get("regions")?.list();
                    let lifetimes = given.get("regions")?.list();
                    if own.len() != lifetimes.len() {
                        return None;
                    }
                    for (lifetime, own) in lifetimes.iter().zip(own) {
                        if own.get("mutability").and_then(Json::text) != Some("Shared") {
                            head.changes.push(head.number(lifetime, 0));
                        }
                    }
                }
                for ty in given.get("types")?.list() {
                    self.changes(ty, head, depth + 1)?;
                }
            }
            "TraitType" | "FnPtr" if !names_any(of) => {}
            _ => head.changes.push(None),
        }
        Some(())
    }

    /// Adds which lifetimes in this type live longer than others, `outer` being those of the borrows that it is behind.
    /// This follows `RegionsHierarchy.ml` of Aeneas step by step, also where that passes over something.
    fn lives_longer(&self, ty: &Json<'a>, outer: u128, head: &mut Head, depth: usize) -> Option<()> {
        head.step(depth)?;
        let Kind::Object(parts) = &ty.bare().kind else { return Some(()) };
        let [(kind, of)] = &parts[..] else { return None };
        match *kind {
            "Scalar" | "TypeVar" | "TraitType" | "DynTrait" | "Slice" | "Array" => {}
            "FnDef" | "FnPtr" if !names_any(of) => {}
            "Ref" => {
                let [lifetime, to, _] = of.list() else { return None };
                let lifetime = head.number(lifetime, 0)?;
                head.shorter[lifetime] |= outer;
                self.lives_longer(to, outer | 1 << lifetime, head, depth + 1)?;
            }
            "Adt" => {
                let given = of.get("generics")?;
                let (lifetimes, types) = (given.get("regions")?.list(), given.get("types")?.list());
                if of.get("builtin")?.raw == "null" {
                    let ty = self.types.get(of.get("id")?.number()?).copied().flatten()?;
                    let own = |lifetime: &Json, head: &Head| match lifetime.get("Var") {
                        Some(v) => head.number(lifetimes.get(v.get("Free")?.number()?)?, 0),
                        None => head.number(lifetime, 0),
                    };
                    for (long, short) in conditions(ty.get("generics")?.get("outlives")?)? {
                        let outer = outer | 1 << own(short, head)?;
                        match long.get("Llo") {
                            Some(ty) => {
                                let ty = types.get(ty.bare().get("TypeVar")?.get("Free")?.number()?)?;
                                self.lives_longer(ty, outer, head, depth + 1)?;
                            }
                            None => {
                                let long = own(long, head)?;
                                head.shorter[long] |= outer;
                            }
                        }
                    }
                }
                for lifetime in lifetimes {
                    let lifetime = head.number(lifetime, 0)?;
                    head.shorter[lifetime] |= outer;
                }
                for ty in types {
                    self.lives_longer(ty, outer, head, depth + 1)?;
                }
            }
            _ => return None,
        }
        Some(())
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

/// How many parts of types are looked at for one head, and how many lifetimes it can have if it changes several things.
/// Functions of the usual kind have ten or twenty parts, and three or four lifetimes.
const LONGEST_HEAD: usize = 10_000;
const MOST_LIFETIMES: usize = 127;

/// What a function changes, as its head says it.
struct Head {
    /// How many lifetimes the function or the trait has, and how many a method of a trait has of its own. Each has a
    /// number, and these come after those.
    free: usize,
    bound: usize,
    /// The lifetime of each thing that it can change, in the order they stand there. None if that cannot be read.
    changes: Vec<Option<usize>>,
    /// For each lifetime, the set of those that it lives longer than.
    shorter: Vec<u128>,
    left: usize,
}

impl Head {
    fn step(&mut self, depth: usize) -> Option<()> {
        self.left = self.left.checked_sub(1)?;
        (depth < DEEPEST_TYPE).then_some(())
    }

    /// The number of a lifetime. `depth`: how many binders stand between the head and it.
    fn number(&self, lifetime: &Json, depth: usize) -> Option<usize> {
        if lifetime.text() == Some("Static") {
            return Some(self.free + self.bound);
        }
        let var = lifetime.get("Var")?;
        if let Some(n) = var.get("Free") {
            return n.number().filter(|n| *n < self.free);
        }
        let [binder, n] = var.get("Bound")?.list() else { return None };
        let n = n.number().filter(|n| binder.number() == Some(depth) && *n < self.bound)?;
        Some(self.free + n)
    }

    /// Whether it changes several things, and through more than one lifetime. What it changes through one is one result.
    fn several(&self) -> bool {
        let mut all = self.changes.iter();
        all.next().is_some_and(|first| all.any(|c| c.is_none() || c != first))
    }

    /// The order in which Aeneas gives the changed things back. Those of one lifetime come together, and so do those of
    /// lifetimes that live longer than each other. The lifetimes come in the order of their numbers, except that one comes
    /// after all those that it lives longer than.
    fn order(&self) -> Option<Vec<usize>> {
        if !self.several() {
            return Some((0..self.changes.len()).collect());
        }
        let has = |set: u128, n: usize| set >> n & 1 == 1;
        let mut reach: Vec<u128> = self.shorter.iter().enumerate().map(|(n, set)| set | 1 << n).collect();
        for k in 0..reach.len() {
            for i in 0..reach.len() {
                if has(reach[i], k) {
                    reach[i] |= reach[k];
                }
            }
        }
        let all = 0..reach.len();
        let group: Vec<usize> =
            all.clone().map(|n| all.clone().find(|o| has(reach[n], *o) && has(reach[*o], n)).unwrap_or(n)).collect();
        let changes: Vec<usize> = self.changes.iter().copied().collect::<Option<_>>()?;
        let last = *group.last()?;
        if changes.iter().any(|c| group[*c] == last) {
            return None;
        }
        let mut done = Vec::new();
        for n in all {
            self.after_the_shorter(group[n], &group, &mut done);
        }
        let each = 0..changes.len();
        Some(done.iter().flat_map(|g| each.clone().filter(|k| group[changes[*k]] == *g)).collect())
    }

    /// Adds a group of lifetimes, after those that it lives longer than. There are at most `MOST_LIFETIMES`, so this does
    /// not go deep, and there are no circles between groups.
    fn after_the_shorter(&self, this: usize, group: &[usize], done: &mut Vec<usize>) {
        if done.contains(&this) {
            return;
        }
        for n in (0..group.len()).filter(|n| group[*n] == this) {
            for other in (0..group.len()).filter(|o| self.shorter[n] >> o & 1 == 1 && group[*o] != this) {
                self.after_the_shorter(group[other], group, done);
            }
        }
        done.push(this);
    }
}

/// Adds the numbers of the `impl`s that are named in this part of the file. None if one of them cannot be read.
fn impls_in(j: &Json, all: &mut Vec<usize>) -> Option<()> {
    match &j.kind {
        Kind::Plain | Kind::Text(_) => {}
        Kind::List(list) => list.iter().try_for_each(|x| impls_in(x, all))?,
        Kind::Object(parts) => {
            for (k, v) in parts {
                if *k == "TraitImpl" {
                    all.push(v.get("id")?.number()?);
                }
                impls_in(v, all)?;
            }
        }
    }
    Some(())
}

/// The conditions between lifetimes, each with the one that lives longer and the other. None if one is for lifetimes that
/// it brings with it.
fn conditions<'j, 'a>(all: &'j Json<'a>) -> Option<Vec<(&'j Json<'a>, &'j Json<'a>)>> {
    all.list()
        .iter()
        .map(|c| match (c.get("regions")?.list(), c.get("skip_binder")?.list()) {
            ([], [long, short]) => Some((long, short)),
            _ => None,
        })
        .collect()
}

/// Whether one of these lifetimes stands somewhere in this part of the file.
fn names_one(j: &Json, these: &[&str]) -> bool {
    lifetime_in(j, &|l| these.contains(&l.raw))
}

/// Whether a lifetime stands somewhere in this part of the file.
fn names_any(j: &Json) -> bool {
    lifetime_in(j, &|_| true)
}

fn lifetime_in(j: &Json, is: &impl Fn(&Json) -> bool) -> bool {
    match &j.kind {
        Kind::Plain | Kind::Text(_) => false,
        Kind::List(all) => all.iter().any(|x| lifetime_in(x, is)),
        Kind::Object(parts) => parts.iter().any(|(k, v)| match *k {
            "Ref" => v.list().first().is_some_and(is) || lifetime_in(v, is),
            // Where lifetimes are declared they have an index.
            "regions" => v.list().iter().any(|l| l.get("index").is_none() && is(l)),
            _ => lifetime_in(v, is),
        }),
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

    /// The head of a function that gets and gives nothing.
    const HEAD: &str = r#""generics":{"regions":[],"outlives":[]},"signature":{"inputs":[],"output":{"Untagged":{"Adt":{"id":0,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]},"builtin":"Tuple"}}}}"#;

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
                r#"{{"Ok":{{{meta},"generics":{{"regions":[{lifetimes}],"outlives":[]}},"src":{src},"kind":{{"Struct":[{fields}]}}}}}}"#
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
        let function = |path: &[&str], line: usize, body: &str| {
            format!(r#"{{"Ok":{{{},{HEAD},"body":{body}}}}}"#, meta(path, line))
        };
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

        // An `impl` that is named in the call, with types that belong to it or to one that it rests on.
        let named = |kind: &str| {
            let refs = format!(r#""trait_refs":[{{"skip_binder":{{"Untagged":{{"kind":{kind}}}}}}}]"#);
            program(&call(r#"{"Fun":0}"#, NUMBER).replace(r#""trait_refs":[]"#, &refs), 0)
        };
        let of = |id: usize| format!(r#"{{"TraitImpl":{{"id":{id},"generics":{{"regions":[],"types":[]}}}}}}"#);
        let ask = |kind: &str, impls: &[(&str, &[usize])]| {
            let impls: Vec<String> = impls
                .iter()
                .map(|(ty, rests_on)| {
                    let ty =
                        if ty.is_empty() { "null".into() } else { format!(r#"{{"skip_binder":{{"value":{ty}}}}}"#) };
                    let rests_on: Vec<String> = rests_on.iter().map(|n| of(*n)).collect();
                    format!(
                        r#"{{"Ok":{{"item_meta":{{"is_local":false}},"types":[{ty}],"implied_trait_refs":[{}]}}}}"#,
                        rests_on.join(",")
                    )
                })
                .collect();
            let with = format!(r#""trait_impls":[{}],"type_decls""#, impls.join(","));
            lost(&named(kind).replacen(r#""type_decls""#, &with, 1)).unwrap()
        };
        for fine in [
            &[("", &[][..])][..],
            &[(NUMBER, &[])],
            &[(NUMBER, &[0])],
            &[(NUMBER, &[1]), ("", &[2]), (NUMBER, &[0])],
            &[(NUMBER, &[]), (&changed, &[])],
        ] {
            assert_eq!(ask(&of(0), fine), None, "{fine:?}");
        }
        for wrong in [
            &[(&*changed, &[][..])][..],
            &[(NUMBER, &[1]), (&changed, &[])],
            &[(NUMBER, &[1]), ("", &[0, 2]), (&borrow(&changed, "Shared"), &[])],
            &[(NUMBER, &[1])],
            &[],
        ] {
            assert!(ask(&of(0), wrong).unwrap().1.starts_with("what `give` gets"), "{wrong:?}");
        }
        assert!(ask(r#"{"TraitImpl":{}}"#, &[(NUMBER, &[])]).is_some());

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
    fn the_order_of_what_is_changed() {
        // For each lifetime those that it lives longer than, and the lifetimes of the changed things.
        let order = |longer: &[&[usize]], changes: &[usize]| {
            let all = longer.len();
            let mut shorter: Vec<u128> = longer.iter().map(|l| l.iter().fold(0, |set, n| set | 1 << n)).collect();
            shorter.push((1 << all) - 1);
            let changes = changes.iter().map(|c| Some(*c)).collect();
            Head { free: all, bound: 0, changes, shorter, left: 0 }.order()
        };
        // They come in the order of the lifetimes, not of the parameters.
        assert_eq!(order(&[&[], &[]], &[0, 1]), Some(vec![0, 1]));
        assert_eq!(order(&[&[], &[]], &[1, 0]), Some(vec![1, 0]));
        assert_eq!(order(&[&[], &[], &[]], &[2, 0, 1, 0]), Some(vec![1, 3, 2, 0]));
        // What lives longer comes later, also over a third one.
        assert_eq!(order(&[&[1], &[]], &[0, 1]), Some(vec![1, 0]));
        assert_eq!(order(&[&[], &[0]], &[0, 1]), Some(vec![0, 1]));
        assert_eq!(order(&[&[2], &[], &[1]], &[0, 1]), Some(vec![1, 0]));
        // The lifetime 0 is only read. It lives longer than 3, which so comes before 2.
        assert_eq!(order(&[&[1, 3], &[], &[], &[]], &[2, 3]), Some(vec![1, 0]));
        assert_eq!(order(&[&[1, 2, 3], &[], &[], &[]], &[2, 3]), Some(vec![0, 1]));
        // Two that live longer than each other are one, in the place of the first.
        assert_eq!(order(&[&[2], &[], &[0]], &[1, 2, 0]), Some(vec![1, 2, 0]));
        // One thing has no order, and nobody knows it for what lasts for ever.
        assert_eq!(order(&[&[1], &[]], &[1]), Some(vec![0]));
        assert_eq!(order(&[&[1], &[]], &[1, 1]), Some(vec![0, 1]));
        assert_eq!(order(&[&[2], &[]], &[0, 1]), None);
        assert_eq!(order(&[&[], &[]], &[0, 2]), None);
    }

    /// Heads as Charon writes them, from a short form: `&3 mut T`, `&3 T`, `D<3>`, `M<3>`, `T`, `[T]`, `(T, T)` and `u32`.
    /// `D` only reads through its lifetime, and `M` changes something. `W<3, T>` asks that `T` lives as long as 3, and
    /// `N<3, 4>` that 4 does. Lifetimes from `own` on belong to the method.
    fn ty(short: &str, own: usize, depth: usize) -> String {
        let lifetime = |n: &str| match n.trim() {
            "static" => r#""Static""#.to_string(),
            n => {
                let n: usize = n.parse().unwrap();
                if n < own {
                    format!(r#"{{"Var":{{"Free":{n}}}}}"#)
                } else {
                    format!(r#"{{"Var":{{"Bound":[{depth},{}]}}}}"#, n - own)
                }
            }
        };
        let short = short.trim();
        let adt = |id: usize, builtin: &str, lifetimes: &[&str], types: &[&str]| {
            let lifetimes: Vec<String> = lifetimes.iter().map(|l| lifetime(l)).collect();
            let types: Vec<String> = types.iter().map(|t| ty(t, own, depth)).collect();
            format!(
                r#"{{"Adt":{{"id":{id},"generics":{{"regions":[{}],"types":[{}],"const_generics":[],"trait_refs":[]}},"builtin":{builtin}}}}}"#,
                lifetimes.join(","),
                types.join(",")
            )
        };
        let whole = if let Some(rest) = short.strip_prefix('&') {
            let (l, to) = rest.split_once(' ').unwrap();
            let (to, how) = to.strip_prefix("mut ").map_or((to, "Shared"), |to| (to, "Mut"));
            format!(r#"{{"Ref":[{},{},"{how}"]}}"#, lifetime(l), ty(to, own, depth))
        } else if let Some(rest) = short.strip_prefix('[') {
            format!(r#"{{"Slice":[{},null]}}"#, ty(rest.strip_suffix(']').unwrap(), own, depth))
        } else if let Some(rest) = short.strip_prefix('(') {
            let of: Vec<&str> = rest.strip_suffix(')').unwrap().split(", ").filter(|t| !t.is_empty()).collect();
            adt(0, r#""Tuple""#, &[], &of)
        } else if let Some((name, rest)) = short.split_once('<') {
            let rest = rest.strip_suffix('>').unwrap();
            // `W` has a type in it, and that can have commas of its own.
            let of: Vec<&str> = rest.splitn(if name == "W" { 2 } else { usize::MAX }, ", ").collect();
            match name {
                "D" => adt(1, "null", &of, &[]),
                "M" => adt(2, "null", &of, &[]),
                "W" => adt(3, "null", &of[..1], &of[1..]),
                "N" => adt(4, "null", &of, &[]),
                _ => panic!("{short}"),
            }
        } else {
            match short {
                "u32" => r#"{"Scalar":{"Integer":{"Unsigned":"U32"}}}"#.into(),
                "T" => r#"{"TypeVar":{"Free":0}}"#.into(),
                "dyn" => r#"{"DynTrait":{}}"#.into(),
                "fn" => r#"{"FnPtr":{}}"#.into(),
                "fn 1" => format!(r#"{{"FnPtr":{{"inputs":[{}]}}}}"#, ty("&1 u32", own, depth)),
                _ => panic!("{short}"),
            }
        };
        format!(r#"{{"Untagged":{whole}}}"#)
    }

    /// `head`: the number of lifetimes, those that live longer (`0:1 T:1`), and the types, the last one for the result.
    /// `outside`: for a method, how many of the lifetimes belong to its trait.
    fn parts(head: &str, outside: Option<usize>) -> (String, String) {
        let own = outside.unwrap_or(usize::MAX);
        let [count, longer, types] = head.split(" | ").collect::<Vec<_>>()[..] else { panic!("{head}") };
        let declared =
            |n: usize| (0..n).map(|k| format!(r#"{{"index":{k},"name":null}}"#)).collect::<Vec<_>>().join(",");
        let conditions: Vec<String> = longer
            .split_whitespace()
            .map(|c| {
                let (long, short) = c.split_once(':').unwrap();
                let name = |n: &str| match n {
                    "T" => format!(r#"{{"Llo":{}}}"#, ty("T", own, 1)),
                    n => ty(&format!("&{n} u32"), own, 1)
                        .split_once("[")
                        .unwrap()
                        .1
                        .split(r#",{"Untagged""#)
                        .next()
                        .unwrap()
                        .into(),
                };
                format!(r#"{{"regions":[],"outlives":[],"skip_binder":[{},{}]}}"#, name(long), name(short))
            })
            .collect();
        let count: usize = count.parse().unwrap();
        let count = count - outside.unwrap_or(0);
        let types: Vec<String> = types.split("; ").map(|t| ty(t, own, 0)).collect();
        let (output, inputs) = types.split_last().unwrap();
        (
            format!(r#"{{"regions":[{}],"outlives":[{}]}}"#, declared(count), conditions.join(",")),
            format!(r#"{{"inputs":[{}],"output":{output}}}"#, inputs.join(",")),
        )
    }

    /// A trait with `of` lifetimes and one method, a type that has it, and a function that calls `func`.
    fn with_trait(asks: &str, of: usize, has: &str, header: &str, func: &str) -> String {
        let meta = |line: usize| {
            format!(
                r#""item_meta":{{"name":{{"Untagged":{{"parent":null,"elem":{{"Ident":["m",0]}}}}}},"span":{{"Untagged":{{"data":{{"file_id":0,"beg":{{"line":{line},"col":0}}}}}}}},"is_local":true}}"#
            )
        };
        let decl = |lifetimes: &[&str], conditions: &str| {
            let l: Vec<String> = lifetimes.iter().map(|m| format!(r#"{{"mutability":"{m}"}}"#)).collect();
            format!(
                r#"{{"Ok":{{{},"generics":{{"regions":[{}],"outlives":[{conditions}]}},"src":"Normal","kind":{{"Struct":[]}}}}}}"#,
                meta(1),
                l.join(",")
            )
        };
        let condition =
            |long: &str| format!(r#"{{"regions":[],"outlives":[],"skip_binder":[{long},{{"Var":{{"Free":0}}}}]}}"#);
        let types = [
            decl(&[], ""),
            decl(&["Shared"], ""),
            decl(&["Mutable"], ""),
            decl(&["Shared"], &condition(&format!(r#"{{"Llo":{}}}"#, ty("T", usize::MAX, 0)))),
            decl(&["Shared", "Shared"], &condition(r#"{"Var":{"Free":1}}"#)),
        ];
        let ((asks, asked), (has, head)) = (parts(asks, Some(of)), parts(has, None));
        let outside = (0..of).map(|k| format!(r#"{{"index":{k}}}"#)).collect::<Vec<_>>().join(",");
        let body = format!(r#"[{{"kind":{{"Call":{{"call":{{"func":{func}}}}}}}}}]"#);
        format!(
            r#"{{"translated":{{"type_decls":[{}],"trait_decls":[{{"Ok":{{{},"generics":{{"regions":[{outside}],"outlives":[]}},"methods":[null,{{"params":{asks},"skip_binder":{{"signature":{asked}}}}}]}}}}],"trait_impls":[{{"Ok":{{{},"src":"Normal","impl_trait":{{"id":0,"generics":{{"regions":[],"types":[{header}]}}}},"methods":[null,{{"skip_binder":{{"id":0}}}}]}}}}],"fun_decls":[{{"Ok":{{{},"generics":{has},"signature":{head},"body":{body}}}}}],"assoc_item_names":[{{"methods":["x","m"]}}]}},"has_errors":false}}"#,
            types.join(","),
            meta(2),
            meta(3),
            meta(4)
        )
    }

    const NO_CALL: &str = r#"{"Regular":{"kind":{"Fun":0},"generics":{"regions":[],"types":[]}}}"#;

    #[test]
    fn an_impl_and_a_trait_that_order_changes_differently() {
        let ask = |asks: &str, of: usize, has: &str| lost(&with_trait(asks, of, has, "", NO_CALL)).unwrap();
        // The lifetimes of the trait come first, then those of its method; in the function, those of the `impl`.
        for (asks, of, has) in [
            ("3 |  | &0 T; &1 mut u32; &2 mut u32; ()", 0, "3 |  | &0 u32; &1 mut u32; &2 mut u32; ()"),
            ("2 |  | &0 mut T; &1 mut u32; ()", 0, "3 | 0:1 | &1 mut D<0>; &2 mut u32; ()"),
            // `fn next(&mut self, to: &mut &'a str)` for a type that has `'a`: both are behind the `&mut`, in their order.
            ("2 |  | &0 mut T; &1 mut T; ()", 0, "3 | 0:1 0:2 | &1 mut D<0>; &2 mut &0 u32; ()"),
            ("2 |  | &0 mut T; &1 mut u32; &0 mut u32", 0, "2 |  | &0 mut u32; &1 mut u32; &0 mut u32"),
            // The trait has the lifetimes in another order, and so has the `impl`.
            ("2 |  | &1 mut u32; &0 mut u32; ()", 0, "2 |  | &1 mut u32; &0 mut u32; ()"),
            ("3 |  | &2 T; &0 mut u32; &1 mut u32; ()", 2, "3 |  | &2 u32; &0 mut u32; &1 mut u32; ()"),
            ("2 | 0:1 | &0 mut u32; &1 mut u32; ()", 0, "2 | 0:1 | &0 mut u32; &1 mut u32; ()"),
            ("2 | T:1 | &0 mut u32; &1 mut T; ()", 0, "2 |  | &0 mut u32; &1 mut u32; ()"),
            // One lifetime for both in the trait, and two in the `impl`.
            ("1 |  | &0 mut u32; &0 mut u32; ()", 0, "2 |  | &0 mut u32; &1 mut u32; ()"),
            // Only one thing is changed, whatever the lifetimes do.
            ("2 |  | &0 u32; &1 mut T; ()", 0, "3 | 0:2 | &1 u32; &2 mut &0 u32; ()"),
            ("1 |  | &0 mut T; ()", 0, "1 |  | &0 mut u32; ()"),
            // A function that is given along changes nothing, if no lifetime is in it.
            ("2 |  | &0 mut T; &1 mut u32; fn", 0, "2 |  | &0 mut u32; &1 mut u32; fn"),
        ] {
            assert_eq!(ask(asks, of, has), None, "{asks} / {has}");
        }
        for (asks, of, has) in [
            // A lifetime of the `impl` behind the second one, by what Charon says or by the type alone.
            ("3 |  | &0 T; &1 mut u32; &2 mut T; ()", 0, "4 | 0:1 0:3 | &1 D<0>; &2 mut u32; &3 mut &0 u32; ()"),
            ("3 |  | &0 T; &1 mut u32; &2 mut T; ()", 0, "4 |  | &1 D<0>; &2 mut u32; &3 mut &0 u32; ()"),
            ("2 |  | &0 mut u32; &1 mut T; ()", 0, "3 |  | &1 mut u32; &2 mut (u32, &0 u32); ()"),
            // Because of what a type asks for: `T: 'a` in `W<'a, T>`, `'b: 'a` in `N<'a, 'b>`.
            ("2 |  | &0 mut u32; &1 mut T; W<1, T>", 0, "3 |  | &1 mut u32; &2 mut u32; W<2, &0 u32>"),
            ("2 |  | &0 mut u32; &1 mut T; T", 0, "3 |  | &1 mut u32; &2 mut u32; N<2, 0>"),
            // The lifetimes of the trait in another order.
            ("3 |  | &2 T; &0 mut u32; &1 mut u32; ()", 2, "3 |  | &2 u32; &1 mut u32; &0 mut u32; ()"),
            // A bound that only one of them has.
            ("2 | 0:1 | &0 mut u32; &1 mut u32; ()", 0, "2 |  | &0 mut u32; &1 mut u32; ()"),
            ("2 |  | &0 mut u32; &1 mut u32; ()", 0, "2 | 0:1 | &0 mut u32; &1 mut u32; ()"),
            // Something that nobody can read, a change that lasts for ever, and another number of changes.
            ("2 |  | &0 mut u32; &1 mut u32; ()", 0, "2 |  | &0 mut u32; &1 mut u32; fn 1"),
            ("2 |  | &0 mut u32; &1 mut dyn; ()", 0, "2 |  | &0 mut u32; &1 mut dyn; ()"),
            ("1 |  | &0 mut u32; &static mut u32; ()", 0, "1 |  | &0 mut u32; &static mut u32; ()"),
            ("2 |  | &0 mut u32; T; ()", 0, "2 |  | &0 mut u32; M<1>; ()"),
        ] {
            let (line, why) = ask(asks, of, has).unwrap_or_else(|| panic!("{asks} / {has}"));
            assert!(
                line == 4
                    && why.starts_with("`m` changes more than one thing")
                    && why.contains("same order as the trait"),
                "{why}"
            );
        }
        // What Rust makes for a closure that changes something does not agree with the trait, and nobody can call it so.
        let both = ("2 |  | &0 mut u32; T; ()", "2 |  | &0 mut u32; M<1>; ()");
        let own = with_trait(both.0, 0, both.1, &ty("M<0>", usize::MAX, 0), NO_CALL);
        let closure = own.replace(r#""src":"Normal","impl_trait""#, r#""src":"Builtin","impl_trait""#);
        assert_ne!(own, closure);
        assert!(lost(&own).unwrap().is_some());
        assert_eq!(lost(&closure), Ok(None));
        let without =
            with_trait(both.0, 0, both.1, "", NO_CALL).replace(r#""src":"Normal","impl"#, r#""src":"Builtin","impl"#);
        assert!(lost(&without).unwrap().is_some());

        let whole = with_trait("1 |  | &0 T; ()", 0, "1 |  | &0 u32; ()", "", NO_CALL);
        assert_eq!(lost(&whole), Ok(None));
        for (part, other) in [
            (r#""impl_trait":{"id":0"#, r#""impl_trait":{"id":1"#),
            (r#""impl_trait""#, r#""trait""#),
            (r#""methods":[null,{"skip"#, r#""methods":[null,null,{"skip"#),
            (r#""methods":[null,{"skip"#, r#""methods":[{"skip"#),
            (r#""skip_binder":{"id":0}"#, r#""skip_binder":{"id":7}"#),
        ] {
            assert!(whole.contains(part), "{part}");
            assert_ne!(lost(&whole.replacen(part, other, 1)), Ok(None), "{part}");
        }
    }

    #[test]
    fn one_lifetime_for_two_in_a_call() {
        let two = "3 |  | &0 u32; &1 mut u32; &2 mut T; ()";
        let one = "3 |  | &0 u32; &1 u32; &2 mut T; ()";
        let body = |n: usize| format!(r#"{{"Body":{n}}}"#);
        let borrow = |n: usize| format!(r#"{{"Untagged":{{"Ref":[{},{NUMBER},"Shared"]}}}}"#, body(n));
        let function = |lifetimes: &[&str], types: &str| {
            format!(
                r#"{{"Regular":{{"kind":{{"Fun":0}},"generics":{{"regions":[{}],"types":[{types}]}}}}}}"#,
                lifetimes.join(",")
            )
        };
        let method = |outside: &[&str], of: &str, lifetimes: &[&str], types: &str| {
            format!(
                r#"{{"Regular":{{"kind":{{"Trait":[{{"Untagged":{{"kind":"Self","trait_decl_ref":{{"id":0,"generics":{{"regions":[{}],"types":[{of}]}}}}}}}},1]}},"generics":{{"regions":[{}],"types":[{types}]}}}}}}"#,
                outside.join(","),
                lifetimes.join(",")
            )
        };
        let ask = |head: &str, of: usize, func: &str| {
            let none = "1 |  | &0 u32; ()";
            let program = if func.contains("Trait") {
                with_trait(head, of, none, "", func)
            } else {
                with_trait(none, 0, head, "", func)
            };
            // Only the call is asked about here.
            let (before, rest) = program.split_once(r#""trait_impls":["#).unwrap();
            lost(&format!(r#"{before}"trait_impls":[{}"#, &rest[rest.find(r#"],"fun_decls""#).unwrap()..])).unwrap()
        };
        const NOT_SAID: &str = r#""Erased""#;
        let (a, b, c) = (&*body(5), &*body(6), &*body(7));
        for fine in
            [function(&[a, NOT_SAID, NOT_SAID], &borrow(6)), function(&[a, b, c], &borrow(8)), function(&[a, b, c], "")]
        {
            assert_eq!(ask(two, 0, &fine), None, "{fine}");
        }
        for fine in [method(&[], NUMBER, &[a, b, c], &borrow(8)), method(&[], &borrow(8), &[a, NOT_SAID, NOT_SAID], "")]
        {
            assert_eq!(ask(two, 0, &fine), None, "{fine}");
        }
        for wrong in [
            function(&[a, NOT_SAID, NOT_SAID], &borrow(5)),
            function(&[a, a, NOT_SAID], NUMBER),
            function(&[r#""Static""#, NOT_SAID, NOT_SAID], NUMBER),
            function(&[NOT_SAID, a, NOT_SAID], &format!("{NUMBER},{}", adt("1", &borrow(5)))),
            method(&[], NUMBER, &[a, b, c], &borrow(5)),
            method(&[], &borrow(6), &[a, b, c], ""),
        ] {
            let (line, why) = ask(two, 0, &wrong).unwrap_or_else(|| panic!("{wrong}"));
            assert!(
                line == 4 && why.starts_with("`m` changes more than one thing") && why.contains("this call"),
                "{why}"
            );
            // With one change there is no order.
            assert_eq!(ask(one, 0, &wrong), None, "{wrong}");
        }
        // A lifetime of the trait stands for one of the function's too.
        let of_trait = method(&[a], &borrow(5), &[NOT_SAID, NOT_SAID], "");
        assert!(ask(two, 1, &of_trait).is_some());
        assert_eq!(ask(two, 1, &method(&[a], &borrow(6), &[NOT_SAID, NOT_SAID], "")), None);
        // With each its own, nobody has to look at what is called. With two the same it has to be there.
        for (lifetimes, fine) in [(r#"{"Body":5},"Erased""#, true), (r#"{"Body":5},{"Body":5}"#, false)] {
            for kind in [r#"{"Fun":3}"#, r#"{"Trait":[]}"#, r#"{"Trait":[{},1]}"#, r#"{"Other":0}"#] {
                let func =
                    format!(r#"{{"Regular":{{"kind":{kind},"generics":{{"regions":[{lifetimes}],"types":[]}}}}}}"#);
                assert_eq!(ask(two, 0, &func).is_none(), fine, "{func}");
            }
            let odd = "1 |  | &0 mut u32; &5 mut u32; ()";
            assert_eq!(ask(odd, 0, &function(&[lifetimes], "")).is_none(), fine, "{lifetimes}");
        }
    }

    /// A head can be as long as somebody wants, and a type can have types in it many times over.
    #[test]
    fn a_head_that_is_too_long() {
        let many: Vec<String> = (0..200).map(|n| format!("&{n} mut u32")).collect();
        let head = format!("200 |  | {}; ()", many.join("; "));
        assert!(lost(&with_trait(&head, 0, &head, "", NO_CALL)).unwrap().is_some());
        let few: Vec<String> = (0..126).map(|n| format!("&{n} mut u32")).collect();
        let head = format!("126 |  | {}; ()", few.join("; "));
        assert_eq!(lost(&with_trait(&head, 0, &head, "", NO_CALL)), Ok(None));
        // Aeneas looks at `T` twice in each `W<'a, T>`.
        let deep = (0..40).fold("u32".to_string(), |t, _| format!("W<0, {t}>"));
        let head = format!("2 |  | &0 mut u32; &1 mut u32; {deep}");
        let begun = std::time::Instant::now();
        assert!(lost(&with_trait(&head, 0, &head, "", NO_CALL)).unwrap().is_some());
        assert!(begun.elapsed() < std::time::Duration::from_secs(5));
    }

    #[test]
    fn other_files_are_no_reason_to_go_on() {
        for bad in ["{}", "[]", "{\"translated\":{\"type_decls\":[]}}"] {
            assert!(renamed(bad, &Json::read(bad).unwrap(), &Mark::of(bad)).is_err(), "{bad}");
        }
    }
}
