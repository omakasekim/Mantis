//! What Aeneas wrote, looked at before Lean gets it.
//!
//! A translated program is a list of definitions, each at the beginning of a line. Anything else in the file did not
//! come from Aeneas alone, and Lean does not get to see it.

use mantis_lean::without_comments;

/// Definitions, with their names after them. There is one theorem for each field of a recursive type, proved by `rfl`.
const DEFINES: [&str; 5] = ["def", "impl_def", "structure", "inductive", "theorem"];
/// What else begins a line.
const BEGINS: [&str; 6] = ["mutual", "end", "partial_fixpoint", "namespace", "|", "}"];
const ATTRIBUTES: [&str; 13] = [
    "discriminant",
    "global_simps",
    "irreducible",
    "reducible",
    "rust_const",
    "rust_fun",
    "rust_loop",
    "rust_loop_body",
    "rust_trait",
    "rust_trait_impl",
    "rust_type",
    "simp",
    "trait_default",
];

/// What stands after the `#` of a number; the last two where it is a case of a `match`.
const NUMBERS: [&str; 14] =
    ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "uscalar", "iscalar"];

/// Words that begin a command of Lean, change how the rest is read, or prove something. None of them can be a name in
/// Lean, so Aeneas writes a name of the program that is one of them as `«open»`.
const NEVER: [&str; 56] = [
    "abbrev",
    "add_decl_doc",
    "alias",
    "attribute",
    "axiom",
    "builtin_initialize",
    "by",
    "class",
    "declare_syntax_cat",
    "deriving",
    "elab",
    "elab_rules",
    "example",
    "export",
    "extends",
    "import",
    "include",
    "infix",
    "infixl",
    "infixr",
    "initialize",
    "instance",
    "irreducible_def",
    "lemma",
    "local",
    "macro",
    "macro_rules",
    "noncomputable",
    "nonrec",
    "notation",
    "notation3",
    "omit",
    "opaque",
    "open",
    "partial",
    "postfix",
    "prefix",
    "private",
    "proof_wanted",
    "protected",
    "register_option",
    "run_cmd",
    "run_elab",
    "run_meta",
    "scoped",
    "seal",
    "section",
    "set_option",
    "simproc",
    "sorry",
    "syntax",
    "unif_hint",
    "universe",
    "unsafe",
    "unseal",
    "variable",
];

#[derive(Debug, PartialEq, Eq)]
pub struct Written {
    /// The text, with the whole name at each definition. `def P.f` alone would open the namespace `P` for what
    /// follows, where a method `g` of `P` is nearer than a function `g`.
    pub lean: String,
    /// The names of the definitions, below `program`.
    pub names: Vec<String>,
}

/// A word, a mark such as `|`, or a text in quotes, and the character at which it begins.
#[derive(Debug, PartialEq, Eq)]
struct Token {
    text: String,
    at: usize,
    /// It is the first of its line, without a blank before it.
    first: bool,
}

fn in_name(c: char) -> bool {
    c.is_alphanumeric() || "_.'!?".contains(c)
}

fn tokens(text: &[char]) -> Result<Vec<Token>, String> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < text.len() {
        let (c, from) = (text[i], i);
        let quoted = c == '\'' && text.get(i + 2) == Some(&'\'');
        if c.is_whitespace() {
            i += 1;
            continue;
        } else if quoted {
            i += 3;
        } else if c == '"' {
            // Texts with a backslash or a quote in them are not translated, so the next quote is the end.
            let long = text[i + 1..].iter().position(|c| *c == '"').ok_or("a text has no end")?;
            i += long + 2;
        } else if in_name(c) || c == '«' || c == '#' {
            i += 1;
            let mut inside = c == '«';
            while let Some(&c) = text.get(i) {
                match c {
                    '»' if inside => inside = false,
                    '«' if !inside => inside = true,
                    _ if inside || in_name(c) || c == '#' => {}
                    _ => break,
                }
                i += 1;
            }
            if inside {
                return Err("a name has no end".into());
            }
        } else {
            i += 1;
        }
        let first = from == 0 || text[from - 1] == '\n';
        all.push(Token { text: text[from..i].iter().collect(), at: from, first });
    }
    Ok(all)
}

/// The lines before the program, which are always the same but for numbers.
fn head(line: &str) -> bool {
    let words: Vec<&str> = line.split_whitespace().collect();
    match &words[..] {
        [] | ["import", "Aeneas"] | ["noncomputable", "section"] => true,
        ["open", "Aeneas", "Aeneas.Std", "Result", "ControlFlow", "Error"] => true,
        ["set_option", name, value] => {
            (name.starts_with("linter.") && *value == "false")
                || (["maxHeartbeats", "maxRecDepth"].contains(name) && value.bytes().all(|b| b.is_ascii_digit()))
        }
        _ => false,
    }
}

/// Accepts a file that has nothing in it but what Aeneas writes for a program.
pub fn look(lean: &str) -> Result<Written, String> {
    let code = without_comments(lean);
    let begin = "namespace program\n";
    let at = code.find(begin).ok_or("the namespace `program` is missing")?;
    if let Some(l) = code[..at].lines().find(|l| !head(l)) {
        return Err(format!("`{}` before the program", l.trim()));
    }
    let chars: Vec<char> = code.chars().collect();
    let start = code[..at].chars().count();
    let line = |at: usize| chars[..at].iter().filter(|c| **c == '\n').count() + 1;
    let all = tokens(&chars[start..])?;
    let body = match &all[..] {
        [space, name, body @ .., end, last]
            if [&*space.text, &*name.text, &*end.text, &*last.text] == ["namespace", "program", "end", "program"] =>
        {
            body
        }
        _ => return Err("it does not end with the namespace `program`".into()),
    };
    let mut names = Vec::new();
    let mut places = Vec::new();
    let mut open = 0usize;
    let mut theorem = false;
    let mut i = 0;
    while let Some(t) = body.get(i) {
        let no = |what: &str| Err(format!("line {}: `{what}` does not belong there", line(start + t.at)));
        i += 1;
        // Attributes stand before a definition, or on the lines before it.
        let mut begins = t.first;
        let mut word = t;
        if t.first && t.text == "@" {
            i = attributes(body, i).map_err(|w| format!("line {}: {w}", line(start + t.at)))?;
            let Some(next) = body.get(i) else { return no("@") };
            if !DEFINES.contains(&&*next.text) {
                return no(&next.text);
            }
            (begins, word) = (true, next);
            i += 1;
        }
        let text = &*word.text;
        if DEFINES.contains(&text) && begins {
            let Some(name) =
                body.get(i).filter(|n| n.text.starts_with(|c: char| c.is_alphabetic() || "_«".contains(c)))
            else {
                return no(text);
            };
            i += 1;
            theorem = text == "theorem";
            if theorem && !name.text.ends_with("._simpLemma_") {
                return no(text);
            }
            if names.contains(&name.text) {
                return no(&format!("{text} {}` a second time, `", name.text));
            }
            names.push(name.text.clone());
            places.push(start + name.at);
        } else if begins {
            match text {
                "mutual" => open += 1,
                "end" if open > 0 => open -= 1,
                "partial_fixpoint" | "|" | "}" => {}
                _ => return no(text),
            }
        } else {
            let commands = [&NEVER[..], &DEFINES, &BEGINS[..4], &["@"]];
            let alone = text.starts_with('"') && !(i >= 2 && body[i - 2].text == "toStr");
            // `3#u32` is a number, but `#eval` would be a command also after one.
            let command =
                !text.starts_with(['"', '\'']) && text.split_once('#').is_some_and(|(_, t)| !NUMBERS.contains(&t));
            let proof = theorem && text == "by" && body.get(i).is_some_and(|t| t.text == "rfl");
            if !proof && (alone || command || commands.iter().any(|c| c.contains(&text))) {
                return no(text);
            }
        }
    }
    if open > 0 {
        return Err("a `mutual` has no end".into());
    }
    let mut out = String::with_capacity(lean.len() + 16 * places.len());
    let mut next = names.iter().zip(&places).filter(|(n, _)| n.contains('.')).map(|(_, p)| *p).peekable();
    for (i, c) in lean.chars().enumerate() {
        if next.next_if_eq(&i).is_some() {
            out += "_root_.program.";
        }
        out.push(c);
    }
    Ok(Written { lean: out, names })
}

/// From after the `@` to after its `]`.
fn attributes(body: &[Token], mut i: usize) -> Result<usize, String> {
    if body.get(i).is_none_or(|t| t.text != "[") {
        return Err("`@` does not belong there".into());
    }
    i += 1;
    let mut depth = 1;
    let mut begins = true;
    while let Some(t) = body.get(i) {
        i += 1;
        if begins && !ATTRIBUTES.contains(&&*t.text) {
            return Err(format!("`{}` is no attribute that Aeneas writes", t.text));
        }
        begins = depth == 1 && t.text == ",";
        match &*t.text {
            "[" => depth += 1,
            "]" => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return Ok(i);
        }
    }
    Err("an attribute has no end".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEAD: &str = "-- made by a program\nimport Aeneas\nopen Aeneas Aeneas.Std Result ControlFlow Error\n\
                        set_option linter.dupNamespace false\n/- x -/\nset_option maxHeartbeats 1000000\n\
                        noncomputable section\n\nnamespace program\n\n";

    fn file(body: &str) -> String {
        format!("{HEAD}{body}\nend program\n")
    }

    #[test]
    fn a_translated_program() {
        let t = file(
            "/-- [program::P] def x := 1 -/\n@[discriminant u8 [5,9]]\ninductive m.Tree where\n| Leaf : m.Tree\n\
             /-- [core::x] -/\n@[reducible, rust_trait_impl \"core::fmt::Display<u8>\"]\nimpl_def P.Insts.X : A P := {\n  \
             ok := P.f\n}\n\n@[global_simps, irreducible] def K : Std.U32 := 3#u32\n\nmutual\n\
             def P.f\n  (x : Std.U8) :\n  Result Bool\n  := do\n  let ← x\n  ok (c = '\"' || c = '#')\npartial_fixpoint\nend\n\n\
             def «end» («from» : Std.U8) : Result Str := do\n  match «from» with\n  | 1#uscalar => ok (toStr \"def #x\")\n\n\
             def L.head (x : L) := match x with | L.mk x1 => x1\n\n\
             @[simp]\ntheorem L.head._simpLemma_ (head : A) :\n  (L.mk head).head = head := by rfl\n",
        );
        let w = look(&t).unwrap();
        assert_eq!(w.names, ["m.Tree", "P.Insts.X", "K", "P.f", "«end»", "L.head", "L.head._simpLemma_"]);
        assert_eq!(w.lean.matches("_root_").count(), 5);
        for whole in ["inductive _root_.program.m.Tree where", "impl_def _root_.program.P.Insts.X :", "\ndef «end» ("]
        {
            assert!(w.lean.contains(whole), "{}", w.lean);
        }
        assert_eq!(w.lean.replace("_root_.program.", ""), t);
        assert_eq!(look(&file("")).unwrap().names.len(), 0);
    }

    #[test]
    fn anything_else() {
        let fine = "def f : Nat := 1\n";
        assert!(look(&file(fine)).is_ok());
        for bad in [
            "axiom a : False",
            "theorem a : True := by rfl",
            "theorem a._simpLemma_ : True := by trivial",
            "theorem a._simpLemma_ : True := by rfl\ndef f : Nat := by rfl",
            "def f : Str := toStr \"\" ) def g : Nat := 1 -- \"",
            "def f : Nat := 1 end program namespace a.program",
            "end program\nnamespace program",
            "end",
            "mutual\ndef f : Nat := 1",
            "namespace a",
            "open Nat",
            "  open Nat",
            "def f : Nat := 1 #eval 2",
            "#eval 1",
            "def f : Nat := 1#eval 2",
            "def f : Nat := by decide",
            "def f : Nat := sorry",
            "@[implemented_by g] def f : Nat := 1",
            "@[reducible, extern \"x\"] def f : Nat := 1",
            "@[reducible] theorem f : Nat := 1",
            "@[reducible]",
            "@[reducible",
            "attribute [simp] f",
            "local notation \"x\" => 1",
            "def f : Nat := x \"a\"",
            "def f : Nat := \"a",
            "def f : Nat := 1\ndef f : Nat := 2",
            "set_option maxHeartbeats 1",
            "def := 1",
            "def",
            "instance : Inhabited Nat := ⟨1⟩",
            "f",
            "def f : Nat := «a",
        ] {
            assert!(look(&file(bad)).is_err(), "{bad}");
        }
        for bad in [
            fine.to_string(),
            file(fine).replace("import Aeneas", "import Aeneas\nimport Lean"),
            file(fine).replace("maxHeartbeats", "autoImplicit"),
            file(fine).replace("dupNamespace false", "dupNamespace false def x := 1"),
            file(fine) + "def g : Nat := 1\n",
            file(fine).replace("end program", ""),
        ] {
            assert!(look(&bad).is_err(), "{bad}");
        }
    }
}
