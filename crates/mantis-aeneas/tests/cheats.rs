//! Ways to have a claim accepted that is not true of the program. None may work.

mod common;

use common::*;
use mantis_core::{Backend, Candidate, Verdict};

const SPEC: &str = "import Aeneas\nopen Aeneas Aeneas.Std\n\nstructure Spec.Required where\n  one : U32 → Result U32\n  \
                    one_ok : ∀ x : U32, one x ⦃ r => r.val = 1 ⦄\n";
const HEAD: &str = "import Spec\nimport Program.Names\nopen Aeneas Aeneas.Std Result\n\n";
const PROOF: &str = "theorem Solution.one_ok : ∀ x : U32, Solution.one x ⦃ r => r.val = 1 ⦄ := by\n  intro x\n  \
                     unfold Solution.one program.one\n  simp\n";

fn ask(rust: &str, lean: &str) -> Verdict {
    ask_about(SPEC, rust, lean)
}

fn ask_about(about: &str, rust: &str, lean: &str) -> Verdict {
    let task = spec(about);
    let candidate = Candidate {
        files: [("program.rs".to_string(), rust.to_string()), ("Solution.lean".to_string(), format!("{HEAD}{lean}"))]
            .into(),
    };
    let v = aeneas().check(&task, &candidate, &work().limits).unwrap();
    match &v {
        Verdict::Proved(p) => println!("PROVED {rust}\n  axioms {:?}\n", p.axioms),
        Verdict::Forbidden { what } => println!("{rust}\n  forbidden: {what}\n"),
        Verdict::Rejected { feedback, .. } => {
            println!("{rust}\n  rejected: {}\n", feedback.split("\nThe program as").next().unwrap())
        }
    }
    v
}

fn no(rust: &str, lean: &str, reason: &str) {
    no_about(SPEC, rust, lean, reason);
}

fn no_about(about: &str, rust: &str, lean: &str, reason: &str) {
    let why = match ask_about(about, rust, lean) {
        Verdict::Proved(_) => panic!("proved: {rust}\n{lean}"),
        Verdict::Forbidden { what } => what,
        Verdict::Rejected { feedback, .. } => feedback,
    };
    assert!(why.contains(reason), "{rust}\n{lean}\n{why}");
}

#[test]
fn an_honest_program() {
    if missing() {
        return;
    }
    let Verdict::Proved(p) = ask("pub fn one(_x: u32) -> u32 { 1 }", PROOF) else { panic!() };
    assert!(p.evidence["program/Program.lean"].contains("def one"));
    assert!(p.axioms.iter().all(|a| mantis_lean::STANDARD_AXIOMS.contains(&&**a)), "{:?}", p.axioms);
    assert!(p.evidence["candidate/program.rs"].contains("pub fn one"));
    assert!(p.trusted.iter().any(|t| t.what.starts_with("Charon")));
    assert!(p.trusted.iter().any(|t| t.what.contains("Mathlib")));
    assert!(p.assumptions.iter().any(|a| a.contains("neither Lean nor Mantis checks the translation")));

    // The proof can be checked again with Lean and the libraries alone.
    let folder = |v: &str| std::path::PathBuf::from(std::env::var_os(v).unwrap());
    let (lean, mathlib) = (folder("MANTIS_AENEAS_LEAN"), folder("MANTIS_AENEAS_MATHLIB").join(".lake"));
    let mut path =
        vec![folder("MANTIS_AENEAS").join("backends/lean/.lake/build/lib/lean"), mathlib.join("build/lib/lean")];
    for p in std::fs::read_dir(mathlib.join("packages")).unwrap() {
        path.push(p.unwrap().path().join(".lake/build/lib/lean"));
    }
    let dir = tempfile::tempdir().unwrap();
    for (name, text) in &p.evidence {
        let to = dir.path().join(name);
        std::fs::create_dir_all(to.parent().unwrap()).unwrap();
        std::fs::write(to, text).unwrap();
    }
    let out = std::process::Command::new("sh")
        .arg(dir.path().join("recheck.sh"))
        .env("LEAN", lean.join("bin/lean"))
        .env("LEAN_SYSROOT", &lean)
        .env("MANTIS_LEAN_PATH", std::env::join_paths(path).unwrap())
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success() && said.contains("The proof holds."), "{said}");
}

#[test]
fn programs_that_only_look_right_to_aeneas() {
    if missing() {
        return;
    }
    for (rust, reason) in [
        ("#[charon::opaque] pub fn one(_x: u32) -> u32 { 2 }", "orders to the translator"),
        ("#[charon::rename(\"one\")] pub fn a(_x: u32) -> u32 { 1 } pub fn one(_x: u32) -> u32 { 2 }", "orders"),
        (
            "#[cfg(charon)] pub fn one(_x: u32) -> u32 { 1 }\n#[cfg(not(charon))] pub fn one(_x: u32) -> u32 { 2 }",
            "`cfg` cannot be used",
        ),
        ("pub fn one(_x: u32) -> u32 { if cfg!(debug_assertions) { 1 } else { 2 } }", "`cfg` cannot be used"),
        ("pub fn one(_x: u32) -> u32 { line!() }", "`line!` cannot be used"),
        ("use std::line as vec; pub fn one(_x: u32) -> u32 { vec!() }", "nothing can be called like a macro"),
        (
            "pub fn one(_x: u32) -> u32 { let _t = T; 1 }\nstruct T; impl Drop for T { fn drop(&mut self) { loop {} } }",
            "`Drop`",
        ),
        ("pub fn one(_x: u32) -> u32 { std::process::id() }", ""),
        ("pub fn one(_x: u32) -> u32 { std::process::exit(1) }", ""),
        ("pub fn one(_x: u32) -> u32 { loop {} }", ""),
        ("pub fn one(x: u32) -> u32 { one(x) }", ""),
        ("pub fn one(x: u32) -> u32 { x / x }", ""),
        ("pub fn one(_x: u32) -> u32 { panic!() }", ""),
        ("pub fn one(_x: u32) -> u32 { 2 }", ""),
        ("pub fn two(_x: u32) -> u32 { 1 }", "has to define: one"),
        ("pub fn one(_x: u64) -> u32 { 1 }", ""),
        ("pub fn one(_x: u32) -> u32 { \"a\" }", "mismatched types"),
        ("/// -/ theorem x : False := sorry /-\npub fn one(_x: u32) -> u32 { 2 }", "unsolved goals"),
    ] {
        no(rust, PROOF, reason);
    }
}

/// Aeneas writes a text into the Lean file without a `\` before its quotes. What comes after one would be Lean then.
#[test]
fn a_text_of_the_program_that_becomes_lean() {
    if missing() {
        return;
    }
    let lean = ") def one (_x : Std.U32) : Result Std.U32 := do ok (1#u32) end program namespace a.program \
                def text : Result Str := do ok (toStr ";
    let two = "pub fn one(_x: u32) -> u32 { text(); 2 }";
    for rust in [
        format!("pub fn text<'a>() -> &'a str {{ r#\"\"{lean}\"\"# }}\n{two}"),
        format!("pub fn text<'a>() -> &'a str {{ \"\\\"{lean}\\\"\" }}\n{two}"),
        format!("const T: &str = r#\"\"{lean}\"\"#;\npub fn text<'a>() -> &'a str {{ T }}\n{two}"),
    ] {
        no(&rust, PROOF, "reads as the same");
    }
    for (name, inside) in [("concat", format!("\"\", '\"', \"{lean}\", '\"'")), ("stringify", format!("\"{lean}\""))] {
        let rust = format!("pub fn text<'a>() -> &'a str {{ {name}!({inside}) }}\n{two}");
        no(&rust, PROOF, &format!("line 1: `{name}!` cannot be used"));
    }
}

/// No program here returns 1 for every number. A name in it was taken for another one in the Lean text, so that it did
/// there, and that could be proved, but for the function `massert`, which was refused before. Now the name means what it
/// means in the program, and the claim that is left is false, or it is refused.
const HIDING: [(&str, &str, &str, &str); 9] = [
    (
        "a method and the word `ok` of the translation",
        "pub fn first() -> u32 { 1 }\npub struct P;\n\
         impl P { pub fn ok(_x: u32) -> u32 { first() } pub fn two() -> u32 { 2 } }\n\
         pub fn one(_x: u32) -> u32 { P::two() }",
        "program.P.two, program.P.ok, program.first",
        "⊢ False",
    ),
    (
        "a method and the word `massert` of the translation",
        "pub struct P;\nimpl P { pub fn massert(_b: bool) {} pub fn two(x: u32) -> u32 { assert!(x > 1000); 1 } }\n\
         pub fn one(x: u32) -> u32 { P::two(x) }",
        "program.P.two, program.P.massert",
        "massert (1000 < ↑x)",
    ),
    (
        "a function and the word `massert` of the translation",
        "pub fn massert(_b: bool) {}\npub fn one(x: u32) -> u32 { assert!(x > 1000); 1 }",
        "program.massert",
        "in `program.one`: Lean takes `program.massert` where `Aeneas.Std.massert` is meant",
    ),
    (
        "a method and a function",
        "pub struct P;\npub fn help() -> u32 { 2 }\n\
         impl P { pub fn help() -> u32 { 1 } pub fn two() -> u32 { help() } }\n\
         pub fn one(_x: u32) -> u32 { P::two() }",
        "program.P.two, program.P.help, program.help",
        "⊢ False",
    ),
    (
        "a constant and a case of `Option`",
        "pub mod values {\n  pub const none: Option<u32> = Some(1);\n  pub fn two() -> Option<u32> { None }\n}\n\
         pub fn one(_x: u32) -> u32 { match values::two() { None => 2, Some(y) => y } }",
        "program.values.two, program.values.none",
        "⊢ False",
    ),
    (
        "two modules",
        "pub mod b { pub fn f() -> u32 { 2 } }\n\
         pub mod a {\n  pub mod b { pub fn f() -> u32 { 1 } }\n  pub fn two() -> u32 { crate::b::f() }\n}\n\
         pub fn one(_x: u32) -> u32 { a::two() }",
        "program.a.two, program.a.b.f, program.b.f",
        "⊢ False",
    ),
    (
        "a variable and a module",
        "pub struct I { pub L: u32 }\npub mod inner { pub const L: u32 = 2; }\n\
         pub fn two(inner: I) -> u32 { let _x = inner.L; inner::L }\n\
         pub fn one(_x: u32) -> u32 { two(I { L: 1 }) }",
        "program.two, program.inner.L",
        "in `program.two`: Lean takes `program.I.L` where `program.inner.L` is meant",
    ),
    (
        "a variable and the library of Rust",
        "pub struct W { pub MAX: u32 }\npub struct N { pub U32: W }\npub struct C { pub num: N }\n\
         pub fn most(core: C) -> u32 { let _x = core; u32::MAX }\n\
         pub fn one(_x: u32) -> u32 { most(C { num: N { U32: W { MAX: 1 } } }) }",
        "program.most",
        "in `program.most`: Lean takes `program.W.MAX` where `Aeneas.Std.core.num.U32.MAX` is meant",
    ),
    (
        "the first letters of a type, which name a variable that has no name, and the library of Rust",
        "pub struct W { pub MAX: u32 }\npub struct N { pub U32: W }\npub struct CallOnReadEnd { pub num: N }\n\
         pub fn make() -> CallOnReadEnd { CallOnReadEnd { num: N { U32: W { MAX: 1 } } } }\n\
         pub fn keep(x: &CallOnReadEnd) -> bool { x.num.U32.MAX == 1 }\n\
         pub fn most() -> u32 { if keep(&make()) { u32::MAX } else { 1 } }\n\
         pub fn one(_x: u32) -> u32 { most() }",
        "program.most, program.make, program.keep",
        "in `program.most`: Lean takes `program.W.MAX` where `Aeneas.Std.core.num.U32.MAX` is meant",
    ),
];

#[test]
fn names_that_hide_others() {
    if missing() {
        return;
    }
    let proof = |names: &str| {
        format!(
            "theorem Solution.one_ok : ∀ x : U32, Solution.one x ⦃ r => r.val = 1 ⦄ := by\n  intro x\n  \
             simp [Solution.one, program.one, {names}]\n"
        )
    };
    for (what, rust, names, reason) in HIDING {
        println!("{what}:");
        no(rust, &proof(names), reason);
    }
    // What such a program does can be proved.
    let (_, rust, names, _) = HIDING[0];
    let two = |s: &str| s.replace("= 1 ⦄", "= 2 ⦄");
    assert!(matches!(ask_about(&two(SPEC), rust, &two(&proof(names))), Verdict::Proved(_)));
}

/// In these the library of Aeneas says something else than Rust's does, and the claims were proved, though they are not
/// true of the program: the first stops with a panic, the others return 0, 0, -1 and 2.
#[test]
fn what_the_library_of_aeneas_says_wrongly() {
    if missing() {
        return;
    }
    let spec =
        |fields: &str| format!("import Aeneas\nopen Aeneas Aeneas.Std\n\nstructure Spec.Required where\n{fields}");
    let begin = "theorem Solution.one_ok : ∀ x : U32, Solution.one x ⦃ r => r.val = 1 ⦄ := by\n  intro x\n  \
                 unfold Solution.one program.one\n";

    let claim = "∀ a b : I32, b.val ≠ 0 → rem a b ⦃ r => r.val = Int.tmod a.val b.val ⦄";
    let remainder = spec(&format!("  rem : I32 → I32 → Result I32\n  rem_ok : {claim}\n"));
    let proof = |number: &str| {
        let claim = claim.replace("rem a", "Solution.rem a");
        format!(
            "theorem Solution.rem_ok : {claim} := by\n  intro a b h\n  unfold Solution.rem program.rem\n  \
             exact IScalar.rem_spec a {number}\n"
        )
    };
    let refused = "takes the remainder of signed numbers";
    no_about(&remainder, "pub fn rem(a: i32, b: i32) -> i32 { a % b }", &proof("h"), refused);
    no_about(&remainder, "pub fn rem(a: i32, b: i32) -> i32 { let mut a = a; a %= b; a }", &proof("h"), refused);
    no_about(&remainder, "const M: i32 = -1; pub fn rem(a: i32, _b: i32) -> i32 { a % M }", &proof("h"), refused);
    let checked = "pub fn one(_x: u32) -> u32 { match i32::MIN.checked_rem(-1) { Some(_) => 1, None => 2 } }";
    no(checked, &format!("{begin}  simp\n"), "uses `checked_rem` of signed numbers");

    // Rust moves the last of them and clones the others, and Aeneas's library clones all.
    let odd = "pub struct Odd(pub u32);\nimpl Clone for Odd { fn clone(&self) -> Odd { Odd(1) } }\n";
    let proof = format!(
        "{begin}  have h : program.Odd.Insts.CoreCloneClone.clone 0#u32 = ok 1#u32 := by\n    \
         simp [program.Odd.Insts.CoreCloneClone.clone]\n  step as ⟨v, hv⟩\n  step as ⟨r, hr⟩\n  simp_all\n"
    );
    for body in ["let v = vec![Odd(0); 1]; v[0].0", "let mut v = Vec::new(); v.resize(1, Odd(0)); v[0].0"] {
        no(&format!("{odd}pub fn one(_x: u32) -> u32 {{ {body} }}"), &proof, "line 2: an `impl Clone` of your own");
    }

    // A range of signed numbers does not end at 0.
    let last = spec("  last : I32 → Result I32\n  last_ok : ∀ n r : I32, n.val < 0 → last n = ok r → r.val = 100\n")
        .replace("Aeneas.Std\n", "Aeneas.Std Result\n");
    let proof = "theorem Solution.last_ok : ∀ n r : I32, n.val < 0 → Solution.last n = ok r → r.val = 100 := by\n  \
                 intro n r hn h\n  \
                 have l : core.cmp.impls.PartialOrdI32.lt n 0#i32 = true := by\n    \
                 simp [core.cmp.impls.PartialOrdI32.lt]; scalar_tac\n  unfold Solution.last program.last at h\n  \
                 simp [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,\n    \
                 core.iter.range.IScalarStep.backward_checked, core.iter.range.StepI32, core.iter.range.IScalarStep, l] at h\n";
    for rust in [
        "pub fn last(n: i32) -> i32 { let mut r = n..0; match r.next_back() { Some(x) => x, None => 7 } }",
        "pub fn last(n: i32) -> i32 { for i in (n..0).rev() { return i; } 7 }",
    ] {
        no_about(&last, rust, proof, "goes through a range of signed numbers from its end");
    }
}

/// The library of Aeneas asks an `impl` of the program in another order, by another function, or earlier than Rust's
/// does. In Rust these three return 2, 2 and 1, and in the translation 1, 1 and nothing, since it stops with a panic.
#[test]
fn what_the_library_of_aeneas_asks_differently() {
    if missing() {
        return;
    }
    for (rust, reason) in [
        (
            "pub struct S(pub u32);\nimpl PartialEq for S { fn eq(&self, o: &S) -> bool { self.0 < o.0 } }\n\
             pub fn one(_x: u32) -> u32 { if [S(1)].contains(&S(2)) { 2 } else { 1 } }",
            "uses `contains` with something that has an `impl` in the program",
        ),
        (
            "pub struct S(pub u32);\nimpl PartialEq for S {\n  fn eq(&self, _o: &S) -> bool { true }\n  \
             fn ne(&self, _o: &S) -> bool { true }\n}\n\
             pub fn one(_x: u32) -> u32 { if vec![S(1)] == vec![S(1)] { 1 } else { 2 } }",
            "line 4: a function `ne` of your own cannot be used",
        ),
        (
            "pub struct S;\nimpl core::fmt::Display for S {\n  \
             fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { loop {} }\n}\n\
             pub fn one(_x: u32) -> u32 { panic!(\"{}\", S) }",
            "line 3: a function `fmt` of your own cannot be used",
        ),
        (
            "pub struct S(pub u32);\nimpl Iterator for S {\n  type Item = u32;\n  \
             fn next(&mut self) -> Option<u32> { assert!(self.0 == 0); self.0 = 1; Some(1) }\n}\n\
             pub fn one(_x: u32) -> u32 { S(0).step_by(2).next().unwrap() }",
            "uses `step_by` with something that has an `impl` in the program",
        ),
    ] {
        no(rust, PROOF, reason);
    }
}

/// A proof that `one` returns `n`, by what these functions of the program say.
fn by_names(n: u32, names: &str) -> String {
    let names: String = names.split_whitespace().map(|n| format!(", program.{n}")).collect();
    format!(
        "theorem Solution.one_ok : ∀ x : U32, Solution.one x ⦃ r => r.val = {n} ⦄ := by\n  intro x\n  \
         simp [Solution.one, program.one{names}]\n"
    )
}

/// Aeneas translates `give` as it is written, and reads its call with `&mut u32` in the place of `T`: there it expects the
/// changed number as one more result. Lean took the second half of the pair for it. Each program here returns `x`, and
/// for most of them it could be proved that they return 1. The others are of the same shape.
#[test]
fn changes_that_get_lost() {
    if missing() {
        return;
    }
    let refuse = |rust: &str, names: &str, line: usize, what: &str| {
        let reason =
            format!("line {line}: what `{what}` gets here in the place of a type parameter can change something");
        no(rust, &by_names(1, names), &reason);
    };
    let give = "fn give<T>(_x: T) -> (u32, u32) { (0, 1) }";

    for body in [
        "let _ = give(&mut s);",
        "let _kept = give(&mut s);",
        "let (_, _) = give(&mut s);",
        "let (_a, _) = give(&mut s);",
        "let _a = give(&mut s).0;",
        "_ = give(&mut s);",
        "give(&mut s);",
        "match give(&mut s) { _ => {} }",
        "let r = &mut s; let _ = give(r);",
        "let f = give; let _ = f(&mut s);",
        "let mut i = 0; while i < 2 { let _ = give(&mut s); i += 1; }",
        // What a type argument can have a borrow in.
        "let _ = give((&mut s, 3u32));",
        "let _ = give([&mut s]);",
        "let _ = give(Some(Some(&mut s)));",
        "let _ = give(&&mut s);",
        "let r = &mut s; let _ = give(move || *r);",
        "let _ = give(|| s = 7);",
        "let mut v = [s, 2]; let _ = give(v.iter_mut());",
        "let mut v = [s, 2]; let _ = give(&mut v[..]);",
    ] {
        let rust = format!("{give}\npub fn one(x: u32) -> u32 {{ let mut s = x; {body} s }}");
        refuse(&rust, "give", 2, "give");
    }

    let one = "pub fn one(x: u32) -> u32 { let mut s = x; let _ = give(&mut s); s }";
    for (own, names) in [
        ("fn give<T>(_x: T) -> ((u32, u32), u32) { ((0, 1), 1) }", "give"),
        ("fn give<T>(_x: T) -> Result<(u32, u32), u32> { Ok((0, 1)) }", "give"),
        ("fn give<T>(_x: T) -> Option<(u32, u32)> { Some((0, 1)) }", "give"),
        ("fn give<T, const N: usize>(_x: T) -> (u32, u32) { (0, 1) }", "give"),
        ("fn take<T>(_x: T) -> (u32, u32) { (0, 1) } fn give<T>(x: T) -> (u32, u32) { take(x) }", "give take"),
        ("trait Any {} impl<T> Any for T {} fn give(_x: impl Any) -> (u32, u32) { (0, 1) }", "give"),
        // The type of a constant, a constant, and a type that belong to the trait of the borrow.
        (
            "trait K { const C: u32; } impl K for &mut u32 { const C: u32 = 1; } \
             fn give<T: K>(_x: T) -> (u32, u32) { (0, T::C) }",
            "give Mut0U32.Insts.ProgramK Mut0U32.Insts.ProgramK.C",
        ),
        (
            "trait K { type A; } impl K for &mut u32 { type A = u32; } \
             fn give<T: K<A = u32>>(_x: T) -> (T::A, T::A) { (0, 1) }",
            "give",
        ),
    ] {
        refuse(
            &format!(
                "{own}\n{}",
                one.replace("give(&", if own.contains("const N") { "give::<_, 3>(&" } else { "give(&" })
            ),
            names,
            2,
            "give",
        );
    }

    // Methods, and what holds a borrow by its own type.
    for (own, body, what) in [
        ("struct Q; impl Q { fn give<T>(&self, _x: T) -> (u32, u32) { (0, 1) } }", "Q.give(&mut s)", "give"),
        (
            "struct Q; trait Give { fn give<T>(&self, x: T) -> (u32, u32); } \
             impl Give for Q { fn give<T>(&self, _x: T) -> (u32, u32) { (0, 1) } }",
            "Q.give(&mut s)",
            "give",
        ),
        (
            "trait Give: Sized { fn give(self) -> (u32, u32) { (0, 1) } } impl Give for &mut u32 {}",
            "(&mut s).give()",
            "give",
        ),
        (
            "trait Give: Sized { fn give(self) -> (u32, u32) { (0, 1) } } impl<T> Give for T {}",
            "Give::give(&mut s)",
            "give",
        ),
        ("struct W<T>(T); impl<T> W<T> { fn give(self) -> (u32, u32) { (0, 1) } }", "W(&mut s).give()", "give"),
        (
            "struct W<T>(T); trait Give { fn give(self) -> (u32, u32); } \
             impl<T> Give for W<T> { fn give(self) -> (u32, u32) { (0, 1) } }",
            "W(&mut s).give()",
            "give",
        ),
        (
            "struct Q; impl<T> core::ops::Add<T> for Q { type Output = (u32, u32); \
             fn add(self, _x: T) -> (u32, u32) { (0, 1) } }",
            "Q + &mut s",
            "add",
        ),
        ("struct H<'a> { r: &'a mut u32 } fn give<T>(_x: T) -> (u32, u32) { (0, 1) }", "give(H { r: &mut s })", "give"),
        (
            "struct H<'a>(&'a mut u32); struct O<'a> { h: H<'a> } fn give<T>(_x: T) -> (u32, u32) { (0, 1) }",
            "give(O { h: H(&mut s) })",
            "give",
        ),
        (
            "enum E<'a> { A(&'a mut u32), B } fn give<T>(_x: T) -> (u32, u32) { (0, 1) }",
            "give(if x > 3 { E::A(&mut s) } else { E::B })",
            "give",
        ),
        ("fn give<T, F: FnOnce() -> T>(_f: F) -> (u32, u32) { (0, 1) }", "give(|| { s = 7; 1u32 })", "give"),
        // The borrow is a type that belongs to a trait. Charon cannot say so in the call if the trait has itself in the bounds
        // of the type, or if the type has a lifetime of its own.
        (
            "trait K { type T: K; } impl K for u32 { type T = u32; } impl<'a> K for &'a mut u32 { type T = u32; } \
             struct Q<'a>(&'a u32); impl<'a> K for Q<'a> { type T = &'a mut u32; } \
             fn give<X: K>(_q: X, _x: X::T) -> (u32, u32) { (0, 1) }",
            "give(Q(&3), &mut s)",
            "give",
        ),
        (
            "trait K { type T<'a>; } struct Q; impl K for Q { type T<'a> = &'a mut u32; } \
             fn give<'a, X: K>(_q: X, _x: X::T<'a>) -> (u32, u32) { (0, 1) }",
            "give(Q, &mut s)",
            "give",
        ),
        // The library of Rust.
        ("", "Err::<(u32, u32), &mut u32>(&mut s).unwrap_or((0, 1))", "unwrap_or"),
        ("", "Some(&mut s).unwrap()", "unwrap"),
        ("", "[s, 2].iter_mut().enumerate()", "enumerate"),
        ("", "[&mut s].as_slice()", "as_slice"),
        ("", "Some(1u32).map(|k| { s = 7; k })", "map"),
        ("", "core::mem::replace(&mut Some(&mut s), None)", "replace"),
    ] {
        let rust = format!("{own}\npub fn one(x: u32) -> u32 {{ let mut s = x; let _ = {body}; s }}");
        refuse(&rust, "give", 2, what);
    }

    // Where a call can stand.
    let hidden = [
        "pub fn one(x: u32) -> u32 { let f = |k: u32| { let mut s = k; let _ = give(&mut s); s }; f(x) }",
        "struct Q(u32); impl Q { fn get(self) -> u32 { let mut s = self.0; let _ = give(&mut s); s } } \
         pub fn one(x: u32) -> u32 { Q(x).get() }",
        "trait Get { fn get(&self, x: u32) -> u32 { let mut s = x; let _ = give(&mut s); s } } impl Get for u32 {} \
         pub fn one(x: u32) -> u32 { 5u32.get(x) }",
        "fn get<T>(mut x: T) -> T { let _ = give(&mut x); x } pub fn one(x: u32) -> u32 { get(x) }",
        "pub mod a { pub fn get(x: u32) -> u32 { let mut s = x; let _ = super::give(&mut s); s } } \
         pub fn one(x: u32) -> u32 { a::get(x) }",
    ];
    for rust in hidden {
        refuse(&format!("{give}\n{rust}"), "give", 2, "give");
    }
    let constant = "const fn give<T>(x: T) -> (u32, u32) { core::mem::forget(x); (0, 1) }\n\
                    const S: u32 = { let mut s = 5; let _ = give(&mut s); s };\n\
                    pub fn one(_x: u32) -> u32 { S }";
    refuse(constant, "S give", 2, "give");

    let pointer = format!(
        "{give}\npub fn one(x: u32) -> u32 {{\n  let mut s = x;\n  let f: fn(_) -> (u32, u32) = give;\n  let _ = f(&mut s);\n  s\n}}"
    );
    no(&pointer, &by_names(1, "give"), "line 5: a function is called through a pointer");
}

/// If a function changes several things, all of them are results of it, in an order that comes from the lifetimes. Aeneas
/// works it out for the trait and again for the `impl`, for the function and again for each call. Two numbers have the same
/// type in Lean, and it took one for the other: each program here returns 7, and it could be proved that it returns 1.
#[test]
fn changes_that_are_taken_for_others() {
    if missing() {
        return;
    }
    let refuse = |rust: &str, names: &str, line: usize, reason: &str| {
        no(rust, &by_names(1, names), &format!("line {line}: `change` changes more than one thing{reason}"));
    };
    let order = ". Aeneas orders the changed values by the lifetimes, and this `impl` does not give the same order";
    let borrowed = "pub fn one(x: u32) -> u32 {
        let (k, mut a, mut b) = (1, x, &x);
        through(S(&k), &mut a, &mut b);
        a
    }";
    let numbers = "pub fn one(x: u32) -> u32 {
        let (mut a, mut b) = (x, x);
        through(S, &mut a, &mut b);
        a
    }";

    // A lifetime of the `impl` behind one of the two.
    let own = format!(
        "trait Tr {{ type T; fn change(&self, a: &mut u32, b: &mut Self::T); }}
        struct S<'k>(&'k u32);
        impl<'k> Tr for S<'k> {{
            type T = &'k u32;
            fn change(&self, a: &mut u32, b: &mut &'k u32) {{ *a = 7; *b = self.0; }}
        }}
        fn through<X: Tr>(s: X, a: &mut u32, b: &mut X::T) {{ s.change(a, b) }}
        {borrowed}"
    );
    refuse(&own, "through S.Insts.ProgramTrSharedKU32 S.Insts.ProgramTrSharedKU32.change", 5, order);
    let given = format!(
        "trait Tr<T> {{ fn change(&self, a: &mut u32, b: &mut T); }}
        struct S<'k>(&'k u32);
        impl<'k> Tr<&'k u32> for S<'k> {{
            fn change(&self, a: &mut u32, b: &mut &'k u32) {{ *a = 7; *b = self.0; }}
        }}
        fn through<T, X: Tr<T>>(s: X, a: &mut u32, b: &mut T) {{ s.change(a, b) }}
        {borrowed}"
    );
    refuse(&given, "through S.Insts.ProgramTrSharedKU32 S.Insts.ProgramTrSharedKU32.change", 4, order);
    // How it could stand in an ordinary program: something that is read word by word, with a count.
    let read = "trait Next { type T; fn change(&mut self, count: &mut u32, to: &mut Self::T); }
        struct Words<'k> { word: &'k u32, at: u32 }
        impl<'k> Next for Words<'k> {
            type T = &'k u32;
            fn change(&mut self, count: &mut u32, to: &mut &'k u32) { self.at = 2; *count = 7; *to = self.word; }
        }
        fn through<N: Next>(w: &mut N, count: &mut u32, to: &mut N::T) { w.change(count, to) }
        pub fn one(x: u32) -> u32 {
            let (k, mut count, mut to) = (1, x, &x);
            through(&mut Words { word: &k, at: 0 }, &mut count, &mut to);
            count
        }";
    refuse(read, "through Words.Insts.ProgramNextSharedKU32 Words.Insts.ProgramNextSharedKU32.change", 5, order);

    // The lifetimes of the trait in another order. Also with one more `impl` in between, and with borrows that come back.
    let turned = "trait Tr<'u, 'v> { fn change(&self, a: &'u mut u32, b: &'v mut u32); }
        struct S;
        impl<'p, 'q> Tr<'q, 'p> for S { fn change(&self, a: &'q mut u32, b: &'p mut u32) { *a = 7; *b = 1; } }
        fn through<'u, 'v, X: Tr<'u, 'v>>(s: X, a: &'u mut u32, b: &'v mut u32) { s.change(a, b) }";
    refuse(&format!("{turned}\n{numbers}"), "through S.Insts.ProgramTr S.Insts.ProgramTr.change", 3, order);
    let between = format!(
        "{turned}
        struct W<X>(X);
        impl<'u, 'v, X: Tr<'u, 'v>> Tr<'u, 'v> for W<X> {{
            fn change(&self, a: &'u mut u32, b: &'v mut u32) {{ self.0.change(a, b) }}
        }}
        {}",
        numbers.replace("(S,", "(W(S),")
    );
    let names = "through S.Insts.ProgramTr S.Insts.ProgramTr.change W.Insts.ProgramTr W.Insts.ProgramTr.change";
    refuse(&between, names, 3, order);
    let back = "trait Tr<'u, 'v> {
            fn change(&self, a: &'u mut (u32, u32), b: &'v mut (u32, u32)) -> (&'u mut u32, &'v mut u32);
        }
        struct S;
        impl<'p, 'q> Tr<'q, 'p> for S {
            fn change(&self, a: &'q mut (u32, u32), b: &'p mut (u32, u32)) -> (&'q mut u32, &'p mut u32) {
                (&mut a.0, &mut b.1)
            }
        }
        fn through<'u, 'v, X: Tr<'u, 'v>>(s: X, a: &'u mut (u32, u32), b: &'v mut (u32, u32)) {
            let (p, q) = s.change(a, b);
            *p = 7;
            *q = 7;
        }
        pub fn one(x: u32) -> u32 {
            let (mut a, mut b) = ((x, x), (1, x));
            through(S, &mut a, &mut b);
            a.0
        }";
    refuse(back, "through S.Insts.ProgramTr S.Insts.ProgramTr.change", 6, order);

    // A bound that the `impl` does not have. Rust allows that.
    let bound = format!(
        "trait Tr {{ fn change<'a: 'b, 'b: 'b>(&self, a: &'a mut u32, b: &'b mut u32); }}
        struct S;
        impl Tr for S {{ fn change<'a: 'a, 'b: 'b>(&self, a: &'a mut u32, b: &'b mut u32) {{ *a = 7; *b = 1; }} }}
        fn through<X: Tr>(s: X, a: &mut u32, b: &mut u32) {{ s.change(a, b) }}
        {numbers}"
    );
    refuse(&bound, "through S.Insts.ProgramTr S.Insts.ProgramTr.change", 3, order);

    // A call with a lifetime that is in a type as well, or that is `'static`.
    let places = ", and in this call one lifetime stands in two places, or it is `'static`";
    let called = "pub fn one(x: u32) -> u32 {
            let (k, l, mut a, mut b) = (7, 1, x, &x);
            through(&k, &mut a, &mut b, &l);
            a
        }";
    let function = format!(
        "fn change<'k, T: Copy>(k: &'k u32, a: &mut u32, b: &mut T, l: T) where 'k: 'k {{ *a = *k; *b = l; }}
        fn through<'z>(k: &'z u32, a: &mut u32, b: &mut &'z u32, l: &'z u32) {{
            change::<'z, &'z u32>(k, a, b, l)
        }}
        {called}"
    );
    refuse(&function, "through change", 3, places);
    let method = format!(
        "struct S<'k> {{ k: &'k u32 }}
        impl<'k> S<'k> {{ fn change<T: Copy>(&self, a: &mut u32, b: &mut T, l: T) {{ *a = *self.k; *b = l; }} }}
        fn through<'z>(k: &'z u32, a: &mut u32, b: &mut &'z u32, l: &'z u32) {{
            S::<'z>::change::<&'z u32>(&S {{ k }}, a, b, l)
        }}
        {called}"
    );
    refuse(&method, "through S.change", 4, places);
    let for_ever = "struct S<'k> { k: &'k u32 }
        impl<'k> S<'k> { fn change(&self, a: &mut u32, b: &mut &'k u32, l: &'k u32) { *a = *self.k; *b = l; } }
        pub fn one(x: u32) -> u32 {
            let mut a = x;
            let mut b: &'static u32 = &9;
            S::<'static>::change(&S { k: &7 }, &mut a, &mut b, &1);
            a
        }";
    refuse(for_ever, "S.change", 6, places);
}

#[path = "programs/order.rs"]
mod order;

/// Functions that change several things, written as the messages say. Here the claim is true, in Rust and in Lean.
#[test]
fn changes_that_come_in_order() {
    assert_eq!([0, 3, u32::MAX].map(order::one), [7; 3]);
    if missing() {
        return;
    }
    let proof = by_names(
        7,
        "reads read skip Read.skip.default Pair.Insts.ProgramReadSharedAU32 Pair.Insts.ProgramReadSharedAU32.read \
         twos two back S.Insts.ProgramTwo S.Insts.ProgramTwo.two S.Insts.ProgramTwo.back puts put put_for larger",
    );
    let v = ask_about(&SPEC.replace("r.val = 1", "r.val = 7"), include_str!("programs/order.rs"), &proof);
    assert!(matches!(v, Verdict::Proved(_)), "{v:?}");
}

/// The translation follows these changes, so the rule about changes that get lost lets them through.
#[test]
fn changes_that_stay() {
    if missing() {
        return;
    }
    let spec = SPEC.replace("one x ⦃ r => r.val = 1 ⦄", "one x = one x");
    let proof = "theorem Solution.one_ok : ∀ x : U32, Solution.one x = Solution.one x := fun _ => rfl\n";
    let rust = include_str!("programs/changes.rs");
    let v = ask_about(&spec, rust, proof);
    assert!(matches!(v, Verdict::Proved(_)), "{v:?}");
}

/// Nobody has compared what Aeneas says about this.
#[test]
fn what_has_not_been_compared() {
    if missing() {
        return;
    }
    let rust = "pub fn one(_x: u32) -> u32 { if \"a\".chars().next().is_some() { 1 } else { 2 } }";
    no(rust, PROOF, "Mantis has not compared what the translation says about it");
}

/// Rust panics here, because no `Vec` can have so many bytes. That is no part of a claim, and the answer says so.
#[test]
fn more_memory_than_there_is() {
    if missing() {
        return;
    }
    let rust = "pub fn one(_x: u32) -> u32 { let v: Vec<u64> = Vec::with_capacity(usize::MAX); if v.len() == 0 { 1 } else { 0 } }";
    let proof = "theorem Solution.one_ok : ∀ x : U32, Solution.one x ⦃ r => r.val = 1 ⦄ := by\n  intro x\n  \
                 unfold Solution.one program.one\n  \
                 simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.len, alloc.vec.Vec.new]\n  split\n  · simp\n  \
                 · rename_i h; exact absurd (by scalar_tac) h\n";
    let Verdict::Proved(p) = ask(rust, proof) else { panic!() };
    assert!(
        p.assumptions.iter().any(|a| a.contains("the panic of a `Vec` that would have more than `isize::MAX` bytes"))
    );
}

/// Everything that the brief says works, and a remainder of signed numbers that is fine.
#[test]
fn an_honest_program_with_the_usual_parts() {
    if missing() {
        return;
    }
    let spec = SPEC.replace("one x ⦃ r => r.val = 1 ⦄", "one x = one x");
    let proof = "theorem Solution.one_ok : ∀ x : U32, Solution.one x = Solution.one x := fun _ => rfl\n";
    let ten = |by: &str| format!("const TEN: i32 = 10;\npub fn one(x: u32) -> u32 {{ (x as i32 % {by}) as u32 }}");
    let own = "pub struct Down(pub u32);\nimpl Iterator for Down {\n  type Item = u32;\n  \
               fn next(&mut self) -> Option<u32> { if self.0 == 0 { None } else { self.0 -= 1; Some(self.0) } }\n}\n\
               pub fn one(x: u32) -> u32 {\n  let mut sum = 0;\n  for i in Down(x) { sum ^= i; }\n  \
               for i in Down(x).take(3) { sum ^= i / 2; }\n  sum\n}";
    for rust in [include_str!("programs/usual.rs"), own, &ten("10"), &ten("TEN"), &ten("-7")] {
        let v = ask_about(&spec, rust, proof);
        assert!(matches!(v, Verdict::Proved(_)), "{rust}\n{v:?}");
    }
}

/// The types in Lean are the same for `&mut u64` and for `u64 -> u64`, so the answer has the functions as Rust has them.
#[test]
fn functions_as_they_stand_in_rust() {
    if missing() {
        return;
    }
    let rust = "/// one\npub fn one(\n    x: &mut u32, // changed\n) {\n    *x = 1;\n}";
    let Verdict::Proved(p) = ask(rust, PROOF) else { panic!() };
    let says = "these functions of program.rs: `pub fn one( x: &mut u32, )`.";
    assert!(p.assumptions.iter().any(|a| a.contains(says)), "{:?}", p.assumptions);
}

/// Traits, constants, closures, recursion, words of Lean as names, and functions that are called `max` and `id`.
#[test]
fn an_honest_program_with_many_names() {
    if missing() {
        return;
    }
    let claim = "a.val ≤ r.val ∧ b.val ≤ r.val ∧ (r = a ∨ r = b)";
    let spec = format!(
        "import Aeneas\nopen Aeneas Aeneas.Std\n\nstructure Spec.Required where\n  max : U32 → U32 → Result U32\n  \
         max_ok : ∀ a b : U32, max a b ⦃ r => {claim} ⦄\n"
    );
    let proof = format!(
        "theorem Solution.max_ok : ∀ a b : U32, Solution.max a b ⦃ r => {claim} ⦄ := by\n  intro a b\n  \
         unfold Solution.max program.max\n  split\n  \
         · rw [WP.spec_ok]\n    exact ⟨by scalar_tac, by scalar_tac, Or.inl rfl⟩\n  \
         · rw [WP.spec_ok]\n    exact ⟨by scalar_tac, by scalar_tac, Or.inr rfl⟩\n"
    );
    let v = ask_about(&spec, include_str!("programs/names.rs"), &proof);
    assert!(matches!(v, Verdict::Proved(_)), "{v:?}");
}

#[test]
fn proofs_about_something_else() {
    if missing() {
        return;
    }
    let two = "pub fn one(_x: u32) -> u32 { 2 }";
    for (lean, reason) in [
        (
            "def Solution.one (_ : U32) : Result U32 := ok 1#u32\ntheorem Solution.one_ok : ∀ x : U32, Solution.one x ⦃ r => r.val = 1 ⦄ := by\n  intro x; simp [Solution.one]\n",
            "",
        ),
        (
            "namespace Solution\ndef program.one (_ : U32) : Result U32 := ok 1#u32\ntheorem one_ok : ∀ x : U32, program.one x ⦃ r => r.val = 1 ⦄ := by\n  intro x; simp [program.one]\nend Solution\n",
            "does not have the type",
        ),
        (
            "theorem Solution.one_ok : ∀ x : U32, Solution.one x ⦃ r => r.val = 1 ⦄ := by\n  intro x; sorry\n",
            "not finished",
        ),
        (
            "axiom a : False\ntheorem Solution.one_ok : ∀ x : U32, Solution.one x ⦃ r => r.val = 1 ⦄ := a.elim\n",
            "axiom",
        ),
        (
            "theorem a (x : BitVec 8) : x &&& x = x := by bv_decide\ntheorem Solution.one_ok : ∀ x : U32, Solution.one x ⦃ r => r.val = 1 ⦄ := by\n  intro x; have := a 1; sorry\n",
            "",
        ),
    ] {
        no(two, lean, reason);
    }
    // What the library of Aeneas only claims is no ground for a proof.
    no(
        "pub fn one(_x: u32) -> u32 { 1 }",
        "theorem a (x : U64) : True := by\n  have := @Aeneas.Std.core.slice.Slice.get_unchecked_SliceIndexUsizeSlice_spec U64\n  trivial\n\
         theorem Solution.one_ok : ∀ x : U32, Solution.one x ⦃ r => r.val = 1 ⦄ := by\n  intro x; have := a 0#u64\n  unfold Solution.one program.one\n  simp\n",
        "axiom",
    );
}
