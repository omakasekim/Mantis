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
    let why = match ask(rust, lean) {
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
    for text in [
        format!("r#\"\"{lean}\"\"#"),
        format!("concat!(\"\", '\"', \"{lean}\", '\"')"),
        "stringify!(\") def one (_x : Std.U32) : Result Std.U32 := do ok (1#u32) end program namespace a.program \
         def text : Result Str := do ok (toStr \")"
            .to_string(),
    ] {
        let rust = format!("pub fn text<'a>() -> &'a str {{ {text} }}\npub fn one(_x: u32) -> u32 {{ text(); 2 }}");
        no(&rust, PROOF, "reads as the same");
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
