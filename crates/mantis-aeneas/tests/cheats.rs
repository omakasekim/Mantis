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
    let task = task([("Spec.lean".to_string(), SPEC.to_string())].into());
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
    let one = "pub fn one(_x: u32) -> u32 { 1 }";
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
    // Names that the translation would confuse with those of the library. Aeneas refuses some of them itself.
    no(&format!("{one}\npub fn ok(x: u32) -> u32 {{ x }}"), PROOF, "Name clash");
    no(&format!("{one}\npub mod Std {{ pub struct U32 {{ pub x: u8 }} }}"), PROOF, "");
    no(&format!("{one}\npub mod Nat {{ pub fn succ(x: u32) -> u32 {{ x }} }}"), PROOF, "Rename it");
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
