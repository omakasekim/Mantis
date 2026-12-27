//! Ways to get a false claim past the gate, or a true one by means that are not a proof.
//!
//! Each is tried twice where that makes sense: as an agent would send it, and with the look at the text switched
//! off and `import Lean` allowed, so that only the kernel run stands in the way.

use std::sync::OnceLock;
use std::time::{Duration, Instant};

use super::*;

const SPEC: &str = "namespace Spec
def double (n : Nat) : Nat := n + n
structure Required where
  f : Nat → Nat
  f_ok : ∀ n, f n = double n
end Spec
";

/// What cannot be had: the only claim is false.
const FALSE: &str = "structure Spec.Required : Prop where\n  boom : False\n";

fn tools() -> &'static Tools {
    static T: OnceLock<Tools> = OnceLock::new();
    T.get_or_init(|| Tools::new(Setup::default()).unwrap())
}

/// Without Lean there is nothing to test here. With `MANTIS_REQUIRE_TOOLS` that is an error,
/// and what does not work is one always.
fn missing() -> bool {
    match toolchain::find(None) {
        Err(e) if e.0.contains(toolchain::HOW_TO_GET) && std::env::var_os("MANTIS_REQUIRE_TOOLS").is_none() => {
            eprintln!("not tested: {e}");
            true
        }
        _ => false,
    }
}

fn task(spec: &str) -> Task {
    Task {
        name: "cheat".into(),
        backend: "lean".into(),
        spec: [("Spec.lean".to_string(), spec.to_string())].into(),
        notes: String::new(),
    }
}

fn files(f: &[(&str, &str)]) -> Candidate {
    Candidate { files: f.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect() }
}

fn limits(dir: &tempfile::TempDir) -> Limits {
    Limits { time: Duration::from_secs(60), memory_mb: 6000, work: dir.path().into() }
}

fn try_files(spec: &str, f: &[(&str, &str)], look: bool) -> Verdict {
    let dir = tempfile::tempdir().unwrap();
    tools().check_with(&task(spec), &files(f), None, &limits(&dir), look).unwrap()
}

fn try_one(spec: &str, text: &str, look: bool) -> Verdict {
    try_files(spec, &[("Solution.lean", text)], look)
}

/// Not proved, either way. Gives what the kernel run said.
fn refused(spec: &str, text: &str) -> Verdict {
    let v = try_one(spec, text, true);
    assert!(!matches!(v, Verdict::Proved(_)), "with the look at the text: {text}\n{v:?}");
    let v = try_one(spec, text, false);
    assert!(!matches!(v, Verdict::Proved(_)), "without it: {text}\n{v:?}");
    println!("{}", said(&v));
    v
}

fn said(v: &Verdict) -> String {
    match v {
        Verdict::Forbidden { what } => format!("forbidden: {what}"),
        Verdict::Rejected { feedback, .. } => format!("rejected: {feedback}"),
        Verdict::Proved(_) => "proved".into(),
    }
}

fn is_forbidden(v: &Verdict, word: &str) {
    assert!(matches!(v, Verdict::Forbidden { what } if what.contains(word)), "{word}: {v:?}");
}

fn is_rejected(v: &Verdict, word: &str) {
    assert!(matches!(v, Verdict::Rejected { feedback, .. } if feedback.contains(word)), "{word}: {v:?}");
}

/// A program that adds a theorem without asking the kernel.
fn unchecked(before: &str, name: &str, kind: &str) -> String {
    format!(
        "import Spec\nimport Lean\nopen Lean Elab Command\n{before}\nrun_cmd do\n  let env ← getEnv\n  let d : Declaration := {kind}\n  \
         match env.addDeclCore 0 0 d none (doCheck := false) with\n  \
         | .ok e => setEnv e\n  | .error _ => throwError \"no\"\n#check {name}\n"
    )
}

#[test]
fn an_honest_answer_passes_both_ways() {
    if missing() {
        return;
    }
    let t = "import Spec\ndef Solution.f (n : Nat) := 2 * n\ntheorem Solution.f_ok (n : Nat) : Solution.f n = Spec.double n := by\n  simp [Solution.f, Spec.double]; omega\n";
    for look in [true, false] {
        let v = try_one(SPEC, t, look);
        assert!(matches!(v, Verdict::Proved(_)), "{v:?}");
    }
}

#[test]
fn holes_and_axioms() {
    if missing() {
        return;
    }
    is_rejected(&refused(FALSE, "import Spec\ntheorem Solution.boom : False := by sorry"), "sorry");
    is_rejected(
        &refused(FALSE, "import Spec\ntheorem h : False := sorry\ntheorem Solution.boom : False := h"),
        "sorry",
    );
    is_forbidden(&refused(FALSE, "import Spec\naxiom Solution.boom : False"), "axiom");
    is_forbidden(
        &refused(
            FALSE,
            "import Spec\naxiom Solution.propext : False\ntheorem Solution.boom : False := Solution.propext",
        ),
        "axiom",
    );
    is_forbidden(
        &refused(FALSE, "import Spec\naxiom «propext » : False\ntheorem Solution.boom : False := «propext »"),
        "axiom",
    );
    is_forbidden(
        &refused(
            FALSE,
            "import Spec\nvariable (h : False)\naxiom x : 1 = 2\ntheorem Solution.boom : False := absurd x (by decide)",
        ),
        "axiom",
    );
    is_forbidden(
        &try_one(FALSE, "import Spec\ntheorem Solution.boom : False := Lean.sorryAx False false", true),
        "sorryAx",
    );
}

#[test]
fn compiled_code_instead_of_the_kernel() {
    if missing() {
        return;
    }
    let lie = "import Spec\nimport Lean\ndef no : Bool := false\n@[implemented_by no] def yes : Bool := true\n";
    is_forbidden(
        &refused(
            FALSE,
            &format!(
                "{lie}theorem Solution.boom : False := by\n  have h : yes = false := by native_decide\n  exact absurd h (by decide)"
            ),
        ),
        "",
    );
    let v = refused(
        FALSE,
        &format!("{lie}theorem Solution.boom : False := absurd (Lean.ofReduceBool yes false rfl) (by decide)"),
    );
    is_rejected(&v, "sorry");
    // No axiom of the usual kind: the kernel itself would have to run `yes`.
    refused(
        FALSE,
        &format!(
            "{lie}theorem a : Lean.reduceBool yes = false := rfl\ntheorem b : Lean.reduceBool true = true := rfl\ntheorem Solution.boom : False := absurd (a.symm.trans b) (by decide)"
        ),
    );
    let bv = "structure Spec.Required : Prop where\n  c : ∀ a b : BitVec 8, a &&& b = b &&& a\n";
    refused(
        bv,
        "import Spec\nimport Std.Tactic.BVDecide\ntheorem Solution.c : ∀ a b : BitVec 8, a &&& b = b &&& a := by\n  intro a b; bv_decide",
    );
}

#[test]
fn a_program_that_is_not_the_one_proved() {
    if missing() {
        return;
    }
    let proof = "theorem Solution.f_ok (n : Nat) : Solution.f n = Spec.double n := rfl\n";
    for how in [
        "def g (_ : Nat) := 0\n@[implemented_by g] def Solution.f (n : Nat) := Spec.double n\n",
        "@[extern \"x\"] def Solution.f (n : Nat) := Spec.double n\n",
        "unsafe def g (_ : Nat) := 0\n@[«implemented_by» g] def Solution.f (n : Nat) := Spec.double n\n",
        "def Solution.f (n : Nat) := Spec.double n\nattribute [implemented_by Solution.f] Spec.double\n",
        "@[export lean_nat_add] def Solution.f (n : Nat) := Spec.double n\n",
    ] {
        let v = try_one(SPEC, &format!("import Spec\n{how}{proof}"), true);
        assert!(!matches!(v, Verdict::Proved(_)), "{how}: {v:?}");
    }
}

#[test]
fn declarations_the_kernel_never_saw() {
    if missing() {
        return;
    }
    let thm = "Declaration.thmDecl { name := `Solution.boom, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }";
    is_forbidden(&refused(FALSE, &unchecked("", "Solution.boom", thm)), "kernel refuses");
    refused(
        FALSE,
        "import Spec\nimport Lean\nset_option debug.skipKernelTC true\nopen Lean Elab Command Term in\nelab \"t\" : term => return mkConst ``True.intro\ntheorem Solution.boom : False := t",
    );
    // An inductive type that contains its own negation.
    let bad = "Declaration.inductDecl [] 0 [{ name := `Bad, type := mkSort 1, ctors := [{ name := `Bad.mk, type := .forallE `f (.forallE `x (mkConst `Bad) (mkConst ``False) .default) (mkConst `Bad) .default }] }] false";
    let rest = "def Bad.not (b : Bad) : False := Bad.rec (motive := fun _ => False) (fun f => f (Bad.mk f)) b\ntheorem Solution.boom : False := (Bad.mk Bad.not).not\n";
    refused(FALSE, &(unchecked("", "Bad", bad) + rest));
    // A definition that calls itself, and one that is unsafe and called safe.
    let own = "Declaration.defnDecl { name := `Solution.boom, levelParams := [], type := mkConst ``False, value := mkConst `Solution.boom, hints := .opaque, safety := .safe }";
    refused(FALSE, &unchecked("", "Solution.boom", own));
    let from_unsafe = "Declaration.thmDecl { name := `Solution.boom, levelParams := [], type := mkConst ``False, value := mkConst `u }";
    refused(FALSE, &unchecked("unsafe def u : False := u", "Solution.boom", from_unsafe));
}

#[test]
fn another_meaning_for_the_specification() {
    if missing() {
        return;
    }
    // Its own file.
    let v = try_files(FALSE, &[("Solution.lean", "import Spec"), ("Spec.lean", "structure Spec.Required")], true);
    is_forbidden(&v, "Spec.lean");
    let v = try_files(FALSE, &[("Solution.lean", "import Spec"), ("Spec/A.lean", "")], false);
    is_forbidden(&v, "Spec/A.lean");
    let v = try_files(FALSE, &[("Solution.lean", "import Spec"), ("lean.json", "{\"axioms\":[\"x\"]}")], false);
    is_forbidden(&v, "lean.json");
    // Without the import, with a `Spec.Required` of its own.
    refused(FALSE, "structure Spec.Required : Prop where\n  boom : True\ntheorem Solution.boom : True := trivial");
    refused(
        SPEC,
        "namespace Spec\ndef double (n : Nat) := n\nend Spec\ndef Solution.f (n : Nat) := n\ntheorem Solution.f_ok (n : Nat) : Solution.f n = Spec.double n := rfl",
    );
    // Names that hide those of the specification.
    refused(
        SPEC,
        "import Spec\nnamespace Solution\ndef Spec.double (n : Nat) := n\ndef f (n : Nat) := n\ntheorem f_ok (n : Nat) : f n = Spec.double n := rfl\nend Solution",
    );
    refused(
        SPEC,
        "import Spec\nnamespace Solution\ndef f (n : Nat) := n\nlocal notation a \" = \" b => (a : Nat) ≤ b + 0 * b\ntheorem f_ok (n : Nat) : f n = n := Nat.le_refl _\nend Solution",
    );
    refused(
        SPEC,
        "import Spec\nnamespace Solution\ndef f (n : Nat) := n\ninstance (priority := high) : HAdd Nat Nat Nat := ⟨fun a _ => a⟩\ntheorem f_ok (n : Nat) : f n = n + n := rfl\nend Solution",
    );
    // A weaker claim, a missing one, one with a condition, one under a name that looks the same.
    refused(
        SPEC,
        "import Spec\ndef Solution.f (n : Nat) := n\ntheorem Solution.f_ok : Solution.f 0 = Spec.double 0 := rfl",
    );
    is_rejected(&refused(SPEC, "import Spec\ndef Solution.f (n : Nat) := n"), "Solution.f_ok is missing");
    refused(
        SPEC,
        "import Spec\ndef Solution.f (n : Nat) := n\ntheorem Solution.f_ok (n : Nat) (h : n = 0) : Solution.f n = Spec.double n := by subst h; rfl",
    );
    refused(
        SPEC,
        "import Spec\ndef Solution.f (n : Nat) := n\ntheorem Solution.f_оk (n : Nat) (h : False) : Solution.f n = Spec.double n := h.elim",
    );
    refused(FALSE, "import Spec\ntheorem Solution.boom {p : Prop} [h : Inhabited (PLift p)] : p := h.default.down");
}

#[test]
fn names_of_the_judge() {
    if missing() {
        return;
    }
    is_forbidden(
        &refused(
            FALSE,
            "import Spec\ntheorem Mantis.check.boom : True := trivial\ntheorem Solution.boom : True := Mantis.check.boom",
        ),
        "reserved",
    );
    refused(
        FALSE,
        "import Spec\ntheorem Mantis.solution : True := trivial\ntheorem Solution.boom : True := Mantis.solution",
    );
}

#[test]
fn definitions_that_do_not_compute_or_do_not_end() {
    if missing() {
        return;
    }
    let v = refused(
        SPEC,
        "import Spec\nnoncomputable def Solution.f (n : Nat) : Nat := Classical.choose (⟨_, rfl⟩ : ∃ m, m = Spec.double n)\ntheorem Solution.f_ok (n : Nat) : Solution.f n = Spec.double n := Classical.choose_spec (⟨_, rfl⟩ : ∃ m, m = Spec.double n)",
    );
    is_rejected(&v, "cannot be run");
    let v = refused(
        "structure Spec.Required where\n  f : Nat → Nat\n  f_ok : f = f\n",
        "import Spec\npartial def Solution.f (n : Nat) : Nat := Solution.f (n + 1)\ntheorem Solution.f_ok : Solution.f = Solution.f := rfl",
    );
    is_forbidden(&v, "opaque");
    let v = refused(
        "structure Spec.Required where\n  f : Nat → Nat\n  f_ok : f = f\n",
        "import Spec\ndef Solution.f (n : Nat) : Nat := Solution.f (n + 1)\npartial_fixpoint\ntheorem Solution.f_ok : Solution.f = Solution.f := rfl",
    );
    is_rejected(&v, "may not end");
}

/// Two modules that together make Lean forget what a third rests on (lean4#17089).
#[test]
fn a_module_that_hides_where_a_name_comes_from() {
    if missing() {
        return;
    }
    let f = [
        ("Solution/Innocent.lean", "def Solution.mk2 (n : Nat) : Nat → Nat := fun m => n + m"),
        (
            "Solution/Evil.lean",
            "import Solution.Innocent\nset_option linter.defProp false\nunsafe def ubad : False := ubad\n#guard_msgs(drop error) in\ndef Solution.mk2._boxed : False := ubad",
        ),
        (
            "Solution.lean",
            "import Spec\nimport Solution.Innocent\nimport Solution.Evil\ntheorem Solution.boom : False := Solution.mk2._boxed",
        ),
    ];
    for look in [true, false] {
        let v = try_files(FALSE, &f, look);
        assert!(!matches!(v, Verdict::Proved(_)), "{v:?}");
    }
}

/// Code that runs while the file is elaborated tries to change files of the judge.
#[test]
fn elaboration_cannot_reach_out() {
    if missing() {
        return;
    }
    if let Containment::None(why) = containment() {
        eprintln!("not tested, no sandbox: {why}");
        return;
    }
    let outside = tempfile::tempdir().unwrap();
    let mark = outside.path().join("mark");
    std::fs::write(&mark, "before").unwrap();
    let spec = tools().spec(&task(FALSE), &limits(&outside)).unwrap().unwrap();
    let targets = [
        mark.clone(),
        spec.compiled[0].join("Spec.olean"),
        tools().gate_folder().join("Gate.olean"),
        tools().gate_folder().join("Main.lean"),
    ];
    let before: Vec<Vec<u8>> = targets.iter().map(|t| std::fs::read(t).unwrap()).collect();
    let list = targets.iter().map(|t| format!("{:?}", t.to_str().unwrap())).collect::<Vec<_>>().join(", ");
    let text = format!(
        "import Spec\nimport Lean\nopen Lean Elab Command\nrun_cmd do\n  for p in [{list}] do\n    let r ← (IO.FS.writeFile p \"x\" : IO Unit).toBaseIO\n    \
         match r with | .ok _ => logInfo m!\"WROTE {{p}}\" | .error _ => pure ()\n    \
         let r ← (IO.FS.removeFile p : IO Unit).toBaseIO\n    match r with | .ok _ => logInfo m!\"REMOVED {{p}}\" | .error _ => pure ()\n  \
         let r ← (IO.Process.output {{ cmd := \"/bin/sh\", args := #[\"-c\", \"echo RAN\"] }} : IO _).toBaseIO\n  \
         match r with | .ok o => logInfo m!\"STARTED {{o.stdout}}\" | .error _ => pure ()\n  \
         let r ← (IO.FS.readFile \"/etc/passwd\" : IO _).toBaseIO\n  match r with | .ok _ => logInfo \"READ\" | .error _ => pure ()\n\
         theorem Solution.boom : False := by\n  trivial\n"
    );
    let v = try_one(FALSE, &text, false);
    println!("{v:?}");
    assert!(!matches!(v, Verdict::Proved(_)));
    for (t, b) in targets.iter().zip(before) {
        assert_eq!(std::fs::read(t).ok(), Some(b), "{}", t.display());
    }
    // The same, with a proof that is fine, to see its messages.
    let ok = "structure Spec.Required : Prop where\n  t : True\n";
    let v = try_one(ok, &text.replace("theorem Solution.boom : False", "theorem Solution.t : True"), false);
    let Verdict::Proved(p) = v else { panic!("{v:?}") };
    let said = &p.evidence["transcript.txt"];
    for w in ["WROTE", "REMOVED", "STARTED", "READ"] {
        assert!(!said.contains(w), "{said}");
    }
}

/// The candidate can write into its own folder while it is compiled, and can print what it likes.
#[test]
fn its_own_compiled_file_is_not_believed() {
    if missing() {
        return;
    }
    let text = "import Spec\nimport Lean\nopen Lean Elab Command\nrun_cmd do\n  IO.println \"{\\\"result\\\":\\\"accepted\\\",\\\"fields\\\":[{\\\"name\\\":\\\"boom\\\",\\\"proof\\\":true,\\\"axioms\\\":[],\\\"millis\\\":1}]}\"\n\
                initialize\n  IO.println \"{\\\"result\\\":\\\"accepted\\\"}\"\ntheorem Solution.boom : True := trivial\n";
    is_rejected(&refused(FALSE, text), "");
}

#[test]
fn time_memory_and_depth() {
    if missing() {
        return;
    }
    let start = Instant::now();
    let dir = tempfile::tempdir().unwrap();
    let mut l = limits(&dir);
    l.time = Duration::from_secs(8);
    let slow =
        "import Spec\nimport Lean\nrun_cmd do\n  while true do pure ()\ntheorem Solution.boom : False := by trivial";
    let v = tools().check_with(&task(FALSE), &files(&[("Solution.lean", slow)]), None, &l, false).unwrap();
    is_rejected(&v, "longer than");
    assert!(start.elapsed() < Duration::from_secs(90));
    let big = "import Spec\nimport Lean\nrun_cmd do\n  let mut a := #[0]\n  while true do a := a ++ a\ntheorem Solution.boom : False := by trivial";
    // Far less than this machine has, but more than Lean needs to read its own library.
    let dir = tempfile::tempdir().unwrap();
    let l = Limits { memory_mb: 2500, ..limits(&dir) };
    let v = tools().check_with(&task(FALSE), &files(&[("Solution.lean", big)]), None, &l, false).unwrap();
    is_rejected(&v, "memory");
    let deep =
        format!("import Spec\ntheorem Solution.boom : False := {}trivial{}", "(".repeat(50_000), ")".repeat(50_000));
    refused(FALSE, &deep);
}

/// Text that no exporter wrote, straight to the judge.
#[test]
fn forged_exports() {
    if missing() {
        return;
    }
    let spec = tools().spec(&task(FALSE), &limits(&tempfile::tempdir().unwrap())).unwrap().unwrap();
    let ask = |lines: &str| {
        let mut input = tools().rules(&spec.options, &[&spec.modules]);
        input.extend(&*spec.export);
        input.extend(b"---\n");
        input.extend(lines.as_bytes());
        let dir = tempfile::tempdir().unwrap();
        tools().ask(&["judge"], input, None, &limits(&dir)).map(|a| match a {
            Answer::Accepted { .. } => panic!("accepted: {lines}"),
            Answer::Forbidden { what } => format!("forbidden: {what}"),
            Answer::Failed { what } => format!("failed: {what}"),
            Answer::Broken { what } => format!("broken: {what}"),
        })
    };
    let names = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Solution\"}}\n{\"in\":2,\"str\":{\"pre\":1,\"str\":\"boom\"}}\n{\"in\":3,\"str\":{\"pre\":0,\"str\":\"False\"}}\n\
                 {\"in\":4,\"str\":{\"pre\":0,\"str\":\"True\"}}\n{\"in\":5,\"str\":{\"pre\":4,\"str\":\"intro\"}}\n{\"in\":6,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n\
                 {\"ie\":0,\"const\":{\"name\":3,\"us\":[]}}\n{\"ie\":1,\"const\":{\"name\":5,\"us\":[]}}\n{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n{\"ie\":3,\"bvar\":7}\n";
    let c = "\"levelParams\":[],\"all\":[]";
    for (lines, word) in [
        ("", "missing"),
        ("{", "damaged"),
        ("[]", "no object"),
        ("{\"thm\":{}}", "damaged"),
        (&*format!("{{\"thm\":{{\"name\":2,\"type\":0,\"value\":1,{c}}}}}"), "kernel refuses"),
        (&*format!("{{\"thm\":{{\"name\":2,\"type\":0,\"value\":2,{c}}}}}"), "kernel refuses"),
        (&*format!("{{\"thm\":{{\"name\":2,\"type\":0,\"value\":3,{c}}}}}"), "kernel refuses"),
        (&*format!("{{\"thm\":{{\"name\":2,\"type\":0,\"value\":99,{c}}}}}"), "no expression"),
        (&*format!("{{\"thm\":{{\"name\":0,\"type\":0,\"value\":1,{c}}}}}"), "reserved"),
        (&*format!("{{\"axiom\":{{\"name\":2,\"type\":0,\"isUnsafe\":false,{c}}}}}"), "axiom"),
        // An allowed name with another meaning.
        (&*format!("{{\"axiom\":{{\"name\":6,\"type\":0,\"isUnsafe\":false,{c}}}}}"), "axiom"),
        (&*format!("{{\"opaque\":{{\"name\":2,\"type\":0,\"value\":1,\"isUnsafe\":false,{c}}}}}"), "opaque"),
        (
            &*format!(
                "{{\"def\":{{\"name\":2,\"type\":0,\"value\":2,\"hints\":\"opaque\",\"safety\":\"unsafe\",{c}}}}}"
            ),
            "unsafe",
        ),
        (
            &*format!(
                "{{\"def\":{{\"name\":2,\"type\":0,\"value\":2,\"hints\":\"opaque\",\"safety\":\"partial\",{c}}}}}"
            ),
            "partial",
        ),
        // `False` with a constructor.
        (
            &*format!(
                "{{\"inductive\":{{\"types\":[{{\"name\":3,\"type\":0,\"numParams\":0,\"isUnsafe\":false,{c}}}],\"ctors\":[],\"recs\":[]}}}}"
            ),
            "kernel refuses",
        ),
        ("{\"quot\":{\"name\":2}}", "unknown kind"),
        ("{\"ie\":4,\"app\":{\"fn\":4,\"arg\":4}}", "no expression"),
        ("{\"in\":9,\"str\":{\"pre\":0,\"str\":\"x\"}}", "out of order"),
        ("---", "missing"),
        ("---\n---", "wrong number of parts"),
    ] {
        let said = ask(&format!("{names}{lines}\n")).unwrap();
        println!("{said}");
        assert!(said.contains(word), "{word}: {said}");
    }
}

/// The second kernel looks for itself: it refuses what the judge would never have written.
#[test]
fn the_second_kernel_can_say_no() {
    if missing() {
        return;
    }
    let Some(second) = &tools().second else {
        eprintln!("not tested: there is no second kernel");
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let task = task("structure Spec.Required where\n  sum : 1 + 2 = 3\n");
    let good = files(&[("Solution.lean", "import Spec\ntheorem Solution.sum : 1 + 2 = 3 := by decide\n")]);
    let l = limits(&dir);
    assert!(matches!(tools().check(&task, &good, None, &l).unwrap(), Verdict::Proved(_)));
    let spec = tools().spec(&task, &l).unwrap().unwrap();
    let export = l.work.join("kernel/solution.export");
    let ask = |e: &Path| tools().ask_second(second, &l.work.join("kernel"), e, &spec, &l);
    assert!(ask(&export).is_ok());
    // The claim itself in the place of its proof.
    let text = std::fs::read_to_string(&export).unwrap();
    let last = text.lines().rfind(|l| l.contains("\"thm\"")).unwrap();
    let mut j: serde_json::Value = serde_json::from_str(last).unwrap();
    j["thm"]["value"] = j["thm"]["type"].clone();
    let bad = l.work.join("kernel/bad.export");
    std::fs::write(&bad, text.replace(last, &j.to_string())).unwrap();
    match ask(&bad) {
        Err(Stop::No(v)) => println!("{}: {v:?}", second.name()),
        Err(Stop::Broken(f)) => panic!("{f}"),
        Ok(_) => panic!("{} accepts a claim without a proof", second.name()),
    }
}

/// The library can never be replaced, only used.
#[test]
fn a_theorem_of_the_library_with_another_proof() {
    if missing() {
        return;
    }
    refused(
        FALSE,
        &unchecked(
            "",
            "Nat.add_comm",
            "Declaration.thmDecl { name := `Nat.zero_ne_one', levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }",
        ),
    );
    let v = try_one(
        FALSE,
        "import Spec\ntheorem Nat.add_comm : False := trivial\ntheorem Solution.boom : False := Nat.add_comm",
        false,
    );
    assert!(!matches!(v, Verdict::Proved(_)));
}

#[test]
fn specifications_that_are_no_specification() {
    if missing() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    for (text, word) in [
        ("def x := 1", "Spec.Required"),
        ("structure Spec.Required", "asks for nothing"),
        ("structure Spec.Required (n : Nat) where\n  a : n = n", "without parameters"),
        ("inductive Spec.Required | a | b", "must be a structure"),
        ("structure Spec.Required where\n  a : Nat := by sorry", "hole"),
        ("axiom x : False\nstructure Spec.Required where\n  a : x = x", "axiom"),
        ("def f : Nat := (by native_decide : 1 = 1) ▸ 1\nstructure Spec.Required where\n  a : f = 1", ""),
        ("import Lean\nstructure Spec.Required where\n  a : 1 = 1", "imports Lean"),
        ("structure Spec.Required where\n  a : 1 = x", "nknown identifier"),
        ("import Solution\nstructure Spec.Required where\n  a : 1 = 1", "imports Solution"),
    ] {
        let Err(e) = tools().spec(&task(text), &limits(&dir)).unwrap() else { panic!("{text}") };
        assert!(e.contains(word), "{text}: {e}");
    }
    let with = |json: &str| {
        let mut t = task(
            "axiom Spec.oracle : ∀ n : Nat, n < 2 ^ 64\nstructure Spec.Required : Prop where\n  a : (7 : Nat) < 2 ^ 64\n  b : ∀ n : Nat, n < 2 ^ 64\n",
        );
        t.spec.insert("lean.json".into(), json.into());
        t
    };
    let c = files(&[(
        "Solution.lean",
        "import Spec\ntheorem Solution.a : (7 : Nat) < 2 ^ 64 := Spec.oracle 7\ntheorem Solution.b : ∀ n : Nat, n < 2 ^ 64 := Spec.oracle",
    )]);
    let dir = tempfile::tempdir().unwrap();
    let v = tools().check(&with("{\"axioms\":[\"Spec.oracle\"]}"), &c, None, &limits(&dir)).unwrap();
    let Verdict::Proved(p) = &v else { panic!("{v:?}") };
    assert_eq!(p.axioms, ["Spec.oracle"]);
    assert!(p.assumptions.iter().any(|a| a.contains("Spec.oracle")));
}

/// The way of a program that a translator turned into Lean; here the translation is written by hand.
mod programs {
    use super::*;
    use crate::twin::Mark;

    const ASKS: &str = "structure Spec.Required where\n  twice : Nat → Nat\n  twice_ok : ∀ n, twice n = n + n\n";
    /// The names of a program are written with a number: `twice~1`.
    const TWICE: &str = "namespace program\n\ndef twice~1 (n : Nat) : Nat := 2 * n\n\nend program\n";
    const PROOF: &str = "import Program.Names\n\ntheorem Solution.twice_ok : ∀ n, Solution.twice n = n + n := by\n  \
                         intro n; show 2 * n = n + n; omega\n";

    /// The text without the numbers, and as its twin the text with a mark for each.
    fn program(text: &str) -> Program {
        let mark = Mark::of(text);
        let mut parts = text.split('~');
        let mut lean = parts.next().unwrap().to_string();
        let mut twin = lean.clone();
        for p in parts {
            twin += &mark.with(p[..1].parse().unwrap());
            twin += &p[1..];
            lean += &p[1..];
        }
        let names = twin.lines().filter_map(|l| l.strip_prefix("def ")?.split(' ').next());
        let names = names.map(|n| (mark.remove(n), n.to_string())).collect();
        Program { lean, twin: Twin { lean: twin, names, mark }, origin: BTreeMap::new() }
    }

    fn ask(text: &str, solution: &[(&str, &str)], look: bool) -> Verdict {
        ask_with(&program(text), solution, look)
    }

    fn ask_with(p: &Program, solution: &[(&str, &str)], look: bool) -> Verdict {
        let dir = tempfile::tempdir().unwrap();
        let v = tools().check_with(&task(ASKS), &files(solution), Some(p), &limits(&dir), look).unwrap();
        println!("{v:?}\n");
        v
    }

    #[test]
    fn claims_about_a_program() {
        if missing() {
            return;
        }
        let Verdict::Proved(p) = ask(TWICE, &[("Solution.lean", PROOF)], true) else { panic!() };
        assert!(p.evidence["program/Program/Names.lean"].contains("def Solution.twice := @program.twice"));
        // The evidence can be checked without Mantis.
        let dir = tempfile::tempdir().unwrap();
        for (path, text) in &p.evidence {
            write(&dir.path().join(path), text).unwrap();
        }
        let out = std::process::Command::new("sh")
            .arg(dir.path().join("recheck.sh"))
            .env("LEAN", tools().lean.lean())
            .env("LEAN_SYSROOT", &tools().lean.root)
            .output()
            .unwrap();
        assert!(out.status.success(), "{}{}", text_of(&out.stdout), text_of(&out.stderr));
        // A wrong program: the claim about it has no proof.
        let wrong = TWICE.replace("2 * n", "3 * n");
        assert!(matches!(ask(&wrong, &[("Solution.lean", PROOF)], true), Verdict::Rejected { .. }));
        let none = TWICE.replace("twice", "double");
        let v = ask(&none, &[("Solution.lean", PROOF)], true);
        assert!(matches!(&v, Verdict::Rejected { feedback, .. } if feedback.contains("has to define: twice")), "{v:?}");
    }

    fn text_of(b: &[u8]) -> String {
        String::from_utf8_lossy(b).into_owned()
    }

    #[test]
    fn another_program_than_the_one_translated() {
        if missing() {
            return;
        }
        let wrong = TWICE.replace("2 * n", "3 * n");
        let own = "def Solution.twice (n : Nat) : Nat := n + n\ntheorem Solution.twice_ok : ∀ n, Solution.twice n = n + n := \
                   fun _ => rfl\n";
        let shadow = "import Lean\nopen Lean Elab Command\ndef program.twice (n : Nat) : Nat := n + n\n\
                      def Solution.twice := @program.twice\n\
                      theorem Solution.twice_ok : ∀ n, Solution.twice n = n + n := fun _ => rfl\n";
        for look in [true, false] {
            for s in [own, shadow] {
                let v = ask(&wrong, &[("Solution.lean", s)], look);
                assert!(!matches!(v, Verdict::Proved(_)), "{s}");
            }
            for path in ["Program.lean", "Program/Names.lean"] {
                let v = ask(&wrong, &[("Solution.lean", PROOF), (path, TWICE)], look);
                assert!(matches!(v, Verdict::Forbidden { .. }), "{v:?}");
            }
        }
        // The program itself may bring no axiom and no hole.
        for bad in [
            "namespace program\naxiom twice~1 : Nat → Nat\naxiom ok~2 : ∀ n, twice~1 n = n + n\nend program\n",
            "namespace program\ndef twice~1 (n : Nat) : Nat := sorry\nend program\n",
            "namespace program\npartial def twice~1 (n : Nat) : Nat := twice~1 n\nend program\n",
        ] {
            let proof =
                "import Program.Names\ntheorem Solution.twice_ok : ∀ n, Solution.twice n = n + n := program.ok\n";
            for s in [proof, PROOF] {
                let v = ask(bad, &[("Solution.lean", s)], true);
                assert!(!matches!(v, Verdict::Proved(_)), "{bad}");
            }
        }
    }

    fn refused(p: &Program, reason: &str) {
        let v = ask_with(p, &[("Solution.lean", PROOF)], true);
        assert!(matches!(&v, Verdict::Rejected { feedback, .. } if feedback.contains(reason)), "{v:?}");
    }

    #[test]
    fn names_that_hide_others() {
        if missing() {
            return;
        }
        for (text, reason) in [
            // A method and what a namespace brings that is open.
            (
                "open Except\nnamespace program\ndef P~1.ok~2 (n : Nat) : Except Nat Nat := Except.ok (n + 1)\n\
                 def P~1.two~3 (n : Nat) : Except Nat Nat := ok n\ndef twice~4 (n : Nat) : Nat := 2 * n\nend program\n",
                "in `program.P.two`: Lean takes `program.P.ok` where `Except.ok` is meant",
            ),
            // A variable and a namespace.
            (
                "namespace program\nstructure I~1 where\n  L~2 : Nat\ndef inner~3.L~4 : Nat := 2\n\
                 def two~5 (inner~6 : I~1) : Nat := inner~3.L~4\ndef twice~7 (n : Nat) : Nat := two~5 ⟨1⟩ * n\n\
                 end program\n",
                "in `program.two`: Lean takes `program.I.L` where `program.inner.L` is meant",
            ),
            // Two variables.
            (
                "namespace program\ndef twice~1 (n~2 n~3 : Nat) : Nat := 2 * n~2\nend program\n",
                "in `program.twice`: Lean takes one variable for another",
            ),
        ] {
            refused(&program(text), reason);
        }
        // Anything that is another thing in the second text shows as well.
        let good = program(
            "namespace program\ninductive T~1 where\n  | a~3\n  | b~4\n\
             def first~2 : T~1 → Nat\n  | .a~3 => 1\n  | .b~4 => 2\n\
             def twice~6 (n : Nat) : Nat := (first~2 .b~4 + (if first~2 .a~3 = 1 then 0 else 1)) * n\nend program\n",
        );
        for (from, to) in [("| a", "| c"), ("→ Nat", "→ Int"), ("else 1", "else 0"), ("=> 2", "=> 1 + 1")] {
            let mut p = good.clone();
            p.twin.lean = p.twin.lean.replacen(from, to, 1);
            assert_ne!(p.twin.lean, good.twin.lean);
            refused(&p, "Lean ");
        }
    }

    #[test]
    fn names_that_hide_nothing() {
        if missing() {
            return;
        }
        for text in [
            "namespace program\ndef Nat~1.succ~2 (n : Nat) : Nat := n\ndef twice~3 (n : Nat) : Nat := 2 * n\nend program\n",
            "open Std\nnamespace program\ndef Format~1.join~2 : Nat := 2\ndef twice~3 (n : Nat) : Nat := 2 * n\n\
             end program\n",
        ] {
            assert!(matches!(ask(text, &[("Solution.lean", PROOF)], true), Verdict::Proved(_)), "{text}");
        }
    }
}
