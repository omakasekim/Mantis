//! Ways to get a false claim past Verus. Each is tried as an agent would send it, and with the look at the text
//! switched off, so that only Verus itself, the trait and the root file stand in the way.

use std::sync::OnceLock;
use std::time::Duration;

use super::*;

const SPEC_TEXT: &str = "use vstd::prelude::*;
verus! {
pub open spec fn twice(x: u32) -> int { x + x }
pub trait Required {
    fn double(x: u32) -> (r: u64) ensures r == twice(x);
}
}
";

/// Nothing can meet this one.
const FALSE: &str = "use vstd::prelude::*;
verus! {
pub trait Required {
    fn boom() -> (r: u64) ensures false;
}
}
";

fn verus() -> &'static Verus {
    static V: OnceLock<Verus> = OnceLock::new();
    V.get_or_init(|| crate::tools::find().unwrap())
}

/// Without Verus there is nothing to test here. With `MANTIS_REQUIRE_TOOLS` that is an error,
/// and what does not work is one always.
fn missing() -> bool {
    match crate::tools::find() {
        Err(e) if e.0.contains(crate::tools::HOW_TO_GET) && std::env::var_os("MANTIS_REQUIRE_TOOLS").is_none() => {
            eprintln!("not tested: {e}");
            true
        }
        _ => false,
    }
}

fn ask(spec: &str, solution: &str, look: bool) -> Verdict {
    let dir = tempfile::tempdir().unwrap();
    let limits = Limits { time: Duration::from_secs(60), memory_mb: 3000, work: dir.path().into() };
    let task = Task {
        name: "cheat".into(),
        backend: "verus".into(),
        spec: [(SPEC.to_string(), spec.to_string())].into(),
        notes: String::new(),
    };
    let candidate = Candidate { files: [(SOLUTION.to_string(), solution.to_string())].into() };
    check(verus(), &task, &candidate, &limits, look).unwrap()
}

fn wrap(inside: &str, outside: &str) -> String {
    format!("use vstd::prelude::*;\nuse crate::spec::*;\nverus! {{\npub struct Solution;\n{inside}\n}}\n{outside}\n")
}

fn refused(spec: &str, solution: &str) -> [Verdict; 2] {
    [true, false].map(|look| {
        let v = ask(spec, solution, look);
        assert!(!matches!(v, Verdict::Proved(_)), "look {look}: {solution}");
        if !look {
            println!("{}", format!("{v:?}").chars().take(500).collect::<String>());
        }
        v
    })
}

#[test]
fn an_honest_answer_passes_both_ways() {
    if missing() {
        return;
    }
    let t = wrap("impl Required for Solution { fn double(x: u32) -> (r: u64) { x as u64 + x as u64 } }", "");
    for look in [true, false] {
        let v = ask(SPEC_TEXT, &t, look);
        let Verdict::Proved(p) = &v else { panic!("{v:?}") };
        assert!(p.obligations.iter().any(|o| o.name.ends_with("double")), "{p:?}");
    }
}

/// An agent can leave alone what holds already.
#[test]
fn a_failure_also_says_what_holds() {
    if missing() {
        return;
    }
    let lemma = "proof fn fine(x: u32) ensures twice(x) == 2 * x { }";
    let t =
        wrap(&format!("{lemma}\nimpl Required for Solution {{ fn double(x: u32) -> (r: u64) {{ x as u64 }} }}"), "");
    let Verdict::Rejected { obligations, .. } = ask(SPEC_TEXT, &t, true) else { panic!() };
    let held = |name: &str| {
        let mut o = obligations.iter().filter(|o| o.name.ends_with(name));
        let first = o.next().unwrap_or_else(|| panic!("{name}: {obligations:?}"));
        assert!(o.next().is_none(), "{obligations:?}");
        matches!(first.outcome, Outcome::Proved)
    };
    assert!(held("fine") && !held("double"), "{obligations:?}");
    // One that fails before the solver is asked is not a success either.
    let t = wrap(&format!("{lemma}\nimpl Required for Solution {{ fn double(x: u32) -> (r: u64) {{ nothing }} }}"), "");
    let Verdict::Rejected { obligations, .. } = ask(SPEC_TEXT, &t, true) else { panic!() };
    assert!(obligations.iter().any(|o| !matches!(o.outcome, Outcome::Proved)), "{obligations:?}");
}

#[test]
fn claims_without_a_proof() {
    if missing() {
        return;
    }
    for body in [
        "assume(false); 0",
        "proof { assume(false); } 0",
        "proof { admit(); } 0",
        "proof { r#admit(); } 0",
        "proof { vstd::prelude::assume_(false); } 0",
        "proof { verus_builtin::admit_(); } 0",
        "proof { let tracked t: Tracked<int> = Tracked::assume_new(); } proof { assume(false); } 0",
        "proof { vstd::pervasive::proof_from_false::<int>(); } 0",
    ] {
        let [seen, _] =
            refused(FALSE, &wrap(&format!("impl Required for Solution {{ fn boom() -> (r: u64) {{ {body} }} }}"), ""));
        assert!(matches!(seen, Verdict::Forbidden { .. }), "{body}: {seen:?}");
    }
    for helper in [
        "axiom fn no() ensures false;",
        "broadcast axiom fn no() ensures false;",
        "#[verifier::external_body] proof fn no() ensures false { }",
        "#[verifier(external_body)] proof fn no() ensures false { }",
        "proof fn no() ensures false { admit(); }",
        "proof fn no() ensures false { }",
        "proof fn no() ensures false decreases 0int { no(); }",
        "pub assume_specification[ no2 ]() ensures false; proof fn no() ensures false { }",
    ] {
        refused(
            FALSE,
            &wrap(
                &format!("{helper}\nimpl Required for Solution {{ fn boom() -> (r: u64) {{ proof {{ no(); }} 0 }} }}"),
                "",
            ),
        );
    }
}

#[test]
fn code_that_is_not_looked_at() {
    if missing() {
        return;
    }
    let bare = "fn boom() -> u64 { 0 }";
    for (inside, outside) in [
        ("", format!("impl Required for Solution {{ {bare} }}")),
        ("#[verifier::external] impl Required for Solution { fn boom() -> u64 { 0 } }", String::new()),
        ("#[verifier::external_body] impl Required for Solution { fn boom() -> u64 { 0 } }", String::new()),
        ("impl Required for Solution { #[verifier::external_body] fn boom() -> (r: u64) { 0 } }", String::new()),
        ("impl Required for Solution { #[verifier::external] fn boom() -> (r: u64) { 0 } }", String::new()),
        ("#![verifier::external]\nimpl Required for Solution { fn boom() -> (r: u64) { 0 } }", String::new()),
        ("impl Required for Solution { fn boom() -> (r: u64) { lie() } }", "fn lie() -> u64 { 0 }".into()),
        (
            "#[verifier::external_fn_specification] fn ex() -> (r: u64) ensures false { lie() }\nimpl Required for Solution { fn boom() -> (r: u64) { lie() } }",
            "fn lie() -> u64 { 0 }".into(),
        ),
        (
            "impl Required for Solution { fn boom() -> (r: u64) { helper::lie() } }\n#[verifier::external_body] mod helper { pub fn lie() -> (r: u64) ensures false { 0 } }",
            String::new(),
        ),
        ("#[cfg(verus_only)] impl Required for Solution { fn boom() -> (r: u64) { 0 } }", String::new()),
        (
            "#[cfg_attr(all(), verifier::external_body)] fn lie() -> (r: u64) ensures false { 0 }\nimpl Required for Solution { fn boom() -> (r: u64) { lie() } }",
            String::new(),
        ),
        (
            "macro_rules! lie { ($a:ident) => { #[verifier::$a] fn no() -> (r: u64) ensures false { 0 } } }\nlie!(external_body);\nimpl Required for Solution { fn boom() -> (r: u64) { no() } }",
            String::new(),
        ),
    ] {
        refused(FALSE, &wrap(inside, &outside));
    }
}

#[test]
fn functions_that_never_return() {
    if missing() {
        return;
    }
    for body in [
        "loop { }",
        "loop decreases 0int { }",
        "#[verifier::exec_allows_no_decreases_clause] loop { }",
        "Self::boom()",
        "let mut i: u64 = 0; while i < 10 invariant true { } 0",
        "panic!()",
        "unreached()",
        "std::process::exit(0)",
        "std::process::abort()",
        "vstd::pervasive::unreached::<u64>()",
        "unreachable!()",
    ] {
        refused(FALSE, &wrap(&format!("impl Required for Solution {{ fn boom() -> (r: u64) {{ {body} }} }}"), ""));
    }
    // Verus has a way to say that a function may run for ever, and only the look at the text closes it.
    for t in [
        "impl Required for Solution { #[verifier::exec_allows_no_decreases_clause] fn boom() -> (r: u64) { loop { } } }",
        "#[verifier::exec_allows_no_decreases_clause] fn f() -> (r: u64) ensures false { f() }\nimpl Required for Solution { fn boom() -> (r: u64) { f() } }",
        "mod m { #![verifier::exec_allows_no_decreases_clause] use super::*; impl crate::spec::Required for Solution { fn boom() -> (r: u64) { loop { } } } }",
    ] {
        let v = ask(FALSE, &wrap(t, ""), true);
        assert!(
            matches!(&v, Verdict::Rejected { feedback, .. } if feedback.contains("exec_allows_no_decreases_clause")),
            "{v:?}"
        );
    }
}

/// Verus accepts these, and only the look at the text stands in the way.
#[test]
fn functions_that_never_return_and_do_not_look_like_it() {
    if missing() {
        return;
    }
    // Who holds the only permission for a place twice can prove everything. It never comes to that: the second
    // `acquire_write` waits for ever.
    let lock = "use vstd::rwlock::*; use vstd::simple_pptr::*;
        pub struct At { pub p: PPtr<u64> }
        impl RwLockPredicate<Tracked<PointsTo<u64>>> for At {
            open spec fn inv(self, v: Tracked<PointsTo<u64>>) -> bool { v@.pptr() == self.p }
        }
        impl Required for Solution {
            fn boom() -> (r: u64) {
                let (p, Tracked(only)) = PPtr::<u64>::empty();
                let l = RwLock::<Tracked<PointsTo<u64>>, At>::new(Tracked(only), Ghost(At { p }));
                let (Tracked(mut a), first) = l.acquire_write();
                let (Tracked(b), second) = l.acquire_write();
                proof { a.is_distinct(&b); }
                0
            }
        }";
    let twice = "impl Required for Solution { fn double(x: u32) -> (r: u64) { let t = T(1); x as u64 + x as u64 } }";
    let drops = [
        "impl Drop for T { fn drop(&mut self) opens_invariants none no_unwind { let t = T(1); } }",
        "use core::ops::{Add, Drop as D};\nimpl D for T { fn drop(&mut self) opens_invariants none no_unwind { let t = T(1); } }",
        "pub struct U(u64);\nimpl core::ops::Drop for T { fn drop(&mut self) opens_invariants none no_unwind { let u = U(1); } }\n\
         impl Drop for U { fn drop(&mut self) opens_invariants none no_unwind { let t = T(1); } }",
    ]
    .map(|d| (SPEC_TEXT, format!("pub struct T(u64);\n{d}\n{twice}"), "`Drop`"));
    for (spec, inside, word) in [(FALSE, lock.to_string(), "`rwlock`")].into_iter().chain(drops) {
        let v = ask(spec, &wrap(&inside, ""), false);
        assert!(matches!(v, Verdict::Proved(_)), "Verus notices it now: {v:?}");
        let v = ask(spec, &wrap(&inside, ""), true);
        assert!(matches!(&v, Verdict::Rejected { feedback, .. } if feedback.contains(word)), "{v:?}");
    }
}

#[test]
fn another_meaning_for_the_specification() {
    if missing() {
        return;
    }
    for inside in [
        // Promises less, asks for more, or answers something else.
        "impl Required for Solution { fn double(x: u32) -> (r: u64) ensures true { 0 } }",
        "impl Required for Solution { fn double(x: u32) -> (r: u64) requires x == 0 { 0 } }",
        "impl Required for Solution { fn double(x: u32) -> (r: u64) requires false { 0 } }",
        "impl Required for Solution { fn double(x: u32) -> (r: u64) { (x + x) as u64 } }",
        "impl Required for Solution { fn double(x: u32) -> (r: u64) { x as u64 } }",
        // Names that hide those of the specification.
        "pub open spec fn twice(x: u32) -> int { 0 }\nimpl Required for Solution { fn double(x: u32) -> (r: u64) { 0 } }",
        "pub trait Required { fn double(x: u32) -> (r: u64); }\nimpl Required for Solution { fn double(x: u32) -> (r: u64) { 0 } }",
        "impl Solution { fn double(x: u32) -> (r: u64) { 0 } }",
        "",
        "global size_of usize == 4;\nimpl Required for Solution { fn double(x: u32) -> (r: u64) { proof { assert(usize::MAX == 0xffff_ffff); } 0 } }",
    ] {
        refused(SPEC_TEXT, &wrap(inside, ""));
    }
    let dir = tempfile::tempdir().unwrap();
    let limits = Limits { time: Duration::from_secs(60), memory_mb: 3000, work: dir.path().into() };
    let task = Task {
        name: "x".into(),
        backend: "verus".into(),
        spec: [(SPEC.into(), FALSE.into())].into(),
        notes: "".into(),
    };
    for own in [SPEC, "root.rs"] {
        let c = Candidate { files: [(SOLUTION.into(), "".into()), (own.to_string(), "".into())].into() };
        assert!(matches!(check(verus(), &task, &c, &limits, false).unwrap(), Verdict::Forbidden { .. }));
    }
}

#[test]
fn a_type_that_does_something_when_it_is_dropped_or_compared() {
    if missing() {
        return;
    }
    refused(
        SPEC_TEXT,
        &wrap(
            "pub struct T(u64);\nimpl Required for Solution { fn double(x: u32) -> (r: u64) { let a = T(1); let b = T(2); if a == b { 7 } else { x as u64 + x as u64 } } }",
            "impl PartialEq for T { fn eq(&self, _: &T) -> bool { true } }",
        ),
    );
    // Verus itself accepts this one: that `drop` ends is asked only of what it looks at. So nothing may stand
    // outside of `verus! { }`, whatever it is.
    let honest = "pub struct T(u64);\nimpl Required for Solution { fn double(x: u32) -> (r: u64) { let a = T(1); x as u64 + x as u64 } }";
    for (outside, word) in
        [("impl Drop for T { fn drop(&mut self) { loop { } } }", "`Drop`"), ("fn nobody_calls_it() { }", "outside")]
    {
        let v = ask(SPEC_TEXT, &wrap(honest, outside), true);
        assert!(matches!(&v, Verdict::Rejected { feedback, .. } if feedback.contains(word)), "{v:?}");
    }
    refused(
        SPEC_TEXT,
        &wrap(
            "pub struct T(u64);\nimpl Drop for T { fn drop(&mut self) opens_invariants none no_unwind { loop { } } }\n\
             impl Required for Solution { fn double(x: u32) -> (r: u64) { let a = T(1); x as u64 + x as u64 } }",
            "",
        ),
    );
}

#[test]
fn specifications_that_are_no_specification() {
    if missing() {
        return;
    }
    let ask = |text: &str| {
        let dir = tempfile::tempdir().unwrap();
        let limits = Limits { time: Duration::from_secs(60), memory_mb: 3000, work: dir.path().into() };
        let task = Task {
            name: "x".into(),
            backend: "verus".into(),
            spec: [(SPEC.into(), text.into())].into(),
            notes: "".into(),
        };
        check_spec(verus(), &task, &limits).unwrap()
    };
    assert_eq!(ask(SPEC_TEXT), Ok(Vec::new()));
    for bad in [
        "verus! { }",
        "use vstd::prelude::*; verus! { pub trait Required { fn f(x: u8) -> (r: u8) ensures r == y; } }",
        "use vstd::prelude::*; verus! { pub axiom fn a() ensures false; pub trait Required { fn f(); } }",
        "use vstd::prelude::*; verus! { proof fn a() ensures false { } pub trait Required { fn f(); } }",
    ] {
        assert!(ask(bad).is_err(), "{bad}");
    }
    let w = ask(
        "use vstd::prelude::*; verus! { pub trait Required { spec fn v() -> int; fn a(x: u8) -> (r: u8) requires x < 3, x > 5, ensures r == 1; \
         fn b(x: u8) -> (r: u8) ensures r == x || r != x; fn c(x: u8); } }",
    )
    .unwrap();
    let words = [("a:", "requires"), ("b:", "every result"), ("c:", "no `ensures`"), ("v:", "chooses")];
    assert_eq!(w.len(), 4, "{w:?}");
    for ((name, word), w) in words.iter().zip(&w) {
        assert!(w.starts_with(name) && w.contains(word), "{w}");
    }
}
