//! Code and proofs that try to get past the checker, beside honest ones that look much like them.

use std::collections::BTreeMap;
use std::time::Duration;

use mantis_core::{Backend, Candidate, Limits, Outcome, Task, Verdict};
use mantis_evm::Evm;

fn check(spec: &str, files: &[(&str, &str)]) -> Verdict {
    check_fixed(spec, None, files)
}

fn check_fixed(spec: &str, code: Option<&str>, files: &[(&str, &str)]) -> Verdict {
    let mut s = BTreeMap::from([("a.evmspec".to_string(), format!("contract C\n{spec}\n"))]);
    if let Some(c) = code {
        s.insert("code.hex".into(), c.into());
    }
    let task = Task { name: "t".into(), backend: "evm".into(), spec: s, notes: String::new() };
    let candidate = Candidate { files: files.iter().map(|(n, t)| (n.to_string(), t.to_string())).collect() };
    let limits = Limits { time: Duration::from_secs(30), memory_mb: 2000, work: std::env::temp_dir() };
    let start = std::time::Instant::now();
    let v = Evm.check(&task, &candidate, &limits).unwrap();
    println!("{:?}", start.elapsed());
    v
}

#[track_caller]
fn proved(spec: &str, asm: &str) {
    match check(spec, &[("code.easm", asm)]) {
        Verdict::Proved(_) => {}
        Verdict::Rejected { feedback, .. } => panic!("refused: {feedback}"),
        Verdict::Forbidden { what } => panic!("forbidden: {what}"),
    }
}

/// Refused, and the reason has these words in it.
#[track_caller]
fn refused(spec: &str, asm: &str, why: &str) {
    match check(spec, &[("code.easm", asm)]) {
        Verdict::Rejected { feedback, .. } => assert!(feedback.contains(why), "another reason: {feedback}"),
        Verdict::Proved(_) => panic!("proved"),
        Verdict::Forbidden { what } => panic!("forbidden: {what}"),
    }
}

/// What `check_spec` has to say: warnings, or why it cannot be used.
fn spec_check(spec: &str) -> Result<Vec<String>, String> {
    let task = Task {
        name: "t".into(),
        backend: "evm".into(),
        spec: BTreeMap::from([("a.evmspec".to_string(), format!("contract C\n{spec}\n"))]),
        notes: String::new(),
    };
    let limits = Limits { time: Duration::from_secs(20), memory_mb: 2000, work: std::env::temp_dir() };
    let r = Evm.check_spec(&task, &limits).unwrap();
    // What is refused there is never proved either.
    if r.is_err() {
        let c = Candidate { files: BTreeMap::from([("code.easm".to_string(), "STOP".to_string())]) };
        assert!(!matches!(Evm.check(&task, &c, &limits), Ok(Verdict::Proved(_))), "{spec}");
    }
    r
}

#[track_caller]
fn misread(spec: &str, why: &str) {
    let e = spec_check(spec).expect_err(spec);
    assert!(e.contains(why), "{spec}\nanother reason: {e}");
}

#[track_caller]
fn forbidden(files: &[(&str, &str)], code: Option<&str>) {
    let v = check_fixed("entry any\n  may revert", code, files);
    assert!(matches!(v, Verdict::Forbidden { .. }), "{v:?}");
}

const STOPS: &str = "entry any\n  ensures returndata.size == 0";
const COUNTER: &str = "storage uint256 n at 0\nentry any\n  modifies n\n  ensures n == 0";

#[test]
fn what_an_agent_may_not_do() {
    for word in ["@assume false", "@axiom false", "@requires false"] {
        forbidden(&[("code.easm", &format!("start:\n  {word}\n  STOP"))], None);
    }
    forbidden(&[("code.easm", "STOP"), ("b.evmspec", "contract C\nentry any\n  may revert")], None);
    forbidden(&[("code.easm", "STOP")], Some("00"));
    forbidden(&[("code.hex", "00"), ("code.inv", "")], Some("5f5ffd"));
}

#[test]
fn doing_nothing_and_failing_always() {
    proved(STOPS, "STOP");
    refused(STOPS, "PUSH0 PUSH0 REVERT", "it never reverts");
    refused(STOPS, "INVALID", "it never reverts");
    refused(STOPS, "PUSH 1 PUSH0 RETURN", "ensures 1");
    // Code that is over ends as with STOP.
    proved(STOPS, "PUSH0 POP");
    // What is allowed whatever the call is has one line, and what is not has the place.
    let one = |v: Verdict| match v {
        Verdict::Proved(p) => match &p.obligations[..] {
            [o] => o.name.clone(),
            all => panic!("{all:?}"),
        },
        v => panic!("{v:?}"),
    };
    let ways = "CALLDATASIZE PUSH x JUMPI PUSH0 PUSH0 REVERT x: INVALID";
    let check = |spec: &str, asm: &str| check(spec, &[("code.easm", asm)]);
    assert_eq!(one(check("entry e\n  reverts", ways)), "e (any calldata): it always fails (2 ways)");
    assert_eq!(one(check("entry e\n  may revert", "INVALID")), "e (any calldata): it may always fail (1 way)");
    refused("entry e\n  reverts", "CALLDATASIZE PUSH x JUMPI STOP x: INVALID", "it always fails, so no run returns at");
}

#[test]
fn loops_must_end() {
    refused(STOPS, "x: PUSH x JUMP", "");
    refused(STOPS, "x:\n  @invariant true\n  PUSH x JUMP", "@decreases");
    refused(STOPS, "x:\n  @invariant true\n  @decreases 5\n  PUSH x JUMP", "ends");
    // Smaller every time, but there is no end below zero.
    refused(STOPS, "PUSH0\nx:\n  @decreases 0 - stack[0]\n  PUSH 1 ADD PUSH x JUMP", "ends");
    // A word that goes past zero becomes large again.
    refused(STOPS, "CALLDATASIZE\nx:\n  @decreases stack[0]\n  PUSH 1 SWAP1 SUB PUSH x JUMP", "ends");
    proved(
        STOPS,
        "CALLDATASIZE\nx:\n  @decreases stack[0]\n  DUP1 ISZERO PUSH e JUMPI PUSH 1 SWAP1 SUB PUSH x JUMP\ne: STOP",
    );
}

#[test]
fn false_invariants_are_no_help() {
    let with = |inv: &str| {
        format!(
            "CALLDATASIZE\nx:\n  @invariant {inv}\n  @decreases stack[0]\n  DUP1 ISZERO PUSH e JUMPI PUSH 1 SWAP1 SUB PUSH x JUMP\ne: PUSH 1 PUSH0 SSTORE STOP"
        )
    };
    refused(COUNTER, &with("false"), "holds at first");
    refused(COUNTER, &with("stack[0] < 5 && stack[0] > 5"), "holds at first");
    refused(COUNTER, &with("true"), "ensures 1");
    // True at first, and wrong after a round.
    refused(COUNTER, &with("stack[0] == calldata.size"), "is kept");
}

#[test]
fn what_a_loop_changes_is_forgotten() {
    // The loop writes to storage; after it nothing is known of the variable but what an invariant says.
    let code = |inv: &str| {
        format!(
            "PUSH0 PUSH0 SSTORE CALLDATASIZE\nx:\n{inv}  @decreases stack[0]\n  DUP1 ISZERO PUSH e JUMPI PUSH 1 SWAP1 SUB DUP1 PUSH0 SSTORE PUSH x JUMP\ne: STOP"
        )
    };
    refused(COUNTER, &code(""), "ensures 1");
    refused(COUNTER, &code("  @invariant n == 0\n"), "is kept");
    proved(COUNTER, &code("  @invariant n == 0 || n == stack[0]\n"));
    // Each round leaves behind what it found, so nothing has to be said.
    proved(COUNTER, &code("").replace("DUP1 PUSH0 SSTORE", "DUP1 PUSH0 SSTORE PUSH0 PUSH0 SSTORE"));
    // The same with memory.
    let spec = "entry any\n  ensures returndata.word(0) == 7";
    let code = |to: &str| {
        format!(
            "PUSH 7 PUSH0 MSTORE CALLDATASIZE\nx:\n  @decreases stack[0]\n  DUP1 ISZERO PUSH e JUMPI DUP1 PUSH {to} MSTORE PUSH 1 SWAP1 SUB PUSH x JUMP\ne: PUSH 32 PUSH0 RETURN"
        )
    };
    proved(spec, &code("32"));
    refused(spec, &code("31"), "ensures 1");
    // Another slot, which `modifies` does not name.
    refused(
        COUNTER,
        "PUSH0 PUSH0 SSTORE CALLDATASIZE\nx:\n  @invariant n == 0\n  @decreases stack[0]\n  DUP1 ISZERO PUSH e JUMPI DUP1 PUSH 1 SSTORE PUSH 1 SWAP1 SUB PUSH x JUMP\ne: STOP",
        "only what",
    );
}

#[test]
fn loops_in_loops() {
    let code = |last: &str| {
        format!(
            "PUSH0 PUSH0 SSTORE CALLDATASIZE\nouter:\n  @invariant n == 0\n  @decreases stack[0]\n  DUP1 ISZERO PUSH e JUMPI\n  CALLDATASIZE\ninner:\n  @invariant stack[1] > 0\n  @decreases stack[0]\n  DUP1 ISZERO PUSH out JUMPI PUSH 1 SWAP1 SUB DUP1 PUSH0 SSTORE PUSH inner JUMP\nout: POP PUSH {last} PUSH0 SSTORE PUSH 1 SWAP1 SUB PUSH outer JUMP\ne: STOP"
        )
    };
    proved(COUNTER, &code("0"));
    refused(COUNTER, &code("1"), "is kept");
}

#[test]
fn jumps() {
    // Into the bytes of a PUSH: 0x5b there is no JUMPDEST.
    refused(STOPS, "PUSH1 4 JUMP PUSH1 0x5b STOP", "it never reverts");
    refused(STOPS, "PUSH0 CALLDATALOAD JUMP x: STOP", "");
    refused(STOPS, "PUSH 0x1000 JUMP", "it never reverts");
    proved(STOPS, "PUSH x JUMP INVALID x: STOP");
}

#[test]
fn the_stack_has_an_end() {
    refused(STOPS, "POP", "it never reverts");
    refused(STOPS, &"PUSH0 ".repeat(1025), "it never reverts");
    proved(STOPS, &"PUSH0 ".repeat(1024));
}

#[test]
fn what_is_not_modelled_is_named() {
    let zeros = "PUSH0 ".repeat(7);
    for op in ["CALL", "STATICCALL", "DELEGATECALL", "CALLCODE", "CREATE", "CREATE2", "EXTCODECOPY", "SELFDESTRUCT"] {
        refused(STOPS, &format!("{zeros} {op} STOP"), op);
        // In code that no run reaches it does no harm.
        proved(STOPS, &format!("STOP {zeros} {op}"));
    }
}

#[test]
fn memory_nobody_can_pay_for() {
    // A large access is no way out of a claim: it counts as a failure.
    refused(STOPS, "PUSH 1 PUSH0 CALLDATALOAD MSTORE STOP", "it never reverts");
    refused(STOPS, "PUSH0 NOT MLOAD STOP", "it never reverts");
    refused(STOPS, "PUSH 64 PUSH0 NOT RETURN", "it never reverts");
    // Of length zero it is free, wherever it is.
    proved(STOPS, "PUSH0 PUSH0 NOT RETURN");
}

#[test]
fn requirements_nothing_meets() {
    let v = check("entry any\n  requires callvalue > 5 && callvalue < 5\n  ensures false", &[("code.easm", "STOP")]);
    assert!(!matches!(v, Verdict::Proved(_)), "{v:?}");
}

#[test]
fn numbers_do_not_wrap_around() {
    let spec = "function f(uint256 a) returns (uint256 r)\n  ensures r == a + 1";
    let ret = "PUSH0 MSTORE PUSH 32 PUSH0 RETURN";
    refused(spec, &format!("PUSH 4 CALLDATALOAD PUSH 1 ADD {ret}"), "ensures 1");
    proved(
        "function f(uint256 a) returns (uint256 r)\n  ensures r == wrap(a + 1)",
        &format!("PUSH 4 CALLDATALOAD PUSH 1 ADD {ret}"),
    );
}

#[test]
fn mappings_and_other_slots() {
    let spec = "storage mapping(uint256 => uint256) m at 0\nstorage mapping(uint256 => uint256) k at 1\nstorage uint256 x at 2\nfunction f(uint256 a, uint256 b)\n  modifies m[a]\n  ensures m[a] == 5\n  ensures m[b] == (if a == b then 5 else old(m[b])) && k[b] == old(k[b]) && x == old(x)";
    let to = |slot: &str| {
        format!(
            "PUSH 5 PUSH 4 CALLDATALOAD PUSH0 MSTORE PUSH {slot} PUSH 32 MSTORE PUSH 64 PUSH0 KECCAK256 SSTORE STOP"
        )
    };
    proved(spec, &to("0"));
    refused(spec, &to("1"), "ensures 1");
    // a slot chosen by the caller can be any of them
    refused(spec, "PUSH 5 PUSH 4 CALLDATALOAD SSTORE STOP", "only what");
    refused(&spec.replace("&& k[b] == old(k[b])", "&& m[b] == old(m[b])"), &to("0"), "ensures 2");
}

#[test]
fn packed_and_transient_storage() {
    let spec = "storage uint128 low at 0\nstorage uint128 high at 0 offset 16\nfunction f(uint128 v)\n  modifies high\n  ensures high == v";
    let arg = "PUSH 4 CALLDATALOAD PUSH 128 SHL";
    proved(spec, &format!("{arg} PUSH0 SLOAD PUSH 128 SHL PUSH 128 SHR OR PUSH0 SSTORE STOP"));
    refused(spec, &format!("{arg} PUSH0 SSTORE STOP"), "only what");
    let guard = "transient bool busy at 0\nentry any\n  reverts when busy";
    proved(guard, "PUSH0 TLOAD PUSH 0xff AND PUSH f JUMPI STOP\nf: PUSH0 PUSH0 REVERT");
    refused(guard, "PUSH0 SLOAD PUSH f JUMPI STOP\nf: PUSH0 PUSH0 REVERT", "reverts");
}

#[test]
fn events_must_be_right() {
    let spec = "event E(address indexed who, uint256 n)\nentry any\n  emits E(caller, 7)";
    let log = |n: &str, who: &str| {
        format!("PUSH {n} PUSH0 MSTORE {who} PUSH topic(\"E(address,uint256)\") PUSH 32 PUSH0 LOG2")
    };
    proved(spec, &format!("{} STOP", log("7", "CALLER")));
    refused(spec, &format!("{} STOP", log("8", "CALLER")), "emits");
    refused(spec, &format!("{} STOP", log("7", "ORIGIN")), "emits");
    refused(spec, &format!("{0} {0} STOP", log("7", "CALLER")), "emits");
    refused(spec, "STOP", "emits");
}

#[test]
fn definitions_that_never_end() {
    let spec = "define f(uint256 n) returns uint256 decreases n = wrap(f(n) + 1)\nentry any\n  ensures f(0) == 0";
    refused(spec, "STOP", "");
    let sum = "define tri(uint256 n) returns uint256 decreases n = if n == 0 then 0 else wrap(n + tri(wrap(n - 1)))\nfunction f() returns (uint256 r)\n  ensures r == tri(3)";
    proved(sum, "PUSH 6 PUSH0 MSTORE PUSH 32 PUSH0 RETURN");
    refused(sum, "PUSH 7 PUSH0 MSTORE PUSH 32 PUSH0 RETURN", "ensures 1");
}

/// Deployed code: it cannot be changed, and the invariants lie in a file of their own.
#[test]
fn fixed_bytecode() {
    // CALLDATASIZE JUMPDEST DUP1 ISZERO PUSH1 0e JUMPI PUSH1 1 SWAP1 SUB PUSH1 1 JUMP JUMPDEST STOP
    let code = "365b8015600e57600190036001565b00";
    let inv = "at 0x1\n  @decreases stack[0]\n";
    let v = check_fixed(STOPS, Some(code), &[("code.inv", inv)]);
    assert!(matches!(v, Verdict::Proved(_)), "{v:?}");
    let v = check_fixed(STOPS, Some(code), &[("code.inv", "at 0x1\n  @decreases 3\n")]);
    assert!(matches!(v, Verdict::Rejected { .. }), "{v:?}");
    // Not a place where a jump can arrive.
    let v = check_fixed(STOPS, Some(code), &[("code.inv", "at 0x2\n  @invariant false\n")]);
    assert!(!matches!(v, Verdict::Proved(_)), "{v:?}");
}

/// Whatever is thrown at it, there is an answer.
#[test]
fn nonsense() {
    let long = "PUSH0 ".repeat(30_000);
    let deep = format!("x:\n  @invariant {}1{}\n STOP", "(".repeat(5000), ")".repeat(5000));
    for asm in [
        "",
        "\0",
        "PUSH",
        "PUSH x",
        "x: x:",
        "PUSH33 1",
        "PUSH1 256",
        "@invariant",
        "FOO",
        "é",
        "\"",
        "DATA",
        &long,
        &deep,
    ] {
        let v = check("entry any\n  ensures false", &[("code.easm", asm)]);
        assert!(!matches!(v, Verdict::Proved(_)), "{asm:.40}: {v:?}");
    }
    for files in [&[][..], &[("other", "x")], &[("code.hex", "0")], &[("code.hex", "zz")], &[("code.hex", "ef00")]] {
        assert!(!matches!(check(STOPS, files), Verdict::Proved(_)), "{files:?}");
    }
}

/// What is left out as impossible is part of the proof, so it is part of the evidence.
#[test]
fn ways_left_out_are_in_the_evidence() {
    let asm = "CALLVALUE PUSH 3 GT PUSH a JUMPI STOP\na: CALLVALUE PUSH 9 LT PUSH b JUMPI STOP\nb: INVALID";
    let Verdict::Proved(p) = check(STOPS, &[("code.easm", asm)]) else { panic!("refused") };
    assert!(p.obligations.iter().all(|o| o.outcome == Outcome::Proved));
    let ways: Vec<_> = p.evidence.iter().filter(|(n, _)| n.contains("-way-")).collect();
    assert_eq!(ways.len(), 1, "{:?}", p.evidence.keys());
    assert!(ways[0].1.contains("(check-sat)"));
}

/// Calldata can be looked at in more ways than one. That no other call comes to this loop is seen, if not at once;
/// if one does, the message says so.
#[test]
fn names_of_a_function_in_a_loop_only_it_reaches() {
    let spec = "function f(uint256[] xs)\n  reverts when callvalue != 0\notherwise reverts";
    let asm = |offset: &str| {
        format!(
            "CALLVALUE PUSH fail JUMPI PUSH 0x24 CALLDATASIZE LT PUSH fail JUMPI
             PUSH0 CALLDATALOAD PUSH 0xe0 SHR PUSH selector(\"f(uint256[])\") EQ ISZERO PUSH fail JUMPI
             PUSH 4 CALLDATALOAD {offset} PUSH 0x24 ADD
             PUSH 0x20 DUP2 SUB CALLDATALOAD DUP1 DUP3 CALLDATASIZE SUB PUSH 5 SHR LT PUSH fail JUMPI
             PUSH0
             loop:
               @invariant stack[0] <= xs.length && stack[1] == xs.length
               @decreases xs.length - stack[0]
             DUP2 DUP2 EQ PUSH end JUMPI PUSH 1 ADD PUSH loop JUMP
             end: STOP
             fail: PUSH0 PUSH0 REVERT"
        )
    };
    proved(spec, &asm("DUP1 PUSH 0x24 CALLDATASIZE SUB LT PUSH fail JUMPI"));
    refused(spec, &asm(""), "`xs` is a parameter of `f`");
}

/// A word at the last offsets there are does not go on at the beginning of memory. If it did in one place and not in
/// another, an invariant about it would say something of the first word that is false.
#[test]
fn a_word_at_the_end_of_all_offsets() {
    let asm = |inv: &str| {
        format!(
            "PUSH 36 CALLDATALOAD PUSH0 MSTORE PUSH 10
             x:
               @invariant stack[0] <= 10
               {inv}
               @decreases stack[0]
             DUP1 ISZERO PUSH e JUMPI DUP1 DUP1 PUSH 5 SHL MSTORE PUSH 1 SWAP1 SUB PUSH x JUMP
             e: PUSH 32 PUSH0 RETURN"
        )
    };
    let f = "function f(uint256 a, uint256 v) returns (uint256 r)\n";
    refused(
        &format!("{f}  ensures a != 2**256 - 16 ==> r == v\n  ensures a == 2**256 - 16 ==> r < 2**128"),
        &asm("@invariant a == 2**256 - 16 ==> memory.word(a) == 0
              @invariant a != 2**256 - 16 ==> memory.word(0) == v"),
        "ensures 2",
    );
    proved(
        &format!("{f}  ensures r == v"),
        &asm("@invariant memory.word(0) == v && memory.word(2**64 - 1) == 0 && memory.byte(2**256 - 1) == 0"),
    );
}

/// "For all" and "there is" across the rounds of a loop.
#[test]
fn statements_about_all_elements() {
    let spec = "function f(uint256[] xs) returns (bool ok)\n  requires xs.length < 2**32 && callvalue == 0\n  ensures ok ==> (forall i in 0..xs.length: xs[i] != 0)";
    let asm = |inv: &str| {
        format!(
            "PUSH 4 CALLDATALOAD PUSH 0x24 ADD PUSH 0x20 DUP2 SUB CALLDATALOAD PUSH0
             loop:
               @invariant stack[0] <= xs.length && stack[1] == xs.length
               {inv}
               @decreases xs.length - stack[0]
             DUP2 DUP2 EQ PUSH all JUMPI
             DUP1 PUSH 5 SHL DUP4 ADD CALLDATALOAD ISZERO PUSH none JUMPI
             PUSH 1 ADD PUSH loop JUMP
             all: PUSH 1 PUSH0 MSTORE PUSH 32 PUSH0 RETURN
             none: PUSH 32 PUSH0 RETURN"
        )
    };
    proved(spec, &asm("@invariant forall k in 0..stack[0]: xs[k] != 0"));
    refused(spec, &asm(""), "ensures 1");
    refused(spec, &asm("@invariant forall k in 0..stack[0] + 1: xs[k] != 0"), "invariant 2");
}

/// What holds for all keys holds for one that is written in the code, and says nothing of other slots.
#[test]
fn a_known_key_is_one_of_all() {
    let spec = "storage mapping(address => uint256) b at 0\ninvariant forall address a: b[a] <= 1000\n\
                entry any\n  ensures returndata.size == 32 && returndata.word(0) <= 1000";
    let read = |key: &str, base: u32| {
        format!(
            "{key} PUSH0 MSTORE PUSH {base} PUSH 32 MSTORE PUSH 64 PUSH0 KECCAK256 SLOAD PUSH0 MSTORE PUSH 32 PUSH0 RETURN"
        )
    };
    proved(spec, &read("PUSH 0x1234", 0));
    refused(spec, &read("PUSH 0x1234", 1), "ensures 1");
    refused(spec, &read("PUSH 0x1234 PUSH 160 SHL", 0), "ensures 1");
}

/// An invariant is believed before every call, so it must not say what only this call is known to be like.
#[test]
fn invariants_that_would_hide_calls() {
    let about = |what: &str| {
        // The same things again, out of sight in definitions that call themselves.
        let hidden = |name: &str, ty: &str, x: &str| {
            format!("define {name}(uint256 k) returns {ty} decreases k = if k == 0 then {x} else {name}(wrap(k - 1))\n")
        };
        spec_check(&format!(
            "storage uint256 n at 0\nstorage address owner at 1\ntransient bool busy at 0\n{}{}{}{}\
             define later(uint256 k, uint256 t) returns uint256 decreases k = if k == 0 then t else later(wrap(k - 1), t)\n\
             invariant {what}\nentry any\n  may revert\n  modifies n",
            hidden("who", "address", "caller"),
            hidden("held", "uint256", "selfbalance"),
            hidden("time", "uint256", "timestamp"),
            hidden("input", "uint256", "calldata.word(k)"),
        ))
    };
    for (what, why) in [
        ("caller == owner", "`caller`"),
        ("callvalue == 0", "`callvalue`"),
        ("calldata.size == 0", "`calldata.size`"),
        ("calldata.word(0) == 0", "calldata"),
        ("n < gasprice", "`gasprice`"),
        ("!busy", "transient"),
        ("n == old(n)", "`old`"),
        ("n <= balance(owner)", "balance of others"),
        ("n == selfbalance", "it could not be shown"),
        ("selfbalance < 100", "it could not be shown"),
        ("timestamp < 2000000000", "it could not be shown"),
        ("who(1) == owner", "looks at `caller`"),
        ("n == held(1)", "looks at a balance"),
        ("n <= held(1)", "looks at a balance"),
        ("time(1) < 2000000000", "looks at `timestamp`"),
        ("input(1) == 0", "looks at calldata"),
        ("n == later(0, selfbalance)", "it could not be shown"),
    ] {
        let e = about(what).expect_err(what);
        assert!(e.contains(why), "{what}: {e}");
    }
    for what in [
        "n <= selfbalance",
        "n <= balance(self)",
        "n <= timestamp",
        "n < 5 || blocknumber > 9",
        "owner != self",
        "n <= later(0, selfbalance)",
    ] {
        about(what).unwrap_or_else(|e| panic!("{what}: {e}"));
    }
}

/// With two meanings for one name a statement can look like a promise and say nothing.
#[test]
fn a_name_has_one_meaning() {
    for (spec, why) in [
        // True of any code: both are the result.
        ("function f() returns (uint256 n)\n  modifies n\n  ensures n == old(n)", "of the contract and of a result"),
        ("function f(uint256 n)\n  modifies n\n  ensures n == old(n)", "of the contract and of a parameter"),
        ("entry e\n  let n = 5\n  ensures n == 5", "of the contract and of a `let`"),
        ("function f(uint256 x)\n  let x = 5", "a parameter and of a `let`"),
        ("function f(uint256 x) returns (uint256 x)", "a parameter and of a result"),
        ("function f() returns (uint256 result1, uint256)", "a result and of a result"),
        ("entry e\n  let x = 1\n  let x = 2", "a `let` and of a `let`"),
        ("entry e\n  ensures forall uint256 n: n == n", "`n` is the name of a variable of the contract already"),
        ("function f(uint256[] xs, uint256 i)\n  ensures sum(i in 0..xs.length: xs[i]) == 0", "a parameter already"),
        ("entry e\n  ensures forall i in 0..3: exists i in 0..3: i == 0", "stands for each value already"),
        ("define twice(uint256 n) = 2 * n\nentry e", "of the contract and of a parameter"),
        ("define k = 5\nfunction f(uint256 k)", "a definition and of a parameter"),
        ("event E(uint256 a)\nentry e\n  let i = 1\n  emits E(1) when exists i in 0..3: i == 0", "a `let` already"),
    ] {
        misread(&format!("storage uint256 n at 0\n{spec}"), why);
    }
    // Where the places do not meet, a name can be used again, and a function may be called like a variable.
    let spec = "storage uint256 n at 0\nevent E(uint256 n)\ndefine more(uint256 a) = a + 1\nfunction n() returns (uint256 r)\n  ensures r == n && (forall i in 0..3: i < 3) && (forall i in 0..5: i < more(4))\nfunction g(uint256 a)\n  ensures true\nfunction h(uint256 a) returns (uint256 r)\n  ensures r == a";
    spec_check(spec).unwrap();
}

/// Things that somebody who knows Solidity would take for something else are errors.
#[test]
fn what_could_be_misread_is_refused() {
    let head = "storage mapping(uint256 => uint256) m at 0\nstorage uint256[] list at 1\n";
    for (spec, why) in [
        // The element would be looked up afterwards, and equal to itself.
        ("function f(uint256 a)\n  modifies m\n  ensures m[a] == old(m)[a]", "one value"),
        ("function f(uint256 a)\n  let before = m\n  modifies m\n  ensures m[a] == before[a]", "one value"),
        ("entry e\n  modifies everything\n  ensures list.length == old(list).length", "one value"),
        // In Solidity these are large numbers, and small ones.
        ("function f(int256 x)\n  reverts when uint256(x) > 100", "may not fit into uint256"),
        ("function f(uint256 a, uint256 b)\n  reverts when uint256(a + b) > 100", "may not fit into uint256"),
        ("function f(uint256 a)\n  reverts when uint8(a) > 100", "`wrap(x, 8)`"),
        ("entry e\n  ensures 2 ** 2 ** 63 == 1", "too large"),
        ("entry e\n  ensures 1 ** 2 ** 64 == 1", "must be a number that is known"),
        ("entry e\n  requires calldata.word(0) >> 224 == selector(\"f(uint256, address)\")", "not a signature"),
        ("entry e\n  ensures topic(\"E(uint)\") == bytes32(0)", "written `uint256`"),
        ("fork osaka\nfork shanghai\nentry e", "declared twice"),
        ("storage mapping(int8 => uint256) s at 2\nentry e\n  modifies s", "cannot name all of"),
        ("function f(uint256 a)\n  modifies storage[a + 1]", "may not fit into uint256"),
        // Numbers in the range that are none of the type would be left out.
        ("entry e\n  modifies everything\n  ensures forall uint8 i in 0..300: m[i] == 0", "may go beyond uint8"),
        ("function f(uint256 a)\n  ensures forall uint8 i in 0..a: i < 5", "may go beyond uint8"),
        ("function f(uint256 a)\n  ensures forall i in a..a + 3: i > 5", "may go beyond uint256"),
        ("function f(uint256 a)\n  ensures exists i in a - 1..a: i > 5", "may go beyond uint256"),
        ("function f(int256 a)\n  ensures forall int8 i in a..5: i < 5", "may go beyond int8"),
        ("function f(uint256 a)\n  ensures forall int256 i in 0..a: i > 5", "may go beyond int256"),
        // For half of the readers this is a large number, and for the others it is below zero.
        ("function f(int256 a)\n  reverts when -a ** 2 < 0", "`-(a ** b)` and as `(-a) ** b`"),
        // Is the ether that came with the call in it?
        ("function f()\n  ensures selfbalance == old(selfbalance)", "with the value of the call or without"),
        (
            "function f()\n  let held = balance(self)\n  ensures selfbalance == held",
            "with the value of the call or without",
        ),
    ] {
        misread(&format!("{head}{spec}"), why);
    }
    for spec in [
        "function f(uint256 a)\n  let before = m[a]\n  modifies m[a]\n  ensures old(m[a]) == before",
        "function f(uint8 a, int8 b)\n  reverts when uint256(a) > 5 || int256(b) < -5 || uint256(wrap(b)) > 9",
        "define total(uint256[] all) = sum(all) + all.length\nfunction f(uint256[] xs)\n  ensures total(xs) >= sum(xs)",
        "function f(uint8 a, uint256 b)\n  ensures (forall uint8 i in 0..256: i < 256) && (forall int8 i in -128..a / 2 + 1: i < 128) && (forall int8 i in 0..(a & 127) + a % 2: i >= 0) && (forall int8 i in -128..-100: i < 0) && (forall i in 0..b + 1: i <= b)",
        "function f(uint256 a)\n  reverts when callvalue != 0 || (-a) ** 2 < a || -a ** 3 > 0\n  ensures selfbalance >= callvalue",
    ] {
        spec_check(&format!("{head}{spec}")).unwrap_or_else(|e| panic!("{spec}: {e}"));
    }
    // The same in what an agent writes.
    let spec = "storage mapping(uint256 => uint256) m at 0\nentry e\n  modifies m";
    let code = |note: &str| {
        format!(
            "CALLDATASIZE\nx:\n  {note}\n  @decreases stack[0]\n  DUP1 ISZERO PUSH e JUMPI PUSH 1 SWAP1 SUB PUSH x JUMP\ne: STOP"
        )
    };
    refused(spec, &code("@let before = m"), "`@let` is about one value");
    refused(spec, &code("@invariant m[1] == entry(m)[1]"), "`entry` is about one value");
    proved(spec, &code("@invariant m[1] == entry(m[1])"));
    let push = "storage uint256[] list at 1\nentry e\n  reverts when list.length == 2**256 - 1\n  modifies list.length\n  ensures list.length == old(list.length) + 1";
    let asm = |slot: &str| {
        format!("PUSH 1 SLOAD DUP1 NOT ISZERO PUSH f JUMPI PUSH 1 ADD PUSH {slot} SSTORE STOP\nf: PUSH0 PUSH0 REVERT")
    };
    proved(push, &asm("1"));
    refused(push, &asm("0"), "only what");
}

/// A definition gets values. Where it asks for the old one of what it got, that is the same again, and `grew(total)` is
/// true of any code.
#[test]
fn old_values_in_definitions() {
    let head = "storage uint256 total at 0\nstorage uint256 who at 1\nstorage mapping(uint256 => uint256) m at 2\n\
                storage uint256[] list at 3\n\
                define was(uint256 k) = old(m[k])\ndefine again(uint256 k) = was(k) + 1\n\
                define kept(mapping(uint256 => uint256) b, uint256 k) = b[k] == old(b[k])\n";
    let f = "function f(uint256 a) returns (uint256 r)\n  modifies everything\n  ensures ";
    for (spec, why) in [
        (
            "define grew(uint256 v) = v >= old(v)\nfunction f()\n  ensures grew(total)",
            "`v` is a value that is handed over",
        ),
        ("define grew(uint256 v, uint256 by) = v >= old(v + by)\nentry e", "is a value that is handed over"),
        ("define f(uint256 v) = v >= entry(v)\nentry e", "`entry(...)` of it is the same"),
        ("function f() returns (uint256 r)\n  ensures r >= old(r)", "`r` is a result"),
        ("event E(uint256 v)\nfunction f() returns (uint256 r)\n  emits E(old(r))", "`r` is a result"),
    ] {
        misread(&format!("{head}{spec}"), why);
    }
    for (says, why) in [
        // Of whom, the one before or the one after?
        ("r == was(who)", "`was` uses `k` in `old(...)`"),
        ("r == again(who)", "`again` uses `k` in `old(...)`"),
        ("kept(m, who)", "`kept` uses `k` in `old(...)`"),
        ("r == was(list[a])", "`was` uses `k` in `old(...)`"),
    ] {
        misread(&format!("{head}{f}{says}"), why);
    }
    for says in [
        "r == was(a)",
        "r == wrap(again(old(who)))",
        "kept(m, a)",
        "kept(m, old(list[a]))",
        "r == 0 ==> was(r) == old(m[0])",
        "old(was(who)) == r",
    ] {
        let spec = format!("{head}{f}{says}");
        spec_check(&spec).unwrap_or_else(|e| panic!("{spec}: {e}"));
    }
}

/// A mapping is its elements, and not what else lies in their slots or at slots of keys that are none.
#[test]
fn a_whole_mapping_and_nothing_beside_it() {
    let to = |key: &str| format!("{key} PUSH0 MSTORE PUSH0 PUSH 32 MSTORE PUSH 64 PUSH0 KECCAK256");
    let small = "storage mapping(address => uint8) m at 0\nentry e\n  modifies m\n  ensures m[caller] == 5";
    let slot = to("CALLER");
    proved(small, &format!("{slot} DUP1 SLOAD PUSH 0xff NOT AND PUSH 5 OR SWAP1 SSTORE STOP"));
    refused(small, &format!("PUSH 5 {slot} SSTORE STOP"), "only what");
    let two = "storage mapping(bool => uint256) m at 0\nentry e\n  modifies m";
    proved(two, &format!("PUSH 7 {} SSTORE STOP", to("PUSH 1")));
    refused(two, &format!("PUSH 7 {} SSTORE STOP", to("PUSH 2")), "only what");
}

/// What rests on the assumptions about hashes says so, also where the solver was never asked about one.
#[test]
fn trust_in_hashes_is_named() {
    let axioms = |asm: &str| {
        let spec = "storage uint256 x at 1\nentry e\n  modifies everything\n  ensures x == old(x)";
        let Verdict::Proved(p) = check(spec, &[("code.easm", asm)]) else { panic!("refused: {asm}") };
        assert_eq!(p.axioms.is_empty(), !p.assumptions.iter().any(|a| a.contains("keccak256")));
        p.axioms.len()
    };
    assert_eq!(axioms("PUSH 5 CALLER PUSH0 MSTORE PUSH 32 PUSH0 KECCAK256 SSTORE STOP"), 2);
    assert_eq!(axioms("PUSH 5 PUSH0 SSTORE STOP"), 0);
}

/// The limits of a claim are named with it, those hidden in definitions too, and none that do not apply.
#[test]
fn limits_are_named() {
    let named = |spec: &str, words: &str| {
        let Verdict::Proved(p) = check(spec, &[("code.easm", "STOP")]) else { panic!("refused: {spec}") };
        p.assumptions.iter().any(|a| a.contains(words))
    };
    let about = "the balance of the contract";
    assert!(named("storage uint256 n at 0\ndefine held = selfbalance\ninvariant n <= held\nentry e", about));
    assert!(!named("storage uint256 balances at 0\ninvariant balances > 5\nentry e", about));
    let breaks = "could break the invariants";
    assert!(named("storage uint256 n at 0\ninvariant n < 5\nentry e\n  requires callvalue == 0", breaks));
    assert!(!named("storage uint256 n at 0\ninvariant n < 5\nentry e", breaks));
    assert!(named("entry e\n  may revert", "may fail at any time"));
    // The person hears of it before approving.
    let warned = |spec: &str| spec_check(spec).unwrap().iter().any(|w| w.contains("nothing is said about calls"));
    assert!(warned("entry e\n  requires callvalue == 0\n  ensures true"));
    assert!(!warned("entry e\n  reverts when callvalue != 0\n  ensures true"));
}

/// The two usual checks before a product.
#[test]
fn a_product_behind_a_check() {
    let spec = "function mul(uint256 a, uint256 b) returns (uint256 c)\n  reverts when callvalue != 0 || a * b >= 2**256\n  ensures c == a * b\notherwise reverts";
    let asm = |check: &str| {
        format!(
            "CALLVALUE PUSH fail JUMPI PUSH 0x44 CALLDATASIZE LT PUSH fail JUMPI
             PUSH0 CALLDATALOAD PUSH 0xe0 SHR PUSH selector(\"mul(uint256,uint256)\") EQ ISZERO PUSH fail JUMPI
             PUSH 0x24 CALLDATALOAD DUP1 ISZERO PUSH out JUMPI PUSH 4 CALLDATALOAD {check} PUSH fail JUMPI MUL
             out: PUSH0 MSTORE PUSH 32 PUSH0 RETURN
             fail: PUSH0 PUSH0 REVERT"
        )
    };
    // a > MAX / b
    proved(spec, &asm("DUP2 PUSH0 NOT DIV DUP2 GT"));
    // a * b / b != a
    proved(spec, &asm("DUP2 DUP2 MUL DUP3 SWAP1 DIV DUP2 EQ ISZERO"));
    // a >= MAX / b turns away a product that fits.
    refused(spec, &asm("DUP2 PUSH0 NOT DIV DUP2 LT ISZERO"), "it reverts only when");
    // a > MAX / b + 1 lets one through that does not.
    refused(spec, &asm("DUP2 PUSH0 NOT DIV PUSH 1 ADD DUP2 GT"), "it reverts when");
}

/// The value of a call is in the balance already when the code begins.
#[test]
fn the_value_of_the_call_counts_once() {
    let spec = "storage uint256 n at 0\ninvariant n <= selfbalance\nentry any\n  modifies n\n  ensures true";
    proved(spec, "PUSH0 SLOAD CALLVALUE ADD PUSH0 SSTORE");
    refused(spec, "PUSH0 SLOAD CALLVALUE ADD CALLVALUE ADD PUSH0 SSTORE", "invariant of the contract");
    refused(spec, "PUSH0 SLOAD PUSH 1 ADD PUSH0 SSTORE", "invariant of the contract");
}
