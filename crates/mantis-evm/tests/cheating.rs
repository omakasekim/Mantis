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

/// An invariant is believed before every call, so it must not say what only this call is known to be like.
#[test]
fn invariants_that_would_hide_calls() {
    let about = |what: &str| -> Result<Vec<String>, String> {
        let spec = format!(
            "contract C\nstorage uint256 n at 0\nstorage address owner at 1\ntransient bool busy at 0\ninvariant {what}\nentry any\n  may revert\n  modifies n"
        );
        let task = Task {
            name: "t".into(),
            backend: "evm".into(),
            spec: BTreeMap::from([("a.evmspec".to_string(), spec)]),
            notes: String::new(),
        };
        let limits = Limits { time: Duration::from_secs(20), memory_mb: 2000, work: std::env::temp_dir() };
        let r = Evm.check_spec(&task, &limits).unwrap();
        // What `check_spec` refuses is never proved either.
        if r.is_err() {
            let c = Candidate { files: BTreeMap::from([("code.easm".to_string(), "STOP".to_string())]) };
            assert!(!matches!(Evm.check(&task, &c, &limits), Ok(Verdict::Proved(_))), "{what}");
        }
        r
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
    ] {
        let e = about(what).expect_err(what);
        assert!(e.contains(why), "{what}: {e}");
    }
    for what in
        ["n <= selfbalance", "n <= balance(self)", "n <= timestamp", "n < 5 || blocknumber > 9", "owner != self"]
    {
        about(what).unwrap_or_else(|e| panic!("{what}: {e}"));
    }
}

/// A parameter with the name of a variable is not that variable in an invariant.
#[test]
fn a_parameter_does_not_change_the_invariants() {
    let spec = "storage uint256 n at 0\ninvariant n < 5\nfunction f(uint256 n)\n  modifies everything";
    refused(spec, "PUSH 4 CALLDATALOAD PUSH0 SSTORE STOP", "invariant of the contract");
}

/// The value of a call is in the balance already when the code begins.
#[test]
fn the_value_of_the_call_counts_once() {
    let spec = "storage uint256 n at 0\ninvariant n <= selfbalance\nentry any\n  modifies n\n  ensures true";
    proved(spec, "PUSH0 SLOAD CALLVALUE ADD PUSH0 SSTORE");
    refused(spec, "PUSH0 SLOAD CALLVALUE ADD CALLVALUE ADD PUSH0 SSTORE", "invariant of the contract");
    refused(spec, "PUSH0 SLOAD PUSH 1 ADD PUSH0 SSTORE", "invariant of the contract");
}
