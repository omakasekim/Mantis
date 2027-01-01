//! Calls that are made up have to come where the mistakes are: behind a check of who calls, into storage that meets the
//! invariants, and to statements about all values.

use std::collections::BTreeMap;
use std::time::{Duration, Instant};

use mantis_core::{Backend, Candidate, Counterexample, Failure, Limits, Task, Verdict};
use mantis_evm::Evm;

fn both(spec: &str, asm: &str) -> (Task, Candidate) {
    let spec = BTreeMap::from([("a.evmspec".to_string(), format!("contract C\n{spec}\n"))]);
    let task = Task { name: "t".into(), backend: "evm".into(), spec, notes: String::new() };
    (task, Candidate { files: BTreeMap::from([("code.easm".to_string(), asm.to_string())]) })
}

fn limits(time: Duration) -> Limits {
    Limits { time, memory_mb: 2000, work: std::env::temp_dir() }
}

fn fuzz(spec: &str, asm: &str, runs: u64) -> Result<Option<Counterexample>, Failure> {
    let (task, c) = both(spec, asm);
    Evm.fuzz(&task, &c, runs, 1, &limits(Duration::from_secs(60)))
}

/// A call that breaks this statement is found, and none with the right code.
#[track_caller]
fn finds(spec: &str, wrong: &str, right: &str, runs: u64, what: &str) {
    let c = fuzz(spec, wrong, runs).unwrap().expect("nothing was found");
    assert!(c.confirmed && c.explanation.contains(what), "{c:?}");
    // That there was a run at all is part of the answer.
    assert_eq!(fuzz(spec, right, runs).unwrap(), None);
}

/// The code of a function with these words in front of its own.
fn function(name: &str, args: u32, body: &str) -> String {
    format!(
        "CALLVALUE PUSH fail JUMPI PUSH {} CALLDATASIZE LT PUSH fail JUMPI\n\
         PUSH0 CALLDATALOAD PUSH 0xe0 SHR PUSH selector(\"{name}\") EQ PUSH go JUMPI\n\
         fail: PUSH0 PUSH0 REVERT\ngo: {body}\n",
        4 + 32 * args
    )
}

#[test]
fn behind_a_check_of_who_calls() {
    let spec = "storage address issuer at 0\nstorage uint256 total at 1\nfunction issue(uint256 n)\n  \
                reverts when callvalue != 0 || caller != issuer || total + n >= 2**256\n  modifies total\n  \
                ensures total == old(total) + n";
    let code = |more: &str| {
        let body = "PUSH0 SLOAD PUSH 96 SHL PUSH 96 SHR CALLER EQ ISZERO PUSH fail JUMPI\n\
                    PUSH 4 CALLDATALOAD PUSH 1 SLOAD ADD DUP1 PUSH 4 CALLDATALOAD GT PUSH fail JUMPI\n";
        function("issue(uint256)", 1, &format!("{body} {more} PUSH 1 SSTORE STOP"))
    };
    finds(spec, &code("PUSH 1 ADD"), &code(""), 1000, "ensures 1: ");

    // Only the one who has something can give it away, and an account in storage is known by its key.
    let spec = "storage mapping(address => address) heir at 0\nstorage mapping(address => uint256) b at 1\n\
                function pass(address from)\n  reverts when callvalue != 0 || caller != heir[from] || b[from] == 0\n  \
                modifies b[from]\n  ensures b[from] == 0";
    let code = |last: &str| {
        let body = "PUSH 4 CALLDATALOAD DUP1 PUSH 160 SHR PUSH fail JUMPI\n\
                    PUSH0 MSTORE PUSH0 PUSH 32 MSTORE PUSH 64 PUSH0 KECCAK256 SLOAD\n\
                    PUSH 96 SHL PUSH 96 SHR CALLER EQ ISZERO PUSH fail JUMPI\n\
                    PUSH 1 PUSH 32 MSTORE PUSH 64 PUSH0 KECCAK256 DUP1 SLOAD ISZERO PUSH fail JUMPI\n";
        function("pass(address)", 1, &format!("{body} {last} SWAP1 SSTORE STOP"))
    };
    finds(spec, &code("PUSH 1"), &code("PUSH0"), 1000, "ensures 1: ");
}

#[test]
fn storage_that_meets_what_is_said_of_all_of_it() {
    let spec = "storage mapping(address => uint256) b at 0\ninvariant forall address a: b[a] <= 1000\n\
                function set(uint256 n)\n  reverts when callvalue != 0 || n > 1000\n  modifies b[caller]\n  \
                ensures b[caller] == n";
    let code = |most: u32| {
        let body = "CALLER PUSH0 MSTORE PUSH0 PUSH 32 MSTORE PUSH 4 CALLDATALOAD PUSH 64 PUSH0 KECCAK256 SSTORE STOP";
        function("set(uint256)", 1, &format!("PUSH {most} PUSH 4 CALLDATALOAD GT PUSH fail JUMPI {body}"))
    };
    finds(spec, &code(1001), &code(1000), 3000, "it reverts when ");
    // Taken to be true before, and broken after.
    let spec = spec.replace(" || n > 1000", "");
    let c = fuzz(&spec, &code(2000).replace("GT PUSH fail JUMPI", "POP POP"), 3000).unwrap().unwrap();
    assert!(c.explanation.contains("invariant of the contract: "), "{c:?}");
}

#[test]
fn fields_that_share_a_slot_change_together() {
    let spec = "storage uint64 low at 0\nstorage bool open at 0 offset 8\nstorage uint64 high at 0 offset 24\n\
                function f(uint64 v)\n  reverts when callvalue != 0\n  modifies high, low\n  \
                ensures low == v && high == v";
    let code = |keep: &str| {
        let body = "PUSH 4 CALLDATALOAD DUP1 PUSH 64 SHR PUSH fail JUMPI DUP1 PUSH 192 SHL OR";
        function("f(uint64)", 1, &format!("{body} PUSH0 SLOAD PUSH {keep} AND OR PUSH0 SSTORE STOP"))
    };
    // What lies between them, `open` among it, is kept, or only the rest of it.
    let between = format!("0x{}{}", "f".repeat(32), "0".repeat(16));
    let but_open = format!("0x{}{}", "f".repeat(30), "0".repeat(18));
    finds(spec, &code(&but_open), &code(&between), 2000, "only what `modifies` names has changed");
}

#[test]
fn that_there_is_one() {
    let spec = "function some(uint256[] xs) returns (uint256 m)\n  reverts when callvalue != 0 || xs.length == 0\n  \
                may revert when calldata.size > 2**20\n  ensures exists i in 0..xs.length: xs[i] == m";
    let code = |m: &str| {
        // Calldata with the list where a compiler puts it, and all of it there; anything else fails.
        let body = "PUSH 4 CALLDATALOAD PUSH 32 EQ ISZERO PUSH fail JUMPI PUSH 0x44 CALLDATASIZE LT PUSH fail JUMPI\n\
                    PUSH 0x24 CALLDATALOAD ISZERO PUSH fail JUMPI\n";
        function("some(uint256[])", 1, &format!("{body} {m} PUSH0 MSTORE PUSH 32 PUSH0 RETURN"))
    };
    let c = fuzz(spec, &code("PUSH 7"), 1000).unwrap().unwrap();
    assert!(c.explanation.contains("ensures 1: "), "{c:?}");

    // Of all addresses there are.
    let spec = "storage mapping(address => bool) member at 0\nfunction any() returns (bool r)\n  \
                reverts when callvalue != 0\n  ensures r == (exists address a: member[a])";
    let code = function("any()", 0, "PUSH 1 PUSH0 MSTORE PUSH 32 PUSH0 RETURN");
    let c = fuzz(spec, &code, 1000).unwrap().unwrap();
    assert!(c.explanation.contains("ensures 1: "), "{c:?}");
}

#[test]
fn time_has_an_end() {
    let spec = "function f(uint256 n) returns (uint256 r)\n  reverts when callvalue != 0\n  ensures r == n\n\
                otherwise reverts";
    let code = function("f(uint256)", 1, "PUSH 4 CALLDATALOAD PUSH0 MSTORE PUSH 32 PUSH0 RETURN");
    let (task, c) = both(spec, &code);
    let start = Instant::now();
    assert_eq!(Evm.fuzz(&task, &c, u64::MAX, 1, &limits(Duration::from_millis(400))).unwrap(), None);
    assert!(start.elapsed() < Duration::from_secs(20), "{:?}", start.elapsed());
}

#[test]
fn a_proof_says_if_it_was_not_tried() {
    // There are such calls, and nobody can name one.
    let spec = "entry any\n  requires uint256(hash(callvalue)) < 2**200\n  ensures returndata.size == 0";
    let (task, c) = both(spec, "STOP");
    let Verdict::Proved(p) = Evm.check(&task, &c, &limits(Duration::from_secs(30))).unwrap() else { panic!() };
    assert!(p.assumptions.iter().any(|a| a.contains("no call could be made up")), "{:#?}", p.assumptions);
    let e = Evm.fuzz(&task, &c, 300, 1, &limits(Duration::from_secs(30))).unwrap_err();
    assert!(e.0.contains("nothing was tried"), "{e:?}");

    let (task, c) = both("entry any\n  ensures returndata.size == 0", "STOP");
    let Verdict::Proved(p) = Evm.check(&task, &c, &limits(Duration::from_secs(30))).unwrap() else { panic!() };
    assert!(!p.assumptions.iter().any(|a| a.contains("made up")), "{:#?}", p.assumptions);
}
