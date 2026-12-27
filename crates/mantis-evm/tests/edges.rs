//! Programs that keep to their specification until a number goes over an end: past the last offset, behind the end of a
//! list, to a slot that belongs to something else, or out of the numbers of its type. Each is refused, and the one that
//! looks at the end is proved, so the specification can be met.

use std::collections::BTreeMap;
use std::time::Duration;

use mantis_core::{Backend, Candidate, Limits, Task, Verdict};
use mantis_evm::Evm;

const X: &str = "PUSH 4 CALLDATALOAD";
const Y: &str = "PUSH 36 CALLDATALOAD";
/// Returns the word on top of the stack.
const RET: &str = "PUSH0 MSTORE PUSH 32 PUSH0 RETURN";
const FAIL: &str = "fail: PUSH0 PUSH0 REVERT";
/// The first element of a list that is the first argument, and how many there are.
const FIRST: &str = "PUSH 4 CALLDATALOAD PUSH 36 ADD";
const LENGTH: &str = "PUSH 4 CALLDATALOAD PUSH 4 ADD CALLDATALOAD";

fn check(spec: &str, asm: &str) -> Verdict {
    let task = Task {
        name: "t".into(),
        backend: "evm".into(),
        spec: BTreeMap::from([("a.evmspec".to_string(), format!("contract C\n{spec}\n"))]),
        notes: String::new(),
    };
    let candidate = Candidate { files: BTreeMap::from([("code.easm".to_string(), asm.to_string())]) };
    let limits = Limits { time: Duration::from_secs(30), memory_mb: 2000, work: std::env::temp_dir() };
    Evm.check(&task, &candidate, &limits).unwrap()
}

#[track_caller]
fn proved(spec: &str, asm: &str) {
    match check(spec, asm) {
        Verdict::Proved(_) => {}
        v => panic!("{spec}\n{asm}\n{v:?}"),
    }
}

/// Refused, and for this reason.
#[track_caller]
fn refused(spec: &str, asm: &str, why: &str) {
    match check(spec, asm) {
        Verdict::Rejected { feedback, .. } => assert!(feedback.contains(why), "{asm}\nanother reason: {feedback}"),
        v => panic!("{spec}\n{asm}\n{v:?}"),
    }
}

/// What lies behind the end of a list belongs to something else.
#[test]
fn elements_of_an_argument() {
    let at = format!("{Y} PUSH 5 SHL {FIRST} ADD CALLDATALOAD {RET}");
    for list in ["uint256[] xs, uint256 i) returns (uint256 r)", "int256[] xs, uint256 i) returns (int256 r)"] {
        let spec = format!("function f({list}\n  ensures r == xs[i]");
        refused(&spec, &at, "ensures 1");
        let ends = format!("{spec}\n  reverts when i >= xs.length");
        // `i <= length` lets one through, and that calldata is long enough is not enough.
        refused(&ends, &format!("{LENGTH} {Y} GT PUSH fail JUMPI {at} {FAIL}"), "it reverts when");
        let inside = format!("CALLDATASIZE {Y} PUSH 5 SHL {FIRST} ADD LT ISZERO PUSH fail JUMPI {at} {FAIL}");
        refused(&ends, &inside, "it reverts when");
        proved(&ends, &format!("{LENGTH} {Y} LT ISZERO PUSH fail JUMPI {at} {FAIL}"));
    }
    let spec = "function f(bytes b, uint256 i) returns (uint256 r)\n  ensures r == b.byte(i)";
    let at = format!("{Y} {FIRST} ADD CALLDATALOAD PUSH 248 SHR");
    refused(spec, &format!("{at} {RET}"), "ensures 1");
    // Zero behind the end is right too.
    proved(spec, &format!("{at} {LENGTH} {Y} LT MUL {RET}"));
}

/// The element of a list in storage lies as far behind the first as its number says, so with a number that is large enough
/// every slot could be one. Whoever does not look at the length lets a caller write to all of them.
#[test]
fn elements_in_storage() {
    let vars = "storage address owner at 0\nstorage uint256[] list at 3\n";
    let slot = format!("PUSH 3 PUSH0 MSTORE PUSH 32 PUSH0 KECCAK256 {X} ADD");
    let inside = format!("PUSH 3 SLOAD {X} LT ISZERO PUSH fail JUMPI");
    let get = format!("{vars}function f(uint256 i) returns (uint256 r)\n  ensures r == list[i]");
    refused(&get, &format!("{slot} SLOAD {RET}"), "ensures 1");
    proved(&format!("{get}\n  reverts when i >= list.length"), &format!("{inside} {slot} SLOAD {RET} {FAIL}"));

    let set = format!("{vars}function f(uint256 i, uint256 v)\n  modifies list[i]");
    refused(&set, &format!("{Y} {slot} SSTORE STOP"), "only what");
    let ends = format!("{set}\n  reverts when i >= list.length\n  ensures list[i] == v");
    let code = format!("{inside} {Y} {slot} SSTORE STOP {FAIL}");
    // That the list may be as long as all of storage has to be ruled out by somebody.
    refused(&ends, &code, "only what");
    proved(&format!("invariant list.length <= 2**64\n{ends}"), &code);
    refused(
        &format!("invariant list.length <= 2**64\n{ends}"),
        &format!("PUSH 3 SLOAD {X} GT PUSH fail JUMPI {Y} {slot} SSTORE STOP {FAIL}"),
        "it reverts when",
    );

    // One more at the end.
    let push = format!(
        "{vars}invariant list.length <= 2**32\nfunction f(uint256 v)\n  reverts when list.length == 2**32\n  \
         modifies list.length, list[list.length]\n  ensures list.length == old(list.length) + 1\n  \
         ensures list[old(list.length)] == v\n  ensures forall i in 0..old(list.length): list[i] == old(list[i])"
    );
    let code = |first: &str| {
        format!(
            "PUSH 3 SLOAD DUP1 PUSH 32 SHR PUSH fail JUMPI DUP1 PUSH 1 ADD PUSH 3 SSTORE
             PUSH 3 PUSH0 MSTORE PUSH 32 PUSH0 KECCAK256 {first} ADD {X} SWAP1 SSTORE STOP {FAIL}"
        )
    };
    proved(&push, &code(""));
    refused(&push, &code("PUSH 1 ADD"), "only what");

    // A list of lists: both numbers have an end.
    let both =
        "storage uint256[][] all at 3\nfunction f(uint256 i, uint256 j) returns (uint256 r)\n  ensures r == all[i][j]";
    let outer = format!("PUSH 3 PUSH0 MSTORE PUSH 32 PUSH0 KECCAK256 {X} ADD");
    let inner = format!("{outer} PUSH0 MSTORE PUSH 32 PUSH0 KECCAK256 {Y} ADD SLOAD {RET}");
    let first = format!("PUSH 3 SLOAD {X} LT ISZERO PUSH fail JUMPI");
    let second = format!("{outer} SLOAD {Y} LT ISZERO PUSH fail JUMPI");
    let ends = format!("{both}\n  reverts when i >= all.length || j >= all[i].length");
    refused(both, &inner, "ensures 1");
    refused(&ends, &format!("{second} {inner} {FAIL}"), "it reverts when");
    refused(&ends, &format!("{first} {inner} {FAIL}"), "it reverts when");
    proved(&ends, &format!("{first} {second} {inner} {FAIL}"));
}

/// The next field of a struct in a mapping lies behind the first one.
#[test]
fn fields_of_a_struct() {
    let spec = "storage mapping(uint256 => uint256) first at 3\nfunction f(uint256 k, uint256 v)\n  \
                modifies storage[slot(first[k]) + 1]\n  ensures storage[slot(first[k]) + 1] == v\n  \
                ensures first[k] == old(first[k])";
    let code =
        |n: u32| format!("{Y} {X} PUSH0 MSTORE PUSH 3 PUSH 32 MSTORE PUSH 64 PUSH0 KECCAK256 PUSH {n} ADD SSTORE STOP");
    proved(spec, &code(1));
    refused(spec, &code(0), "only what");
    refused(spec, &code(2), "only what");
}
