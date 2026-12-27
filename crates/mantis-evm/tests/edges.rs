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

/// Of two words the result `r`: what it is, the program that gives it, and one that gives something else at an end.
#[track_caller]
fn of_two(ensures: &str, right: &str, wrong: &str) {
    let spec = format!("function f(uint256 x, uint256 y) returns (uint256 r)\n  ensures {ensures}");
    proved(&spec, &format!("{right} {RET}"));
    refused(&spec, &format!("{wrong} {RET}"), "ensures 1");
}

#[test]
fn operators() {
    // Divided by zero it is zero, and not what was divided.
    of_two("r == x / y", &format!("{Y} {X} DIV"), &format!("{Y} DUP1 ISZERO ADD {X} DIV"));
    of_two("r == x % y", &format!("{Y} {X} MOD"), &format!("{Y} {Y} {X} DIV MUL {X} SUB"));
    // Nothing is left of a word that is shifted by its length or more.
    of_two("r == x >> y", &format!("{X} {Y} SHR"), &format!("{X} {Y} PUSH 255 AND SHR"));
    // What goes over the end at the top is lost to the machine, and not to the specification.
    of_two("r == wrap(x << 8)", &format!("{X} PUSH 8 SHL"), &format!("{X} PUSH 9 SHL"));
    refused(
        "function f(uint256 x) returns (uint256 r)\n  ensures r == x << 8",
        &format!("{X} PUSH 8 SHL {RET}"),
        "ensures 1",
    );
    of_two("r == wrap(x ** 2)", &format!("{X} DUP1 MUL"), &format!("{X} DUP1 ADD"));
    refused(
        "function f(uint256 x) returns (uint256 r)\n  ensures r == x ** 2",
        &format!("{X} DUP1 MUL {RET}"),
        "ensures 1",
    );
    of_two("r == min(x + 1, 2**256 - 1)", &format!("{X} PUSH 1 ADD DUP1 ISZERO SWAP1 SUB"), &format!("{X} PUSH 1 ADD"));
    of_two("r == max(x - y, 0)", &format!("{Y} {X} SUB {Y} {X} LT ISZERO MUL"), &format!("{Y} {X} SUB"));
    of_two("r == ~x", &format!("{X} NOT"), &format!("{X} PUSH0 SUB"));
    of_two("r == wrap(x, 8)", &format!("{X} PUSH 255 AND"), &format!("{X} PUSH 127 AND"));
    of_two("r == uint256(address(x))", &format!("{X} PUSH 96 SHL PUSH 96 SHR"), X);
    // The largest number has no successor among the words.
    of_two("r == sum(i in x..wrap(x + 1): 5)", &format!("{X} NOT ISZERO ISZERO PUSH 5 MUL"), "PUSH 5");
    of_two("forall uint256 i: x <= i && i < x + 2 ==> i != r", &format!("{X} PUSH 2 ADD"), &format!("{X} PUSH 1 ADD"));
    of_two("exists uint256 i: x <= i && i < x + 2 && i == r", X, &format!("{X} PUSH 1 ADD"));
}

#[test]
fn numbers_with_a_sign() {
    // The smallest one has no counterpart.
    let minus = format!("{X} PUSH0 SUB {RET}");
    let spec = "function f(int256 x) returns (int256 r)\n  ensures r == -x";
    refused(spec, &minus, "ensures 1");
    proved(
        &format!("{spec}\n  reverts when x == -(2**255)"),
        &format!("{X} DUP1 PUSH 1 PUSH 255 SHL EQ PUSH fail JUMPI PUSH0 SUB {RET} {FAIL}"),
    );
    let below = "function f(int256 x) returns (bool r)\n  ensures r <==> x < 0";
    proved(below, &format!("PUSH0 {X} SLT {RET}"));
    refused(below, &format!("PUSH0 {X} LT {RET}"), "ensures 1");
    let large = "function f(uint256 x) returns (bool r)\n  ensures r <==> signed(x) < 0";
    proved(large, &format!("{X} PUSH 255 SHR {RET}"));
    refused(large, &format!("{X} PUSH 254 SHR ISZERO ISZERO {RET}"), "ensures 1");
    // In a word a small number has its sign in all the bits above.
    let (same, cut) = (format!("{X} {RET}"), format!("{X} PUSH8 0xffffffffffffffff AND {RET}"));
    let wide = "function f(int64 x) returns (int256 r)\n  ensures r == x";
    proved(wide, &same);
    refused(wide, &cut, "ensures 1");
    let small = "function f(int64 x) returns (int64 r)\n  ensures r == x";
    proved(small, &same);
    refused(small, &cut, "it returns (int64)");
    let hash = "PUSH0 MSTORE PUSH0 PUSH 32 MSTORE PUSH 64 PUSH0 KECCAK256 SLOAD";
    let key = "storage mapping(int64 => uint256) m at 0\nfunction f(int64 x) returns (uint256 r)\n  ensures r == m[x]";
    proved(key, &format!("{X} {hash} {RET}"));
    refused(key, &format!("{X} PUSH8 0xffffffffffffffff AND {hash} {RET}"), "ensures 1");
}

/// Beyond the last offset nothing begins again with the first one.
#[test]
fn offsets() {
    let halves = format!("{X} CALLDATALOAD PUSH 128 SHR PUSH 128 SHL {X} PUSH 16 ADD CALLDATALOAD PUSH 128 SHR OR");
    of_two("r == calldata.word(x)", &format!("{X} CALLDATALOAD"), &halves);
    proved(
        "function f(uint256 x) returns (uint256 r)\n  requires x < 2**255\n  ensures r == calldata.word(x)",
        &format!("{halves} {RET}"),
    );
    // The last byte of the word before it, which begins far away for the first ones.
    of_two(
        "r == calldata.byte(x)",
        &format!("{X} CALLDATALOAD PUSH 248 SHR"),
        &format!("PUSH 31 {X} SUB CALLDATALOAD PUSH 255 AND"),
    );
    let ones = format!("PUSH0 NOT {RET}");
    let returned = |what: &str| {
        format!(
            "entry e\n  requires calldata.word(0) >= 2**256 - 16\n  ensures returndata.word(calldata.word(0)) {what}"
        )
    };
    proved(&returned("== 0"), &ones);
    refused(&returned("!= 0"), &ones, "ensures 1");
    let byte = "entry e\n  ensures returndata.byte(calldata.word(0)) == 255";
    refused(byte, &ones, "ensures 1");
    proved(&format!("{byte}\n  requires calldata.word(0) < 32"), &ones);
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

/// The same words are about another moment in `old`, and in the invariant of a loop in `entry`.
#[test]
fn moments() {
    let spec = "storage uint256 n at 0\nfunction f(uint256 x) returns (uint256 r)\n  modifies n\n  \
                ensures n == wrap(old(n) + x)\n  ensures r == old(n)";
    let code = |last: &str| format!("PUSH0 SLOAD {X} DUP2 ADD PUSH0 SSTORE {last} {RET}");
    proved(spec, &code(""));
    refused(spec, &code("POP PUSH0 SLOAD"), "ensures 2");
    // The loop begins after `n` was changed once already.
    let spec = "storage uint256 n at 0\nfunction f(uint256 x) returns (uint256 r)\n  modifies n\n  \
                ensures n == wrap(old(n) + 1 + wrap(x, 8))\n  ensures r == old(n)";
    let code = |inv: &str| {
        format!(
            "PUSH0 SLOAD DUP1 PUSH 1 ADD PUSH0 SSTORE {X} PUSH 255 AND
             x:
               @invariant stack[1] == old(n) && stack[0] <= entry(stack[0]) && entry(stack[0]) == wrap(x, 8)
               @invariant {inv}
               @decreases stack[0]
             DUP1 ISZERO PUSH e JUMPI PUSH0 SLOAD PUSH 1 ADD PUSH0 SSTORE PUSH 1 SWAP1 SUB PUSH x JUMP
             e: POP {RET}"
        )
    };
    proved(spec, &code("entry(n) == wrap(old(n) + 1) && n == wrap(entry(n) + entry(stack[0]) - stack[0])"));
    refused(spec, &code("n == wrap(old(n) + entry(stack[0]) - stack[0])"), "holds at first");
    // What is known of the moment before says nothing of this one.
    refused(spec, &code("entry(n) == wrap(old(n) + 1)"), "ensures 1");
}
