//! What is said of a specification before anybody approves it: mistakes that would cost a proof, or be worth none.

use std::collections::BTreeMap;
use std::time::Duration;

use mantis_core::{Backend, Limits, Task};
use mantis_evm::Evm;

fn about(spec: &str) -> Result<Vec<String>, String> {
    let rest = if spec.contains("\nentry ") { "" } else { "otherwise reverts\n" };
    check(format!("contract C\n{spec}\n{rest}"), 60)
}

fn check(text: String, seconds: u64) -> Result<Vec<String>, String> {
    let task = Task {
        name: "t".into(),
        backend: "evm".into(),
        spec: BTreeMap::from([("a.evmspec".to_string(), text)]),
        notes: String::new(),
    };
    let limits = Limits { time: Duration::from_secs(seconds), memory_mb: 2000, work: std::env::temp_dir() };
    let start = std::time::Instant::now();
    let r = Evm.check_spec(&task, &limits).unwrap();
    println!("{:?} {r:#?}", start.elapsed());
    r
}

/// Refused, with all of these words.
#[track_caller]
fn impossible(spec: &str, words: &[&str]) {
    let e = about(spec).expect_err(spec);
    // As with every other mistake, the place comes first.
    assert!(e.starts_with("a.evmspec:") && e.contains(": no code can do this. With "), "{e}");
    words.iter().for_each(|w| assert!(e.contains(w), "{w}: {e}"));
}

/// Nothing is said against it, except for these, one warning each.
#[track_caller]
fn warned(spec: &str, words: &[&str]) {
    let w = about(spec).expect(spec);
    assert_eq!(w.len(), words.len(), "{w:#?}");
    words.iter().for_each(|x| assert!(w.iter().any(|w| w.contains(x)), "{x}: {w:#?}"));
}

const TOKEN: &str = "storage mapping(address => uint256) b at 0\nstorage uint256 total at 1\n";
const MOVE: &str = "function move(address to, uint256 n)\n  reverts when callvalue != 0 || n > b[caller]\n";

/// Nothing is wrong with this one, and the calls that are made up for it must not be such that something seems to be:
/// they begin with a receiver that is not allowed, and get another one.
#[test]
fn a_receiver_that_is_not_allowed() {
    let transfer = "invariant sum(b) == total\nfunction transfer(address to, uint256 n) returns (bool ok)\n  \
                    reverts when callvalue != 0\n  reverts when to == address(0)\n  reverts when n > b[caller]\n  \
                    modifies b[caller], b[to]\n  ensures ok\n  \
                    ensures to != caller ==> b[caller] == old(b[caller]) - n\n  \
                    ensures to != caller ==> b[to] == old(b[to]) + n\n  ensures to == caller ==> b[to] == old(b[to])";
    warned(&format!("{TOKEN}{transfer}"), &[]);
}

#[test]
fn what_no_code_can_do() {
    // The case that is forgotten most often: both are the same account.
    let both =
        "  modifies b[caller], b[to]\n  ensures b[caller] == old(b[caller]) - n\n  ensures b[to] == old(b[to]) + n";
    let e = ["ensures 1: ", "ensures 2: ", "to = 0x", "n = ", "caller = 0x", " (so to == caller) it must not fail"];
    impossible(&format!("{TOKEN}invariant sum(b) == total\n{MOVE}{both}"), &e);
    // With it, there is nothing to say.
    let apart = "  modifies b[caller], b[to]\n  ensures to != caller ==> b[caller] == old(b[caller]) - n\n  \
                 ensures to != caller ==> b[to] == old(b[to]) + n\n  ensures to == caller ==> b[to] == old(b[to])";
    warned(&format!("{TOKEN}invariant sum(b) == total\n{MOVE}{apart}"), &[]);
    // Without the invariant it is not known that the sum fits.
    impossible(&format!("{TOKEN}{MOVE}{apart}"), &["this cannot be true", "ensures 2: "]);

    let add = "function add(uint256 x, uint256 y) returns (uint256 z)\n  reverts when callvalue != 0";
    impossible(&format!("{add}\n  ensures z == x + y"), &["ensures 1: ", "x = ", "y = "]);
    warned(&format!("{add} || x + y >= 2**256\n  ensures z == x + y"), &[]);
    // It may not be changed, and it has to be.
    let set =
        "storage address owner at 0\nfunction set(address to)\n  reverts when callvalue != 0\n  ensures owner == to";
    impossible(set, &["only what `modifies` names has changed", "ensures 1: "]);
    warned(&set.replace("  ensures", "  modifies owner\n  ensures"), &[]);
    // An invariant that a call would break.
    let pay = "storage uint256 left at 0\ninvariant left >= 10\nfunction take(uint256 n)\n  modifies left\n  \
               reverts when callvalue != 0 || n > left\n  ensures left == old(left) - n";
    impossible(pay, &["invariant of the contract: ", "ensures 1: "]);
}

#[test]
fn what_is_left_open() {
    let larger = "function larger(uint256 x, uint256 y) returns (uint256 m)\n  reverts when callvalue != 0\n  \
                  ensures m >= x && m >= y";
    warned(larger, &["the result `m` is left open. With x = "]);
    warned(&format!("{larger}\n  ensures m == x || m == y"), &[]);
    let most = "function most(uint256[] xs) returns (uint256 m)\n  reverts when callvalue != 0 || xs.length == 0\n  \
                ensures forall i in 0..xs.length: xs[i] <= m";
    warned(most, &["the result `m` is left open"]);
    warned(&format!("{most}\n  ensures exists i in 0..xs.length: xs[i] == m"), &[]);

    // It may take from the one, and does not say that the other gets it.
    let half = "  modifies b[caller], b[to]\n  ensures to != caller ==> b[caller] == old(b[caller]) - n\n  \
                ensures to == caller ==> b[to] == old(b[to])";
    warned(&format!("{TOKEN}{MOVE}{half}"), &["`b[to]` is left open. With to = "]);
    // The sum says so.
    warned(&format!("{TOKEN}invariant sum(b) == total\n{MOVE}{half}"), &[]);
    // A caller who pays himself is forgotten, and could be given anything.
    let apart = "  modifies b[caller], b[to]\n  reverts when b[to] + n >= 2**256\n  \
                 ensures to != caller ==> b[caller] == old(b[caller]) - n\n  ensures to != caller ==> b[to] == old(b[to]) + n";
    warned(&format!("{TOKEN}{MOVE}{apart}"), &["`b[caller]` is left open", "`b[to]` is left open"]);

    // All of a mapping may change.
    let clear = "function clear(address who)\n  reverts when callvalue != 0\n  modifies b\n  ensures b[who] == 0";
    warned(&format!("{TOKEN}{clear}"), &["`b[caller]` is left open", "other elements of `b` are left open"]);
    warned(&format!("{TOKEN}{clear}\n  ensures forall address a: a != who ==> b[a] == old(b[a])"), &[]);
    // Fields of one slot, and nothing said of one of them.
    let packed = "storage address owner at 0\nstorage bool open at 0 offset 20\nfunction set(address to)\n  \
                  reverts when callvalue != 0\n  modifies owner, open\n  ensures owner == to";
    warned(packed, &["`open` is left open"]);
    // Calls of any form: what they return is seen by the caller too.
    let any =
        "storage uint256 n at 0\nentry any\n  reverts when callvalue != 0\n  modifies n\n  ensures n == calldata.size";
    warned(any, &["what it returns is left open. With "]);
    warned(&format!("{any}\n  ensures returndata.size == 32"), &["what it returns is left open"]);
    warned(&format!("{any}\n  ensures returndata.size == 32 && returndata.word(0) == n"), &[]);
}

/// Each line of the examples that says something, left out alone. What is not noticed follows from the other lines, or
/// is a promise less that code may well not make.
#[test]
fn a_line_that_is_missing() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/evm");
    let (mut refused, mut warned, mut silent) = (0, 0, vec![]);
    for (name, file) in [
        ("largest", "largest"),
        ("math", "math"),
        ("owner", "owned"),
        ("sum", "sum"),
        ("transfer", "token"),
        ("vault", "vault"),
    ] {
        let text = std::fs::read_to_string(root.join(name).join("spec").join(file.to_string() + ".evmspec")).unwrap();
        let (parts, head): (Vec<&str>, Vec<&str>) = text.split("\n\n").partition(|p| p.starts_with("function "));
        let head: Vec<&str> = head.into_iter().filter(|p| !p.starts_with("otherwise")).collect();
        let look = |part: &str| check(format!("{}\n\n{part}\n\notherwise reverts\n", head.join("\n\n")), 60);
        for part in parts {
            let before = look(part).unwrap();
            for (i, line) in part.lines().enumerate().skip(1) {
                let line = line.trim();
                if line.starts_with("emits") || line.starts_with("//") {
                    continue;
                }
                let rest: Vec<&str> = part.lines().enumerate().filter(|(k, _)| *k != i).map(|(_, l)| l).collect();
                match look(&rest.join("\n")) {
                    Err(_) => refused += 1,
                    Ok(w) if w.iter().any(|w| !before.contains(w)) => warned += 1,
                    Ok(_) => silent.push(format!("{name}: {line}")),
                }
            }
        }
    }
    println!("{refused} refused, {warned} warned of, {} in silence", silent.len());
    assert_eq!(silent, SILENT);
}

/// That a call with ether fails is a decision, which nobody can guess. With the sum of all balances fixed, each of the
/// three lines about the balances after a transfer follows from the other two.
const SILENT: &[&str] = &[
    "largest: reverts when callvalue != 0",
    "owner: reverts when callvalue != 0",
    "sum: reverts when callvalue != 0",
    "transfer: reverts when callvalue != 0",
    "transfer: ensures to != caller ==> balances[caller] == old(balances[caller]) - amount",
    "transfer: ensures to != caller ==> balances[to] == old(balances[to]) + amount",
    "transfer: ensures to == caller ==> balances[to] == old(balances[to])",
    "vault: reverts when callvalue != 0",
];

#[test]
fn what_was_not_looked_at_is_said() {
    let f = "contract C\nfunction f(uint256 n) returns (uint256 r)\n  reverts when callvalue != 0\notherwise reverts\n";
    let w = check(f.into(), 0).unwrap();
    assert!(w.iter().any(|w| w.starts_with("f(uint256): time was over")), "{w:?}");
    assert!(!w.iter().any(|w| w.starts_with("otherwise")), "{w:?}");
    let hidden = f.replace("  reverts", "  requires uint256(hash(n)) < 2**200\n  reverts");
    let w = check(hidden, 60).unwrap();
    assert!(w.iter().any(|w| w.contains("no call could be made up")), "{w:?}");
}

#[test]
fn what_does_nothing_is_described_by_that() {
    warned("function ping()\n  reverts when callvalue != 0", &[]);
    warned("event E(uint256 n)\nfunction log(uint256 n)\n  reverts when callvalue != 0\n  emits E(n)", &[]);
    warned("storage uint256 x at 0\nfunction f()\n  reverts when callvalue != 0\n  modifies x", &["`x` is left open"]);
}

#[test]
fn words_that_say_nothing() {
    let f = "function f(uint256 n) returns (uint256 r)\n  reverts when callvalue != 0\n  ensures r == n";
    warned(f, &[]);
    warned(&format!("{f}\n  ensures r >= 0"), &["whatever the code does, `ensures r >= 0` is true"]);
    warned(&format!("{f}\n  ensures n > 5 || r != 3 || n < 8"), &["is true, so it promises nothing"]);
    warned(&format!("{f}\n  reverts when n + 1 == 0"), &["it never happens that (n + 1) == 0"]);
    warned(&format!("{f}\n  may revert when caller != caller"), &["so `may revert when` says nothing there"]);
    // Two names for one place are most likely a wrong number.
    let slots = "storage uint256 x at 0\nstorage address who at 1\nstorage bool open at 1 offset 20\n";
    warned(&format!("{slots}{f}"), &[]);
    warned(&format!("{}{f}", slots.replace("offset 20", "offset 19")), &["`who` and `open` have the same place"]);
    warned(
        &format!("{slots}storage mapping(address => bool) listed at 0\n{f}"),
        &["`x` and `listed` have the same place"],
    );
    let kept = "storage uint256 x at 0\ninvariant x + 1 > 0\n";
    warned(&format!("{kept}{f}"), &["the invariant (x + 1) > 0 is true of any storage"]);
}
