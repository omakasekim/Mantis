//! A proof of Verus rests on what vstd says about Rust's library. Here that is compared with Rust itself.

mod common;

use std::path::Path;
use std::process::Command;

#[test]
fn verus_says_nothing_wrong_about_the_library_of_rust() {
    if common::missing() {
        return;
    }
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("compare/compare.py");
    let done = Command::new("python3").arg("-B").arg(script).output().expect("python3 is needed for this test");
    print!("{}", String::from_utf8_lossy(&done.stdout));
    assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
}
