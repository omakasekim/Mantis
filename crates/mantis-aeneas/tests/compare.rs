//! A proof about a program rests on what Aeneas says about Rust's library. Here that is compared with Rust itself.

mod common;

use std::path::Path;
use std::process::Command;

/// Mantis lets a program use what is in compared.txt: all of it gives in Lean what it gives in Rust.
#[test]
fn what_a_program_may_use_does_in_lean_what_it_does_in_rust() {
    if common::missing() {
        return;
    }
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("compare/compare.py");
    let done = Command::new("python3").arg("-B").arg(script).output().expect("python3 is needed for this test");
    print!("{}", String::from_utf8_lossy(&done.stdout));
    assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
}
