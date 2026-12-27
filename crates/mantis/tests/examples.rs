//! Every example with the real checkers, by the commands that the README tells people to type.
//!
//! A backend that is not installed is left out and named, unless MANTIS_TEST_NEED (names with commas) says
//! that it must be there.

use std::path::Path;
use std::process::Command;

use mantis::init::{Example, examples};

struct Out {
    code: Option<i32>,
    text: String,
}

fn mantis(here: &Path, home: &Path, args: &[&str]) -> Out {
    let mut c = Command::new(env!("CARGO_BIN_EXE_mantis"));
    let o = c.args(args).current_dir(here).env("MANTIS_HOME", home).env_remove("MANTIS_AGENT").output().unwrap();
    let text = String::from_utf8(o.stdout).unwrap() + &String::from_utf8(o.stderr).unwrap();
    Out { code: o.status.code(), text }
}

/// The examples of a backend that is here.
fn ready(name: &str) -> Vec<Example> {
    let tools = mantis::backends::all();
    let needed = std::env::var("MANTIS_TEST_NEED").is_ok_and(|n| n.split(',').any(|n| n == name));
    match tools.backend(name).unwrap().available() {
        Ok(_) => examples().into_iter().filter(|e| e.backend == name).collect(),
        Err(why) if needed => panic!("the backend {name} is needed: {why}"),
        Err(why) => {
            println!("NOT TESTED: {name}: {why}");
            vec![]
        }
    }
}

fn all_of(backend: &str) {
    for e in ready(backend) {
        let name = format!("{backend}/{}", e.name);
        assert!(!e.about.is_empty(), "{name} has no ABOUT.txt");
        let d = tempfile::tempdir().unwrap();
        let (home, p) = (d.path().join("home"), d.path().join("p"));
        let run = |args: &[&str], code: i32| {
            let o = mantis(&p, &home, args);
            assert_eq!(o.code, Some(code), "{name}: {args:?}\n{}", o.text);
            o.text
        };
        let made = mantis(d.path(), &home, &["init", "p", "--example", &name]);
        assert_eq!(made.code, Some(0), "{}", made.text);
        let hash = run(&["spec", "hash"], 0);
        run(&["check"], 2);
        run(&["spec", "approve", "--hash", hash.trim()], 0);
        if e.folders.contains_key("good") {
            let said = run(&["check"], 0);
            assert!(said.contains("Proved"), "{said}");
            run(&["bundle", "--candidate", "candidate", "-o", "b.mantis"], 0);
            // Nothing in a bundle tells whose computer it was made on.
            let grep =
                Command::new("grep").args(["-rlE", "/Users/|/home/", "b.mantis"]).current_dir(&p).output().unwrap();
            assert_eq!(String::from_utf8_lossy(&grep.stdout), "", "{name}");
            run(&["recheck", "--task-hash", hash.trim(), "b.mantis"], 0);
        }
        for w in e.folders.keys().filter(|f| f.starts_with("wrong")) {
            let o = mantis(&p, &home, &["check", w]);
            assert!(
                matches!(o.code, Some(1 | 3)) && !o.text.contains("Proved"),
                "{name} {w}: {:?}\n{}",
                o.code,
                o.text
            );
        }
        println!("{name}: {} folders", e.folders.len());
    }
}

#[test]
fn lean() {
    all_of("lean");
}
