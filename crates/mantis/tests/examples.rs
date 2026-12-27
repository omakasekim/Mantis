//! Every example with the real checkers, by the commands that the README tells people to type.
//!
//! A backend that is not installed is left out and named, unless MANTIS_TEST_NEED (names with commas) says
//! that it must be there.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use mantis::init::{Example, examples};
use serde_json::{Value, json};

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
            // To make a bundle checks the candidate too. The slow ones are not checked three times.
            if backend != "evm" || e.name == "transfer" {
                let said = run(&["check"], 0);
                assert!(said.contains("Proved"), "{said}");
            }
            run(&["bundle", "--candidate", "candidate", "-o", "b.mantis"], 0);
            // Nothing in a bundle tells whose computer it was made on.
            let grep =
                Command::new("grep").args(["-rlE", "/Users/|/home/", "b.mantis"]).current_dir(&p).output().unwrap();
            assert_eq!(String::from_utf8_lossy(&grep.stdout), "", "{name}");
            run(&["recheck", "--task-hash", hash.trim(), "b.mantis"], 0);
            if name == "evm/transfer" {
                without_mantis(&p.join("b.mantis"));
            }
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

/// Code that is there already: the way in that README shows, with the bytecode of an example.
#[test]
fn a_project_for_given_bytecode() {
    let Some(e) = ready("evm").into_iter().find(|e| e.name == "deployed") else { return };
    let d = tempfile::tempdir().unwrap();
    let (home, p) = (d.path().join("home"), d.path().join("p"));
    std::fs::write(d.path().join("Fib.bin-runtime"), format!("0x{}", e.folders["spec"]["code.hex"].trim())).unwrap();
    let o = mantis(d.path(), &home, &["init", "p", "--code", "Fib.bin-runtime"]);
    assert_eq!(o.code, Some(0), "{}", o.text);
    std::fs::write(p.join("spec/fib.evmspec"), &e.folders["spec"]["fib.evmspec"]).unwrap();
    std::fs::create_dir(p.join("candidate")).unwrap();
    std::fs::write(p.join("candidate/code.inv"), &e.folders["good"]["code.inv"]).unwrap();
    let hash = mantis(&p, &home, &["spec", "hash"]).text;
    assert_eq!(mantis(&p, &home, &["spec", "approve", "--hash", hash.trim()]).code, Some(0));
    let o = mantis(&p, &home, &["check"]);
    assert_eq!(o.code, Some(0), "{}", o.text);
}

/// What the README of a bundle says about checking it without Mantis. The tests of Lean and Aeneas try theirs.
fn without_mantis(bundle: &Path) {
    let manifest: Value =
        serde_json::from_str(&std::fs::read_to_string(bundle.join("manifest.json")).unwrap()).unwrap();
    let command: Vec<&str> = manifest["recheck"].as_array().unwrap().iter().map(|w| w.as_str().unwrap()).collect();
    let evidence = bundle.join("evidence");
    let run = || {
        let o = Command::new(command[0]).args(&command[1..]).current_dir(&evidence).output().unwrap();
        (o.status.code(), String::from_utf8(o.stdout).unwrap())
    };
    let (code, said) = run();
    assert!(code == Some(0) && said.contains(" 0 not answered with unsat"), "{said}");
    // It would notice.
    let question = std::fs::read_dir(evidence.join("smt")).unwrap().next().unwrap().unwrap().path();
    std::fs::write(&question, "(check-sat)\n").unwrap();
    let (code, said) = run();
    assert!(code == Some(1) && said.contains(": sat") && said.contains(" 1 not answered with unsat"), "{said}");
    std::fs::remove_file(&question).unwrap();
    assert_eq!(run().0, Some(1));
}

#[test]
fn evm() {
    all_of("evm");
}

#[test]
fn verus() {
    all_of("verus");
}

#[test]
fn aeneas() {
    all_of("aeneas");
}

#[test]
fn lean() {
    all_of("lean");
}

/// A project from an example, approved, whose agent is a shell script.
fn approved(d: &Path, example: &str, agent: &str) -> (PathBuf, PathBuf, String) {
    let (home, p) = (d.join("home"), d.join("p"));
    assert_eq!(mantis(d, &home, &["init", "p", "--example", example]).code, Some(0));
    let toml = std::fs::read_to_string(p.join("mantis.toml")).unwrap();
    std::fs::write(d.join("agent.sh"), agent).unwrap();
    let command = format!("[[agent]]\nname = \"script\"\ncommand = [\"/bin/sh\", {:?}]\n", d.join("agent.sh"));
    std::fs::write(p.join("mantis.toml"), toml + "\n" + &command).unwrap();
    let hash = mantis(&p, &home, &["spec", "hash"]).text.trim().to_string();
    assert_eq!(mantis(&p, &home, &["spec", "approve", "--hash", &hash]).code, Some(0));
    (home, p, hash)
}

/// An agent that is wrong first, reads what the checker says, and is right then: from the question to a bundle
/// that stands on its own.
#[test]
fn a_run_with_lean() {
    let Some(e) = ready("lean").into_iter().find(|e| e.name == "sum-list") else { return };
    let d = tempfile::tempdir().unwrap();
    for (name, folder) in [("good", "good"), ("wrong", "wrong-first-dropped")] {
        std::fs::write(d.path().join(name), &e.folders[folder]["Solution.lean"]).unwrap();
    }
    let agent = format!(
        "cd {:?}\nif grep -q 'rejected your last candidate'; then f=good; else f=wrong; fi\necho 'Here it is:'\necho \
         '=== file: Solution.lean'\ncat $f\necho '=== end'\n",
        d.path()
    );
    let (home, p, hash) = approved(d.path(), "lean/sum-list", &agent);
    let o = mantis(&p, &home, &["prove"]);
    assert_eq!(o.code, Some(0), "{}", o.text);
    let o = mantis(&p, &home, &["bundle", "-o", "b.mantis"]);
    assert_eq!(o.code, Some(0), "{}", o.text);
    let o = mantis(&p, &home, &["recheck", "--task-hash", &hash, "b.mantis"]);
    assert_eq!(o.code, Some(0), "{}", o.text);
    let o = mantis(&p, &home, &["report"]);
    assert!(o.code == Some(0) && o.text.contains("unsolved goals"), "{}", o.text);
    let o = mantis(&p, &home, &["lemmas", "list"]);
    assert!(o.code == Some(0) && o.text.contains("sum"), "{}", o.text);
}

/// The two tools that only a proof assistant can offer.
#[test]
fn goals_and_tactics_with_lean() {
    if ready("lean").is_empty() {
        return;
    }
    let d = tempfile::tempdir().unwrap();
    let (home, p, _) = approved(d.path(), "lean/select", "");
    let mut child = Command::new(env!("CARGO_BIN_EXE_mantis"))
        .arg("mcp")
        .current_dir(&p)
        .env("MANTIS_HOME", &home)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut out = BufReader::new(child.stdout.take().unwrap());
    let mut call = |name: &str, args: Value| -> Value {
        let ask =
            json!({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": name, "arguments": args}});
        writeln!(child.stdin.as_mut().unwrap(), "{ask}").unwrap();
        let mut l = String::new();
        out.read_line(&mut l).unwrap();
        let a: Value = serde_json::from_str(&l).unwrap();
        assert_ne!(a["result"]["isError"], json!(true), "{a}");
        a["result"]["structuredContent"].clone()
    };
    let files = json!({"Solution.lean": "import Spec\n\nnamespace Solution\n\ndef select (c a b : BitVec 32) : BitVec 32 :=\n  if c = 0 then b else a\n\ntheorem select_ok (c a b : BitVec 32) : select c a b = if c = 0 then b else a := by\n  sorry\n\nend Solution\n"});
    let v = call("verify_file", json!({"files": files}));
    assert_eq!(v["verdict"], "rejected");
    let g = call("get_goal_state", json!({"files": files, "line": 9})).to_string();
    assert!(g.contains("select c a b = if c = 0"), "{g}");
    let good = call("check_tactic", json!({"files": files, "hole": 1, "tactic": "rfl"}));
    let bad = call("check_tactic", json!({"files": files, "hole": 1, "tactic": "omega"}));
    println!("{g}\n{good}\n{bad}");
    assert_ne!(good, bad);
    let done = files["Solution.lean"].as_str().unwrap().replace("sorry", "rfl");
    assert_eq!(call("verify_file", json!({"files": {"Solution.lean": done}}))["verdict"], "proved");
    drop(child.stdin.take());
    assert!(child.wait().unwrap().success());
}
