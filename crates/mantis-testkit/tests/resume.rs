//! A run that is killed at any moment goes on as if nothing had been.

mod common;

use std::process::Stdio;
use std::time::Duration;

use common::{AGENT, Project, agent, output, running};

/// Everything of a run that must not depend on whether it was interrupted.
fn outcome(p: &Project) -> (String, Vec<(u64, Vec<String>)>) {
    let r = p.report();
    let branches = r["run"]["branches"].as_array().unwrap().iter();
    let of = |b: &serde_json::Value| {
        let lines = b["history"].as_array().unwrap().iter().map(|h| h.as_str().unwrap().to_string()).collect();
        (b["attempts"].as_u64().unwrap(), lines)
    };
    (r["outcome"].as_str().unwrap().into(), branches.map(of).collect())
}

fn over(p: &Project) -> bool {
    let state = &p.run(&["runs", "--json"]).json()[0]["state"];
    state != "interrupted"
}

#[test]
fn killed_after_each_event() {
    let (hard, wrong) = (Some("f = (x + y) % 256\nneeds a lemma\n"), Some("f = x + y\n"));
    for (role, given, code) in [
        ("learn", None, 0),
        ("axiom", None, 3),
        ("blame", None, 3),
        ("repeat", None, 1),
        ("lemma", hard, 0),
        ("blame-code", hard, 3),
        ("crash", wrong, 3),
    ] {
        let new = || match given {
            Some(code) => Project::given(code, &agent(&[role], "")),
            None => Project::new(&agent(&[role], "")),
        };
        let whole = new();
        whole.run(&["prove"]).is(code);
        let expected = outcome(&whole);
        let mut n = 0;
        loop {
            n += 1;
            let p = new();
            let first = output(p.command(&["prove"]).env("MANTIS_TEST_CRASH_AFTER", n.to_string()));
            if first.code != -1 {
                first.is(code);
                break;
            }
            // Killed after its last event it is over, and to resume it would ask for more.
            if !over(&p) {
                p.run(&["prove", "--resume"]).is(code);
            }
            // The number of the same attempt, the same candidates, no attempt lost or given twice.
            assert_eq!(outcome(&p), expected, "{role}, killed after event {n}");
        }
        // A run in which nobody is asked has three events.
        assert!(n > if given == wrong { 3 } else { 4 }, "{role}: {n}");
    }
}

#[test]
fn killed_again_and_again() {
    let p = Project::new(&agent(&["garbage"], "branches = 2"));
    let mut args = vec!["prove"];
    let mut kills = 0;
    loop {
        let o = output(p.command(&args).env("MANTIS_TEST_CRASH_AFTER", "4"));
        args = vec!["prove", "--resume"];
        if o.code != -1 {
            o.is(1);
            break;
        }
        kills += 1;
        if over(&p) {
            break;
        }
        assert!(kills < 200);
    }
    assert!(kills > 10, "{kills}");
    assert!(outcome(&p).1.iter().all(|b| b.0 == 12));
}

#[test]
fn killed_at_odd_times() {
    for ms in [5, 20, 45, 80, 130, 210] {
        let p = Project::new(&agent(&["learn"], "branches = 2"));
        let mut c = p.command(&["prove"]).stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
        std::thread::sleep(Duration::from_millis(ms));
        c.kill().unwrap();
        c.wait().unwrap();
        let begun = p.run(&["runs", "--json"]).json().as_array().unwrap().len();
        let args: &[&str] = if begun == 0 { &["prove"] } else { &["prove", "--resume"] };
        p.run(args).is(0);
        assert_eq!(outcome(&p).0, "proved", "killed after {ms} ms");
    }
}

#[test]
fn an_agent_left_behind_is_ended_and_an_interrupted_run_goes_on() {
    let p = Project::new("");
    let own = p.path("left-agent");
    std::fs::copy(AGENT, &own).unwrap();
    let own = own.to_str().unwrap();
    p.config(&agent(&["stall"], "").replace(AGENT, own));
    let mut c = p.command(&["prove"]).stdout(Stdio::null()).stderr(Stdio::piped()).spawn().unwrap();
    while running(own) == 0 {
        std::thread::sleep(Duration::from_millis(20));
    }
    c.kill().unwrap();
    c.wait().unwrap();
    // Nobody waits for its answer any more.
    for _ in 0..100 {
        if running(own) == 0 {
            break;
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    assert_eq!(running(own), 0);
    p.run(&["prove"]).is(2).says("is not finished");

    // Another one, that is asked to stop, and ends its agent itself.
    let mut c = p.command(&["prove", "--resume"]).stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
    std::thread::sleep(Duration::from_millis(800));
    // One agent, not two; seen twice if a guard has started it.
    assert!(running(own) <= 2, "{}", running(own));
    let runs = p.run(&["runs"]).is(0);
    assert!(runs.out.contains("working"), "{}", runs.out);
    p.run(&["prove", "--resume"]).is(2).says("another Mantis");
    let kill = std::process::Command::new("kill").args(["-INT", &c.id().to_string()]).status().unwrap();
    assert!(kill.success());
    assert_eq!(c.wait().unwrap().code(), Some(130));
    assert_eq!(running(own), 0);
    p.run(&["runs"]).is(0).says("interrupted");
}

#[test]
fn a_damaged_transcript_is_refused() {
    let p = Project::new(&agent(&["garbage"], ""));
    p.run(&["prove"]).is(1);
    let run = std::fs::read_dir(p.path("p/.mantis/runs")).unwrap().next().unwrap().unwrap().path();
    let events = run.join("events.jsonl");
    let text = std::fs::read_to_string(&events).unwrap();
    std::fs::write(&events, text.replacen("could", "can", 1).replacen("\"attempt\":2", "\"attempt\":1", 1)).unwrap();
    p.run(&["prove", "--resume"]).is(2).says("it was changed");
    p.run(&["runs"]).is(0).says("damaged");
}

#[test]
fn another_specification_needs_another_run() {
    let p = Project::new(&agent(&["give-up"], ""));
    p.run(&["prove"]).is(1);
    let spec = p.path("p/spec/spec.toy");
    std::fs::write(&spec, std::fs::read_to_string(&spec).unwrap() + "ensures result >= 0\n").unwrap();
    p.approve();
    p.run(&["prove", "--resume"]).is(2).says("for another task");
}
