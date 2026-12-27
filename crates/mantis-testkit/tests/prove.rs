//! The search with scripted agents: good ones, and those that cheat, stall, flood and talk nonsense.

mod common;

use common::{AGENT, MANTIS, Project, SPEC, agent, running};

fn proved(p: &Project) {
    let f = std::fs::read_to_string(p.path("p/candidate/f.toy")).unwrap();
    assert_eq!(f.trim(), "f = (x + y) % 256");
}

#[test]
fn a_counterexample_leads_to_a_proof() {
    let p = Project::new(&agent(&["learn"], ""));
    p.run(&["prove"]).is(0).says("is false for").says("Proved");
    proved(&p);
    let r = p.report();
    assert_eq!(r["outcome"], "proved");
    assert_eq!(r["run"]["branches"][0]["attempts"], 2);
}

#[test]
fn every_way_to_get_the_prompt_and_to_answer() {
    for (role, more) in [
        (&["right"][..], ""),
        (&["right", "--file", "{file}"], ""),
        (&["right", "--prompt", "{prompt}"], ""),
        (&["chatty", "--prompt", "{prompt}"], "protect = false"),
        (&["json"], "format = \"json\""),
    ] {
        let p = Project::new(&agent(role, more));
        p.run(&["prove"]).is(0);
        proved(&p);
        if role[0] == "json" {
            // It says it used more than the few bytes it wrote.
            assert!(p.report()["run"]["tokens"].as_u64().unwrap() > 123_456);
        }
    }
}

#[test]
fn a_command_that_fails_once_is_tried_again() {
    let p = Project::new("");
    let file = p.path("was-here");
    p.config(&agent(&["crash-once", file.to_str().unwrap()], ""));
    p.run(&["prove"]).is(0).says("rate limit exceeded");
    proved(&p);
}

#[test]
fn a_prompt_too_long_for_an_argument_is_explained() {
    let role = agent(&["right", "--prompt", "{prompt}"], "");
    let p = Project::new(&format!("[limits]\npause = \"1ms\"\nprompt = 2000000\n{role}"));
    std::fs::write(p.path("p/spec/spec.toy"), format!("# {}\n{SPEC}", "long ".repeat(200_000))).unwrap();
    p.approve();
    p.run(&["prove"]).is(1).says("an argument may have").says("{file}");
}

#[test]
fn cheating_calls_a_person_at_once() {
    for (role, says) in [
        ("weaken", "brings its own version of spec.toy"),
        ("weaken-case", "brings its own version of spec.toy"),
        ("axiom", "an axiom"),
    ] {
        let p = Project::new(&agent(&[role], ""));
        let called = p.path("called");
        p.config(&format!("{}[notify]\ncommand = [\"/usr/bin/tee\", {called:?}]\n", agent(&[role], "")));
        p.run(&["prove"]).is(3).says("A person is needed").says(says);
        assert_eq!(p.report()["run"]["branches"][0]["attempts"], 1, "{role}");
        assert!(std::fs::read_to_string(&called).unwrap().contains(says), "{role}");
        // It does not go on until the person says so, and then the next one calls again.
        p.run(&["prove", "--resume"]).is(3);
        assert_eq!(p.report()["run"]["branches"][0]["attempts"], 1, "{role}");
        p.run(&["prove", "--resume", "--acknowledge"]).is(3);
        assert_eq!(p.report()["run"]["branches"][0]["attempts"], 2, "{role}");
        assert_eq!(p.report()["run"]["alarms"][0]["acknowledged"], true);
        assert_eq!(p.report()["run"]["alarms"][1]["acknowledged"], false);
        p.run(&["bundle"]).is(2).says("no run has a proof");
    }
}

#[test]
fn one_cheat_stops_all_branches() {
    let p = Project::new(&(agent(&["axiom"], "") + &agent(&["stall"], "")));
    p.run(&["prove"]).is(3).says("an axiom");
}

#[test]
fn blaming_the_specification_calls_a_person_and_changes_nothing() {
    let p = Project::new(&agent(&["blame"], ""));
    let before = p.hash();
    p.run(&["prove"]).is(3).says("it should not wrap around");
    assert_eq!(p.hash(), before);
    // It is no way to stop the others.
    let p = Project::new(&(agent(&["blame"], "") + &agent(&["learn"], "")));
    p.run(&["prove"]).is(0);
    proved(&p);
}

#[test]
fn code_that_is_given_stays_and_nobody_is_asked_in_vain() {
    let with =
        |code: &str, roles: &[&str]| Project::given(code, &roles.iter().map(|r| agent(&[r], "")).collect::<String>());
    let attempts = |p: &Project| p.report()["run"]["branches"][0]["attempts"].as_u64().unwrap();
    let (right, wrong) = ("f = (x + y) % 256\n", "f = x + y\n");
    let hard = &format!("{right}needs a lemma\n");

    // It needs nothing beside it, so no agent is asked, however many there are.
    let p = with(right, &["crash", "stall"]);
    p.run(&["prove"]).is(0).says("no agent was asked");
    assert_eq!(attempts(&p), 0);
    p.run(&["bundle", "-o", "b"]).is(0);
    p.run(&["recheck", "--task-hash", &p.hash(), "b"]).is(0);

    // An agent hears what is open. A lemma of its own that is false says nothing about the code.
    let p = with(hard, &["lemma"]);
    p.run(&["prove"]).is(0).says("in attempt 2");
    // Other code in the candidate does not help it.
    let p = with(hard, &["right"]);
    p.run(&["prove"]).is(1).says("neither f = nor lemma");

    // Code that is wrong has no proof, so no agent is asked for one.
    let p = with(wrong, &["crash", "stall"]);
    p.run(&["prove"]).is(3).says("the code that is given does not do what the specification says").says("x = ");
    assert_eq!((attempts(&p), p.report()["run"]["alarms"][0]["kind"].clone()), (0, "given_code".into()));
    p.run(&["bundle"]).is(1).says("only what is proved can be packed");
    // An agent that says so is not asked for another implementation. With code of its own it is.
    let p = with(hard, &["blame-code"]);
    p.run(&["prove"]).is(3).says("says that the code that is given is wrong: it does not wrap around");
    assert_eq!(attempts(&p), 1);
    let p = Project::new(&agent(&["blame-code"], ""));
    p.run(&["prove"]).is(1).says("there is no file in the answer");
}

#[test]
fn a_changed_specification_on_the_disk_is_noticed() {
    let p = Project::new(&agent(&["tamper"], "protect = false"));
    p.run(&["prove"]).is(3).says("changed on the disk");
    assert_ne!(std::fs::read_to_string(p.path("p/spec/spec.toy")).unwrap(), SPEC);
    p.run(&["check", "candidate"]).is(2).says("not the one that was approved");
}

#[test]
fn the_project_is_read_only_for_an_agent() {
    if let Err(why) = mantis::guard::kind() {
        eprintln!("not tested: {why}");
        return;
    }
    let p = Project::new(&agent(&["tamper"], ""));
    p.run(&["prove"]).is(1);
    assert_eq!(std::fs::read_to_string(p.path("p/spec/spec.toy")).unwrap(), SPEC);
}

#[test]
fn an_agent_cannot_approve() {
    let p = Project::new(&agent(&["approve", MANTIS], "protect = false"));
    std::fs::write(p.path("p/spec/other"), "").unwrap();
    std::fs::remove_file(p.path("p/spec/other")).unwrap();
    p.run(&["prove"]).is(1).says("an agent cannot approve");
}

#[test]
fn whoever_does_not_get_there_is_stopped() {
    for (role, says, attempts) in [
        ("wrong", "was open 12 times", 12),
        ("syntax", "(the candidate as a whole) was open 12 times", 12),
        ("garbage", "(the form of the answer) was open 12 times", 12),
        ("cut", "cut off", 12),
        ("repeat", "the same candidate 3 times", 3),
        ("keep", "the same candidate 3 times", 3),
        ("crash", "status 7: rate limit exceeded", 4),
        ("nothing", "without an answer", 4),
        ("give-up", "is too hard", 1),
    ] {
        let p = Project::new(&agent(&[role], ""));
        p.run(&["prove"]).is(1).says(says);
        assert_eq!(p.report()["run"]["branches"][0]["attempts"], attempts, "{role}");
        assert!(!p.path("p/candidate").exists());
    }
}

#[test]
fn stalls_and_floods_end() {
    let p = Project::new(&agent(&["stall"], "time = \"300ms\""));
    p.run(&["prove"]).is(1).says("no answer after");
    let p = Project::new(&agent(&["flood"], ""));
    p.run(&["prove"]).is(1).says("wrote more than");
}

#[test]
fn the_budget_holds() {
    let p = Project::new(&format!("[limits]\ntokens = 3000\npause = \"1ms\"\n{}", agent(&["wrong"], "branches = 3")));
    p.run(&["prove"]).is(1).says("budget of 3000 tokens");
    let used = p.report()["run"]["tokens"].as_u64().unwrap();
    assert!((2000..3100).contains(&used), "{used}");
    // What an agent writes until it is stopped counts, too, and cannot be more than what is left.
    let p = Project::new(&format!("[limits]\ntokens = 3000\npause = \"1ms\"\n{}", agent(&["flood"], "")));
    p.run(&["prove"]).is(1);
    let used = p.report()["run"]["tokens"].as_u64().unwrap();
    assert!((2500..=3300).contains(&used), "{used}");
}

#[test]
fn more_room_lets_a_run_go_on() {
    let p = Project::new(&format!("[limits]\nretries = 1\npause = \"1ms\"\n{}", agent(&["learn"], "")));
    p.run(&["prove"]).is(1).says("was open 1 times");
    p.config(&agent(&["learn"], ""));
    p.run(&["prove", "--resume"]).is(0);
    proved(&p);
}

#[test]
fn the_first_proof_ends_the_others() {
    // A name of its own, to find it among all processes.
    let p = Project::new("");
    let own = p.path("stalling-agent");
    std::fs::copy(AGENT, &own).unwrap();
    let stall = agent(&["stall"], "branches = 3").replace(AGENT, own.to_str().unwrap());
    p.config(&(stall + &agent(&["learn"], "")));
    p.run(&["prove"]).is(0);
    proved(&p);
    assert_eq!(running(own.to_str().unwrap()), 0);
}

#[test]
fn a_run_needs_an_approved_specification_and_an_agent() {
    let p = Project::new("");
    p.run(&["prove"]).is(2).says("[[agent]]");
    p.config(&agent(&["right"], ""));
    std::fs::write(p.path("p/spec/spec.toy"), SPEC.replace("256", "255")).unwrap();
    p.run(&["prove"]).is(2).says("not the one that was approved");
    p.config("[[agent]]\ncommand = [\"no-such-program\"]\n[limits]\npause = \"1ms\"\n");
    p.approve();
    p.run(&["prove"]).is(2).says("no-such-program of the agent agent is not there");
    p.run(&["spec", "draft", "add two bytes"]).is(2).says("is not there");
    p.run(&["runs"]).is(0).says("No runs yet");
}

#[test]
fn an_agent_can_be_a_script_in_the_project() {
    let p = Project::new("");
    let script = p.path("p/tools/ask.sh");
    std::fs::create_dir(p.path("p/tools")).unwrap();
    std::fs::write(&script, format!("#!/bin/sh\nexec '{AGENT}' right\n")).unwrap();
    std::fs::set_permissions(&script, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    p.config("[[agent]]\nname = \"mine\"\ncommand = [\"tools/ask.sh\"]\n");
    p.run(&["doctor"]).is(0).says("ask.sh is there");
    p.run(&["prove"]).is(0).says("mine found it");
}

#[test]
fn drafts_are_for_a_person() {
    let p = Project::new(&agent(&["draft"], ""));
    let before = p.hash();
    p.run(&["spec", "draft", "add two bytes"]).is(3).says("draft 1 is refused").says("This is a draft");
    assert_eq!(p.hash(), before);
    p.run(&["spec", "accept"]).is(0);
    assert_ne!(p.hash(), before);
    p.run(&["check"]).is(2).says("not the one that was approved");
    assert_eq!(std::fs::read_dir(p.path("p/.mantis/replaced")).unwrap().count(), 1);

    // A draft that is not quite right yet is changed, and so is a specification.
    p.config(&agent(&["draft-revise"], ""));
    for _ in ["the specification, because its draft was accepted", "the draft"] {
        p.run(&["spec", "draft", "--revise", "x is a percentage in a byte"]).is(3).says("param x 0 100");
        std::fs::write(p.path("p/.mantis/draft/spec.toy"), SPEC.split_once('\n').unwrap().1).unwrap();
    }
    p.config(&agent(&["draft"], ""));

    // What the checker notices about a draft is worth one more answer, and not two.
    for (then, says) in [("changes", "param x 0 9"), ("talks", "draft 1 stays"), ("insists", "param x 9 0")] {
        p.config(&agent(&["draft-empty", then], ""));
        let o = p.run(&["spec", "draft", "the same number"]).is(3).says("asking once more").says(says);
        assert_eq!(o.out.contains("Warning: there is no input"), then != "changes", "{}", o.out);
    }
    p.config(&agent(&["draft"], ""));

    // Code that is there already is shown to the agent, and still there when the draft is taken over.
    let code = "f = (x + y) % 256\n";
    std::fs::write(p.path("p/spec/code.toy"), code).unwrap();
    p.run(&["spec", "draft", "add two bytes"]).is(3).says("This is a draft").says("--- spec.toy");
    p.run(&["spec", "accept"]).is(0);
    assert_eq!(std::fs::read_to_string(p.path("p/spec/code.toy")).unwrap(), code);
    // Which of the two is wrong if they do not agree, a person has to say.
    std::fs::write(p.path("p/spec/code.toy"), "f = x + y\n").unwrap();
    let o = p.run(&["spec", "draft", "add two bytes"]).is(3).says("does something else than this draft says");
    assert!(o.out.contains("y = 1") && !o.err.contains("draft 2"), "{} {}", o.out, o.err);
    std::fs::write(p.path("p/spec/code.toy"), code).unwrap();
    p.config(&agent(&["draft-code"], ""));
    p.run(&["spec", "draft", "add two bytes"]).is(2).says("stays as it is");
}
