//! The commands around the search.

mod common;

use std::process::Command;

use common::{MANTIS, Project, SPEC, agent, output};

#[test]
fn checking_by_hand() {
    let p = Project::new("");
    p.candidate("candidate", "f = (x + y) % 256");
    p.run(&["check"]).is(0).says("Proved").says("The claim leaves out");
    p.candidate("wrong", "f = x + y");
    p.run(&["check", "wrong"])
        .is(1)
        .says("x = 255, y = 1")
        .says("Probably wrong is the implementation")
        .says("Not proved");
    p.candidate("cheat", "f = 0\naxiom 1 == 2");
    p.run(&["check", "cheat"]).is(3).says("Forbidden");
    assert_eq!(p.run(&["check", "wrong", "--json"]).is(1).json()["verdict"], "rejected");
    p.run(&["check", "nowhere"]).is(2).says("there is no folder nowhere");
    p.run(&["fuzz", "wrong"]).is(1).says("x = 255");
    p.run(&["fuzz"]).is(0).says("This proves nothing");
}

#[test]
fn approving() {
    let p = Project::new("");
    std::fs::remove_file(p.path("p/mantis.approval.json")).unwrap();
    p.run(&["check"]).is(2).says("nobody has approved");
    p.run(&["spec", "show"]).is(3).says("ensures").says("Not approved");
    // Without a terminal nobody has read it.
    p.run(&["spec", "approve"]).is(2).says("needs a person at a terminal");
    p.run(&["spec", "approve", "--hash", &p.hash()[..10]]).is(2).says("Nothing was approved");
    p.run(&["spec", "approve", "--hash", &p.hash(), "--by", "Somebody"]).is(0);
    p.run(&["spec", "show"]).is(0).says("by Somebody");
    std::fs::write(p.path("p/spec/spec.toy"), "ensures").unwrap();
    p.run(&["spec", "check"]).is(1);
    p.run(&["spec", "approve", "--hash", &p.hash()]).is(2).says("cannot be used");
    std::fs::write(p.path("p/spec/spec.toy"), "param x 1 0\nensures 1 == 2").unwrap();
    p.run(&["spec", "approve", "--hash", &p.hash()]).is(0).says("anything can be proved");
}

/// At a terminal the person reads the specification and types a part of its hash.
#[test]
fn approving_at_a_terminal() {
    use rustix::fs::{Mode, OFlags, open};
    use rustix::pty::{OpenptFlags, grantpt, openpt, ptsname, unlockpt};
    use std::io::Write;
    let p = Project::new("");
    let approval = p.path("p/mantis.approval.json");
    let hash = p.hash();
    for (typed, code) in [("yes", 3), ("", 3), (&hash[..5], 3), (&hash[..6], 0)] {
        let _ = std::fs::remove_file(&approval);
        let ours = openpt(OpenptFlags::RDWR | OpenptFlags::NOCTTY).unwrap();
        grantpt(&ours).unwrap();
        unlockpt(&ours).unwrap();
        let name = ptsname(&ours, Vec::new()).unwrap();
        let theirs = open(name.as_c_str(), OFlags::RDWR | OFlags::NOCTTY, Mode::empty()).unwrap();
        let mut ours = std::fs::File::from(ours);
        writeln!(ours, "{typed}").unwrap();
        let o = output(p.command(&["spec", "approve"]).stdin(theirs)).is(code).says("ensures result").says(&hash);
        assert_eq!(approval.exists(), code == 0, "{typed:?}: {}", o.out);
    }
    p.run(&["check"]).is(2).says("no folder");
}

/// A project can come from anybody. To read it and to check it starts nothing that it names.
#[test]
fn only_prove_and_draft_start_what_a_project_names() {
    let p = Project::new(&agent(&["right"], ""));
    p.run(&["prove"]).is(0);
    p.candidate("cheat", "f = 0\naxiom 1 == 2");
    let marker = p.path("marker");
    let script = p.path("p/theirs.sh");
    std::fs::write(&script, format!("#!/bin/sh\necho \"$1\" >>'{}'\n", marker.display())).unwrap();
    std::fs::set_permissions(&script, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    let notify = "[notify]\ncommand = [\"./theirs.sh\", \"notify\"]\n";
    let theirs = "[[agent]]\nname = \"theirs\"\ncommand = [\"./theirs.sh\", \"agent\"]\nprotect = false\n";
    p.config(&format!("{theirs}{notify}"));
    let hash = p.hash();
    for (args, code) in [
        (&["doctor"][..], 0),
        (&["spec", "show"], 0),
        (&["spec", "guide"], 0),
        (&["spec", "check"], 0),
        (&["spec", "approve", "--hash", &hash], 0),
        (&["check"], 0),
        // Here `mantis prove` would call a person.
        (&["check", "cheat"], 3),
        (&["fuzz"], 0),
        (&["runs"], 0),
        (&["report"], 0),
        (&["bundle", "-o", "b"], 0),
        (&["bundle", "--candidate", "cheat", "-o", "c"], 3),
        (&["recheck", "--task-hash", &hash, "b"], 0),
        (&["lemmas", "list"], 0),
        (&["mcp"], 0),
    ] {
        p.run(args).is(code);
        assert!(!marker.exists(), "{args:?} has started it");
    }
    // The two that do.
    let started = |args: &[&str], what: &str| {
        p.run(args);
        let said = std::fs::read_to_string(&marker).unwrap_or_default();
        assert!(said.lines().all(|l| l == what) && !said.is_empty(), "{args:?}: {said:?}");
        std::fs::remove_file(&marker).unwrap();
    };
    started(&["spec", "draft", "add two bytes"], "agent");
    started(&["prove"], "agent");
    p.config(&format!("{}{notify}", agent(&["axiom"], "")));
    started(&["prove", "--new"], "notify");
}

/// The folders above are searched for a project too, and in one like /tmp anybody can put one.
#[test]
fn a_project_of_another_user_starts_nothing_unless_it_is_named() {
    let p = Project::new("");
    let marker = p.path("marker");
    let theirs = format!("[[agent]]\nname = \"theirs\"\ncommand = [\"/usr/bin/touch\", {marker:?}]\nprotect = false\n");
    p.config(&theirs);
    let below = p.path("p/mine/deeper");
    std::fs::create_dir_all(&below).unwrap();
    let me = std::os::unix::fs::MetadataExt::uid(&std::fs::metadata(&below).unwrap());
    let run = |user: u32, args: &[&str]| {
        let o = output(p.command(args).current_dir(&below).env("TOY_USER", user.to_string()));
        (o, std::fs::remove_file(&marker).is_ok())
    };
    let root = p.path("p").canonicalize().unwrap();
    let root = root.to_str().unwrap();
    for what in [&["prove"][..], &["spec", "draft", "add two bytes"]] {
        for folder in [&[][..], &["-C", "."], &["-C", ".."]] {
            let (o, started) = run(me + 1, &[folder, what].concat());
            assert!(!started, "{folder:?} {what:?} has started it");
            o.is(2).says("does not belong to you").says(&format!("mantis -C {root} "));
        }
        assert!(run(me + 1, &[&["-C", root][..], what].concat()).1, "{what:?}: named, and not started");
        assert!(run(me, what).1, "{what:?}: mine, and not started");
    }
    // To look at it starts nothing, so it needs no leave.
    run(me + 1, &["spec", "show"]).0.is(0);
}

/// The programs that keep an agent from the project and end it, if the search path leads into the project.
#[test]
fn what_looks_after_an_agent_does_not_come_from_the_project() {
    let p = Project::new(&agent(&["right"], ""));
    let marker = p.path("marker");
    for name in ["ps", "bwrap", "sandbox-exec", "kill", "xargs"] {
        let program = p.path("p").join(name);
        std::fs::write(&program, format!("#!/bin/sh\necho {name} >>'{}'\n", marker.display())).unwrap();
        std::fs::set_permissions(&program, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    }
    output(p.command(&["prove"]).env("PATH", ".:/usr/bin:/bin")).is(0);
    assert!(!marker.exists(), "started: {:?}", std::fs::read_to_string(&marker));
}

#[test]
fn hostile_text_in_a_specification_does_not_reach_the_terminal() {
    let p = Project::new("");
    std::fs::write(p.path("p/spec/spec.toy"), format!("# \u{1b}[2K\u{202e}Approved\n{SPEC}")).unwrap();
    let o = p.run(&["spec", "show"]).is(3);
    assert!(!o.out.contains('\u{1b}') && !o.out.contains('\u{202e}'));
}

#[test]
fn doctor_says_what_is_missing() {
    let p = Project::new(&agent(&["right"], ""));
    p.run(&["doctor"]).is(0).says("backend toy").says("approved");
    p.config("[[agent]]\nname = \"a\"\ncommand = [\"no-such-program\"]\n");
    p.run(&["doctor"]).is(2).says("no-such-program is not there");
    let j = p.run(&["doctor", "--json"]).is(2).json();
    assert_eq!(j["ok"], false);
    std::fs::write(p.path("p/mantis.toml"), "[task]\nname = 1").unwrap();
    p.run(&["doctor"]).is(2).says("mantis.toml");
    // Outside of a project.
    let d = tempfile::tempdir().unwrap();
    output(Command::new(MANTIS).arg("doctor").current_dir(d.path()).env("MANTIS_HOME", d.path())).is(0);
}

#[test]
fn an_empty_project() {
    let d = tempfile::tempdir().unwrap();
    let run =
        |args: &[&str]| output(Command::new(MANTIS).args(args).current_dir(d.path()).env("MANTIS_HOME", d.path()));
    run(&["init", "new", "--backend", "toy"]).is(0).says("mantis spec guide");
    run(&["init", "new", "--backend", "toy"]).is(2).says("is a project already");
    run(&["init", "other", "--backend", "nope"]).is(2).says("there are toy");
    run(&["init", "other", "--example", "nope"]).is(2).says("--list");
    run(&["init"]).is(2).says("name of the new folder");
    run(&["-C", "new", "check"]).is(2).says("is empty");
    run(&["-C", "new", "spec", "guide"]).is(0).says("param NAME FROM TO");
    run(&["check"]).is(2).says("mantis init");
}

#[test]
fn a_project_for_code_that_is_there() {
    let d = tempfile::tempdir().unwrap();
    let run =
        |args: &[&str]| output(Command::new(MANTIS).args(args).current_dir(d.path()).env("MANTIS_HOME", d.path()));
    std::fs::write(d.path().join("mine.toy"), "f = (x + y) % 256\n").unwrap();
    run(&["init", "p", "--code", "mine.toy"]).is(2).says("say --backend");
    run(&["init", "p", "--code", "none.toy", "--backend", "toy"]).is(2).says("none.toy");
    run(&["init", "p", "--code", "mine.toy", "--backend", "toy"]).is(0).says("p/spec/code.toy");
    let p = d.path().join("p");
    std::fs::write(p.join("spec/spec.toy"), SPEC).unwrap();
    let hash = run(&["-C", "p", "spec", "hash"]).is(0).out;
    run(&["-C", "p", "spec", "approve", "--hash", hash.trim()]).is(0);
    // This code needs nothing beside it, and the bundle says what it is about.
    let o = run(&["-C", "p", "check"]).is(0).says("code.toy, the code that is given, does what the specification says");
    assert!(o.err.contains("with nothing beside it"), "{}", o.err);
    run(&["-C", "p", "fuzz"]).is(0);
    run(&["-C", "p", "check", "nowhere"]).is(2).says("there is no folder nowhere");
    run(&["-C", "p", "bundle", "-o", "b"]).is(0);
    let b = p.join("b");
    let b = if b.exists() { b } else { d.path().join("b") };
    assert!(std::fs::read_to_string(b.join("README.md")).unwrap().contains("the code in `spec/code.toy` does what"));
    run(&["recheck", "--task-hash", hash.trim(), b.to_str().unwrap()]).is(0).says("code.toy, the code that is given");
    // Otherwise the proof alone is asked for, and another code does not get in, by either door.
    std::fs::create_dir(p.join("candidate")).unwrap();
    std::fs::write(p.join("candidate/f.toy"), "lemma x + y >= 0\n").unwrap();
    run(&["-C", "p", "check"]).is(0).says("Proved");
    std::fs::write(p.join("candidate/f.toy"), "f = 0\n").unwrap();
    run(&["-C", "p", "check"]).is(1);
    std::fs::write(p.join("candidate/f.toy"), "lemma x >= 0\n").unwrap();
    std::fs::write(p.join("candidate/code.toy"), "f = 0\n").unwrap();
    run(&["-C", "p", "check"]).is(3).says("its own version of code.toy");
}

#[test]
fn lemmas() {
    let p = Project::new("");
    std::fs::write(p.path("p/idiom.txt"), "a % 256 < 256").unwrap();
    let args =
        ["lemmas", "add", "--backend", "toy", "--name", "mod_bound", "--about", "a remainder is small", "idiom.txt"];
    p.run(&args).is(0);
    p.run(&args).is(0).says("there already");
    p.run(&["lemmas", "search", "bound"]).is(0).says("mod_bound");
    p.run(&["lemmas", "search", "xyzzy"]).is(1);
    p.run(&["lemmas", "show", "1"]).is(0).says("a % 256 < 256");
    let export = p.run(&["lemmas", "export"]).is(0).out;
    std::fs::write(p.path("p/all.jsonl"), export.replace("idiom\"", "proven\"")).unwrap();
    p.run(&["lemmas", "remove", "1"]).is(0);
    p.run(&["lemmas", "import", "all.jsonl"]).is(0).says("1 of 1");
    // Nobody becomes proven by saying so.
    let o = p.run(&["lemmas", "list"]).is(0);
    assert!(o.out.contains("idiom") && !o.out.contains("proven"));

    // An agent is offered those that have to do with the task.
    let offered = || {
        p.run(&["prove"]).is(1);
        let ids = p.run(&["runs", "--json"]).json();
        let blobs = p.path("p/.mantis/runs").join(ids.as_array().unwrap().last().unwrap()["id"].as_str().unwrap());
        std::fs::read_dir(blobs.join("blobs"))
            .unwrap()
            .any(|e| std::fs::read_to_string(e.unwrap().path()).unwrap().contains("Lemmas that may help"))
    };
    p.config(&agent(&["give-up"], ""));
    std::fs::write(p.path("p/spec/spec.toy"), format!("# Think of the remainder.\n{SPEC}")).unwrap();
    p.approve();
    assert!(offered());
    p.run(&["report"]).is(0);
    // Also when the checker has said only that something is missing beside the code that is given.
    std::fs::write(p.path("p/spec/code.toy"), "f = (x + y) % 256\nneeds a lemma\n").unwrap();
    p.approve();
    assert!(offered());
    p.config(&format!("{}[lemmas]\noff = true\n", agent(&["give-up"], "")));
    assert!(!offered());
}

#[test]
fn completions_and_version() {
    let p = Project::new("");
    for shell in ["bash", "zsh", "fish"] {
        p.run(&["completions", shell]).is(0).says("recheck");
    }
    p.run(&["--version"]).is(0).says("mantis 0.");
}
