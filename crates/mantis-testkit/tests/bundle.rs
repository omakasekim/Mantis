//! The bundle in the hands of somebody who believes nothing, and of somebody who forges it.

mod common;

use std::path::{Path, PathBuf};

use common::{MANTIS, Out, Project, SPEC, agent, copy, output};
use mantis_core::sha256;
use serde_json::Value;

const RIGHT: &str = "f = (x + y) % 256\nlemma (x + y) % 256 < 256\n";

fn made() -> (Project, PathBuf) {
    let p = Project::new("");
    p.candidate("candidate", RIGHT);
    let b = p.path("add.mantis");
    p.run(&["bundle", "--candidate", "candidate", "-o", b.to_str().unwrap()]).is(0).says("2 obligations proved");
    (p, b)
}

/// Somebody else, in another folder and without the project.
fn recheck(b: &Path, more: &[&str]) -> Out {
    let elsewhere = tempfile::tempdir().unwrap();
    let mut c = std::process::Command::new(MANTIS);
    c.arg("recheck").arg(b).args(more).current_dir(elsewhere.path());
    output(&mut c)
}

/// Changes a file and lets the manifest say that this is right.
fn forge(b: &Path, file: &str, text: &str, more: impl Fn(&mut Value)) {
    std::fs::write(b.join(file), text).unwrap();
    let path = b.join("manifest.json");
    let mut m: Value = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
    m["files"][file] = sha256(text.as_bytes()).into();
    more(&mut m);
    std::fs::write(&path, m.to_string()).unwrap();
}

#[test]
fn a_good_bundle_is_confirmed_for_whoever_knows_the_specification() {
    let (p, b) = made();
    let hash = p.hash();
    recheck(&b, &["--task-hash", &hash]).is(0).says("Confirmed");
    recheck(&b, &["--spec", p.path("p/spec").to_str().unwrap()]).is(0).says("Confirmed");
    // Who has not said what they expect is told to read, and gets no 0 that a script would take for a yes.
    recheck(&b, &[]).is(3).says("only you can tell").says(&hash);
    let j = recheck(&b, &["--json", "--task-hash", &hash]).is(0).json();
    assert_eq!((&j["proved"], &j["expected"]), (&true.into(), &true.into()));
}

#[test]
fn another_specification_is_not_the_expected_one() {
    let (p, b) = made();
    recheck(&b, &["--task-hash", &"0".repeat(64)]).is(1).says("not about the one you expect");
    std::fs::write(p.path("p/spec/spec.toy"), format!("{SPEC}ensures result != 7\n")).unwrap();
    let own = p.path("p/spec");
    let out = recheck(&b, &["--spec", own.to_str().unwrap()]).is(1).says("not yours; it differs in spec.toy");
    assert!(!out.out.contains("spec.toy, spec.toy"), "{}", out.out);
}

#[test]
fn forgeries_are_found() {
    let (p, good) = made();
    let hash = p.hash();
    type Change = fn(&Path);
    let forgeries: [(&str, Change); 9] = [
        ("is not the file the manifest names", |b| std::fs::write(b.join("candidate/f.toy"), "f = x").unwrap()),
        ("the checker rejects the candidate", |b| {
            let c = mantis_core::hash_files(&[("f.toy".to_string(), "f = x".to_string())].into());
            forge(b, "candidate/f.toy", "f = x", |m| m["candidate_hash"] = c.clone().into());
        }),
        ("names another candidate", |b| forge(b, "candidate/f.toy", "f = (y + x) % 256", |_| {})),
        ("what is forbidden", |b| forge(b, "candidate/f.toy", "f = 0\naxiom 1 == 0", |_| {})),
        ("not about the one you expect", |b| {
            forge(b, "spec/spec.toy", "param x 0 1\nparam y 0 1\nensures 1 == 1", |_| {});
        }),
        ("not about the one you expect", |b| {
            forge(b, "report.md", "x", |m| m["allowed_axioms"] = serde_json::json!(["anything"]));
        }),
        ("is not in the manifest", |b| std::fs::write(b.join("spec/more.toy"), "").unwrap()),
        ("report.html is missing", |b| std::fs::remove_file(b.join("report.html")).unwrap()),
        ("places without a proof", |b| forge(b, "report.md", "x", |m| m["unproved"] = serde_json::json!(["x"]))),
    ];
    for (i, (says, change)) in forgeries.iter().enumerate() {
        let b = p.path(&format!("forged-{i}"));
        copy(&good, &b);
        change(&b);
        let o = recheck(&b, &["--task-hash", &hash]).says(says).is(1);
        assert!(!o.out.contains("Confirmed"), "{i}: {}", o.out);
    }
}

#[test]
fn a_manifest_that_counts_otherwise_is_mentioned() {
    let (p, b) = made();
    forge(&b, "report.md", "x", |m| {
        m["assumptions"] = serde_json::json!([]);
        m["obligations"][0] = "it is fast".into();
    });
    let o = recheck(&b, &["--task-hash", &p.hash()]).is(0);
    let o = o.says("has assumptions that the bundle does not name").says("does not have: it is fast");
    // The result shows what was found, not what was claimed.
    assert!(o.out.contains("proved   ensures result") && !o.out.contains("proved   it is fast"));
}

#[test]
fn what_is_no_bundle_is_refused() {
    let (p, good) = made();
    let fresh = |n: &str| {
        let b = p.path(n);
        copy(&good, &b);
        b
    };
    let b = fresh("link");
    std::fs::remove_file(b.join("report.md")).unwrap();
    std::os::unix::fs::symlink("/etc/passwd", b.join("report.md")).unwrap();
    recheck(&b, &[]).is(2).says("links are not followed");
    let b = fresh("format");
    forge(&b, "report.md", "x", |m| m["mantis_bundle"] = 9.into());
    recheck(&b, &[]).is(2).says("format 9");
    let b = fresh("backend");
    forge(&b, "report.md", "x", |m| m["backend"] = "\u{1b}[32mtrust-me".into());
    let o = recheck(&b, &[]).is(2);
    assert!(!o.err.contains('\u{1b}'));
    let b = fresh("json");
    std::fs::write(b.join("manifest.json"), "[".repeat(100_000)).unwrap();
    recheck(&b, &[]).is(2).says("manifest.json");
    recheck(&p.path("nothing"), &[]).is(2);
}

#[test]
fn the_same_proof_gives_the_same_bytes() {
    let (p, a) = made();
    let b = p.path("again.mantis");
    p.run(&["bundle", "--candidate", "candidate", "-o", b.to_str().unwrap()]).is(0);
    let read = |b: &Path| std::fs::read_to_string(b.join("manifest.json")).unwrap();
    assert_eq!(read(&a), read(&b));
    p.run(&["bundle", "--candidate", "candidate", "-o", b.to_str().unwrap()]).is(2).says("--force");
    p.run(&["bundle", "--force", "--candidate", "candidate", "-o", b.to_str().unwrap()]).is(0);
    // What is no bundle is never replaced.
    p.run(&["bundle", "--force", "--candidate", "candidate", "-o", "spec"]).is(2).says("is no bundle");
}

#[test]
fn only_what_is_proved_is_packed() {
    let p = Project::new("");
    p.candidate("candidate", "f = x + y");
    p.run(&["bundle", "--candidate", "candidate"]).is(1).says("only what is proved");
    p.candidate("candidate", "f = 0\naxiom 1 == 0");
    p.run(&["bundle", "--candidate", "candidate"]).is(3).says("only what is proved");
    assert!(!p.path("p/add.mantis").exists());
}

#[test]
fn a_run_goes_into_the_bundle_with_its_transcript() {
    let p = Project::new(&agent(&["learn"], ""));
    p.run(&["prove"]).is(0);
    p.run(&["bundle"]).is(0);
    let b = p.path("p/add.mantis");
    assert!(b.join("transcript/events.jsonl").is_file());
    recheck(&b, &["--task-hash", &p.hash()]).is(0);
    let report = std::fs::read_to_string(b.join("report.html")).unwrap();
    assert!(report.contains("Attempts") && report.contains("is false for"));
    p.run(&["bundle", "--no-transcript", "-o", "short.mantis"]).is(0);
    assert!(!p.path("p/short.mantis/transcript").exists());
    // What somebody has changed in the transcript is not packed.
    let runs = std::fs::read_dir(p.path("p/.mantis/runs")).unwrap().next().unwrap().unwrap().path();
    for e in std::fs::read_dir(runs.join("blobs")).unwrap() {
        let e = e.unwrap().path();
        let t = std::fs::read_to_string(&e).unwrap();
        std::fs::write(&e, t.replace("% 256\\n", "% 255\\n")).unwrap();
    }
    p.run(&["bundle", "-o", "third.mantis"]).is(2).says("was changed");
}
