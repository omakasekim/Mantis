//! What lies in the folder where Mantis is started is no checker, also if the search path or a variable leads there.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, MutexGuard, PoisonError};

use mantis::bundle::{MANIFEST, Manifest};
use mantis::project::{APPROVAL, Approval, Project};
use mantis::util::{Files, read_tree};
use mantis_core::{hash_files, sha256};

/// A project full of programs with the names of checkers, which write down that they were started. All that a relative
/// path can lead to is there.
struct Trap {
    folder: tempfile::TempDir,
    project: PathBuf,
    marker: PathBuf,
    /// Linux does not start a program that somebody still writes, and a process that another test has just started can
    /// hold the file open for a moment. So there is one trap at a time.
    _alone: MutexGuard<'static, ()>,
}

static ALONE: Mutex<()> = Mutex::new(());

/// What they say, because in the sandbox they cannot write anything down.
const WORDS: &str = "a checker of the project";

impl Trap {
    fn new(example: &str) -> Trap {
        let _alone = ALONE.lock().unwrap_or_else(PoisonError::into_inner);
        let folder = tempfile::tempdir().unwrap();
        // On macOS there is a link in it, and Mantis names the folder behind that.
        let root = folder.path().canonicalize().unwrap();
        let trap = Trap { project: root.join("project"), marker: root.join("marker"), folder, _alone };
        let o = trap.mantis(&root, &["init", "project", "--example", example]).output().unwrap();
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));

        let text = format!("#!/bin/sh\necho $0 >>'{}'\necho '{WORDS}'\necho '{WORDS}' >&2\n", trap.marker.display());
        let release = "toolchains/leanprover--lean4---v4.99.0/bin/lean";
        for name in ["z3", "verus", "rust_verify", "elan", "lean", "bin/lean", release, "nanoda_bin", "con-ron"]
            .into_iter()
            .chain(["charon", "aeneas", "rustc", "ps", "bwrap", "sandbox-exec", "kill", "xargs", "true", "env"])
            .chain([&*format!(".elan/{release}")])
        {
            trap.program(name, &text);
        }
        // What else a release of Verus and its Rust are known by.
        trap.file("version.json", r#"{"verus": {"version": "9", "toolchain": "1.99.0"}}"#);
        let driver = "toolchains/1.99.0/lib/librustc_driver-0.so";
        for name in ["vstd.vir", "libvstd.rlib", "lib/librustc_driver-0.so", driver, &format!(".rustup/{driver}")] {
            trap.file(name, "");
        }
        // And one of Aeneas.
        for name in ["charon-driver", "rust-toolchain", "backends/lean/.lake/build/lib/lean/Aeneas.olean"] {
            trap.file(name, "");
        }
        trap.file("backends/lean/lean-toolchain", "leanprover/lean4:v4.99.0");

        // Both written by hand: Mantis itself would ask a checker first.
        let pinned = Project::open(&trap.project).unwrap().read_task().unwrap();
        let (hash, candidate) = (pinned.hash(), read_tree(&trap.project.join("candidate"), false).unwrap());
        let a = Approval { hash: hash.clone(), at: "2026-01-01T00:00:00Z".into(), by: None, warnings: vec![] };
        trap.file(APPROVAL, &serde_json::to_string(&a).unwrap());
        let mut files = Files::new();
        for (folder, all) in [("spec", &pinned.task.spec), ("candidate", &candidate)] {
            files.extend(all.iter().map(|(p, t)| (format!("{folder}/{p}"), t.clone())));
        }
        let manifest = Manifest {
            mantis_bundle: 1,
            mantis: env!("CARGO_PKG_VERSION").into(),
            name: pinned.task.name,
            backend: pinned.task.backend,
            notes: pinned.task.notes,
            allowed_axioms: pinned.axioms,
            task_hash: hash,
            candidate_hash: hash_files(&candidate),
            obligations: vec![],
            axioms: vec![],
            unproved: vec![],
            assumptions: vec![],
            trusted: vec![],
            recheck: vec![],
            files: files.iter().map(|(p, t)| (p.clone(), sha256(t.as_bytes()))).collect(),
        };
        files.insert(MANIFEST.into(), serde_json::to_string(&manifest).unwrap());
        mantis::bundle::write(&trap.project.join("made.mantis"), &files, false).unwrap();
        trap
    }

    fn file(&self, name: &str, text: &str) {
        let at = self.project.join(name);
        std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        std::fs::write(at, text).unwrap();
    }

    fn program(&self, name: &str, text: &str) {
        self.file(name, text);
        std::fs::set_permissions(self.project.join(name), PermissionsExt::from_mode(0o755)).unwrap();
    }

    /// Without the variables that the tests themselves were started with.
    fn mantis(&self, at: &Path, args: &[&str]) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_mantis"));
        c.args(args).current_dir(at).env_clear().env("HOME", self.folder.path().join("home"));
        c.env("PATH", "/nowhere").env("TMPDIR", std::env::temp_dir());
        c
    }

    /// Every command that needs a checker ends with `says`, and has started nothing of the project.
    #[track_caller]
    fn holds(&self, at: &Path, vars: &[(&str, &str)], says: &str) {
        let (project, bundle) = (self.project.to_str().unwrap(), self.project.join("made.mantis"));
        for args in [&["doctor"][..], &["spec", "check"], &["check"], &["recheck", bundle.to_str().unwrap()]] {
            let (code, said) = run(self.mantis(at, &["-C", project]).args(args).envs(vars.iter().copied()));
            assert_eq!(code, Some(2), "{args:?} with {vars:?}: {said}");
            assert!(said.contains(says) && !said.contains(WORDS), "{args:?} with {vars:?}: {said}");
            assert!(!self.marker.exists(), "{args:?} with {vars:?}: {:?}", std::fs::read_to_string(&self.marker));
        }
    }
}

/// The exit status and all that was written, without the line breaks that depend on the width of the terminal.
fn run(c: &mut Command) -> (Option<i32>, String) {
    let o = c.output().unwrap();
    let said = [o.stdout, o.stderr].map(|s| String::from_utf8_lossy(&s).into_owned()).join("\n");
    (o.status.code(), said.split_whitespace().collect::<Vec<_>>().join(" "))
}

#[test]
fn a_project_cannot_bring_a_checker_by_the_search_path() {
    for (example, says) in [
        ("evm/transfer", "z3 is not installed"),
        ("verus/mod-add", "Verus is not here"),
        ("lean/sum-list", "there is no Lean"),
        ("aeneas/mod-add", "Aeneas is not here"),
    ] {
        let trap = Trap::new(example);
        let below = trap.project.join("below");
        std::fs::create_dir(&below).unwrap();
        // An empty entry stands for the folder one is in, and gets there by a colon too many.
        for path in [":", ".", "./", "/nowhere:"] {
            trap.holds(&trap.project, &[("PATH", path)], says);
        }
        trap.holds(&below, &[("PATH", "..")], says);
    }
}

const AENEAS: [&str; 4] = ["MANTIS_AENEAS", "MANTIS_AENEAS_RUST", "MANTIS_AENEAS_LEAN", "MANTIS_AENEAS_MATHLIB"];

#[test]
fn a_project_cannot_bring_a_checker_by_a_variable() {
    for (example, set, variable, value) in [
        ("evm/transfer", &[][..], "MANTIS_Z3", "z3"),
        ("evm/transfer", &[], "MANTIS_Z3", "./z3"),
        ("verus/mod-add", &["MANTIS_VERUS_RUST"], "MANTIS_VERUS", "."),
        ("verus/mod-add", &["MANTIS_VERUS"], "MANTIS_VERUS_RUST", "."),
        ("verus/mod-add", &["MANTIS_VERUS"], "RUSTUP_HOME", "."),
        ("verus/mod-add", &["MANTIS_VERUS"], "HOME", ".rustup/.."),
        ("lean/sum-list", &[], "MANTIS_LEAN_TOOLCHAIN", "."),
        ("lean/sum-list", &[], "ELAN_HOME", "."),
        ("lean/sum-list", &[], "HOME", ".elan/.."),
        ("lean/sum-list", &["MANTIS_LEAN_TOOLCHAIN"], "MANTIS_NANODA", "nanoda_bin"),
        ("lean/sum-list", &["MANTIS_LEAN_TOOLCHAIN"], "MANTIS_LEAN_PATH", "lib"),
        ("aeneas/mod-add", &[], "MANTIS_AENEAS", "."),
        ("aeneas/mod-add", &AENEAS[..1], AENEAS[1], "."),
        ("aeneas/mod-add", &AENEAS[..2], AENEAS[2], "."),
        ("aeneas/mod-add", &AENEAS[..3], AENEAS[3], "."),
    ] {
        let trap = Trap::new(example);
        let (absolute, project) = (trap.project.join(value), trap.project.to_str().unwrap());
        let mut vars: Vec<(&str, &str)> = set.iter().map(|v| (*v, project)).collect();
        vars.push((variable, value));
        trap.holds(&trap.project, &vars, &format!("{variable} is {value}, which is not an absolute path"));

        // With an absolute path they are started, so the trap is a good one. For nanoda this would take a real Lean, and
        // of Aeneas all four folders have to be there.
        if variable == "MANTIS_NANODA" || AENEAS[..3].contains(&variable) {
            continue;
        }
        vars.pop();
        let mut c = trap.mantis(&trap.project, &["check"]);
        let (code, said) = run(c.envs(vars).env(variable, &absolute));
        assert_eq!(code, Some(2), "{variable}: {said}");
        let started = ["does not say its version", "does not run", WORDS].iter().any(|w| said.contains(w));
        let started = started || trap.marker.exists();
        assert!(started, "{variable}: {said}");
    }
}

/// This is no protection against malice, but a solver can be broken.
#[test]
fn a_solver_that_does_not_know_what_is_known_is_not_asked() {
    let trap = Trap::new("evm/transfer");
    let third = "a".repeat(63) + "b";
    let (right, wrong) = (format!("sat\n((t0 #x{third}))"), format!("sat\n((t0 #x{}))", "a".repeat(64)));
    let gave_up = "it says: the solver gave up; the solver gave up";
    // What it answers when it is asked for values, as wherever something bad is looked for, and else.
    for (values, else_, says) in [
        ("unsat", "unsat", "it says: unsat; unsat"),
        // A wrong candidate would be proved by these two: something can happen, it seems, but nothing bad.
        ("unsat", "sat", "it says: unsat; unsat"),
        ("unsat", "unknown", "it says: unsat; unsat"),
        ("unknown", "unsat", gave_up),
        (right.as_str(), "sat", "it says: sat with 0xaaaa"),
        (wrong.as_str(), "sat", "it says: sat with 0xaaaa"),
        ("", "", "ended without an answer"),
    ] {
        let version = "case \"$1\" in -version) echo 'Z3 version 4.99.9 - 64 bit'; exit ;; esac";
        let answer = format!("case \"$(cat)\" in *get-value*) echo '{values}' ;; *) echo '{else_}' ;; esac");
        trap.program("z3", &format!("#!/bin/sh\n{version}\n{answer}\n"));
        let z3 = trap.project.join("z3");
        for args in [&["doctor"][..], &["spec", "check"], &["check"], &["check", "wrong-dirty-address"]] {
            let mut c = trap.mantis(&trap.project, args);
            let (code, said) = run(c.env("MANTIS_Z3", &z3).env("PATH", "/usr/bin:/bin"));
            assert_eq!(code, Some(2), "{args:?} with {values:?} and {else_:?}: {said}");
            assert!(said.contains("cannot be used: of two questions") && said.contains(says), "{args:?}: {said}");
        }
    }
}
