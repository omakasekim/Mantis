#![allow(dead_code)] // each test program uses its own part

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::Value;

pub const MANTIS: &str = env!("CARGO_BIN_EXE_mantis-toy");
pub const AGENT: &str = env!("CARGO_BIN_EXE_scripted-agent");
pub const SPEC: &str = "# Addition that wraps around.\nparam x 0 255\nparam y 0 255\nensures result == (x + y) % 256\n";

pub struct Out {
    pub code: i32,
    pub out: String,
    pub err: String,
}

impl Out {
    #[track_caller]
    pub fn is(self, code: i32) -> Out {
        assert_eq!(self.code, code, "standard output:\n{}\nstandard error:\n{}", self.out, self.err);
        self
    }
    #[track_caller]
    pub fn says(self, what: &str) -> Out {
        assert!(self.out.contains(what) || self.err.contains(what), "{what:?} is not in\n{}\n{}", self.out, self.err);
        self
    }
    pub fn json(&self) -> Value {
        serde_json::from_str(&self.out).unwrap_or_else(|e| panic!("{e}: {}", self.out))
    }
}

/// A project with an approved specification, and a home of its own for the lemmas.
pub struct Project {
    pub folder: tempfile::TempDir,
}

pub fn agent(role: &[&str], more: &str) -> String {
    let args: Vec<String> = role.iter().map(|r| format!(", {r:?}")).collect();
    format!("[[agent]]\nname = {:?}\ncommand = [{AGENT:?}{}]\n{more}\n", role[0], args.concat())
}

impl Project {
    /// `rest`: what follows `[task]` in mantis.toml.
    pub fn new(rest: &str) -> Project {
        let p = Project { folder: tempfile::tempdir().unwrap() };
        std::fs::create_dir_all(p.path("p/spec")).unwrap();
        std::fs::write(p.path("p/spec/spec.toy"), SPEC).unwrap();
        p.config(rest);
        p.approve();
        p
    }

    /// One whose code is given.
    pub fn given(code: &str, rest: &str) -> Project {
        let p = Project::new(rest);
        std::fs::write(p.path("p/spec/code.toy"), code).unwrap();
        p.approve();
        p
    }

    pub fn path(&self, below: &str) -> PathBuf {
        self.folder.path().join(below)
    }

    pub fn config(&self, rest: &str) {
        let pause = if rest.contains("[limits]") { "" } else { "[limits]\npause = \"1ms\"\n" };
        let text = format!("[task]\nname = \"add\"\nbackend = \"toy\"\n{pause}{rest}");
        std::fs::write(self.path("p/mantis.toml"), text).unwrap();
    }

    pub fn hash(&self) -> String {
        self.run(&["spec", "hash"]).is(0).out.trim().to_string()
    }

    pub fn approve(&self) {
        self.run(&["spec", "approve", "--hash", &self.hash()]).is(0);
    }

    pub fn candidate(&self, folder: &str, text: &str) {
        std::fs::create_dir_all(self.path("p").join(folder)).unwrap();
        std::fs::write(self.path("p").join(folder).join("f.toy"), text).unwrap();
    }

    pub fn command(&self, args: &[&str]) -> Command {
        let mut c = Command::new(MANTIS);
        c.args(args).current_dir(self.path("p")).env("MANTIS_HOME", self.path("home"));
        c.env_remove("MANTIS_AGENT").env_remove("MANTIS_PROJECT").stdin(Stdio::null());
        c
    }

    pub fn run(&self, args: &[&str]) -> Out {
        output(&mut self.command(args))
    }

    /// The report of the last run.
    pub fn report(&self) -> Value {
        self.run(&["report", "--format", "json"]).is(0).json()
    }
}

pub fn output(c: &mut Command) -> Out {
    let o = c.output().unwrap();
    Out {
        code: o.status.code().unwrap_or(-1),
        out: String::from_utf8(o.stdout).unwrap(),
        err: String::from_utf8(o.stderr).unwrap(),
    }
}

/// How many processes have this in their command line.
pub fn running(what: &str) -> usize {
    let o = Command::new("ps").args(["-axo", "args="]).output().unwrap();
    String::from_utf8_lossy(&o.stdout).lines().filter(|l| l.contains(what)).count()
}

pub fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).unwrap() {
        let e = e.unwrap();
        if e.path().is_dir() {
            copy(&e.path(), &to.join(e.file_name()));
        } else {
            std::fs::copy(e.path(), to.join(e.file_name())).unwrap();
        }
    }
}
