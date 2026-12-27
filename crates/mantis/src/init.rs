//! `mantis init`: a new project, empty or from an example.

use std::collections::BTreeMap;
use std::path::Path;

use crate::project::CONFIG;
use crate::util::{Files, write_atomic, write_tree};

mod examples {
    include!(concat!(env!("OUT_DIR"), "/examples.rs"));
}

pub struct Example {
    pub backend: &'static str,
    pub name: &'static str,
    pub about: &'static str,
    /// By folder: `spec`, `good`, `wrong-...`.
    pub folders: BTreeMap<&'static str, Files>,
    /// What is beside the folders, such as the source of a bytecode.
    pub files: Files,
}

/// Good to begin with, one for each backend: short, soon checked, and it shows what a proof is worth.
const FIRST: [(&str, &str); 4] =
    [("evm", "transfer"), ("lean", "sum-list"), ("verus", "mod-add"), ("aeneas", "mod-add")];

/// The example for somebody who named none: of those whose backend is ready, the best to begin with.
pub fn first<'a>(known: &[&'a Example], mut ready: impl FnMut(&str) -> bool) -> Option<&'a Example> {
    let mut known = known.to_vec();
    known.sort_by_key(|e| FIRST.iter().position(|f| *f == (e.backend, e.name)).unwrap_or(FIRST.len()));
    // To ask a backend can take seconds, so each is asked once.
    let mut asked = BTreeMap::new();
    known.into_iter().find(|e| *asked.entry(e.backend).or_insert_with(|| ready(e.backend)))
}

/// The examples in the program: `examples/<backend>/<name>/<folder>/<path>`.
pub fn examples() -> Vec<Example> {
    of(examples::FILES)
}

fn of(files: &[(&'static str, &'static str)]) -> Vec<Example> {
    let mut all: BTreeMap<(&str, &str), Example> = BTreeMap::new();
    for (path, text) in files {
        let mut parts = path.splitn(4, '/');
        let (Some(backend), Some(name), Some(folder)) = (parts.next(), parts.next(), parts.next()) else { continue };
        let e = all.entry((backend, name)).or_insert(Example {
            backend,
            name,
            about: "",
            folders: BTreeMap::new(),
            files: Files::new(),
        });
        match parts.next() {
            Some(rest) => drop(e.folders.entry(folder).or_default().insert(rest.to_string(), text.to_string())),
            None if folder == "ABOUT.txt" => e.about = text.trim(),
            None => drop(e.files.insert(folder.to_string(), text.to_string())),
        }
    }
    all.into_values().filter(|e| e.folders.contains_key("spec")).collect()
}

/// A string of TOML.
fn quoted(s: &str) -> String {
    toml::Value::String(s.into()).to_string()
}

pub fn config(name: &str, backend: &str) -> String {
    format!(
        r#"# The task. `mantis spec approve` fixes all of [task] and every file in the folder `spec`.
[task]
name = {}
backend = {}
spec = "spec"
# What an agent should know beside the specification.
notes = ""
# Axioms that a proof may use beside those that the backend itself is built on (docs/CONFIG.md). Each one is something
# that you believe without a proof.
axioms = []

# Who `mantis prove` asks: any command that takes a prompt and prints an answer. The prompt comes on standard input, or
# as an argument where the command has {{prompt}}, or in a file where it has {{file}}. More: docs/AGENTS.md
#
# [[agent]]
# name = "claude"
# command = ["claude", "-p", "--output-format", "text"]
#
# [[agent]]
# name = "codex"
# command = ["codex", "exec", "--skip-git-repo-check", "-"]
# protect = false     # it brings a sandbox of its own, and one does not work inside another
#
# [[agent]]
# name = "gemini"
# command = ["agy", "--mode", "plan", "--sandbox", "-p", "{{prompt}}"]
# branches = 2        # so many attempts side by side
# time = "10m"        # for one answer

[limits]
check_time = "120s"     # for one question to a solver, or one run of a checker
check_memory_mb = {}  # for all programs of a check together
checks = 1              # at the same time
retries = 12            # failures of one obligation in a branch
attempts = 40           # answers of one branch
tokens = 1000000        # of the whole run, about 4 bytes each
"#,
        quoted(name),
        quoted(backend),
        crate::verify::usual_memory_mb(backend)
    )
}

/// What a new project begins with.
pub enum Start<'a> {
    Empty,
    Example(&'a Example),
    /// Code that is there already, and the file of the specification it goes to.
    Code(&'static str, String),
}

/// The backend that takes such a file of code, by its name.
pub fn reads(code: &Path) -> Result<&'static str, String> {
    match code.extension().and_then(|e| e.to_str()) {
        Some("hex" | "bin-runtime") => Ok("evm"),
        Some("rs") => Err(format!(
            "{0} is Rust, and only EVM bytecode can be taken as it is. With --backend aeneas, and without --code, an agent \
             writes the program with its proof, and `mantis spec draft --from {0}` has a specification drafted from yours",
            code.display()
        )),
        // The name solc gives it. Checked in place of the contract, it would only be refused later and with odd words.
        Some("bin") => Err(format!(
            "{} is probably the code that puts a contract on the chain. The contract itself is what solc writes with \
             --bin-runtime. If that is what it is, say --backend evm",
            code.display()
        )),
        _ => Err(format!("cannot tell by its name what {} is; say --backend", code.display())),
    }
}

/// Makes a project in `folder`, which may exist but has no project in it yet.
pub fn make(folder: &Path, name: &str, backend: &str, start: &Start) -> Result<(), String> {
    if folder.join(CONFIG).exists() {
        return Err(format!("{} is a project already", folder.display()));
    }
    let mut files = Files::new();
    if let Start::Code(at, text) = start {
        files.insert(format!("spec/{at}"), text.clone());
    }
    if let Start::Example(e) = start {
        files.extend(e.files.clone());
        for (from, to) in [("spec", "spec"), ("good", "candidate")] {
            for (p, t) in e.folders.get(from).into_iter().flatten() {
                files.insert(format!("{to}/{p}"), t.clone());
            }
        }
        for (f, all) in e.folders.iter().filter(|(f, _)| f.starts_with("wrong")) {
            files.extend(all.iter().map(|(p, t)| (format!("{f}/{p}"), t.clone())));
        }
    }
    if let Some(p) = files.keys().find(|p| folder.join(p).exists()) {
        return Err(format!("{} is there already and would be overwritten", folder.join(p).display()));
    }
    write_tree(folder, &files)?;
    if matches!(start, Start::Empty) {
        std::fs::create_dir_all(folder.join("spec")).map_err(|e| format!("{}: {e}", folder.display()))?;
    }
    let ignore = folder.join(".gitignore");
    if !ignore.exists() {
        write_atomic(&ignore, b".mantis/\n")?;
    }
    // Last: with it the folder is a project.
    write_atomic(&folder.join(CONFIG), config(name, backend).as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::project::Project;

    #[test]
    fn a_new_project_opens() {
        let d = tempfile::tempdir().unwrap();
        make(d.path(), "it's \"mine\"\n", "lean", &Start::Empty).unwrap();
        let p = Project::open(d.path()).unwrap();
        assert_eq!(p.config.task.name, "it's \"mine\"\n");
        assert_eq!(p.config.limits.retries, 12);
        assert!(make(d.path(), "x", "lean", &Start::Empty).unwrap_err().contains("already"));
        // What the comments offer works when somebody removes the marks.
        let text = config("t", "evm").replace("# [[agent]]", "[[agent]]").replace("# name =", "name =");
        let text =
            text.replace("# command", "command").replace("# protect", "protect").replace("# branches", "branches");
        std::fs::write(d.path().join(CONFIG), text.replace("# time", "time")).unwrap();
        assert_eq!(Project::open(d.path()).unwrap().config.agent.len(), 3);
    }

    #[test]
    fn examples_are_sorted_into_folders() {
        let all = of(&[
            ("evm/a/ABOUT.txt", "First.\n"),
            ("evm/a/A.sol", "source"),
            ("evm/a/spec/s.spec", "s"),
            ("evm/a/good/src/x.asm", "x"),
            ("evm/a/wrong-1/x.asm", "y"),
            ("README.md", ""),
            ("evm/no-spec/good/x", ""),
        ]);
        assert_eq!(all.len(), 1);
        assert_eq!((all[0].name, all[0].about, all[0].folders.len()), ("a", "First.", 3));
        let d = tempfile::tempdir().unwrap();
        make(d.path(), "a", "evm", &Start::Example(&all[0])).unwrap();
        assert_eq!(std::fs::read_to_string(d.path().join("candidate/src/x.asm")).unwrap(), "x");
        assert!(d.path().join("wrong-1/x.asm").exists());
        assert_eq!(std::fs::read_to_string(d.path().join("A.sol")).unwrap(), "source");
    }

    #[test]
    fn code_is_told_by_its_name() {
        for name in ["a/Token.bin-runtime", "x.hex"] {
            assert_eq!(reads(Path::new(name)).unwrap(), "evm");
        }
        assert!(reads(Path::new("a/search.rs")).unwrap_err().contains("--backend aeneas, and without --code"));
        assert!(reads(Path::new("Token.bin")).unwrap_err().contains("--bin-runtime"));
        assert!(reads(Path::new("Makefile")).unwrap_err().contains("--backend"));
    }

    #[test]
    fn the_first_example_is_one_to_begin_with() {
        let all = examples();
        let known: Vec<&Example> = all.iter().collect();
        for (backend, name) in FIRST {
            let e = first(&known, |b| b == backend).unwrap();
            assert_eq!((e.backend, e.name), (backend, name));
            assert!(e.folders.contains_key("good") && e.folders.keys().any(|f| f.starts_with("wrong")));
        }
        assert_eq!(first(&known, |_| true).unwrap().name, "transfer");
        let mut asked = Vec::new();
        assert!(
            first(&known, |b| {
                asked.push(b.to_string());
                false
            })
            .is_none()
        );
        assert_eq!(asked, ["evm", "lean", "verus", "aeneas"]);
    }
}
