//! A project: `mantis.toml`, the specification beside it, and the approval of a person.

use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::time::Duration;

use mantis_core::Task;
use serde::{Deserialize, Serialize};

use crate::guard;
use crate::util::{read_text, read_tree, write_atomic};

pub const CONFIG: &str = "mantis.toml";
pub const APPROVAL: &str = "mantis.approval.json";
pub const STATE: &str = ".mantis";
/// The folder for the code and its proof.
pub const CANDIDATE: &str = "candidate";

/// The axioms that a backend is built on, and that need no word of a person. A result names them all the same.
fn own_axioms(backend: &str) -> &'static [&'static str] {
    match backend {
        // Everybody who uses the library of Lean uses them.
        "lean" | "aeneas" => &["propext", "Classical.choice", "Quot.sound"],
        // Without them nothing can be said about a mapping in the storage of a contract.
        "evm" => &["keccak256.collision_free", "keccak256.far_apart"],
        _ => &[],
    }
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub task: TaskConfig,
    #[serde(default)]
    pub agent: Vec<AgentConfig>,
    #[serde(default)]
    pub limits: LimitsConfig,
    #[serde(default)]
    pub notify: Notify,
    #[serde(default)]
    pub lemmas: Lemmas,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaskConfig {
    pub name: String,
    pub backend: String,
    /// The folder of the specification, relative to the project.
    #[serde(default = "spec_folder")]
    pub spec: String,
    #[serde(default)]
    pub notes: String,
    /// Axioms that a proof may use beside those that the backend itself is built on.
    #[serde(default)]
    pub axioms: Vec<String>,
}

fn spec_folder() -> String {
    "spec".into()
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Format {
    #[default]
    Text,
    Json,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AgentConfig {
    #[serde(default = "agent_name")]
    pub name: String,
    pub command: Vec<String>,
    /// How many branches this agent works on at the same time.
    #[serde(default = "one")]
    pub branches: u32,
    #[serde(default = "ten_minutes", deserialize_with = "duration")]
    pub time: Duration,
    #[serde(default)]
    pub format: Format,
    /// More for the prompt of this agent. Not part of the task, so it needs no approval.
    #[serde(default)]
    pub hints: String,
    /// The project is read-only for the agent, where the system can do that.
    #[serde(default = "yes")]
    pub protect: bool,
}

fn agent_name() -> String {
    "agent".into()
}
fn one() -> u32 {
    1
}
fn yes() -> bool {
    true
}
fn ten_minutes() -> Duration {
    Duration::from_secs(600)
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct LimitsConfig {
    /// For one question to a solver, or one run of a checker.
    #[serde(deserialize_with = "duration")]
    pub check_time: Duration,
    pub check_memory_mb: u64,
    /// Checks at the same time.
    pub checks: usize,
    /// How often one obligation may fail in a branch.
    pub retries: u32,
    /// Answers of one branch.
    pub attempts: u32,
    /// For the whole run.
    pub tokens: u64,
    /// The longest prompt, in bytes.
    pub prompt: usize,
    /// The longest answer, in bytes.
    pub answer: usize,
    /// The first pause after a command that failed; each next one is twice as long.
    #[serde(deserialize_with = "duration")]
    pub pause: Duration,
}

impl Default for LimitsConfig {
    fn default() -> Self {
        LimitsConfig {
            check_time: Duration::from_secs(120),
            check_memory_mb: 4096,
            checks: 1,
            retries: 12,
            attempts: 40,
            tokens: 1_000_000,
            prompt: 100_000,
            answer: 2_000_000,
            pause: Duration::from_secs(3),
        }
    }
}

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct Notify {
    /// Started when a person is needed; `{message}` is the reason.
    pub command: Vec<String>,
}

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct Lemmas {
    /// Another place for the store, relative to the project.
    pub store: Option<PathBuf>,
    pub off: bool,
}

/// Whether somebody can be asked. A run that begins without would only count failures.
pub fn can_ask(agents: &[AgentConfig]) -> Result<(), String> {
    if agents.is_empty() {
        return Err(format!("{CONFIG} names no [[agent]] to ask; its comments and docs/AGENTS.md have examples"));
    }
    match agents.iter().find(|a| !guard::on_path(&a.command[0])) {
        Some(a) => Err(format!("the program {} of the agent {} is not there; {CONFIG} names it", a.command[0], a.name)),
        None => Ok(()),
    }
}

/// A path to a program counts from the project. An agent is started in an empty folder, where it would lead nowhere.
fn from_the_project(root: &Path, command: &mut [String]) {
    if let Some(program) = command.first_mut().filter(|p| p.contains('/'))
        && let Ok(p) = std::path::absolute(root.join(&*program))
        && let Ok(p) = p.into_os_string().into_string()
    {
        *program = p;
    }
}

/// `90s`, `10m`, `2h`, `500ms`.
pub fn parse_duration(s: &str) -> Result<Duration, String> {
    let digits = s.bytes().take_while(u8::is_ascii_digit).count();
    let n: u64 = s[..digits].parse().map_err(|_| format!("{s:?} is no time; write for example 90s, 10m or 2h"))?;
    let ms = match s[digits..].trim() {
        "ms" => Some(1),
        "s" => Some(1000),
        "m" => Some(60_000),
        "h" => Some(3_600_000),
        _ => None,
    };
    ms.and_then(|f| n.checked_mul(f))
        .filter(|ms| *ms > 0 && *ms <= 7 * 24 * 3_600_000)
        .map(Duration::from_millis)
        .ok_or_else(|| format!("{s:?} is no time from 1ms to a week; write for example 90s, 10m or 2h"))
}

fn duration<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Duration, D::Error> {
    parse_duration(&String::deserialize(d)?).map_err(serde::de::Error::custom)
}

/// The task as a person approves it, held in memory: what is on the disk later does not matter for a run.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pinned {
    pub task: Task,
    pub axioms: Vec<String>,
}

impl Pinned {
    /// Covers all of it: name, backend, notes, allowed axioms, and path and text of every file. It is the
    /// SHA-256 of the JSON that `serde_json` writes for this value, in which nothing is optional.
    pub fn hash(&self) -> String {
        mantis_core::sha256(&serde_json::to_vec(&("mantis task 1", self)).expect("plain data"))
    }

    /// The axioms of `used` that nobody has allowed.
    pub fn forbidden_axioms<'a>(&self, used: &'a [String]) -> Vec<&'a str> {
        let own = own_axioms(&self.task.backend);
        used.iter()
            .map(String::as_str)
            .filter(|a| *a == "sorryAx" || !(own.contains(a) || self.axioms.iter().any(|x| x == a)))
            .collect()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Approval {
    /// Of the task: see `Pinned::hash`.
    pub hash: String,
    pub at: String,
    /// Whoever approves may say who they are.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub by: Option<String>,
    /// What the backend had warned of when it was approved.
    #[serde(default)]
    pub warnings: Vec<String>,
}

pub struct Project {
    pub root: PathBuf,
    pub config: Config,
}

impl Project {
    /// The project that `at` is in: the nearest folder upwards with a `mantis.toml`.
    pub fn find(at: &Path) -> Result<Project, String> {
        let at = at.canonicalize().map_err(|e| format!("{}: {e}", at.display()))?;
        let root = at.ancestors().find(|d| d.join(CONFIG).is_file()).ok_or_else(|| {
            format!("there is no {CONFIG} in {} or above it; `mantis init` makes a project", at.display())
        })?;
        Self::open(root)
    }

    pub fn open(root: &Path) -> Result<Project, String> {
        let file = root.join(CONFIG);
        let text = read_text(&file, 1024 * 1024)?;
        let mut config: Config = toml::from_str(&text).map_err(|e| format!("{}: {e}", file.display()))?;
        let wrong = |m: String| Err(format!("{}: {m}", file.display()));
        if !mantis_core::safe_path(&config.task.spec) {
            return wrong(format!("spec = {:?} is no folder in the project", config.task.spec));
        }
        for a in &mut config.agent {
            if a.command.first().is_none_or(String::is_empty) {
                return wrong(format!("the command of agent {:?} is empty", a.name));
            }
            from_the_project(root, &mut a.command);
            if a.branches == 0 || a.branches > 16 {
                return wrong(format!("agent {:?}: branches must be 1 to 16", a.name));
            }
        }
        from_the_project(root, &mut config.notify.command);
        let l = &config.limits;
        if l.checks == 0 || l.retries == 0 || l.attempts == 0 || l.check_memory_mb < 64 || l.prompt < 4096 {
            return wrong("a value in [limits] is too small to work with".into());
        }
        Ok(Project { root: root.to_path_buf(), config })
    }

    /// Whether the programs that the file names may be started. `find` looks in the folders above too, and one of them
    /// can be open to everybody, such as /tmp: whoever puts a `mantis.toml` there would have their programs started by
    /// all who work below it. So folder and file have to belong to `user`, or `user` has named this very folder.
    pub fn may_start(&self, named: Option<&Path>, user: u32) -> Result<(), String> {
        if named.and_then(|n| n.canonicalize().ok()).is_some_and(|n| n == self.root) {
            return Ok(());
        }
        let file = self.root.join(CONFIG);
        for path in [&self.root, &file] {
            // A link counts as well: it leads to where its owner wants.
            for found in [path.symlink_metadata(), path.metadata()] {
                if found.map_err(|e| format!("{}: {e}", path.display()))?.uid() != user {
                    return Err(format!(
                        "{} does not belong to you, and {} names programs that this would start as you. Read it first. If \
                         you want them started, name the folder: `mantis -C {} ...`",
                        path.display(),
                        file.display(),
                        self.root.display()
                    ));
                }
            }
        }
        Ok(())
    }

    pub fn spec_dir(&self) -> PathBuf {
        self.root.join(&self.config.task.spec)
    }

    pub fn state(&self) -> PathBuf {
        self.root.join(STATE)
    }

    /// The task as it is on the disk now, approved or not.
    pub fn read_task(&self) -> Result<Pinned, String> {
        let spec = read_tree(&self.spec_dir(), true)?;
        if spec.is_empty() {
            return Err(format!("{} is empty: the specification belongs there", self.spec_dir().display()));
        }
        let t = &self.config.task;
        let task = Task { name: t.name.clone(), backend: t.backend.clone(), spec, notes: t.notes.clone() };
        Ok(Pinned { task, axioms: t.axioms.clone() })
    }

    pub fn approval(&self) -> Result<Option<Approval>, String> {
        let file = self.root.join(APPROVAL);
        if !file.exists() {
            return Ok(None);
        }
        let text = read_text(&file, 1024 * 1024)?;
        serde_json::from_str(&text).map(Some).map_err(|e| format!("{}: {e}", file.display()))
    }

    /// The task, if a person has approved exactly this one.
    pub fn approved_task(&self) -> Result<Pinned, String> {
        let pinned = self.read_task()?;
        match self.approval()? {
            None => Err("nobody has approved the specification yet: read it, then run `mantis spec approve`".into()),
            Some(a) if a.hash != pinned.hash() => Err(format!(
                "the task is not the one that was approved on {}: it has the hash {} now, and had {} then. Look at what \
                 changed (`mantis spec show`), then run `mantis spec approve`",
                a.at,
                &pinned.hash()[..16],
                a.hash.get(..16).unwrap_or(&a.hash)
            )),
            Some(_) => Ok(pinned),
        }
    }

    pub fn approve(&self, a: &Approval) -> Result<(), String> {
        let mut text = serde_json::to_string_pretty(a).expect("plain data");
        text.push('\n');
        write_atomic(&self.root.join(APPROVAL), text.as_bytes())
    }

    /// The store of lemmas, if this project uses one.
    pub fn lemma_store(&self) -> Option<PathBuf> {
        let l = &self.config.lemmas;
        if l.off {
            return None;
        }
        match &l.store {
            Some(p) => Some(self.root.join(p)),
            None => home().map(|h| h.join("lemmas.db")),
        }
    }
}

/// Where Mantis keeps what belongs to no single project.
pub fn home() -> Option<PathBuf> {
    if let Some(h) = std::env::var_os("MANTIS_HOME").filter(|h| !h.is_empty()) {
        return Some(h.into());
    }
    let data = std::env::var_os("XDG_DATA_HOME").map(PathBuf::from).filter(|p| p.is_absolute());
    data.or_else(|| std::env::home_dir().map(|h| h.join(".local/share"))).map(|d| d.join("mantis"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn project(toml: &str) -> (tempfile::TempDir, Result<Project, String>) {
        let d = tempfile::tempdir().unwrap();
        std::fs::create_dir(d.path().join("spec")).unwrap();
        std::fs::write(d.path().join("spec/a.spec"), "one").unwrap();
        std::fs::write(d.path().join(CONFIG), toml).unwrap();
        let p = Project::open(d.path());
        (d, p)
    }

    const TASK: &str = "[task]\nname = \"t\"\nbackend = \"lean\"\n";

    #[test]
    fn any_change_needs_a_new_approval() {
        let (d, p) = project(TASK);
        let mut p = p.unwrap();
        assert!(p.approved_task().unwrap_err().contains("nobody"));
        let hash = p.read_task().unwrap().hash();
        p.approve(&Approval { hash, at: "now".into(), by: None, warnings: vec![] }).unwrap();
        assert!(p.approved_task().is_ok());
        for change in 0..5 {
            let before = p.config.task.clone();
            match change {
                0 => p.config.task.name.push('x'),
                1 => p.config.task.backend = "verus".into(),
                2 => p.config.task.notes.push('x'),
                3 => p.config.task.axioms.push("sorryAx".into()),
                _ => std::fs::write(d.path().join("spec/b.spec"), "").unwrap(),
            }
            assert!(p.approved_task().unwrap_err().contains("not the one"), "{change}");
            p.config.task = before;
        }
        std::fs::remove_file(d.path().join("spec/b.spec")).unwrap();
        std::fs::write(d.path().join("spec/.DS_Store"), [0xff]).unwrap();
        assert!(p.approved_task().is_ok());
    }

    #[test]
    fn axioms() {
        let of = |backend: &str, axioms: &[&str]| Pinned {
            task: Task { name: "t".into(), backend: backend.into(), spec: Default::default(), notes: String::new() },
            axioms: axioms.iter().map(|s| s.to_string()).collect(),
        };
        let used = ["propext", "mine", "sorryAx"].map(String::from);
        assert_eq!(of("lean", &[]).forbidden_axioms(&used), ["mine", "sorryAx"]);
        assert_eq!(of("lean", &["mine", "sorryAx"]).forbidden_axioms(&used), ["sorryAx"]);
        assert_eq!(of("verus", &["mine"]).forbidden_axioms(&used), ["propext", "sorryAx"]);
        let keccak = ["keccak256.collision_free", "keccak256.far_apart", "propext"].map(String::from);
        assert_eq!(of("evm", &[]).forbidden_axioms(&keccak), ["propext"]);
        assert_eq!(of("lean", &[]).forbidden_axioms(&keccak), keccak[..2]);
    }

    #[test]
    fn mistakes_in_the_file_are_explained() {
        for (more, says) in [
            ("[limits]\nretrys = 3", "retrys"),
            ("[limits]\ncheck_time = \"5\"", "90s"),
            ("[limits]\nchecks = 0", "too small"),
            ("[[agent]]\ncommand = []", "empty"),
            ("[[agent]]\ncommand = [\"x\"]\nbranches = 99", "1 to 16"),
        ] {
            let e = project(&format!("{TASK}{more}")).1.err().unwrap();
            assert!(e.contains(says) && e.contains(CONFIG), "{e}");
        }
        assert!(project("[task]\nname = \"t\"\nbackend = \"x\"\nspec = \"../y\"").1.is_err());
    }

    #[test]
    fn durations() {
        assert_eq!(parse_duration("10m").unwrap().as_secs(), 600);
        assert_eq!(parse_duration("20ms").unwrap().as_millis(), 20);
        for bad in ["", "10", "m", "0s", "-1s", "99999999999999999999h", "1000h", "1 day"] {
            assert!(parse_duration(bad).is_err(), "{bad}");
        }
    }
}
