//! The commands.

use std::io::{IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use clap::{Args, CommandFactory, Parser, Subcommand, ValueEnum};
use mantis_core::{Backend, Candidate, Failure, Limits, Task, Verdict};
use mantis_lemmas::{Entry, Kind, Store, lemmas_in};
use serde_json::{Value, json};

use crate::bundle::{self, Expect, Extra};
use crate::doctor::{self, State as Found};
use crate::judge::{first_refuted, judge};
use crate::log::{Blobs, EVENTS, Event, Log, Outcome, read_events};
use crate::project::{Approval, CANDIDATE, CONFIG, Pinned, Project, can_ask, home, parse_duration};
use crate::prompt::Sources;
use crate::prove::{Finish, Run, State, new_id};
use crate::report::{Report, items, short_evidence};
use crate::util::{Files, bytecode, clean, iso, line, now_ms, read_text, read_tree, write_atomic, write_tree};
use crate::verify::{self, Room, plural};
use crate::{draft, init, mcp, proc};

/// It is proved, or what was asked for is done.
const YES: u8 = 0;
/// It is not proved.
const NO: u8 = 1;
/// Mantis could not do it: a mistake in the call or in a file, a missing program.
const CANNOT: u8 = 2;
/// A person has to decide something.
const PERSON: u8 = 3;
const INTERRUPTED: u8 = 130;

/// A look at goals inside a proof, for backends that have some. It helps to find a proof and decides
/// nothing.
pub trait Goals: Send + Sync {
    fn backends(&self) -> &'static [&'static str];
    fn goal_state(&self, task: &Task, c: &Candidate, line: Option<u32>, limits: &Limits) -> Result<Value, Failure>;
    /// The inner error is for whoever wrote the tactic.
    fn check_tactic(
        &self,
        task: &Task,
        c: &Candidate,
        at: Spot,
        tactic: &str,
        limits: &Limits,
    ) -> Result<Result<Value, String>, Failure>;
}

/// Where a tactic is to be tried.
#[derive(Clone, Copy, Debug)]
pub enum Spot {
    /// The first open place in this line.
    Line(u32),
    /// The n-th open place, counted from 1.
    Hole(u32),
}

pub struct Tools {
    pub backends: Vec<Arc<dyn Backend>>,
    pub goals: Vec<Arc<dyn Goals>>,
    /// Who runs Mantis, see `Project::may_start`.
    pub user: u32,
}

/// The user that this program runs as.
pub fn user() -> u32 {
    rustix::process::geteuid().as_raw()
}

impl Tools {
    pub fn backend(&self, name: &str) -> Result<&dyn Backend, String> {
        self.backends.iter().find(|b| b.name() == name).map(|b| b.as_ref()).ok_or_else(|| {
            let names: Vec<&str> = self.backends.iter().map(|b| b.name()).collect();
            format!("there is no backend {name:?}; there are {}", names.join(", "))
        })
    }
}

#[derive(Parser)]
#[command(
    name = "mantis",
    version,
    about = "Code together with proofs that a kernel or solver has accepted",
    after_help = "Begin with `mantis init demo`. Exit status: 0 proved or done, 1 not proved, 2 it could not be done, 3 a \
                  person has to decide, 130 interrupted."
)]
struct Cli {
    /// The project, or a folder in it (default: here)
    #[arg(short = 'C', long, global = true, value_name = "DIR")]
    project: Option<PathBuf>,
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Make a project: from an example, for code that is there already, or empty
    Init(InitArgs),
    /// Say what is installed, what is missing and how to get it
    Doctor {
        /// Print it as JSON
        #[arg(long)]
        json: bool,
    },
    /// Read, check, draft and approve the specification
    #[command(subcommand)]
    Spec(SpecCommand),
    /// Check one candidate
    Check(CheckArgs),
    /// Run a candidate on many inputs, looking for one that breaks the specification
    Fuzz(FuzzArgs),
    /// Let agents search for code and a proof
    Prove(ProveArgs),
    /// List the runs of `prove`
    Runs {
        /// Print it as JSON
        #[arg(long)]
        json: bool,
    },
    /// Write the report of a run
    Report(ReportArgs),
    /// Pack a proof with everything somebody else needs to check it
    Bundle(BundleArgs),
    /// Check a bundle without believing anything in it
    Recheck(RecheckArgs),
    /// Search and keep lemmas from earlier proofs
    #[command(subcommand)]
    Lemmas(LemmaCommand),
    /// Serve the checker to an agent as MCP tools, on standard input and output
    Mcp,
    /// Print the JSON schemas of what agents send and get
    Schema {
        /// Which of them
        #[arg(value_enum)]
        what: SchemaKind,
    },
    /// Print the completion script for a shell
    Completions {
        /// Yours
        shell: clap_complete::Shell,
    },
}

#[derive(Args)]
struct InitArgs {
    /// The new folder
    folder: Option<PathBuf>,
    /// Begin with this example (see --list)
    #[arg(long, value_name = "NAME")]
    example: Option<String>,
    /// Begin with code that is there already and stays as it is: EVM bytecode in hexadecimal digits
    #[arg(long, value_name = "FILE", conflicts_with = "example")]
    code: Option<PathBuf>,
    /// Begin empty, or with that code, for this backend
    #[arg(long, conflicts_with = "example")]
    backend: Option<String>,
    /// The name of the task (default: that of the example, or of the folder)
    #[arg(long)]
    name: Option<String>,
    /// List the examples
    #[arg(long)]
    list: bool,
}

#[derive(Subcommand)]
enum SpecCommand {
    /// Print the task as it is now, with its hash and whether it is approved
    Show,
    /// Print the hash of the task
    Hash,
    /// Look for mistakes and contradictions in the specification
    Check,
    /// Explain the language of the specification
    Guide {
        /// Of this backend (default: that of the project)
        backend: Option<String>,
    },
    /// Fix the specification: from now on nothing but it is proved
    Approve {
        /// The whole hash, for use without a terminal
        #[arg(long)]
        hash: Option<String>,
        /// Who approves, if that shall be written down
        #[arg(long)]
        by: Option<String>,
    },
    /// Have an agent draft a specification from a wish in plain words
    Draft {
        /// What the code shall do, or @FILE
        wish: String,
        /// Existing sources that the agent should see
        #[arg(long = "from", value_name = "FILE")]
        sources: Vec<PathBuf>,
        /// The wish says what shall be different in the last draft, or in the specification if there is no draft
        #[arg(long)]
        revise: bool,
    },
    /// Take the draft over into the specification; it still has to be approved
    Accept,
}

#[derive(Args)]
struct CheckArgs {
    /// The folder of the candidate
    #[arg(default_value = CANDIDATE)]
    candidate: PathBuf,
    /// Print it as JSON
    #[arg(long)]
    json: bool,
    /// For one question to a solver, or one run of a checker (default: from mantis.toml)
    #[arg(long, value_parser = parse_duration)]
    time: Option<std::time::Duration>,
}

#[derive(Args)]
struct FuzzArgs {
    /// The folder of the candidate
    #[arg(default_value = CANDIDATE)]
    candidate: PathBuf,
    /// How many inputs to try
    #[arg(long, default_value_t = 10_000)]
    runs: u64,
    /// The same seed tries the same inputs
    #[arg(long, default_value_t = 0)]
    seed: u64,
    /// Print it as JSON
    #[arg(long)]
    json: bool,
}

#[derive(Args)]
struct ProveArgs {
    /// Continue a run (default: the last one)
    #[arg(long, value_name = "RUN", num_args = 0..=1, default_missing_value = "")]
    resume: Option<String>,
    /// You have looked at why a person was called, and the run shall go on
    #[arg(long, requires = "resume")]
    acknowledge: bool,
    /// Begin a new run although the last one is not finished
    #[arg(long, conflicts_with = "resume")]
    new: bool,
    /// Only this agent of mantis.toml
    #[arg(long, value_name = "NAME")]
    agent: Option<String>,
    /// Print the events as JSON, one on each line
    #[arg(long)]
    json: bool,
}

#[derive(Clone, Copy, ValueEnum)]
enum Form {
    Md,
    Json,
    Html,
}

#[derive(Args)]
struct ReportArgs {
    /// The run (default: the last one)
    run: Option<String>,
    /// Markdown, JSON or one HTML page
    #[arg(long, value_enum, default_value = "md")]
    format: Form,
    /// Write it to this file
    #[arg(short, long, value_name = "FILE")]
    output: Option<PathBuf>,
}

#[derive(Args)]
struct BundleArgs {
    /// The new folder (default: NAME.mantis)
    #[arg(short, long, value_name = "DIR")]
    output: Option<PathBuf>,
    /// The proof of this run (default: the last run with one)
    #[arg(long)]
    run: Option<String>,
    /// Instead of a run: the candidate in this folder
    #[arg(long, value_name = "DIR", conflicts_with = "run")]
    candidate: Option<PathBuf>,
    /// Leave out what the agents were asked and have answered
    #[arg(long)]
    no_transcript: bool,
    /// Replace a bundle that is there
    #[arg(long)]
    force: bool,
}

#[derive(Args)]
struct RecheckArgs {
    /// The folder of the bundle
    bundle: PathBuf,
    /// The hash of the task that you have read or approved
    #[arg(long, value_name = "HASH")]
    task_hash: Option<String>,
    /// Your own copy of the specification, to be compared with the one in the bundle
    #[arg(long, value_name = "DIR")]
    spec: Option<PathBuf>,
    /// For one question to a solver, or one run of a checker
    #[arg(long, value_parser = parse_duration, default_value = "10m")]
    time: std::time::Duration,
    /// For one checker [default: 4096, for aeneas 8192]
    #[arg(long, value_name = "MB")]
    memory_mb: Option<u64>,
    /// Print it as JSON
    #[arg(long)]
    json: bool,
}

#[derive(Subcommand)]
enum LemmaCommand {
    /// Find lemmas by name, statement or words of a goal
    Search {
        /// Words, or the goal that is open
        query: Vec<String>,
        /// Only of this backend
        #[arg(long)]
        backend: Option<String>,
        /// At most so many
        #[arg(long, default_value_t = 10)]
        limit: usize,
        /// Print it as JSON
        #[arg(long)]
        json: bool,
    },
    /// List all
    List {
        /// Only of this backend
        #[arg(long)]
        backend: Option<String>,
    },
    /// Print one with its text
    Show {
        /// The number that `search` and `list` print
        id: i64,
    },
    /// Keep an idiom of your own; `mantis prove` keeps proven lemmas by itself
    Add {
        /// The backend it is for
        #[arg(long)]
        backend: String,
        /// Its name
        #[arg(long)]
        name: String,
        /// What it is good for
        #[arg(long)]
        about: String,
        /// The file with its text
        file: PathBuf,
    },
    /// Forget one
    Remove {
        /// The number that `search` and `list` print
        id: i64,
    },
    /// Print all as JSON, one on each line
    Export,
    /// Add what `export` has printed; nothing in it counts as proven here
    Import {
        /// The file that `export` has written
        file: PathBuf,
    },
}

#[derive(Clone, Copy, ValueEnum)]
enum SchemaKind {
    /// What an agent gets on standard input with format = "json"
    Request,
    /// What it answers
    Answer,
    /// The MCP tools
    Mcp,
}

pub const REQUEST_SCHEMA: &str = include_str!("../schemas/request.schema.json");
pub const ANSWER_SCHEMA: &str = include_str!("../schemas/answer.schema.json");

/// Set by the first ctrl+c. A second one ends the process at once.
fn interrupt() -> Arc<AtomicBool> {
    let flag = Arc::new(AtomicBool::new(false));
    for s in [signal_hook::consts::SIGINT, signal_hook::consts::SIGTERM, signal_hook::consts::SIGHUP] {
        // Without them ctrl+c works as in any program, only less tidily.
        let _ = signal_hook::flag::register_conditional_shutdown(s, i32::from(INTERRUPTED), flag.clone());
        let _ = signal_hook::flag::register(s, flag.clone());
    }
    flag
}

/// For commands that only wait for a checker: ends it and the process on ctrl+c.
fn leave_on_interrupt() {
    let flag = interrupt();
    std::thread::spawn(move || {
        while !flag.load(Ordering::SeqCst) {
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        proc::kill_own_children();
        eprintln!("mantis: interrupted");
        std::process::exit(i32::from(INTERRUPTED));
    });
}

struct Look {
    colour: bool,
}

impl Look {
    fn new(on: bool) -> Look {
        Look { colour: on && std::env::var_os("NO_COLOR").is_none_or(|v| v.is_empty()) }
    }
    fn paint(&self, code: &str, s: &str) -> String {
        if self.colour { format!("\x1b[{code}m{s}\x1b[0m") } else { s.into() }
    }
    fn good(&self, s: &str) -> String {
        self.paint("1;32", s)
    }
    fn bad(&self, s: &str) -> String {
        self.paint("1;31", s)
    }
    fn soft(&self, s: &str) -> String {
        self.paint("2", s)
    }
}

/// Prints to standard output. That nobody reads it any more is no error of ours.
fn out(s: &str) {
    let mut o = std::io::stdout().lock();
    let _ = o.write_all(s.as_bytes()).and_then(|()| o.flush());
}

fn json_out(v: &impl serde::Serialize) {
    out(&(serde_json::to_string_pretty(v).expect("plain data") + "\n"));
}

pub fn main(tools: Tools) -> ExitCode {
    let cli = Cli::parse();
    match run(cli, tools) {
        Ok(code) => ExitCode::from(code),
        Err(e) => {
            eprintln!("mantis: {}", clean(&e));
            ExitCode::from(CANNOT)
        }
    }
}

fn run(cli: Cli, tools: Tools) -> Result<u8, String> {
    let here = cli.project.clone().unwrap_or_else(|| PathBuf::from("."));
    let project = || Project::find(&here);
    match cli.command {
        Command::Init(a) => make(&here, a, &tools),
        Command::Doctor { json } => look(&here, cli.project.is_some(), json, &tools),
        Command::Spec(c) => spec(&here, cli.project.as_deref(), c, &tools),
        Command::Check(a) => check(&project()?, a, &tools),
        Command::Fuzz(a) => fuzz(&project()?, a, &tools),
        Command::Prove(a) => {
            let p = project()?;
            p.may_start(cli.project.as_deref(), tools.user)?;
            prove(p, a, &tools)
        }
        Command::Runs { json } => runs(&project()?, json),
        Command::Report(a) => report(&project()?, a),
        Command::Bundle(a) => make_bundle(&project()?, a, &tools),
        Command::Recheck(a) => recheck(a, &tools),
        Command::Lemmas(c) => lemmas(&here, c),
        Command::Mcp => {
            let root = match std::env::var_os("MANTIS_PROJECT").filter(|_| cli.project.is_none()) {
                Some(p) => Project::find(Path::new(&p))?.root,
                None => project()?.root,
            };
            mcp::serve(tools, root).map(|()| YES)
        }
        Command::Schema { what } => {
            match what {
                SchemaKind::Request => out(REQUEST_SCHEMA),
                SchemaKind::Answer => out(ANSWER_SCHEMA),
                SchemaKind::Mcp => json_out(&mcp::tools(true)),
            }
            Ok(YES)
        }
        Command::Completions { shell } => {
            let mut text = Vec::new();
            clap_complete::generate(shell, &mut Cli::command(), "mantis", &mut text);
            out(&String::from_utf8_lossy(&text));
            Ok(YES)
        }
    }
}

fn make(here: &Path, a: InitArgs, tools: &Tools) -> Result<u8, String> {
    let all = init::examples();
    let known: Vec<&init::Example> =
        all.iter().filter(|e| tools.backends.iter().any(|b| b.name() == e.backend)).collect();
    if a.list {
        for e in &known {
            out(&format!("{:<8} {:<24} {}\n", e.backend, e.name, e.about));
        }
        return Ok(YES);
    }
    let folder = here.join(a.folder.as_ref().ok_or("give the name of the new folder, or --list to see the examples")?);
    if let Some(code) = &a.code {
        return make_with_code(&folder, code, &a, tools);
    }
    let example = match (&a.example, &a.backend) {
        (_, Some(b)) => {
            tools.backend(b)?;
            None
        }
        (Some(n), None) => {
            let (backend, name) = n.split_once('/').map_or((None, n.as_str()), |(b, n)| (Some(b), n));
            let mut fit = known.iter().filter(|e| e.name == name && backend.is_none_or(|b| b == e.backend));
            let e =
                fit.next().ok_or_else(|| format!("there is no example {n:?}; `mantis init --list` names them all"))?;
            if let Some(other) = fit.next() {
                return Err(format!("say which one: {}/{name} or {}/{name}", e.backend, other.backend));
            }
            Some(*e)
        }
        // The first one that works on this computer, so that the first steps end with a proof.
        (None, None) => {
            let ready = |name: &str| tools.backend(name).is_ok_and(|b| b.available().is_ok());
            Some(init::first(&known, ready).ok_or(
                "no backend is ready yet, and one is enough to begin with: `mantis doctor` says how to get it",
            )?)
        }
    };
    let backend = example.map_or_else(|| a.backend.clone().unwrap_or_default(), |e| e.backend.to_string());
    let name = a.name.unwrap_or_else(|| match example {
        Some(e) => e.name.to_string(),
        None => folder.file_name().map_or("task".into(), |n| n.to_string_lossy().into_owned()),
    });
    init::make(&folder, &name, &backend, &example.map_or(init::Start::Empty, init::Start::Example))?;
    let shown = folder.strip_prefix(".").unwrap_or(&folder).display().to_string();
    match example {
        Some(e) => {
            let wrong = e.folders.keys().find(|f| f.starts_with("wrong"));
            out(&format!("Made {shown} from the example {}/{}. {}\n\nNext:\n", e.backend, e.name, e.about));
            let step = |c: &str, why: &str| out(&(format!("  {c:<36} {why}").trim_end().to_string() + "\n"));
            step(&format!("cd {shown}"), "");
            step("mantis spec show", "read what is to be proved");
            step("mantis spec approve", "fix it");
            if e.folders.contains_key("good") {
                step("mantis check", "have the candidate in the folder `candidate` checked");
            }
            if let Some(w) = wrong {
                step(&format!("mantis check {w}"), "and one that must fail");
            }
            step("mantis bundle --candidate candidate", "pack the proof for somebody else");
            out("\nTo let agents do the work, name one in mantis.toml and run `mantis \
                 prove`.\n");
        }
        None => out(&format!(
            "Made {shown}.\n\nNext:\n  cd {shown}\n  mantis spec guide      how a specification for {backend} is written\n  \
             write it into the folder spec, or name an agent in mantis.toml and use `mantis spec draft`\n  mantis spec check\n  \
             mantis spec approve\n"
        )),
    }
    Ok(YES)
}

/// The way in for somebody who has the code already.
fn make_with_code(folder: &Path, code: &Path, a: &InitArgs, tools: &Tools) -> Result<u8, String> {
    let backend = match &a.backend {
        Some(b) => b.clone(),
        None => init::reads(code)?.to_string(),
    };
    let at = tools
        .backend(&backend)?
        .given_code()
        .ok_or_else(|| format!("{backend} takes no code that is there already; its candidates bring the code"))?;
    let text = read_text(code, 1024 * 1024)?;
    let name = a.name.clone().or_else(|| Some(folder.file_name()?.to_string_lossy().into_owned()));
    init::make(folder, &name.unwrap_or("task".into()), &backend, &init::Start::Code(at, text))?;
    let shown = folder.strip_prefix(".").unwrap_or(folder).display().to_string();
    out(&format!(
        "Made {shown}. The code is in {shown}/spec/{at}, a part of the specification: nobody changes it, and only the proof \
         is asked for.\n\nNext:\n  cd {shown}\n  mantis spec guide      how a specification for {backend} is written\n  \
         write it into the folder spec, or name an agent in mantis.toml and use `mantis spec draft`\n  mantis spec check\n  \
         mantis spec approve\n  mantis check           may be enough; if not, an agent helps: mantis prove\n"
    ));
    Ok(YES)
}

/// Where the last column of `mantis doctor` begins.
const DETAIL: usize = 29;

/// The text with its lines broken at spaces to be no longer than `width`, all but the first after `indent` spaces.
fn wrapped(text: &str, width: usize, indent: usize) -> String {
    let next = "\n".to_string() + &" ".repeat(indent);
    let mut lines = Vec::new();
    for l in text.lines() {
        if l.chars().count() <= width {
            lines.push(l.to_string());
            continue;
        }
        let mut line = String::new();
        for word in l.split(' ') {
            if !line.is_empty() && line.chars().count() + 1 + word.chars().count() > width {
                lines.push(std::mem::take(&mut line));
            } else if !line.is_empty() {
                line.push(' ');
            }
            line.push_str(word);
        }
        lines.push(line);
    }
    lines.join(&next)
}

fn look(here: &Path, asked: bool, json: bool, tools: &Tools) -> Result<u8, String> {
    // Outside of any project the computer alone is looked at.
    let inside = here.canonicalize().is_ok_and(|h| h.ancestors().any(|d| d.join(CONFIG).is_file()));
    let project = (inside || asked).then(|| Project::find(here));
    if std::io::stderr().is_terminal() {
        eprintln!("Looking at the checkers. This takes some seconds.");
    }
    let found = doctor::look(&tools.backends, project.as_ref());
    let bad = found.iter().any(|f| f.state == Found::Missing);
    if json {
        json_out(&json!({"version": env!("CARGO_PKG_VERSION"), "ok": !bad, "findings": found}));
        return Ok(if bad { CANNOT } else { YES });
    }
    let l = Look::new(std::io::stdout().is_terminal());
    out(&format!("mantis {}\n", env!("CARGO_PKG_VERSION")));
    let columns = rustix::termios::tcgetwinsize(std::io::stdout()).map_or(0, |w| usize::from(w.ws_col));
    // In a file or a pipe each finding stays on its line.
    let width = if columns == 0 { usize::MAX } else { columns.saturating_sub(DETAIL).max(30) };
    for f in &found {
        let mark = match f.state {
            Found::Ok => l.good("ok      "),
            Found::Optional => l.soft("optional"),
            Found::Missing => l.bad("missing "),
        };
        out(&format!("{mark}  {:<18} {}\n", f.what, wrapped(&clean(&f.detail), width, DETAIL)));
    }
    if project.is_none() && !found.iter().any(|f| f.state == Found::Ok && f.what.starts_with("backend ")) {
        out(
            "\nOne backend is enough. The smallest to get is z3, for evm. Then `mantis init demo` makes a first project.\n",
        );
    }
    Ok(if bad { CANNOT } else { YES })
}

fn room(p: &Project, time: Option<std::time::Duration>) -> Room {
    let l = &p.config.limits;
    Room { time: time.unwrap_or(l.check_time), memory_mb: l.check_memory_mb }
}

fn check_spec(tools: &Tools, p: &Project, pinned: &Pinned) -> Result<Result<Vec<String>, String>, String> {
    let backend = tools.backend(&pinned.task.backend)?;
    let work = verify::folder().map_err(|f| f.0)?;
    let l = &p.config.limits;
    let limits = Limits { time: l.check_time, memory_mb: l.check_memory_mb, work: work.path().into() };
    verify::guarded(backend, || backend.check_spec(&pinned.task, &limits)).map_err(|f| f.0)
}

fn show_task(p: &Pinned) {
    let t = &p.task;
    out(&format!("Task {}, backend {}\n", clean(&t.name), clean(&t.backend)));
    if !t.notes.trim().is_empty() {
        out(&format!("Notes: {}\n", clean(t.notes.trim())));
    }
    if !p.axioms.is_empty() {
        out(&format!("Axioms a proof may use without showing them: {}\n", clean(&p.axioms.join(", "))));
    }
    for (path, text) in &t.spec {
        if let Some(code) = bytecode(text) {
            out(&format!("\n--- {path}\n{code}\n"));
            continue;
        }
        out(&format!("\n--- {path}\n{}", clean(text)));
        if !text.ends_with('\n') {
            out("\n");
        }
    }
    out("\n");
}

fn spec(here: &Path, named: Option<&Path>, c: SpecCommand, tools: &Tools) -> Result<u8, String> {
    if let SpecCommand::Guide { backend: Some(b) } = &c {
        return guide(tools, b);
    }
    let p = Project::find(here)?;
    match c {
        SpecCommand::Guide { .. } => guide(tools, &p.config.task.backend),
        SpecCommand::Hash => {
            out(&format!("{}\n", p.read_task()?.hash()));
            Ok(YES)
        }
        SpecCommand::Show => {
            let t = p.read_task()?;
            show_task(&t);
            out(&format!("Hash {}\n", t.hash()));
            match p.approved_task() {
                Ok(_) => {
                    let a = p.approval()?.ok_or("the approval is gone")?;
                    let by = a.by.map_or(String::new(), |b| format!(" by {}", clean(&b)));
                    out(&format!("Approved {}{by}\n", clean(&a.at)));
                    Ok(YES)
                }
                Err(e) => {
                    out(&format!("Not approved: {}\n", clean(&e)));
                    Ok(PERSON)
                }
            }
        }
        SpecCommand::Check => {
            leave_on_interrupt();
            match check_spec(tools, &p, &p.read_task()?)? {
                Ok(warnings) => {
                    warnings.iter().for_each(|w| out(&format!("Warning: {}\n", clean(w))));
                    out(&format!("The specification can be used; {}.\n", plural(warnings.len(), "warning")));
                    Ok(YES)
                }
                Err(e) => {
                    out(&format!("{}\n", clean(&e)));
                    Ok(NO)
                }
            }
        }
        SpecCommand::Approve { hash, by } => approve(tools, &p, hash, by),
        SpecCommand::Draft { wish, sources, revise } => {
            p.may_start(named, tools.user)?;
            let stop = interrupt();
            let wish = match wish.strip_prefix('@') {
                Some(f) => read_text(Path::new(f), 1024 * 1024)?,
                None => wish,
            };
            let mut files = Files::new();
            for s in sources {
                let name = s.file_name().map_or("source".into(), |n| n.to_string_lossy().into_owned());
                if files.insert(name.clone(), read_text(&s, 1024 * 1024)?).is_some() {
                    return Err(format!("two sources have the name {name}"));
                }
            }
            let warn = |w: &str| eprintln!("{}", clean(w));
            let backend = tools.backend(&p.config.task.backend)?;
            let given = match backend.given_code().filter(|n| p.spec_dir().join(n).exists()) {
                Some(n) => Some((n, read_text(&p.spec_dir().join(n), 1024 * 1024)?)),
                None => None,
            };
            let kept = given.as_ref().map(|(n, _)| *n);
            let to = p.state().join("draft");
            let so_far = if revise {
                let mut files = read_tree(&if to.exists() { to.clone() } else { p.spec_dir() }, true)?;
                files.retain(|n, _| Some(n.as_str()) != kept);
                if files.is_empty() {
                    return Err("there is no draft and no specification to change".into());
                }
                Some(files)
            } else {
                None
            };
            let from = Sources { so_far, given, others: files };
            let d = draft::draft(&p, backend, &wish, &from, &stop, &warn)?;
            if to.exists() {
                std::fs::remove_dir_all(&to).map_err(|e| format!("{}: {e}", to.display()))?;
            }
            write_tree(&to, &d.files)?;
            for (path, text) in d.files.iter().filter(|f| Some(f.0.as_str()) != kept) {
                out(&format!("--- {path}\n{}\n", clean(text)));
            }
            d.warnings.iter().for_each(|w| out(&format!("Warning: {}\n", clean(w))));
            out(&format!(
                "This is a draft, in {}. Read it. Does it say what you want, and all of it? If not, change it there, or say \
                 what shall be different: `mantis spec draft --revise \"...\"`. Then `mantis spec accept` puts it into {}, and \
                 `mantis spec approve` fixes it.\n",
                to.display(),
                p.config.task.spec
            ));
            Ok(PERSON)
        }
        SpecCommand::Accept => {
            only_a_person("accept a draft")?;
            let from = p.state().join("draft");
            let new = read_tree(&from, true).map_err(|_| "there is no draft; `mantis spec draft` makes one")?;
            let to = p.spec_dir();
            let old = if to.exists() { read_tree(&to, true)? } else { Files::new() };
            if !old.is_empty() {
                // The person's own text is not thrown away.
                write_tree(&p.state().join("replaced").join(now_ms().to_string()), &old)?;
            }
            for f in old.keys().filter(|f| !new.contains_key(*f)) {
                std::fs::remove_file(to.join(f)).map_err(|e| format!("{f}: {e}"))?;
            }
            write_tree(&to, &new)?;
            std::fs::remove_dir_all(&from).map_err(|e| format!("{}: {e}", from.display()))?;
            out(&format!("{} is the draft now. Not approved yet: `mantis spec approve`\n", p.config.task.spec));
            Ok(YES)
        }
    }
}

fn guide(tools: &Tools, backend: &str) -> Result<u8, String> {
    let g = tools.backend(backend)?.spec_guide();
    if g.trim().is_empty() {
        return Err(format!("the backend {backend} has no guide"));
    }
    out(&format!("{}\n", g.trim_end()));
    Ok(YES)
}

/// An agent that Mantis has started is told apart by its environment. One that hides it can as well write
/// the files itself; what holds against that is in docs/SECURITY.md.
fn only_a_person(what: &str) -> Result<(), String> {
    if std::env::var_os("MANTIS_AGENT").is_some() {
        return Err(format!("an agent cannot {what}; a person does that"));
    }
    Ok(())
}

fn approve(tools: &Tools, p: &Project, hash: Option<String>, by: Option<String>) -> Result<u8, String> {
    only_a_person("approve a specification")?;
    let pinned = p.read_task()?;
    let is = pinned.hash();
    let warnings = match check_spec(tools, p, &pinned)? {
        Ok(w) => w,
        Err(e) => return Err(format!("this specification cannot be used, so there is nothing to approve:\n{e}")),
    };
    match hash {
        Some(h) if h.eq_ignore_ascii_case(&is) => {}
        Some(h) => return Err(format!("the task has the hash {is}, not {h}. Nothing was approved")),
        None => {
            if !std::io::stdin().is_terminal() {
                return Err(format!(
                    "approving needs a person at a terminal. In a script: read the specification, then give its whole hash \
                     with --hash (it is {is})"
                ));
            }
            show_task(&pinned);
            warnings.iter().for_each(|w| out(&format!("Warning: {}\n", clean(w))));
            out(&format!(
                "Hash {is}\n\nWhat is proved from now on is this text and nothing else. Does it say what you want, and all of \
                 it?\nType the first 6 characters of the hash to approve it: "
            ));
            let mut typed = String::new();
            std::io::stdin().read_line(&mut typed).map_err(|e| e.to_string())?;
            let typed = typed.trim().to_ascii_lowercase();
            if typed.len() < 6 || !is.starts_with(&typed) {
                out("Nothing was approved.\n");
                return Ok(PERSON);
            }
        }
    }
    p.approve(&Approval { hash: is.clone(), at: iso(now_ms()), by, warnings: warnings.clone() })?;
    for w in &warnings {
        eprintln!("Warning: {}", clean(w));
    }
    out(&format!("Approved: {is}\n"));
    Ok(YES)
}

/// A folder as the person names it: from where they are, or else from the project.
fn candidate_at(p: &Project, folder: &Path, given: Option<&str>) -> Result<Candidate, String> {
    let there = if folder.exists() || folder.is_absolute() { folder.to_path_buf() } else { p.root.join(folder) };
    if let Some(code) = given.filter(|_| folder == Path::new(CANDIDATE) && !there.exists()) {
        eprintln!("There is no folder {CANDIDATE}, so {code} is checked with nothing beside it.");
        return Ok(Candidate::default());
    }
    if !there.is_dir() {
        return Err(format!("there is no folder {}", folder.display()));
    }
    Ok(Candidate { files: read_tree(&there, true)? })
}

/// What is trusted, one line for each version: many files come from one toolchain.
pub fn trusted_lines(all: &[mantis_core::Trusted]) -> Vec<String> {
    let mut by: Vec<(&str, Vec<&str>)> = Vec::new();
    for t in all {
        match by.iter_mut().find(|b| b.0 == t.version) {
            Some(b) => b.1.push(&t.what),
            None => by.push((&t.version, vec![&t.what])),
        }
    }
    by.iter().map(|(v, w)| line(&format!("{} [{v}]", w.join("; ")), 1000)).collect()
}

/// `given` is `verify::given`.
fn show_verdict(l: &Look, pinned: &Pinned, given: Option<&str>, v: &Verdict) -> u8 {
    // What is proved for several ways through a program is one line.
    let proved = |all: &[mantis_core::Obligation]| {
        let mut by: Vec<(&str, usize)> = Vec::new();
        for o in all {
            let name = o.name.rsplit_once(" (way ").map_or(o.name.as_str(), |(n, _)| n);
            match by.last_mut().filter(|b| b.0 == name) {
                Some(b) => b.1 += 1,
                None => by.push((name, 1)),
            }
        }
        for (name, n) in by {
            let ways = if n > 1 { format!(", {n} ways") } else { String::new() };
            out(&format!("{}  {}{ways}\n", l.good("proved "), line(name, 200)));
        }
    };
    // What failed comes last, because that is where one looks. The checker's own words say more than a list.
    let failed = |all: &[mantis_core::Obligation], said: &str| {
        for i in items(all).into_iter().filter(|i| i.state != "proved") {
            let mark = if i.state == "false" { "false  " } else { "unknown" };
            out(&format!("{}  {}\n", l.bad(mark), line(&i.name, 200)));
            if !i.detail.is_empty() && !said.contains(&i.name) {
                out(&format!("         {}\n", line(&i.detail, 1000)));
            }
        }
        let n = all.iter().filter(|o| o.outcome == mantis_core::Outcome::Proved).count();
        if n > 0 {
            out(&format!("{}  {} of {}\n", l.good("proved "), n, verify::plural(all.len(), "obligation")));
        }
    };
    match v {
        Verdict::Proved(p) => {
            proved(&p.obligations);
            let what = given.map_or("the candidate meets the specification".into(), |code| {
                format!("{code}, the code that is given, does what the specification says")
            });
            out(&format!("\n{}: {what}.\n", l.good("Proved")));
            out(&format!("Task {}\n\nThe claim leaves out:\n", pinned.hash()));
            p.assumptions.iter().for_each(|a| out(&format!("- {}\n", line(a, 2000))));
            let axioms = if p.axioms.is_empty() { "none".into() } else { line(&p.axioms.join(", "), 1000) };
            out(&format!("Axioms: {axioms}\nTrusted:\n"));
            trusted_lines(&p.trusted).iter().for_each(|t| out(&format!("- {t}\n")));
            YES
        }
        Verdict::Rejected { obligations, feedback } => {
            failed(obligations, feedback);
            if !feedback.trim().is_empty() {
                out(&format!("\n{}\n", clean(feedback.trim())));
            }
            if let Some((n, c)) = first_refuted(obligations) {
                let j = judge(n, c, "", &[]);
                match j.side {
                    Some(side) => out(&format!("\nProbably wrong is the {}: {}\n", side.word(), j.reason)),
                    None => out(&format!("\nIt is open who is wrong: {}\n", j.reason)),
                }
            }
            out(&format!("\n{}.\n", l.bad("Not proved")));
            NO
        }
        Verdict::Forbidden { what } => {
            out(&format!("{}: {}\n", l.bad("Forbidden"), clean(what)));
            out("This is not a proof that failed. The candidate tries what no candidate may.\n");
            PERSON
        }
    }
}

fn check(p: &Project, a: CheckArgs, tools: &Tools) -> Result<u8, String> {
    leave_on_interrupt();
    let pinned = p.approved_task()?;
    let backend = tools.backend(&pinned.task.backend)?;
    let given = verify::given(backend, &pinned.task);
    let c = candidate_at(p, &a.candidate, given)?;
    let v = verify::check(backend, &pinned, &c, room(p, a.time)).map_err(|f| f.0)?;
    if a.json {
        json_out(&short_evidence(&v));
        return Ok(match v {
            Verdict::Proved(_) => YES,
            Verdict::Rejected { .. } => NO,
            Verdict::Forbidden { .. } => PERSON,
        });
    }
    Ok(show_verdict(&Look::new(std::io::stdout().is_terminal()), &pinned, given, &v))
}

fn fuzz(p: &Project, a: FuzzArgs, tools: &Tools) -> Result<u8, String> {
    leave_on_interrupt();
    let pinned = p.approved_task()?;
    let backend = tools.backend(&pinned.task.backend)?;
    let given = verify::given(backend, &pinned.task);
    let c = match verify::clean(&pinned, &candidate_at(p, &a.candidate, given)?, given.is_some()) {
        Ok(c) => c,
        Err(v) => return Ok(show_verdict(&Look::new(false), &pinned, given, &v)),
    };
    let work = verify::folder().map_err(|f| f.0)?;
    let r = room(p, None);
    let limits = Limits { time: r.time, memory_mb: r.memory_mb, work: work.path().into() };
    let found =
        verify::guarded(backend, || backend.fuzz(&pinned.task, &c, a.runs, a.seed, &limits)).map_err(|f| f.0)?;
    if a.json {
        json_out(&json!({"found": found.is_some(), "counterexample": found, "runs": a.runs, "seed": a.seed}));
    } else if let Some(x) = &found {
        out("This input breaks the specification:\n");
        x.values.iter().for_each(|(n, v)| out(&format!("  {} = {}\n", line(n, 100), line(v, 1000))));
        out(&format!("{}\n", clean(&x.explanation)));
    } else {
        out(&format!("{} runs found nothing. This proves nothing: `mantis check` does.\n", a.runs));
    }
    Ok(if found.is_some() { NO } else { YES })
}

fn runs_dir(p: &Project) -> PathBuf {
    p.state().join("runs")
}

/// The ids of all runs, the oldest first.
fn run_ids(p: &Project) -> Vec<String> {
    let mut ids: Vec<String> = std::fs::read_dir(runs_dir(p))
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.path().join(EVENTS).is_file())
        .filter_map(|e| e.file_name().into_string().ok())
        .collect();
    ids.sort();
    ids
}

/// Reads a run, the last one if none is named, whether or not Mantis is working on it.
pub fn load_run(p: &Project, id: Option<&str>) -> Result<(String, State, Blobs), String> {
    let id = match id.filter(|i| !i.is_empty()) {
        Some(i) => {
            let ids = run_ids(p);
            let mut fit = ids.iter().filter(|x| x.starts_with(i));
            match (fit.next(), fit.next()) {
                (Some(x), None) => x.clone(),
                (None, _) => return Err(format!("there is no run {i:?}; `mantis runs` lists them")),
                _ => return Err(format!("several runs begin with {i:?}")),
            }
        }
        None => run_ids(p).pop().ok_or("there is no run yet; `mantis prove` makes one")?,
    };
    let folder = runs_dir(p).join(&id);
    let text = read_text(&folder.join(EVENTS), 256 * 1024 * 1024)?;
    let t = read_events(text.as_bytes()).map_err(|e| format!("run {id}: {e}"))?;
    Ok((id, State::of(&t.events), Blobs(folder.join("blobs"))))
}

fn event_line(l: &Look, s: &State, e: &Event) -> Option<String> {
    let name = |b: &usize| s.branches.get(*b).map_or("?", |b| b.name.as_str()).to_string();
    let last = |b: &usize| s.branches.get(*b).and_then(|b| b.history.last()).cloned().unwrap_or_default();
    Some(match e {
        Event::Started { branches, protection, .. } => l.soft(&format!(
            "{}; protection: {}",
            plural(branches.len(), "branch").replace("branchs", "branches"),
            line(protection, 200)
        )),
        Event::Resumed { .. } => l.soft("goes on"),
        Event::Asked { branch, attempt, tokens, .. } => {
            l.soft(&format!("[{}] {attempt}: asked, about {tokens} tokens", line(&name(branch), 40)))
        }
        Event::Working { .. } | Event::Answered { .. } | Event::Ended { .. } => return None,
        Event::AgentFailed { branch, .. } | Event::Unusable { branch, .. } => {
            format!("[{}] {}", line(&name(branch), 40), line(&last(branch), 400))
        }
        Event::Checked { attempt: 0, proved, given_is_wrong, .. } => {
            let text = "The code was checked with nothing beside it: ".to_string();
            match (proved, given_is_wrong) {
                (true, _) => l.good(&(text + "proved")),
                (_, true) => l.bad(&(text + "it breaks the specification")),
                _ => l.soft(&(text + "not proved that way")),
            }
        }
        Event::Checked { branch, proved, forbidden, .. } => {
            let text = format!("[{}] {}", line(&name(branch), 40), line(&last(branch), 400));
            if *proved {
                l.good(&text)
            } else if forbidden.is_some() {
                l.bad(&text)
            } else {
                text
            }
        }
        Event::Alarm { what, .. } => l.bad(&format!("A person is needed: {}", line(what, 1000))),
        Event::BranchEnded { branch, what, .. } => {
            format!("[{}] stops: {}", line(&name(branch), 40), line(what, 400))
        }
    })
}

fn prove(mut p: Project, a: ProveArgs, tools: &Tools) -> Result<u8, String> {
    let stop = interrupt();
    let pinned = p.approved_task()?;
    let backend = tools.backend(&pinned.task.backend)?;
    backend.available().map_err(|f| f.0)?;
    if let Some(n) = &a.agent {
        p.config.agent.retain(|x| x.name == *n);
        if p.config.agent.is_empty() {
            return Err(format!("{CONFIG} names no agent {n:?}"));
        }
    }
    let (id, proved) = match &a.resume {
        Some(id) => {
            let (id, s, _) = load_run(&p, Some(id))?;
            (id, matches!(s.ended, Some((Outcome::Proved, _))))
        }
        None => {
            if let Ok((id, s, _)) = load_run(&p, None)
                && s.ended.is_none()
                && !a.new
            {
                return Err(format!(
                    "the run {id} is not finished: `mantis prove --resume` goes on with it, `mantis prove --new` begins \
                     another"
                ));
            }
            (new_id(), false)
        }
    };
    if !proved {
        can_ask(&p.config.agent)?;
    }
    let folder = runs_dir(&p).join(&id);
    let l = Look::new(std::io::stderr().is_terminal());
    if !a.json {
        eprintln!("{}", l.soft(&format!("run {id} for the task {}", &pinned.hash()[..16])));
    }
    let watch = |s: &State, e: &Event| {
        if a.json {
            out(&(serde_json::to_string(e).expect("plain data") + "\n"));
        } else if let Some(t) = event_line(&l, s, e) {
            eprintln!("{t}");
        }
    };
    let warn = |w: &str| eprintln!("{}", clean(w));
    let run =
        Run { backend, project: &p, pinned, folder: folder.clone(), interrupt: &stop, watch: &watch, warn: &warn };
    let state = match run.go(a.acknowledge)? {
        Finish::Interrupted => {
            eprintln!("Interrupted. `mantis prove --resume` goes on.");
            return Ok(INTERRUPTED);
        }
        Finish::Ended(s) => *s,
    };
    let (outcome, what) = state.ended.clone().ok_or("the run has no end")?;
    if a.json {
        return Ok(match outcome {
            Outcome::Proved => {
                keep(&p, &run.pinned, &state, &folder)?;
                YES
            }
            Outcome::NotProved => NO,
            Outcome::NeedsPerson => PERSON,
        });
    }
    // Code that is given may need nobody.
    let used = match attempts(&state) {
        0 => String::new(),
        n => format!(", after {} and about {} tokens", plural(n, "attempt"), state.tokens),
    };
    Ok(match outcome {
        Outcome::Proved => {
            let (to, lemmas) = keep(&p, &run.pinned, &state, &folder)?;
            eprintln!("\n{}: {}{used}.", l.good("Proved"), line(&what, 400));
            if lemmas > 0 {
                eprintln!("{} kept for later proofs.", plural(lemmas, "lemma"));
            }
            match to {
                Some(to) => eprintln!("The candidate is in {}. `mantis bundle` packs it with its proof.", to.display()),
                None => eprintln!("`mantis bundle` packs it with its proof."),
            }
            YES
        }
        Outcome::NotProved => {
            eprintln!("\n{}{used}. {}", l.bad("Not proved"), line(&what, 1000));
            eprintln!("`mantis report` has the details. With higher [limits] `mantis prove --resume` goes on.");
            NO
        }
        Outcome::NeedsPerson => {
            eprintln!("\n{}: {}", l.bad("A person is needed"), line(&what, 1000));
            eprintln!(
                "`mantis report` has the details. If the run shall go on: `mantis prove --resume --acknowledge`. If the \
                 specification is wrong, change it and approve it again."
            );
            PERSON
        }
    })
}

fn attempts(s: &State) -> usize {
    s.branches.iter().map(|b| b.attempts as usize).sum()
}

/// Puts what was proved where a person finds it, and its lemmas where the next run does.
fn keep(p: &Project, pinned: &Pinned, s: &State, folder: &Path) -> Result<(Option<PathBuf>, usize), String> {
    let Some(Event::Checked { candidate, candidate_hash, .. }) = &s.winner else {
        return Err("the run has no proof".into());
    };
    let c: Candidate = Blobs(folder.join("blobs")).get_json(candidate)?;
    if c.files.is_empty() {
        return Ok((None, 0));
    }
    let mut to = p.root.join(CANDIDATE);
    let there = to.exists() && read_tree(&to, true).map_or(true, |t| !t.is_empty() && t != c.files);
    if there {
        // Something of the person's is there.
        to = folder.join(CANDIDATE);
    }
    write_tree(&to, &c.files)?;
    let mut added = 0;
    if let Some(path) = p.lemma_store() {
        let origin =
            format!("task {} candidate {}", &pinned.hash()[..16], candidate_hash.get(..16).unwrap_or_default());
        let found = lemmas_in(&pinned.task.backend, &c, &origin);
        let put = || -> Result<usize, mantis_lemmas::Error> {
            if found.is_empty() {
                return Ok(0);
            }
            let mut store = Store::open(&path)?;
            found.iter().try_fold(0, |n, e| Ok(n + usize::from(store.add(e)?.is_some())))
        };
        match put() {
            Ok(n) => added = n,
            Err(e) => eprintln!("mantis: the lemmas were not kept: {e}"),
        }
    }
    Ok((Some(to), added))
}

fn runs(p: &Project, json: bool) -> Result<u8, String> {
    let mut all = Vec::new();
    for id in run_ids(p) {
        let (state, what, tokens, n) = match load_run(p, Some(&id)) {
            Ok((_, s, _)) => {
                let (state, what) = match &s.ended {
                    Some((o, w)) => (serde_json::to_value(o).expect("plain data"), w.clone()),
                    // Whoever works on it holds the lock.
                    None if Log::open(&runs_dir(p).join(&id)).is_err() => ("working".into(), String::new()),
                    None => ("interrupted".into(), String::new()),
                };
                (state, what, s.tokens, attempts(&s))
            }
            Err(e) => ("damaged".into(), e, 0, 0),
        };
        all.push(json!({"id": id, "state": state, "what": what, "tokens": tokens, "attempts": n}));
    }
    if json {
        json_out(&all);
    } else if all.is_empty() {
        out("No runs yet. `mantis prove` makes one.\n");
    } else {
        for r in all {
            let state = r["state"].as_str().unwrap_or_default();
            let what = line(r["what"].as_str().unwrap_or_default(), 100);
            let n = r["attempts"].as_u64().unwrap_or(0) as usize;
            out(&format!(
                "{}  {state:<12} {:>12}  {what}\n",
                r["id"].as_str().unwrap_or_default(),
                plural(n, "attempt")
            ));
        }
    }
    Ok(YES)
}

fn report(p: &Project, a: ReportArgs) -> Result<u8, String> {
    let (id, s, blobs) = load_run(p, a.run.as_deref())?;
    let r = Report::of_run(&id, &s, &blobs)?;
    let text = match a.format {
        Form::Md => r.markdown(),
        Form::Json => r.json(),
        Form::Html => r.html(),
    };
    match a.output {
        Some(f) => {
            // `write_atomic` needs a folder to put its new file into.
            let f = if f.parent().is_some_and(|p| p.as_os_str().is_empty()) { Path::new(".").join(f) } else { f };
            write_atomic(&f, text.as_bytes())?;
        }
        None => out(&text),
    }
    Ok(YES)
}

fn make_bundle(p: &Project, a: BundleArgs, tools: &Tools) -> Result<u8, String> {
    leave_on_interrupt();
    let pinned = p.approved_task()?;
    let backend = tools.backend(&pinned.task.backend)?;
    let given = verify::given(backend, &pinned.task);
    let to = a.output.clone().unwrap_or_else(|| {
        let plain: String = pinned
            .task
            .name
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' { c } else { '-' })
            .collect();
        PathBuf::from(format!("{plain}.mantis"))
    });
    // Before the checker works for some time.
    bundle::may_write(&to, a.force)?;
    let mut run = None;
    let candidate = match &a.candidate {
        Some(f) => candidate_at(p, f, given)?,
        None => {
            let mut found = None;
            let ids = a.run.clone().map_or_else(|| run_ids(p).into_iter().rev().collect(), |r| vec![r]);
            for id in ids {
                let (id, s, blobs) = load_run(p, Some(&id))?;
                if let Some(Event::Checked { candidate, .. }) = &s.winner
                    && s.task == pinned.hash()
                {
                    found = Some(blobs.get_json(candidate)?);
                    run = Some((id, s, blobs));
                    break;
                }
            }
            // Code that is given may need no run and no candidate.
            if found.is_none() && a.run.is_none() && given.is_some() && !p.root.join(CANDIDATE).exists() {
                found = Some(candidate_at(p, Path::new(CANDIDATE), given)?);
            }
            found.ok_or(
                "no run has a proof for the task as it is approved now. `mantis prove` looks for one, and `--candidate DIR` \
                 takes a candidate of your own",
            )?
        }
    };
    // The transcript says it was proved. That is not enough: it is checked again, now.
    let candidate = verify::clean(&pinned, &candidate, given.is_some()).unwrap_or(candidate);
    let v = verify::check(backend, &pinned, &candidate, room(p, None)).map_err(|f| f.0)?;
    let Verdict::Proved(proof) = &v else {
        show_verdict(&Look::new(std::io::stdout().is_terminal()), &pinned, given, &v);
        eprintln!("mantis: no bundle: only what is proved can be packed");
        return Ok(if matches!(v, Verdict::Forbidden { .. }) { PERSON } else { NO });
    };
    let mut transcript = Files::new();
    let mut r = Report::of_verdict(&pinned, &candidate, &v);
    if let Some((id, s, blobs)) = &run {
        r.run = Report::of_run(id, s, blobs)?.run;
        if !a.no_transcript {
            transcript = bundle::transcript(&runs_dir(p).join(id))?;
        }
    }
    let approval = p.approval()?;
    let files =
        bundle::make(&pinned, &candidate, proof, Extra { approval: approval.as_ref(), report: &r, given, transcript })?;
    bundle::write(&to, &files, a.force)?;
    out(&format!(
        "{}: {}, {} proved.\nWhoever gets it checks it with\n  mantis recheck --task-hash {} {}\n",
        to.display(),
        plural(files.len(), "file"),
        plural(proof.obligations.len(), "obligation"),
        pinned.hash(),
        to.display()
    ));
    Ok(YES)
}

fn recheck(a: RecheckArgs, tools: &Tools) -> Result<u8, String> {
    leave_on_interrupt();
    let spec = a.spec.as_ref().map(|d| read_tree(d, true)).transpose()?;
    let expect = Expect { task_hash: a.task_hash.clone(), spec, memory_mb: a.memory_mb };
    let r = bundle::recheck(&a.bundle, &tools.backends, &expect, a.time)?;
    let code = match (r.proved, r.expected) {
        (false, _) => NO,
        (true, false) => PERSON,
        (true, true) => YES,
    };
    if a.json {
        json_out(&r);
        return Ok(code);
    }
    let l = Look::new(std::io::stdout().is_terminal());
    let given = verify::given(tools.backend(&r.pinned.task.backend)?, &r.pinned.task);
    if let Some(p) = &r.proof {
        show_verdict(&l, &r.pinned, given, &Verdict::Proved(p.clone()));
        out("\n");
    }
    r.notes.iter().for_each(|n| out(&format!("Note: {}\n", line(n, 1000))));
    if !r.proved {
        out(&format!("{}:\n", l.bad("This bundle is not to be trusted")));
        r.problems.iter().for_each(|p| out(&format!("- {}\n", clean(p))));
    } else if r.expected {
        out(&format!("{}: the candidate in the bundle meets the specification you expect.\n", l.good("Confirmed")));
    } else {
        out(&format!(
            "The candidate meets the specification in the bundle. Whether that says what you want, only you can tell: read {}. \
             {}If it is right, run this again with\n  --task-hash {}\nor compare it with your own copy with --spec DIR. Until then \
             the exit status is {PERSON}.\n",
            a.bundle.join("spec").display(),
            if r.pinned.axioms.is_empty() {
                String::new()
            } else {
                format!("It takes these axioms for granted: {}. ", line(&r.pinned.axioms.join(", "), 1000))
            },
            r.task_hash
        ));
    }
    Ok(code)
}

fn lemmas(here: &Path, c: LemmaCommand) -> Result<u8, String> {
    let path = match Project::find(here) {
        Ok(p) => p.lemma_store().ok_or("the lemmas are switched off in this project")?,
        Err(_) => home().ok_or("there is no home folder; set MANTIS_HOME")?.join("lemmas.db"),
    };
    let mut store = Store::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let say = |e: mantis_lemmas::Error| e.to_string();
    let short = |all: &[mantis_lemmas::Lemma]| {
        for m in all {
            let e = &m.entry;
            out(&format!(
                "{:>5}  {:<7} {:<7} {}  {}\n",
                m.id,
                e.backend,
                e.kind.word(),
                line(&e.name, 60),
                line(&e.statement, 100)
            ));
        }
    };
    match c {
        LemmaCommand::Search { query, backend, limit, json } => {
            let found = store.search(&query.join(" "), backend.as_deref(), limit).map_err(say)?;
            if json {
                json_out(&found);
            } else if found.is_empty() {
                out("Nothing found.\n");
            } else {
                short(&found);
            }
            return Ok(if found.is_empty() { NO } else { YES });
        }
        LemmaCommand::List { backend } => {
            let all = store.list(backend.as_deref(), usize::MAX).map_err(say)?;
            if all.is_empty() {
                eprintln!(
                    "No lemmas yet. `mantis prove` keeps those of a proof, and `mantis lemmas add` one of your own."
                );
            }
            short(&all)
        }
        LemmaCommand::Show { id } => {
            let m = store.get(id).map_err(say)?.ok_or_else(|| format!("there is no lemma {id}"))?;
            let e = m.entry;
            out(&format!("{} ({}, {})\n", clean(&e.name), clean(&e.backend), e.kind.word()));
            if !e.origin.is_empty() {
                out(&format!("From {}\n", clean(&e.origin)));
            }
            out(&format!("{}\n\n{}\n", clean(&e.statement), clean(&e.text)));
        }
        LemmaCommand::Add { backend, name, about, file } => {
            let text = read_text(&file, mantis_lemmas::MAX_TEXT as u64)?;
            let origin = "added by hand".into();
            let e = Entry { backend, name, kind: Kind::Idiom, statement: about, text, origin };
            match store.add(&e).map_err(say)? {
                Some(id) => out(&format!("Kept as {id}.\n")),
                None => out("This text is there already.\n"),
            }
        }
        LemmaCommand::Remove { id } => {
            if !store.remove(id).map_err(say)? {
                return Err(format!("there is no lemma {id}"));
            }
        }
        LemmaCommand::Export => {
            for m in store.list(None, usize::MAX).map_err(say)? {
                out(&(serde_json::to_string(&m.entry).expect("plain data") + "\n"));
            }
        }
        LemmaCommand::Import { file } => {
            let (mut new, mut all) = (0, 0);
            for (n, l) in read_text(&file, 256 * 1024 * 1024)?.lines().enumerate() {
                if l.trim().is_empty() {
                    continue;
                }
                let mut e: Entry = serde_json::from_str(l).map_err(|e| format!("line {}: {e}", n + 1))?;
                // Proven elsewhere, by whoever says so.
                e.kind = Kind::Idiom;
                e.origin = line(&format!("imported; {}", e.origin), 300);
                all += 1;
                new += usize::from(store.add(&e).map_err(say)?.is_some());
            }
            out(&format!("{new} of {all} were new.\n"));
        }
    }
    Ok(YES)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_findings_are_broken_at_spaces() {
        assert_eq!(wrapped("one two three", 7, 2), "one two\n  three");
        assert_eq!(wrapped("a word that-is-too-long x", 6, 0), "a word\nthat-is-too-long\nx");
        // What stands below each other on purpose stays there.
        assert_eq!(wrapped("a\n  ^ here", 9, 1), "a\n   ^ here");
        assert_eq!(wrapped("all of it", usize::MAX, 3), "all of it");
    }

    #[test]
    fn everything_has_a_help_text() {
        fn look(c: &clap::Command, path: &str) {
            let path = format!("{path} {}", c.get_name());
            assert!(c.get_about().is_some(), "{path}");
            for a in c.get_arguments() {
                assert!(a.get_help().is_some(), "{path}: {}", a.get_id());
            }
            c.get_subcommands().for_each(|c| look(c, &path));
        }
        Cli::command().debug_assert();
        look(&Cli::command(), "");
    }
}
