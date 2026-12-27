//! The way of a candidate through the gate.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

use mantis_core::{Candidate, Failure, Limits, Obligation, Outcome, Proof, Task, Trusted, Verdict, sha256};
use mantis_run::{Containment, Done, Ended, Folder, Job, containment};
use serde::Deserialize;

use crate::messages::{self, Message};
use crate::options::Options;
use crate::text::{self, Modules, Refusal};
use crate::toolchain::{self, Kind, Second, Toolchain};
use crate::twin::Twin;

const GATE: &str = include_str!("../lean/Gate.lean");
/// What differs between versions of Lean. The first that compiles is the right one.
const SHIMS: [&str; 2] = [include_str!("../lean/ShimNew.lean"), include_str!("../lean/ShimOld.lean")];
const MAIN: &str = include_str!("../lean/Main.lean");
const OWN: [(&str, &str); 6] = [
    ("Gate.lean", GATE),
    ("Main.lean", MAIN),
    ("Probe.lean", include_str!("../lean/Probe.lean")),
    ("ProbeMain.lean", include_str!("../lean/ProbeMain.lean")),
    ("Fuzz.lean", include_str!("../lean/Fuzz.lean")),
    ("FuzzMain.lean", include_str!("../lean/FuzzMain.lean")),
];

/// The most that is read of the text of an export.
const EXPORT_BYTES: usize = 512 << 20;

fn io(path: &Path) -> impl Fn(std::io::Error) -> Failure {
    move |e| Failure(format!("{}: {e}", path.display()))
}

pub fn write(path: &Path, text: &str) -> Result<(), Failure> {
    if let Some(p) = path.parent() {
        std::fs::create_dir_all(p).map_err(io(p))?;
    }
    std::fs::write(path, text).map_err(io(path))
}

/// Where Lean and compiled libraries are, if not where the environment says, and what every task may use.
#[derive(Clone, Debug, Default)]
pub struct Setup {
    /// The folder of a toolchain.
    pub toolchain: Option<PathBuf>,
    /// Folders with compiled modules, beside those of `MANTIS_LEAN_PATH`.
    pub libraries: Vec<PathBuf>,
    /// Allowed beside what `lean.json` allows.
    pub options: Options,
    pub known: Option<Known>,
}

/// What a program that was translated to Lean may use of the library of the translator, which describes that of its
/// language: only what has been compared with the original.
#[derive(Clone, Copy, Debug)]
pub struct Known {
    /// The modules of the library are at and below this one.
    pub library: &'static str,
    /// What of it may be used, one name in each line.
    pub names: &'static str,
}

/// Lean text that a translator made from a program of the candidate. The candidate's own Lean files come after it
/// and cannot change it.
#[derive(Clone, Debug)]
pub struct Program {
    /// The module `Program`. Its declarations stand in the namespace `program`.
    pub lean: String,
    pub twin: Twin,
    /// What it was made from and by, for the evidence.
    pub origin: BTreeMap<String, String>,
}

/// Lean with the programs of Mantis, compiled once for the life of this object.
pub struct Tools {
    setup: Setup,
    pub lean: Toolchain,
    pub second: Option<Second>,
    folder: Folder,
    /// The compiled judge and its hashes.
    gate: Vec<(PathBuf, String)>,
    shim: &'static str,
    probe: OnceLock<Result<(PathBuf, String), Failure>>,
    fuzz: OnceLock<Result<(PathBuf, String), Failure>>,
    trusted: OnceLock<Result<Vec<Trusted>, String>>,
    specs: Mutex<BTreeMap<String, Arc<Spec>>>,
    /// The last programs, by their texts.
    programs: Mutex<Vec<(String, Given)>>,
}

/// How many programs are kept. An agent asks about the same one many times.
const PROGRAMS: usize = 6;

/// A specification that Lean has accepted.
#[derive(Clone)]
pub struct Spec {
    pub options: Options,
    pub modules: Arc<Modules>,
    /// Where its modules are compiled, and those made from a program.
    pub compiled: Vec<PathBuf>,
    /// The text for the judge. It is kept here, where no candidate can reach it.
    export: Arc<Vec<u8>>,
    pub fields: Vec<Asked>,
    pub messages: Vec<Message>,
    program: Option<Given>,
}

/// What came out of a translator, after the specification and before the candidate.
#[derive(Clone)]
struct Given {
    modules: Arc<Modules>,
    /// Paths and texts.
    files: BTreeMap<String, String>,
    origin: BTreeMap<String, String>,
    export: Arc<Vec<u8>>,
    /// Goes when nobody uses the program any more.
    folder: Arc<tempfile::TempDir>,
}

impl Given {
    fn compiled(&self) -> PathBuf {
        self.folder.path().join("to")
    }
}

/// A field of `Spec.Required`.
#[derive(Clone, Debug, Deserialize)]
pub struct Asked {
    pub name: String,
    /// A claim, not a function or a type.
    pub proof: bool,
}

impl Spec {
    pub fn see(&self) -> Vec<&Path> {
        self.compiled.iter().map(|p| &**p).collect()
    }
}

#[derive(Deserialize)]
#[serde(tag = "result", rename_all = "snake_case")]
enum Answer {
    Accepted {
        #[serde(default)]
        fields: serde_json::Value,
    },
    Forbidden {
        what: String,
    },
    Failed {
        what: String,
    },
    Broken {
        what: String,
    },
}

#[derive(Deserialize)]
struct Shown {
    name: String,
    proof: bool,
    axioms: Vec<String>,
    millis: u64,
}

/// The messages of all files, or those up to the first with an error, and what else is known about it.
pub type Compiled = Result<Vec<Message>, (Vec<Message>, String)>;

/// A step that did not go well: about the candidate, or about the machine.
pub enum Stop {
    No(Box<Verdict>),
    Broken(Failure),
}

impl From<Failure> for Stop {
    fn from(f: Failure) -> Stop {
        Stop::Broken(f)
    }
}

pub fn rejected(name: &str, why: &str, feedback: impl Into<String>) -> Stop {
    Stop::No(Box::new(Verdict::Rejected {
        obligations: vec![Obligation { name: name.into(), outcome: Outcome::Unknown(why.into()), millis: 0 }],
        feedback: feedback.into(),
    }))
}

pub fn see<'a>(first: &'a Path, spec: &'a Spec) -> Vec<&'a Path> {
    std::iter::once(first).chain(spec.compiled.iter().map(|p| &**p)).collect()
}

impl Tools {
    pub fn new(mut setup: Setup) -> Result<Tools, Failure> {
        let lean = toolchain::find(setup.toolchain.as_deref())?;
        if let Some(p) = std::env::var_os("MANTIS_LEAN_PATH") {
            setup.libraries.extend(std::env::split_paths(&p).filter(|p| !p.as_os_str().is_empty()));
        }
        let folder = Folder::new("mantis-lean-").map_err(|e| Failure(format!("no folder for temporary files: {e}")))?;
        let mut tools = Tools {
            setup,
            lean,
            second: None,
            folder,
            gate: Vec::new(),
            shim: "",
            probe: OnceLock::new(),
            fuzz: OnceLock::new(),
            trusted: OnceLock::new(),
            specs: Mutex::new(BTreeMap::new()),
            programs: Mutex::new(Vec::new()),
        };
        let dir = tools.gate_folder();
        for (name, text) in OWN {
            write(&dir.join(name), text)?;
        }
        for text in SHIMS {
            write(&dir.join("Shim.lean"), text)?;
            tools.shim = text;
            if let Ok(shim) = tools.compile_own("Shim") {
                tools.gate.push(shim);
                break;
            }
        }
        let gate = tools.compile_own("Gate")?;
        tools.gate.push(gate);
        let format = tools.shim.split("def format := \"").nth(1).and_then(|s| s.split('"').next()).unwrap_or_default();
        tools.second = toolchain::second(&tools.lean, format);
        Ok(tools)
    }

    pub fn gate_folder(&self) -> PathBuf {
        self.folder.path().join("gate")
    }

    fn compile_own(&self, name: &str) -> Result<(PathBuf, String), Failure> {
        let dir = self.gate_folder();
        let to = dir.join(format!("{name}.olean"));
        let mut job = self.job(&dir, &[&dir]).arg("-o").arg(&to).arg(format!("{name}.lean"));
        job.write = vec![dir.clone()];
        job.time = std::time::Duration::from_secs(300);
        let done = self.start(&job)?;
        if !done.ok() {
            let text = String::from_utf8_lossy(&done.stdout).into_owned();
            return Err(Failure(format!(
                "Lean {} does not compile {name}.lean, a part of Mantis: {} {}",
                self.lean.version(),
                done.stopped(&job).unwrap_or_default(),
                messages::cut(&text, 2000)
            )));
        }
        let hash = sha256(&std::fs::read(&to).map_err(io(&to))?);
        Ok((to, hash))
    }

    /// Makes the program that shows goals ready. It takes some seconds, once.
    pub fn need_probe(&self) -> Result<(), Failure> {
        self.probe.get_or_init(|| self.compile_own("Probe")).clone().map(drop)
    }

    pub fn need_fuzz(&self) -> Result<(), Failure> {
        self.fuzz.get_or_init(|| self.compile_own("Fuzz")).clone().map(drop)
    }

    /// Whether somebody has changed the compiled programs since.
    fn untouched(&self) -> Result<(), Failure> {
        for (path, hash) in &self.gate {
            if sha256(&std::fs::read(path).map_err(io(path))?) != *hash {
                return Err(Failure(format!("{} was changed from outside while Mantis ran", path.display())));
            }
        }
        Ok(())
    }

    pub fn trusted(&self) -> Result<Vec<Trusted>, Failure> {
        self.trusted
            .get_or_init(|| {
                let mut all = self.lean.trusted()?;
                for dir in &self.setup.libraries {
                    let tops = tops(dir);
                    let tops: Vec<&str> = tops.iter().map(|s| &**s).collect();
                    let what = format!("the compiled library {}", tops.join(", "));
                    all.push(toolchain::library(&what, "as found", dir, &tops)?);
                }
                all.push(Trusted {
                    what: "Mantis, the programs Shim.lean and Gate.lean that give the kernel what it checks".into(),
                    version: env!("CARGO_PKG_VERSION").into(),
                    sha256: Some(sha256(format!("{}{GATE}", self.shim).as_bytes())),
                });
                all.extend(self.second.iter().map(|s| s.trusted.clone()));
                Ok(all)
            })
            .clone()
            .map_err(Failure)
    }

    /// A run of Lean that sees the toolchain and these folders of compiled modules.
    pub fn job(&self, cwd: &Path, path: &[&Path]) -> Job {
        let mut job = Job::new(self.lean.lean(), cwd);
        let libraries = &self.setup.libraries;
        let all: Vec<PathBuf> = path.iter().map(|p| p.to_path_buf()).chain(libraries.iter().cloned()).collect();
        job.env.push(("LEAN_PATH".into(), std::env::join_paths(&all).unwrap_or_default()));
        // Without it Lean starts itself to ask where it lives.
        job.env.push(("LEAN_SYSROOT".into(), self.lean.root.clone().into()));
        job.env.push(("LEAN_NUM_THREADS".into(), "2".into()));
        job.read.push(self.lean.root.clone());
        job.read.push(cwd.to_path_buf());
        job.read.extend(all.into_iter().filter(|p| p.exists()));
        job
    }

    pub fn limited(&self, mut job: Job, limits: &Limits) -> Job {
        job.time = limits.time;
        job.memory_mb = limits.memory_mb;
        job
    }

    pub fn start(&self, job: &Job) -> Result<Done, Failure> {
        mantis_run::run(job).map_err(Failure)
    }

    /// One of the programs in the gate folder.
    pub fn program(&self, main: &str, path: &[&Path], args: &[&str], limits: &Limits) -> Job {
        let gate = self.gate_folder();
        let mut all: Vec<&Path> = vec![&gate];
        all.extend(path);
        let mut job = self.limited(self.job(&gate, &all), limits);
        job.args = ["--run", main].iter().chain(args).map(OsString::from).collect();
        job.output_bytes = EXPORT_BYTES;
        job
    }

    /// Compiles modules in order. The messages of the first one with an error, or of all.
    pub fn compile(
        &self,
        source: &Path,
        to: &Path,
        see: &[&Path],
        modules: &Modules,
        limits: &Limits,
    ) -> Result<Compiled, Failure> {
        std::fs::create_dir_all(to).map_err(io(to))?;
        let mut all = Vec::new();
        for (module, path) in &modules.order {
            let olean = to.join(format!("{}.olean", module.replace('.', "/")));
            if let Some(p) = olean.parent() {
                std::fs::create_dir_all(p).map_err(io(p))?;
            }
            let mut dirs = vec![to];
            dirs.extend(see);
            let mut job = self.limited(self.job(source, &dirs), limits);
            job.args = vec!["--json".into(), "-j2".into(), format!("-M{}", limits.memory_mb).into()];
            if module.split('.').next() != Some("Solution") {
                // In a specification or a translated program, a name with a typing error would become "for all" of
                // something.
                job.args.push("-DautoImplicit=false".into());
            }
            job.args.push("-o".into());
            job.args.push(olean.clone().into());
            job.args.push(path.into());
            job.write = vec![to.to_path_buf()];
            let done = self.start(&job)?;
            let file = std::fs::read_to_string(source.join(path)).unwrap_or_default();
            let mut found = messages::parse(path, &file, &done.stdout);
            let bad = !done.ok() || !olean.is_file() || found.iter().any(|m| m.is_error());
            all.append(&mut found);
            if bad {
                let why = done.stopped(&job).unwrap_or_else(|| {
                    let e = String::from_utf8_lossy(&done.stderr).into_owned();
                    if all.iter().any(|m| m.is_error()) { String::new() } else { messages::cut(&e, 1500) }
                });
                return Ok(Err((all, why)));
            }
        }
        Ok(Ok(all))
    }

    /// Compiles the specification and lets the judge see it, or takes what is known from the last time.
    pub fn spec(&self, task: &Task, limits: &Limits) -> Result<Result<Arc<Spec>, String>, Failure> {
        let key = mantis_core::hash_files(&task.spec);
        if let Some(s) = self.specs.lock().ok().and_then(|m| m.get(&key).cloned()) {
            return Ok(Ok(s));
        }
        let mut options = match Options::of(task) {
            Ok(o) => o,
            Err(e) => return Ok(Err(e)),
        };
        options.imports.extend(self.setup.options.imports.iter().cloned());
        options.axioms.extend(self.setup.options.axioms.iter().cloned());
        options.noncomputable |= self.setup.options.noncomputable;
        let mut files = BTreeMap::new();
        for (path, content) in &task.spec {
            if path == crate::options::FILE {
                continue;
            }
            if !mantis_core::safe_path(path) {
                return Ok(Err(format!("{path}: this is not a path Mantis writes to")));
            }
            files.insert(path.clone(), text::without_comments(content));
        }
        let modules = match text::modules("Spec", &files) {
            Ok(m) => m,
            Err(e) => return Ok(Err(e)),
        };
        if let Some(m) = modules.outside.iter().find(|m| !options.may_import(m)) {
            return Ok(Err(format!("the specification imports {m}, which lean.json does not allow under \"imports\"")));
        }
        for (path, content) in &files {
            if let Some(w) = ["sorry", "admit"].iter().find(|w| text::has_word(content, w)) {
                return Ok(Err(format!("{path}: a specification cannot have a hole (`{w}`)")));
            }
        }
        // Two threads may do this at once for the same specification, so each has a folder of its own.
        let dir = tempfile::Builder::new()
            .prefix("spec-")
            .tempdir_in(self.folder.path())
            .map_err(|e| Failure(format!("no folder for temporary files: {e}")))?
            .keep();
        let (source, compiled) = (dir.join("from"), dir.join("to"));
        for (path, content) in &files {
            write(&source.join(path), content)?;
        }
        let messages = match self.compile(&source, &compiled, &[], &modules, limits)? {
            Ok(m) => m,
            Err((m, why)) => return Ok(Err(messages::errors(&m, &why, 4000))),
        };
        let job = self.program("Main.lean", &[&compiled], &["export", "Spec", "Spec"], limits);
        let done = self.start(&job)?;
        if !done.ok() {
            return Err(Failure(self.broke("the export of the specification", &job, &done)));
        }
        let export = done.stdout;
        let input = [&self.rules(&options, &[&modules])[..], &export].concat();
        let fields = match self.ask(&["judge-spec"], input, None, limits)? {
            Answer::Accepted { fields } => serde_json::from_value(fields).map_err(|e| Failure(e.to_string()))?,
            Answer::Forbidden { what } | Answer::Failed { what } | Answer::Broken { what } => return Ok(Err(what)),
        };
        let spec = Arc::new(Spec {
            options,
            modules: Arc::new(modules),
            compiled: vec![compiled],
            export: Arc::new(export),
            fields,
            messages,
            program: None,
        });
        if let Ok(mut m) = self.specs.lock() {
            m.insert(key, spec.clone());
        }
        Ok(Ok(spec))
    }

    fn broke(&self, what: &str, job: &Job, done: &Done) -> String {
        let e = String::from_utf8_lossy(&done.stderr).into_owned();
        format!("{what} did not work: {} {}", done.stopped(job).unwrap_or_default(), messages::cut(&e, 1500))
    }

    fn rules(&self, options: &Options, parts: &[&Modules]) -> Vec<u8> {
        let mut imports: BTreeSet<&str> = ["Init"].into();
        for m in parts {
            let own = |s: &str| ["Spec", "Program"].contains(&s.split('.').next().unwrap_or_default());
            imports.extend(m.outside.iter().map(|s| &**s).filter(|s| !own(s)));
        }
        let j = serde_json::json!({
            "axioms": options.all_axioms(), "noncomputable": options.noncomputable, "imports": imports });
        format!("{j}\n").into_bytes()
    }

    /// Asks the judge. It sees the toolchain, the gate folder and its input, and nothing a candidate wrote but text.
    fn ask(&self, args: &[&str], input: Vec<u8>, full: Option<&Path>, limits: &Limits) -> Result<Answer, Failure> {
        self.untouched()?;
        let mut job = self.program("Main.lean", &[], args, limits);
        job.stdin = input;
        job.write = full.map(Path::to_path_buf).into_iter().collect();
        let done = self.start(&job)?;
        if done.ended == Ended::Time || done.ended == Ended::Memory {
            let why = done.stopped(&job).unwrap_or_default();
            return Ok(Answer::Failed { what: format!("the kernel did not finish: {why}. Make the proof smaller.") });
        }
        if !done.ok() {
            let why = String::from_utf8_lossy(&done.stderr).into_owned();
            if why.contains("Stack overflow") || why.contains("deep recursion") {
                return Ok(Answer::Failed {
                    what: "the kernel ran out of stack on this proof. Make it smaller.".into(),
                });
            }
            return Err(Failure(self.broke("the judge", &job, &done)));
        }
        serde_json::from_slice(&done.stdout).map_err(|e| Failure(format!("the judge gave no clear answer: {e}")))
    }

    pub fn check(
        &self,
        task: &Task,
        candidate: &Candidate,
        program: Option<&Program>,
        limits: &Limits,
    ) -> Result<Verdict, Failure> {
        self.check_with(task, candidate, program, limits, true)
    }

    fn check_with(
        &self,
        task: &Task,
        candidate: &Candidate,
        program: Option<&Program>,
        limits: &Limits,
        look: bool,
    ) -> Result<Verdict, Failure> {
        match self.steps(task, candidate, program, limits, look) {
            Ok(p) => Ok(Verdict::Proved(p)),
            Err(Stop::No(v)) => Ok(*v),
            Err(Stop::Broken(f)) => Err(f),
        }
    }

    /// The specification, and after it the translated program with its functions under the names that are asked for.
    pub fn with_program(&self, spec: &Spec, program: &Program, limits: &Limits) -> Result<Spec, Stop> {
        let mut names = "import Program\n\nnoncomputable section\n\n".to_string();
        for f in spec.fields.iter().filter(|f| !f.proof) {
            names += &format!("def Solution.{0} := @program.{0}\n", f.name);
        }
        let key = sha256([&*program.lean, "\0", &program.twin.lean, "\0", &names].concat().as_bytes());
        let kept =
            self.programs.lock().ok().and_then(|all| all.iter().find(|(k, _)| *k == key).map(|(_, g)| g.clone()));
        let given = match kept {
            Some(g) => Given { origin: program.origin.clone(), ..g },
            None => {
                let g = self.compile_program(spec, program, names, limits)?;
                if let Ok(mut all) = self.programs.lock() {
                    all.push((key, g.clone()));
                    let more = all.len().saturating_sub(PROGRAMS);
                    all.drain(..more);
                }
                g
            }
        };
        let mut with = spec.clone();
        with.compiled.push(given.compiled());
        with.program = Some(given);
        Ok(with)
    }

    fn compile_program(&self, spec: &Spec, program: &Program, names: String, limits: &Limits) -> Result<Given, Stop> {
        let files: BTreeMap<String, String> =
            [("Program.lean".to_string(), program.lean.clone()), ("Program/Names.lean".to_string(), names)].into();
        // `Names` stands above `Program`, so the order is given here and not found.
        let outside = text::imports("Program.lean", &text::without_comments(&program.lean))
            .map_err(|e| Failure(format!("the translated program is not as expected: {e}")))?;
        if let Some(m) = outside.iter().find(|m| !spec.options.may_import(m)) {
            return Err(Failure(format!("the translated program imports {m}, which is not expected")).into());
        }
        let modules = Modules {
            order: vec![
                ("Program".into(), "Program.lean".into()),
                ("Program.Names".into(), "Program/Names.lean".into()),
            ],
            outside: outside.into_iter().collect(),
        };
        let mut given = Given {
            modules: Arc::new(modules),
            files,
            origin: program.origin.clone(),
            export: Arc::default(),
            folder: Arc::new(self.program_folder()?),
        };
        let (source, compiled) = (given.folder.path().join("from"), given.compiled());
        for (path, content) in &given.files {
            // Without comments, as everything else, so that a word that was passed over in one is not there at all.
            write(&source.join(path), &text::without_comments(content))?;
        }
        if let Err((m, why)) = self.compile(&source, &compiled, &spec.see(), &given.modules, limits)? {
            let mut text = messages::errors(&m, &why, 4000);
            if m.iter().any(|m| m.is_error() && m.path == "Program/Names.lean") {
                let names: Vec<&str> = spec.fields.iter().filter(|f| !f.proof).map(|f| &*f.name).collect();
                text += &format!("\nThe program has to define: {}.", names.join(", "));
            } else if self.compile_twin(&program.twin, limits)?.1.is_ok() {
                text += "\nWith other names in the program Lean accepts it. So a name in the program hides one that the \
                         translation uses: that of a variable, a function, a type, a field or a module. Rename it.";
            }
            return Err(rejected("Lean accepts the translated program", "there are errors", text));
        }
        if let Err(why) = self.unmistakable("Program", &compiled, &program.twin, limits)? {
            return Err(rejected("Lean takes every name in the program for what it is", "it does not", why));
        }
        if let Err(why) = self.known(spec, &compiled, limits)? {
            return Err(rejected("the translation does what Rust does", "that is not known", why));
        }
        let job = self.program("Main.lean", &[&compiled], &["export", "Program.Names", "Program"], limits);
        let done = self.start(&job)?;
        if !done.ok() {
            return Err(Failure(self.broke("the export of the translated program", &job, &done)).into());
        }
        given.export = Arc::new(done.stdout);
        Ok(given)
    }

    /// Compiles the second text in a folder of its own.
    fn compile_twin(&self, twin: &Twin, limits: &Limits) -> Result<(tempfile::TempDir, Compiled), Failure> {
        let dir = self.program_folder()?;
        write(&dir.path().join("from/Twin.lean"), &text::without_comments(&twin.lean))?;
        let order = vec![("Twin".to_string(), "Twin.lean".to_string())];
        let modules = Modules { order, outside: BTreeSet::new() };
        let done = self.compile(&dir.path().join("from"), &dir.path().join("to"), &[], &modules, limits)?;
        Ok((dir, done))
    }

    /// Whether Lean takes every name in the module, which is compiled in `folder`, for what the translator meant. The
    /// inner error is about the program.
    fn unmistakable(
        &self,
        module: &str,
        folder: &Path,
        twin: &Twin,
        limits: &Limits,
    ) -> Result<Result<(), String>, Failure> {
        let no = |text: String| {
            Ok(Err(format!("{}\nGive one of them another name in the program.", twin.mark.remove(&text).trim_end())))
        };
        let (dir, compiled) = self.compile_twin(twin, limits)?;
        if let Err((m, why)) = compiled {
            let text = messages::errors(&m, &why, 2000);
            return no(format!("Lean does not accept the program when its names are other ones:\n{text}"));
        }
        let see = [folder, &dir.path().join("to")];
        let mut job = self.program("Main.lean", &see, &["same", module, "Twin"], limits);
        for (a, b) in &twin.names {
            job.stdin.extend(format!("program.{a} program.{b}\n").into_bytes());
        }
        let done = self.start(&job)?;
        if !done.ok() {
            return Err(Failure(self.broke("the comparison of two translations", &job, &done)));
        }
        let said = String::from_utf8_lossy(&done.stdout).trim().to_string();
        if said.is_empty() { Ok(Ok(())) } else { no(said) }
    }

    /// Whether the functions that are asked for use only what is known to be right of the library of the translator. The
    /// program is compiled in `folder`. The inner error is about it.
    fn known(&self, spec: &Spec, folder: &Path, limits: &Limits) -> Result<Result<(), String>, Failure> {
        let Some(known) = &self.setup.known else { return Ok(Ok(())) };
        let mut job = self.program("Main.lean", &[folder], &["uses", "Program", known.library], limits);
        job.stdin = format!("{}\n---\n", known.names.trim_end()).into_bytes();
        for f in spec.fields.iter().filter(|f| !f.proof) {
            job.stdin.extend(format!("program.{}\n", f.name).into_bytes());
        }
        let done = self.start(&job)?;
        if !done.ok() {
            return Err(Failure(self.broke("the look at what the program uses", &job, &done)));
        }
        let said = String::from_utf8_lossy(&done.stdout).trim().to_string();
        Ok(if said.is_empty() { Ok(()) } else { Err(said) })
    }

    fn program_folder(&self) -> Result<tempfile::TempDir, Failure> {
        tempfile::Builder::new()
            .prefix("program-")
            .tempdir_in(self.folder.path())
            .map_err(|e| Failure(format!("no folder for temporary files: {e}")))
    }

    /// The candidate as Lean is to see it: looked at, without comments, in order.
    pub fn prepare(&self, spec: &Spec, candidate: &Candidate) -> Result<(BTreeMap<String, String>, Modules), Stop> {
        self.prepare_with(spec, candidate, true)
    }

    /// Without `look`, only the kernel run stands between a candidate and a verdict. The tests use that.
    fn prepare_with(
        &self,
        spec: &Spec,
        candidate: &Candidate,
        look: bool,
    ) -> Result<(BTreeMap<String, String>, Modules), Stop> {
        let mut files = BTreeMap::new();
        for (path, content) in &candidate.files {
            if !mantis_core::safe_path(path) {
                return Err(rejected(
                    "the files",
                    "a path is not allowed",
                    format!("{path}: this path is not allowed"),
                ));
            }
            let ours = ["Spec.lean", "Program.lean", crate::options::FILE].contains(&&**path);
            if ours || path.starts_with("Spec/") || path.starts_with("Program/") {
                return Err(Stop::No(Box::new(Verdict::Forbidden {
                    what: format!("the candidate brings its own {path}"),
                })));
            }
            let content = text::without_comments(content);
            match if look { text::look(path, &content) } else { Ok(()) } {
                Ok(()) => {}
                Err(Refusal::Forbidden(what)) => return Err(Stop::No(Box::new(Verdict::Forbidden { what }))),
                Err(Refusal::Refused(what)) => return Err(rejected("the text", "a word is not allowed", what)),
            }
            files.insert(path.clone(), content);
        }
        let modules =
            text::modules("Solution", &files).map_err(|e| rejected("the files", "they do not fit together", e))?;
        for m in &modules.outside {
            let given = spec.program.iter().flat_map(|p| &p.modules.order);
            if spec.modules.order.iter().chain(given).any(|(s, _)| s == m) || spec.options.may_import(m) || !look {
                continue;
            }
            let why = format!("`import {m}` is not allowed. A candidate may import Spec, Init, Std and its own files.");
            return Err(rejected("the imports", "a module is not allowed", why));
        }
        Ok((files, modules))
    }

    fn steps(
        &self,
        task: &Task,
        candidate: &Candidate,
        program: Option<&Program>,
        limits: &Limits,
        look: bool,
    ) -> Result<Proof, Stop> {
        let mut spec =
            self.spec(task, limits)?.map_err(|e| Failure(format!("the specification is not usable: {e}")))?;
        if let Some(p) = program {
            spec = Arc::new(self.with_program(&spec, p, limits)?);
        }
        let (files, modules) = self.prepare_with(&spec, candidate, look)?;
        let work = &limits.work;
        let (source, compiled, full) = (work.join("candidate"), work.join("compiled"), work.join("kernel"));
        for d in [&source, &compiled, &full] {
            if d.exists() {
                return Err(Failure(format!("{} is there already; a run needs an empty folder", d.display())).into());
            }
            std::fs::create_dir_all(d).map_err(io(d))?;
        }
        for (path, content) in &files {
            write(&source.join(path), content)?;
        }
        let messages = match self.compile(&source, &compiled, &spec.see(), &modules, limits)? {
            Ok(m) => m,
            Err((m, why)) => {
                let mut text = messages::errors(&m, &why, 5000);
                if let Some(g) = self.goal_of_failure(&spec, &source, &compiled, &m, limits) {
                    text += &g;
                }
                return Err(rejected("Lean accepts the files", "there are errors", text));
            }
        };
        if look
            && let Some((path, _)) = files.iter().find(|(_, t)| ["sorry", "admit"].iter().any(|w| text::has_word(t, w)))
        {
            let mut text = format!("{path}: the proof is not finished, there is a `sorry` or `admit` in it.\n");
            text += &self.goals_at_holes(&spec, &source, &compiled, &files, limits);
            return Err(rejected("the proof is complete", "it has a `sorry`", text));
        }

        let wanted: Vec<String> = spec.fields.iter().map(|f| format!("Solution.{}", f.name)).collect();
        let mut args = vec!["export", "Solution", "Solution"];
        args.extend(wanted.iter().map(|w| &**w));
        let job = self.program("Main.lean", &see(&compiled, &spec), &args, limits);
        let done = self.start(&job)?;
        if !done.ok() {
            let why = done.stopped(&job).unwrap_or_else(|| messages::cut(&String::from_utf8_lossy(&done.stderr), 800));
            return Err(rejected(
                "the export of the proof",
                "it did not work",
                format!("The proof cannot be read back: {why}"),
            ));
        }

        let mut parts = vec![&*spec.modules];
        parts.extend(spec.program.iter().map(|p| &*p.modules));
        parts.push(&modules);
        let mut input = self.rules(&spec.options, &parts);
        input.extend(&*spec.export);
        input.extend(b"---\n");
        if let Some(p) = &spec.program {
            input.extend(&*p.export);
            input.extend(b"---\n");
        }
        input.extend(&done.stdout);
        let export = full.join("solution.export");
        let path = export.to_str().ok_or_else(|| Failure("the work folder has a name that is not text".into()))?;
        let mut args = vec!["judge"];
        if self.second.is_some() {
            args.push(path);
        }
        let shown: Vec<Shown> = match self.ask(&args, input, Some(&full), limits)? {
            Answer::Accepted { fields } => serde_json::from_value(fields).map_err(|e| Failure(e.to_string()))?,
            Answer::Forbidden { what } => return Err(Stop::No(Box::new(Verdict::Forbidden { what }))),
            Answer::Failed { what } => return Err(rejected("the kernel accepts the claim", "it does not", what)),
            Answer::Broken { what } => return Err(rejected("the export of the proof", "it is damaged", what)),
        };
        // The judge names what it has checked; this is only against a mistake of ours.
        if shown.iter().map(|s| &s.name).ne(spec.fields.iter().map(|f| &f.name)) {
            return Err(Failure("the judge did not check what the specification asks for".into()).into());
        }

        let mut obligations: Vec<Obligation> = shown
            .iter()
            .map(|s| Obligation {
                name: if s.proof { s.name.clone() } else { format!("{} is a definition of the right type", s.name) },
                outcome: Outcome::Proved,
                millis: s.millis,
            })
            .collect();
        if let Some(second) = &self.second {
            obligations.push(self.ask_second(second, &full, &export, &spec, limits)?);
        }
        let axioms: BTreeSet<String> = shown.into_iter().flat_map(|s| s.axioms).collect();
        let mut evidence: BTreeMap<String, String> =
            task.spec.iter().map(|(p, t)| (format!("spec/{p}"), t.clone())).collect();
        evidence.extend(candidate.files.iter().map(|(p, t)| (format!("candidate/{p}"), t.clone())));
        if let Some(p) = &spec.program {
            evidence.extend(p.files.iter().map(|(p, t)| (format!("program/{p}"), t.clone())));
            evidence.extend(p.origin.clone());
        }
        evidence.insert("gate/Shim.lean".into(), self.shim.into());
        evidence.insert("gate/Gate.lean".into(), GATE.into());
        evidence.insert("gate/Main.lean".into(), MAIN.into());
        evidence.insert("recheck.sh".into(), self.recheck(&spec, &modules, &wanted));
        evidence.insert("transcript.txt".into(), messages::all(&messages));
        Ok(Proof {
            obligations,
            axioms: axioms.into_iter().collect(),
            assumptions: self.assumptions(&spec),
            trusted: self.trusted()?,
            evidence,
            recheck: vec!["sh".into(), "recheck.sh".into()],
        })
    }

    fn ask_second(
        &self,
        second: &Second,
        dir: &Path,
        export: &Path,
        spec: &Spec,
        limits: &Limits,
    ) -> Result<Obligation, Stop> {
        let mut job = self.limited(Job::new(&second.program, dir), limits);
        job.read = vec![dir.to_path_buf()];
        match second.kind {
            Kind::Nanoda => {
                let config = dir.join("nanoda.json");
                let j = serde_json::json!({
                    "export_file_path": export, "permitted_axioms": spec.options.all_axioms(),
                    "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
                    "num_threads": 2, "pp_declars": ["Mantis.solution"], "pp_to_stdout": true });
                write(&config, &j.to_string())?;
                job.args = vec![config.into()];
            }
            Kind::ConRon => job.args = vec!["--jobs=2".into(), export.into()],
        }
        let done = self.start(&job)?;
        let said = String::from_utf8_lossy(&done.stdout).into_owned();
        // con-ron names no declaration, but its file was written by the judge and ends with the claim.
        let seen = match second.kind {
            Kind::Nanoda => said.contains("Mantis.solution : Spec.Required"),
            Kind::ConRon => true,
        };
        let name = second.name();
        if done.ok() && seen {
            return Ok(Obligation {
                name: format!("a second kernel ({name}) accepts all of it, the library too"),
                outcome: Outcome::Proved,
                millis: done.millis,
            });
        }
        let why =
            done.stopped(&job).unwrap_or_else(|| messages::cut(&(said + &String::from_utf8_lossy(&done.stderr)), 1000));
        Err(rejected(
            &format!("a second kernel ({name}) accepts it too"),
            "it does not",
            format!(
                "The kernel of Lean accepts the proof, but the second kernel does not, so it does not count: {why}"
            ),
        ))
    }

    fn assumptions(&self, spec: &Spec) -> Vec<String> {
        let mut a = vec![
            "The claim is what the structure Spec.Required says, and nothing else: whether that is what was meant, only a \
             person can judge."
                .to_string(),
            "It is about the definitions as Lean understands them. A program compiled from them is as right as the \
             compiler of Lean and what it links to."
                .into(),
            "Nothing is said about running time, memory or side channels, unless Spec.Required speaks of them.".into(),
        ];
        if self.second.is_none() {
            a.push(
                "Only the kernel of Lean has checked the proof: no second kernel (nanoda or con-ron) was found.".into(),
            );
        }
        if let Containment::None(why) = containment() {
            a.push(format!(
                "The files of the candidate were elaborated without a sandbox ({why}). If they changed files of this \
                 machine meanwhile, the result may be wrong."
            ));
        }
        if !spec.options.axioms.is_empty() {
            a.push(format!("lean.json allows these further axioms: {}.", spec.options.axioms.join(", ")));
        }
        if spec.options.noncomputable {
            a.push("lean.json allows definitions that cannot be run.".into());
        }
        if !spec.options.imports.is_empty() {
            a.push(format!(
                "Compiled modules of {} were taken from MANTIS_LEAN_PATH as they are. The first kernel did not check them \
                 again{}.",
                spec.options.imports.join(", "),
                if self.second.is_some() { "; the second one did, as far as the proof needs them" } else { "" }
            ));
        }
        a
    }

    /// A script that needs only Lean. It is written for a person to read.
    fn recheck(&self, spec: &Spec, modules: &Modules, wanted: &[String]) -> String {
        let mut s = format!(
            "#!/bin/sh\n# Checks the proof again with Lean {} and nothing of Mantis but gate/.\n\
             # Compiling candidate/ runs code of its author. Do it where that does no harm.\n\
             # LEAN names the program; it must not be the one of elan if that would load another version.\n\
             set -eu\ncd \"$(dirname \"$0\")\"\nLEAN=\"${{LEAN:-lean}}\"\nout=\"$(mktemp -d)\"\n\
             trap 'rm -rf \"$out\"' EXIT\nmkdir \"$out/g\" \"$out/s\" \"$out/p\" \"$out/c\"\n\
             more=\"${{MANTIS_LEAN_PATH:-}}\"\n\
             (cd gate && \"$LEAN\" -o \"$out/g/Shim.olean\" Shim.lean)\n\
             (cd gate && LEAN_PATH=\"$out/g\" \"$LEAN\" -o \"$out/g/Gate.olean\" Gate.lean)\n",
            self.lean.version()
        );
        let mut build = |dir: &str, to: &str, path: &str, option: &str, m: &Modules| {
            for (module, file) in &m.order {
                let o = format!("{}.olean", module.replace('.', "/"));
                if let Some((d, _)) = o.rsplit_once('/') {
                    s += &format!("mkdir -p \"$out/{to}/{d}\"\n");
                }
                s += &format!(
                    "(cd {dir} && LEAN_PATH=\"{path}:$more\" \"$LEAN\" {option}-o \"$out/{to}/{o}\" {file})\n"
                );
            }
        };
        build("spec", "s", "$out/s", "-DautoImplicit=false ", &spec.modules);
        if let Some(p) = &spec.program {
            build("program", "p", "$out/p", "-DautoImplicit=false ", &p.modules);
        }
        build("candidate", "c", "$out/c:$out/p:$out/s", "", modules);
        s += "LEAN_PATH=\"$out/g:$out/s:$more\" \"$LEAN\" --run gate/Main.lean export Spec Spec > \"$out/spec\"\n";
        s += &format!(
            "LEAN_PATH=\"$out/g:$out/c:$out/p:$out/s:$more\" \"$LEAN\" --run gate/Main.lean export Solution Solution \\\n    {} > \"$out/candidate\"\n",
            wanted.iter().map(|w| format!("'{}'", w.replace('\'', "'\\''"))).collect::<Vec<_>>().join(" \\\n    ")
        );
        let mut parts = vec![&*spec.modules];
        let mut program = "";
        if let Some(p) = &spec.program {
            s += "LEAN_PATH=\"$out/g:$out/p:$more\" \"$LEAN\" --run gate/Main.lean export Program.Names Program > \"$out/program\"\n";
            parts.push(&p.modules);
            program = "cat \"$out/program\"; echo ---; ";
        }
        parts.push(modules);
        let rules = String::from_utf8_lossy(&self.rules(&spec.options, &parts)).trim().replace('\'', "'\\''");
        s += &format!(
            "answer=\"$( (printf '%s\\n' '{rules}'; cat \"$out/spec\"; echo ---; {program}cat \"$out/candidate\") |\n    \
             LEAN_PATH=\"$out/g:$more\" \"$LEAN\" --run gate/Main.lean judge)\"\n\
             echo \"$answer\"\ncase \"$answer\" in *'\"result\":\"accepted\"'*) echo 'The proof holds.';; \
             *) echo 'The proof does not hold.'; exit 1;; esac\n"
        );
        s
    }
}

/// The modules at the top of a folder with compiled files.
fn tops(dir: &Path) -> Vec<String> {
    let Ok(d) = std::fs::read_dir(dir) else { return Vec::new() };
    let names = d.filter_map(|e| {
        let e = e.ok()?;
        let name = e.file_name().into_string().ok()?;
        if e.path().is_dir() { Some(name) } else { name.strip_suffix(".olean").map(String::from) }
    });
    names.collect::<BTreeSet<String>>().into_iter().collect()
}

#[cfg(test)]
#[path = "cheats.rs"]
mod cheats;
