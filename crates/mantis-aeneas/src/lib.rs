//! Proofs in Lean about a Rust program as it is written.
//!
//! Charon reads the program with the front end of the Rust compiler, and Aeneas translates it to Lean functions. A
//! specification is `Spec.lean`, as for plain Lean: the functions that `structure Spec.Required` asks for are those of
//! the program, and its claims are about them. A candidate is `program.rs` with these functions and `Solution.lean`
//! with a theorem `Solution.x` for each claim `x`. The translation is made by Mantis for every check and stands
//! between the two, where the candidate cannot change it. Then all of it goes the way of `mantis-lean`.
//!
//! Needed are four folders, named by `MANTIS_AENEAS`, `MANTIS_AENEAS_RUST`, `MANTIS_AENEAS_LEAN` and
//! `MANTIS_AENEAS_MATHLIB`. docs/aeneas.md says what is in them and what has to be trusted.

mod llbc;
mod text;
mod tools;
mod translate;
mod written;

use std::sync::OnceLock;

use mantis_core::{Backend, Candidate, Counterexample, Failure, Limits, Obligation, Outcome, Task, Trusted, Verdict};
use mantis_lean::{At, GoalState, Known, LeanBackend, Options, Setup, Tried};
use translate::Translated;

pub use tools::{HOW_TO_GET, TESTED};

/// The file of a candidate that is translated.
pub const PROGRAM: &str = "program.rs";

struct Found {
    aeneas: tools::Aeneas,
    lean: LeanBackend,
}

/// Aeneas is looked for when it is first needed.
#[derive(Default)]
pub struct AeneasBackend {
    found: OnceLock<Result<Found, Failure>>,
}

/// Why there is no translation, in words for the agent.
enum Stop {
    No(Box<Verdict>),
    Broken(Failure),
}

impl From<Failure> for Stop {
    fn from(f: Failure) -> Stop {
        Stop::Broken(f)
    }
}

fn rejected(name: &str, why: &str, feedback: impl Into<String>) -> Stop {
    Stop::No(Box::new(Verdict::Rejected {
        obligations: vec![Obligation { name: name.into(), outcome: Outcome::Unknown(why.into()), millis: 0 }],
        feedback: feedback.into(),
    }))
}

fn words(v: &Verdict) -> String {
    match v {
        Verdict::Forbidden { what } => what.clone(),
        Verdict::Rejected { feedback, .. } => feedback.clone(),
        Verdict::Proved(_) => String::new(),
    }
}

impl AeneasBackend {
    pub fn new() -> AeneasBackend {
        AeneasBackend::default()
    }

    fn found(&self) -> Result<&Found, Failure> {
        let make = || {
            let aeneas = tools::find()?;
            translate::try_it(&aeneas)?;
            let lean = LeanBackend::with(Setup {
                toolchain: Some(aeneas.lean.clone()),
                libraries: aeneas.libraries.clone(),
                options: Options {
                    imports: ["Aeneas", "Mathlib", "Batteries"].map(String::from).to_vec(),
                    // Aeneas gives loops and recursion a meaning that Lean does not run.
                    noncomputable: true,
                    ..Options::default()
                },
                known: Some(Known { library: "Aeneas", names: tools::compared().1 }),
            });
            Ok(Found { aeneas, lean })
        };
        self.found.get_or_init(make).as_ref().map_err(Clone::clone)
    }

    /// The program in Lean, and what is left of the candidate for Lean.
    fn translated(
        &self,
        found: &Found,
        candidate: &Candidate,
        limits: &Limits,
    ) -> Result<(Translated, Candidate), Stop> {
        let mut files = candidate.files.clone();
        let Some(rust) = files.remove(PROGRAM) else {
            return Err(rejected("the files", "one is missing", format!("{PROGRAM} is missing")));
        };
        if let Some(p) = files.keys().find(|p| !p.ends_with(".lean")) {
            let why = format!("{p}: a candidate is {PROGRAM}, Solution.lean and files in Solution/");
            return Err(rejected("the files", "one does not belong here", why));
        }
        match text::look(PROGRAM, &rust) {
            Ok(Ok(())) => {}
            Ok(Err(why)) => return Err(rejected("the text of the program", "something is not allowed", why)),
            Err(what) => return Err(Stop::No(Box::new(Verdict::Forbidden { what }))),
        }
        let program = translate::translate(&found.aeneas, &rust, limits)?;
        Ok((program, Candidate { files }))
    }

    /// The goals in Solution.lean: at a line, or at its errors and holes.
    pub fn goal_state(
        &self,
        task: &Task,
        candidate: &Candidate,
        line: Option<u32>,
        limits: &Limits,
    ) -> Result<GoalState, Failure> {
        let found = self.found()?;
        match self.translated(found, candidate, limits) {
            Ok((t, c)) => found.lean.program_goal_state(task, &c, &t.program, line, limits),
            Err(Stop::No(v)) => Ok(GoalState { places: Vec::new(), note: words(&v) }),
            Err(Stop::Broken(f)) => Err(f),
        }
    }

    /// Tries a tactic in the place of a `sorry` in Solution.lean. The inner error is for the agent.
    pub fn check_tactic(
        &self,
        task: &Task,
        candidate: &Candidate,
        at: &At,
        tactic: &str,
        limits: &Limits,
    ) -> Result<Result<Tried, String>, Failure> {
        let found = self.found()?;
        match self.translated(found, candidate, limits) {
            Ok((t, c)) => found.lean.program_check_tactic(task, &c, &t.program, at, tactic, limits),
            Err(Stop::No(v)) => Ok(Err(words(&v))),
            Err(Stop::Broken(f)) => Err(f),
        }
    }
}

impl Backend for AeneasBackend {
    fn name(&self) -> &'static str {
        "aeneas"
    }

    fn available(&self) -> Result<Vec<Trusted>, Failure> {
        let found = self.found()?;
        let mut all = found.aeneas.trusted.clone();
        all.extend(found.lean.available()?);
        Ok(all)
    }

    fn check_spec(&self, task: &Task, limits: &Limits) -> Result<Result<Vec<String>, String>, Failure> {
        let found = self.found()?;
        let asked = match found.lean.asked(task, limits)? {
            Ok(a) => a,
            Err(e) => return Ok(Err(e)),
        };
        if !asked.iter().any(|a| !a.proof) {
            return Ok(Err("Spec.Required asks for no function of the program".into()));
        }
        if !asked.iter().any(|a| a.proof) {
            return Ok(Err("Spec.Required claims nothing about the program".into()));
        }
        let rust = |s: &str| {
            s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !s.starts_with(|c: char| c.is_ascii_digit())
        };
        if let Some(a) = asked.iter().find(|a| !a.proof && !rust(&a.name)) {
            return Ok(Err(format!("`{}` cannot be the name of a function in Rust", a.name)));
        }
        found.lean.check_spec(task, limits)
    }

    fn brief(&self, task: &Task) -> String {
        let mut s = include_str!("brief.md").to_string();
        for (path, text) in &task.spec {
            s += &format!("\n`{path}`, which you cannot change:\n\n```lean\n{}\n```\n", text.trim_end());
        }
        s
    }

    fn spec_guide(&self) -> String {
        include_str!("guide.md").into()
    }

    fn check(&self, task: &Task, candidate: &Candidate, limits: &Limits) -> Result<Verdict, Failure> {
        let found = self.found()?;
        let (Translated { program, heads }, rest) = match self.translated(found, candidate, limits) {
            Ok(x) => x,
            Err(Stop::No(v)) => return Ok(*v),
            Err(Stop::Broken(f)) => return Err(f),
        };
        let mut verdict = found.lean.check_program(task, &rest, &program, limits)?;
        match &mut verdict {
            Verdict::Proved(p) => {
                p.evidence.insert(format!("candidate/{PROGRAM}"), candidate.files[PROGRAM].clone());
                p.trusted.splice(0..0, found.aeneas.trusted.iter().cloned());
                let asked = found.lean.asked(task, limits)?.map_err(Failure)?;
                let functions = asked.iter().filter(|a| !a.proof).map(|a| match heads.get(&a.name) {
                    Some(h) => format!("`{h}`"),
                    None => format!("`{}`", a.name),
                });
                p.assumptions.extend(assumptions(&functions.collect::<Vec<_>>().join(", ")));
            }
            Verdict::Rejected { feedback, .. } if !feedback.is_empty() => {
                *feedback += &format!("\nThe program as Lean sees it:\n\n```lean\n{}\n```\n", shown(&program.lean));
            }
            _ => {}
        }
        Ok(verdict)
    }

    /// The functions of Aeneas have no compiled form that could be run on examples here.
    fn fuzz(
        &self,
        _task: &Task,
        _candidate: &Candidate,
        _runs: u64,
        _seed: u64,
        _limits: &Limits,
    ) -> Result<Option<Counterexample>, Failure> {
        Err(Failure("these claims cannot be run, so nothing was tried: what Aeneas makes of a program is for proofs and is not run".into()))
    }
}

/// `functions` are those that the claims are about, as they begin in Rust.
fn assumptions(functions: &str) -> Vec<String> {
    vec![
        format!(
            "The claims are about these functions of {PROGRAM}: {functions}. In Lean, what a function changes through \
             `&mut` is a part of its result, so look here whether they are the functions that you want."
        ),
        "The claims are about the Lean text that Aeneas made of program.rs. That it means the same as the program is \
         trusted: neither Lean nor Mantis checks the translation."
            .into(),
        "What the program uses of the standard library of Rust is described by the Lean library of Aeneas. Everything that \
         it uses has given the same as Rust's own in the calls that Mantis has compared. That it does so in every call is \
         trusted."
            .into(),
        "The program is built with overflow checks. Arithmetic that overflows is then a panic, and the translation has it as \
         one. A claim that a function succeeds says that nothing overflows, and holds in a build without the checks too. A \
         claim that begins with \"if it returns\" need not hold there."
            .into(),
        "There is enough memory. Nothing is said about running out of memory or stack, which includes the panic of a `Vec` \
         that would have more than `isize::MAX` bytes. Nor is anything said about running time or side channels."
            .into(),
    ]
}

/// The part that the agent needs: from the first declaration on.
fn shown(lean: &str) -> String {
    let from = lean.find("\nnamespace ").map_or(0, |i| i + 1);
    let text = &lean[from..];
    match text.char_indices().nth(6000) {
        Some((i, _)) => format!("{}\n-- (cut here)", &text[..i]),
        None => text.trim_end().into(),
    }
}
