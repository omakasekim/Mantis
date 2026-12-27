//! The way of a candidate through Verus.

use std::collections::BTreeMap;
use std::path::Path;

use mantis_core::{Candidate, Failure, Limits, Obligation, Outcome, Proof, Task, Verdict};
use mantis_run::{Containment, Done, Job, containment};
use serde::Deserialize;

use crate::text::{self, Method, Refusal};
use crate::tools::Verus;

const SPEC: &str = "spec.rs";
const SOLUTION: &str = "solution.rs";

/// The root of the crate. The bound in `ask` is the claim: it is met only by an implementation Verus has seen.
const ROOT: &str = "\
#![allow(unused_imports, unused_variables, dead_code, unused_mut, unused_parens, unused_braces)]
use vstd::prelude::*;

pub mod spec;
pub mod solution;

verus! {

fn required<T: crate::spec::Required>() {
}

fn ask() {
    required::<crate::solution::Solution>()
}

} // verus!

";

const SPEC_ROOT: &str = "\
#![allow(unused_imports, unused_variables, dead_code, unused_mut, unused_parens, unused_braces)]
pub mod spec;

";

#[derive(Deserialize)]
#[serde(rename_all = "kebab-case")]
struct Results {
    verification_results: Counts,
    #[serde(default)]
    times_ms: serde_json::Value,
}

#[derive(Deserialize)]
#[serde(rename_all = "kebab-case")]
struct Counts {
    success: bool,
    #[serde(default)]
    encountered_vir_error: bool,
    #[serde(default)]
    verified: u64,
    #[serde(default)]
    errors: u64,
    #[serde(default)]
    is_verifying_entire_crate: bool,
}

/// A function that Verus asked the solver about.
#[derive(Clone, Debug, Deserialize)]
struct Asked {
    function: String,
    #[serde(default)]
    time: u64,
    success: bool,
}

struct Ran {
    done: Done,
    results: Option<Results>,
    asked: Vec<Asked>,
    /// Errors as Verus renders them.
    errors: Vec<String>,
    job: Job,
}

fn write(path: &Path, text: &str) -> Result<(), Failure> {
    std::fs::write(path, text).map_err(|e| Failure(format!("{}: {e}", path.display())))
}

/// Everything called `function-breakdown`, wherever it stands: it is given for each module.
fn breakdown(v: &serde_json::Value, out: &mut Vec<Asked>) {
    match v {
        serde_json::Value::Object(o) => {
            for (k, v) in o {
                match v.as_array().filter(|_| k == "function-breakdown") {
                    Some(a) => out.extend(a.iter().filter_map(|x| serde_json::from_value(x.clone()).ok())),
                    None => breakdown(v, out),
                }
            }
        }
        serde_json::Value::Array(a) => a.iter().for_each(|v| breakdown(v, out)),
        _ => {}
    }
}

fn rendered(stderr: &[u8]) -> Vec<String> {
    #[derive(Deserialize)]
    struct Message {
        level: String,
        message: String,
        #[serde(default)]
        rendered: Option<String>,
    }
    String::from_utf8_lossy(stderr)
        .lines()
        .filter_map(|l| serde_json::from_str::<Message>(l).ok())
        .filter(|m| m.level.starts_with("error") && !m.message.starts_with("aborting due to"))
        .map(|m| m.rendered.unwrap_or(m.message))
        .collect()
}

fn run(v: &Verus, limits: &Limits, more: &[&str]) -> Result<Ran, Failure> {
    // `--no-cheating` is the point: Verus itself refuses `assume`, `admit`, `external_body` and options that weaken it.
    let mut args = vec!["root.rs", "--no-cheating", "--output-json", "--time-expanded", "--num-threads", "2"];
    args.extend(more);
    // A library needs no linker, which is not in the sandbox.
    args.extend(["--", "--crate-type=lib", "--error-format=json"]);
    let job = v.job(&limits.work, &args, limits.time, limits.memory_mb);
    let done = v.start(&job)?;
    let results: Option<Results> = serde_json::from_slice(&done.stdout).ok();
    let mut asked = Vec::new();
    if let Some(r) = &results {
        breakdown(&r.times_ms, &mut asked);
    }
    Ok(Ran { errors: rendered(&done.stderr), done, results, asked, job })
}

fn cut(s: &str, n: usize) -> String {
    match s.char_indices().nth(n) {
        None => s.trim_end().to_string(),
        Some((at, _)) => format!("{} ... (cut)", s[..at].trim_end()),
    }
}

impl Ran {
    /// Errors for somebody who has to repair them.
    fn feedback(&self) -> String {
        let mut out = String::new();
        if let Some(why) = self.done.stopped(&self.job) {
            out += &format!("Verus did not finish: {why}\n");
        }
        for (i, e) in self.errors.iter().enumerate() {
            if i >= 5 || out.len() + e.len() > 6000 && i > 0 {
                out += &format!("{} more errors after these.\n", self.errors.len() - i);
                break;
            }
            // The help tells how to switch the check off.
            let lines: Vec<&str> = e.lines().filter(|l| !l.contains("= help: to disable this check")).collect();
            out += &cut(&lines.join("\n"), 2500);
            out += "\n\n";
        }
        if out.is_empty() {
            out = cut(&String::from_utf8_lossy(&self.done.stderr), 2000);
        }
        out
    }

    /// Whether this says anything about the code. If not, Verus itself broke down.
    fn broken(&self) -> Option<Failure> {
        let quiet = self.results.is_none() && self.errors.is_empty() && self.done.stopped(&self.job).is_none();
        quiet.then(|| Failure(format!("Verus broke down: {}", cut(&String::from_utf8_lossy(&self.done.stderr), 1500))))
    }

    /// Each function once, in the order in which Verus asked. After a failure Verus can ask again in smaller pieces, and
    /// then one piece that fails is enough.
    fn obligations(&self) -> Vec<Obligation> {
        let mut out: Vec<Obligation> = Vec::new();
        for a in self.asked.iter().filter(|a| !a.function.starts_with("vstd::")) {
            let outcome = if a.success {
                Outcome::Proved
            } else {
                Outcome::Unknown("z3 did not prove it; it does not say whether it is false".into())
            };
            match out.iter_mut().find(|o| o.name == a.function) {
                None => out.push(Obligation { name: a.function.clone(), outcome, millis: a.time }),
                Some(o) => {
                    o.millis += a.time;
                    if !a.success {
                        o.outcome = outcome;
                    }
                }
            }
        }
        out
    }

    /// The only thing that counts as a proof: a run to the end over the whole crate, without a single error.
    fn proved(&self) -> bool {
        self.done.ok()
            && self.errors.is_empty()
            && self.results.as_ref().is_some_and(|r| {
                let c = &r.verification_results;
                c.success && !c.encountered_vir_error && c.errors == 0 && c.verified > 0 && c.is_verifying_entire_crate
            })
            && self.asked.iter().all(|a| a.success)
    }
}

/// The specification, read. The error is for the person.
fn spec(task: &Task) -> Result<(&str, Vec<Method>), String> {
    if let Some(other) = task.spec.keys().find(|k| *k != SPEC) {
        return Err(format!("{other}: a specification for Verus is one file, {SPEC}"));
    }
    let text = task.spec.get(SPEC).ok_or_else(|| format!("{SPEC} is missing"))?;
    let say = |r| match r {
        Refusal::Forbidden(w) | Refusal::Refused(w) => w,
    };
    let tokens = text::read(SPEC, text).map_err(say)?;
    let body = text::body(SPEC, &tokens).map_err(say)?;
    text::look(SPEC, &tokens).map_err(say)?;
    Ok((text, text::required(SPEC, &body)?))
}

/// Questions about each function of the trait: whether its precondition can be met at all, and whether every
/// result would do.
fn questions(methods: &[Method]) -> String {
    let mut s = String::from("\nverus! {\n");
    for (i, m) in methods.iter().enumerate() {
        let whole = format!("{} {:?} {:?}", m.params, m.requires, m.ensures);
        // A receiver or something that changes needs more than a copy of the text.
        if m.mode == "spec" || m.generic || ["self", "Self", "mut", "old"].iter().any(|w| has(&whole, w)) {
            continue;
        }
        let comma = if m.params.trim().is_empty() || m.params.trim_end().ends_with(',') { "" } else { "," };
        if let Some(r) = &m.requires {
            s += &format!("proof fn mantis_before_{i}({}) requires {r}, ensures false {{ }}\n", m.params);
        }
        if let Some(e) = &m.ensures {
            let returns = m.returns.as_ref().map(|(n, t)| format!("{comma} {n}: {t}")).unwrap_or_default();
            let r = m.requires.as_ref().map(|r| format!("requires {r},")).unwrap_or_default();
            s += &format!("proof fn mantis_any_{i}({}{returns}) {r} ensures {e} {{ }}\n", m.params);
        }
    }
    s + "}\n"
}

fn has(text: &str, w: &str) -> bool {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_')).any(|x| x == w)
}

pub fn check_spec(v: &Verus, task: &Task, limits: &Limits) -> Result<Result<Vec<String>, String>, Failure> {
    let (text, methods) = match spec(task) {
        Ok(s) => s,
        Err(e) => return Ok(Err(e)),
    };
    write(&limits.work.join("root.rs"), SPEC_ROOT)?;
    write(&limits.work.join(SPEC), text)?;
    // A trait alone gives the solver nothing to do.
    let ran = run(v, limits, &[])?;
    if let Some(f) = ran.broken() {
        return Err(f);
    }
    let fine =
        ran.done.ok() && ran.errors.is_empty() && ran.results.as_ref().is_some_and(|r| r.verification_results.success);
    if !fine {
        return Ok(Err(ran.feedback()));
    }
    let mut warnings = Vec::new();
    for m in &methods {
        if m.mode == "spec" {
            warnings.push(format!(
                "{}: a candidate chooses what this means, because it is a `spec fn` in the trait",
                m.name
            ));
        } else if m.ensures.is_none() {
            warnings
                .push(format!("{}: there is no `ensures`, so every implementation that does not fail will do", m.name));
        }
    }
    let asked = questions(&methods);
    if asked.contains("proof fn") {
        write(&limits.work.join(SPEC), &format!("{text}\n{asked}"))?;
        let ran = run(v, limits, &["--multiple-errors", "0"])?;
        let answers: Vec<&Asked> = ran.asked.iter().filter(|a| a.function.contains("mantis_")).collect();
        if answers.is_empty() {
            warnings.push(format!("whether the claims say anything could not be asked: {}", cut(&ran.feedback(), 600)));
        }
        for a in answers.iter().filter(|a| a.success) {
            let name = a.function.rsplit("::").next().unwrap_or_default();
            let Some((kind, i)) = name.strip_prefix("mantis_").and_then(|n| n.rsplit_once('_')) else { continue };
            let Some(m) = i.parse().ok().and_then(|i: usize| methods.get(i)) else { continue };
            let never = answers.iter().any(|b| b.success && b.function.ends_with(&format!("mantis_before_{i}")));
            match kind {
                "before" => warnings.push(format!("{}: nothing can meet its `requires`, so it says nothing", m.name)),
                "any" if !never && m.mode == "exec" => {
                    warnings.push(format!("{}: every result meets its `ensures`, so it asks for nothing", m.name));
                }
                _ => {}
            }
        }
    }
    warnings.sort();
    Ok(Ok(warnings))
}

pub fn check(v: &Verus, task: &Task, candidate: &Candidate, limits: &Limits, look: bool) -> Result<Verdict, Failure> {
    let (spec_text, methods) = spec(task).map_err(|e| Failure(format!("the specification is not usable: {e}")))?;
    let rejected = |name: &str, why: &str, feedback: String| {
        let outcome = Outcome::Unknown(why.into());
        Ok(Verdict::Rejected { obligations: vec![Obligation { name: name.into(), outcome, millis: 0 }], feedback })
    };
    if let Some(p) = candidate.files.keys().find(|p| *p == SPEC || *p == "root.rs") {
        return Ok(Verdict::Forbidden { what: format!("the candidate brings its own {p}") });
    }
    if let Some(p) = candidate.files.keys().find(|p| *p != SOLUTION) {
        return rejected("the files", "a file is not known", format!("{p}: a candidate is one file, {SOLUTION}"));
    }
    let Some(text) = candidate.files.get(SOLUTION) else {
        return rejected("the files", "one is missing", format!("{SOLUTION} is missing"));
    };
    if look {
        let seen = text::read(SOLUTION, text)
            .and_then(|t| text::look(SOLUTION, &t).and_then(|()| text::body(SOLUTION, &t).map(drop)));
        match seen {
            Ok(()) => {}
            Err(Refusal::Forbidden(what)) => return Ok(Verdict::Forbidden { what }),
            Err(Refusal::Refused(why)) => return rejected("the text", "something is not allowed", why),
        }
    }
    for (name, content) in [("root.rs", ROOT), (SPEC, spec_text), (SOLUTION, text)] {
        write(&limits.work.join(name), content)?;
    }
    // With `--compile` the Rust compiler looks at all of it too, borrows and constants included.
    let ran = run(v, limits, &["--expand-errors", "--compile", "-V", "axiom-usage-info"])?;
    if let Some(f) = ran.broken() {
        return Err(f);
    }
    if !ran.proved() {
        let mut obligations = ran.obligations();
        if obligations.iter().all(|o| matches!(o.outcome, Outcome::Proved)) {
            obligations.push(Obligation {
                name: "Verus accepts the file".into(),
                outcome: Outcome::Unknown("there are errors".into()),
                millis: ran.done.millis,
            });
        }
        return Ok(Verdict::Rejected { obligations, feedback: ran.feedback() });
    }
    // Verus says of each function that it was asked about. One that the trait wants and that is not there was
    // hidden from it in a way nobody has thought of.
    for m in methods.iter().filter(|m| m.mode != "spec") {
        let there = |a: &Asked| a.function.contains("solution") && a.function.rsplit("::").next() == Some(&m.name);
        if !ran.asked.iter().any(there) {
            return rejected(
                &m.name,
                "Verus did not look at it",
                format!(
                    "Verus does not say that it verified `{}` of the implementation of Required for Solution.",
                    m.name
                ),
            );
        }
    }
    let evidence: BTreeMap<String, String> = [
        ("root.rs".to_string(), ROOT.to_string()),
        (SPEC.into(), spec_text.into()),
        (SOLUTION.into(), text.clone()),
        ("transcript.json".into(), cut(&String::from_utf8_lossy(&ran.done.stdout), 400_000)),
        ("transcript.txt".into(), cut(&String::from_utf8_lossy(&ran.done.stderr), 100_000)),
    ]
    .into();
    Ok(Verdict::Proved(Proof {
        obligations: ran.obligations(),
        axioms: Vec::new(),
        assumptions: assumptions(&methods),
        trusted: v.trusted.clone(),
        evidence,
        recheck: ["verus", "root.rs", "--no-cheating", "--compile", "--", "--crate-type=lib"]
            .map(String::from)
            .to_vec(),
    }))
}

fn assumptions(methods: &[Method]) -> Vec<String> {
    let mut a = vec![
        "The claim is what the trait Required in spec.rs says, and nothing else: whether that is what was meant, only a \
         person can judge."
            .to_string(),
        "A function keeps its promise only when it is called as its `requires` says. Code that Verus does not look at is not \
         held to that."
            .into(),
        "Verus and z3 are believed: there is no proof that something smaller could check again. vstd, the library of Verus, \
         describes Rust's own library by axioms, which are believed too."
            .into(),
        "Arithmetic does not overflow, indices are in range, nothing panics and everything ends. Running out of memory or \
         stack is not excluded."
            .into(),
        "Nothing is said about running time or side channels.".into(),
        "The machine code is as right as the Rust compiler.".into(),
    ];
    let open: Vec<&str> = methods.iter().filter(|m| m.mode == "spec").map(|m| &*m.name).collect();
    if !open.is_empty() {
        a.push(format!("The candidate chose the meaning of: {}.", open.join(", ")));
    }
    if let Containment::None(why) = containment() {
        a.push(format!("Verus ran without a sandbox ({why})."));
    }
    a
}

#[cfg(test)]
#[path = "cheats.rs"]
mod cheats;
