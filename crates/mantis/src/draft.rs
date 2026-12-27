//! An agent drafts a specification from a wish in plain words. What comes out is a proposal in a folder of
//! its own: a person takes it over, and approves it, or does not.

use std::sync::atomic::AtomicBool;

use mantis_core::{Backend, Candidate, Limits, Task};

use crate::answer;
use crate::project::{Format, Project};
use crate::prompt;
use crate::prove::call;
use crate::util::{Files, line};
use crate::verify;

pub struct Draft {
    pub files: Files,
    pub warnings: Vec<String>,
}

const TRIES: u32 = 5;

/// Runs the code that is given against the draft. That they differ is for a person to judge: an agent that heard of it
/// would fit the draft to the code, and a mistake in the code would become what is specified.
fn tried(backend: &dyn Backend, task: &Task, limits: &Limits) -> Option<String> {
    match verify::guarded(backend, || backend.fuzz(task, &Candidate::default(), 2000, 0, limits)) {
        Ok(None) => None,
        Ok(Some(c)) => {
            let values: Vec<String> = c.values.iter().map(|(n, v)| format!("{n} = {v}")).collect();
            Some(format!(
                "the code that is given does something else than this draft says, for example with {}. Either the draft is \
                 wrong or the code. ({})",
                line(&values.join(", "), 1000),
                line(&c.explanation, 1000)
            ))
        }
        Err(f) => Some(format!("the code that is given was not tried with this draft: {}", line(&f.0, 1000))),
    }
}

/// Asks until the backend accepts the form of the draft. That says nothing about whether it is what the
/// person wants.
pub fn draft(
    project: &Project,
    backend: &dyn Backend,
    wish: &str,
    sources: &Files,
    given: Option<(&str, String)>,
    stop: &AtomicBool,
    warn: &(dyn Fn(&str) + Sync),
) -> Result<Draft, String> {
    let agent = project.config.agent.first().ok_or("mantis.toml names no [[agent]] to ask")?;
    if backend.spec_guide().trim().is_empty() {
        return Err(format!("the backend {} does not explain its specifications to agents", backend.name()));
    }
    let l = &project.config.limits;
    let t = &project.config.task;
    let mut last: Option<(Files, String)> = None;
    for n in 1..=TRIES {
        let text =
            prompt::draft(backend, &t.name, wish, sources, given.as_ref(), last.as_ref().map(|(f, w)| (f, w.as_str())));
        let task =
            |spec: Files| Task { name: t.name.clone(), backend: t.backend.clone(), spec, notes: t.notes.clone() };
        let text = prompt::wrap(agent.format, "draft", &task(Files::new()), 0, n, text);
        let (answer, _) = call(agent, &project.root, &text, l.answer, stop, |_| {}, warn).map_err(|f| f.why)?;
        let read = match agent.format {
            Format::Text => answer::read(&answer),
            Format::Json => answer::read_json(&answer),
        };
        let why = match read {
            Err(why) => format!("The answer could not be read: {why}"),
            Ok(a) if a.files.is_empty() => "There is no file in the answer.".into(),
            Ok(a) if given.as_ref().is_some_and(|(n, t)| a.files.get(*n).is_some_and(|x| x != t)) => {
                "The code is given and stays as it is. Leave its file out.".into()
            }
            Ok(mut a) => {
                a.files.extend(given.iter().map(|(n, t)| (n.to_string(), t.clone())));
                let work = verify::folder().map_err(|f| f.0)?;
                let limits = Limits { time: l.check_time, memory_mb: l.check_memory_mb, work: work.path().into() };
                let task = task(a.files);
                match verify::guarded(backend, || backend.check_spec(&task, &limits)).map_err(|f| f.0)? {
                    Ok(mut warnings) => {
                        warnings.extend(given.iter().filter_map(|_| tried(backend, &task, &limits)));
                        return Ok(Draft { files: task.spec, warnings });
                    }
                    Err(why) => {
                        warn(&format!("draft {n} is refused: {}", line(&why, 300)));
                        last = Some((task.spec, why));
                        continue;
                    }
                }
            }
        };
        warn(&format!("draft {n}: {why}"));
        last = Some((last.map(|l| l.0).unwrap_or_default(), why));
    }
    Err(format!("no draft in {TRIES} attempts; the last one failed: {}", last.map_or(String::new(), |l| l.1)))
}
