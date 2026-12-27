//! An agent drafts a specification from a wish in plain words. What comes out is a proposal in a folder of
//! its own: a person takes it over, and approves it, or does not.

use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use mantis_core::{Backend, Candidate, Limits, Task};

use crate::answer;
use crate::project::{Format, Project, can_ask};
use crate::prompt::{self, Drafted, Sources};
use crate::prove::call;
use crate::util::{Files, line};
use crate::verify;

pub struct Draft {
    pub files: Files,
    pub warnings: Vec<String>,
}

const TRIES: u32 = 5;
/// So often the code that is given is run against a draft, as long as there is time.
const RUNS: u64 = 50_000;
const TIME: Duration = Duration::from_secs(20);

/// Runs the code that is given against the draft. That they differ is for a person to judge: an agent that heard of it
/// would fit the draft to the code, and a mistake in the code would become what is specified.
fn tried(backend: &dyn Backend, task: &Task, limits: &Limits) -> Option<String> {
    match verify::guarded(backend, || backend.fuzz(task, &Candidate::default(), RUNS, 0, limits)) {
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

/// What came of one question. `Err` in it: the draft cannot be used, and why; with its files, if it had any.
type Answered = Result<Draft, (Option<Files>, String)>;

/// Asks until the backend accepts the form of the draft, and once more if it has noticed something, such as a result that
/// is left open. That says nothing about whether it is what the person wants.
pub fn draft(
    project: &Project,
    backend: &dyn Backend,
    wish: &str,
    from: &Sources,
    stop: &AtomicBool,
    warn: &(dyn Fn(&str) + Sync),
) -> Result<Draft, String> {
    can_ask(&project.config.agent[..project.config.agent.len().min(1)])?;
    let agent = &project.config.agent[0];
    if backend.spec_guide().trim().is_empty() {
        return Err(format!("the backend {} does not explain its specifications to agents", backend.name()));
    }
    let l = &project.config.limits;
    let t = &project.config.task;
    let given = &from.given;
    let task = |spec: Files| Task { name: t.name.clone(), backend: t.backend.clone(), spec, notes: t.notes.clone() };
    let ask = |n: u32, last: Option<&Drafted>| -> Result<Answered, String> {
        let text = prompt::draft(backend, &t.name, wish, from, last);
        let text = prompt::wrap(agent.format, "draft", &task(Files::new()), 0, n, text);
        let (answer, _) = call(agent, &project.root, &text, l.answer, stop, |_| {}, warn).map_err(|f| f.why)?;
        let read = match agent.format {
            Format::Text => answer::read(&answer),
            Format::Json => answer::read_json(&answer),
        };
        let mut files = match read {
            Err(why) => return Ok(Err((None, format!("The answer could not be read: {why}")))),
            Ok(a) if a.files.is_empty() => return Ok(Err((None, "There is no file in the answer.".into()))),
            Ok(a) => a.files,
        };
        if given.as_ref().is_some_and(|(n, t)| files.get(*n).is_some_and(|x| x != t)) {
            return Ok(Err((None, "The code is given and stays as it is. Leave its file out.".into())));
        }
        files.extend(given.iter().map(|(n, t)| (n.to_string(), t.clone())));
        let work = verify::folder().map_err(|f| f.0)?;
        let limits = Limits { time: l.check_time, memory_mb: l.check_memory_mb, work: work.path().into() };
        let task = task(files);
        Ok(match verify::guarded(backend, || backend.check_spec(&task, &limits)).map_err(|f| f.0)? {
            Ok(warnings) => Ok(Draft { files: task.spec, warnings }),
            Err(why) => Err((Some(task.spec), why)),
        })
    };
    let done = |mut d: Draft| -> Result<Draft, String> {
        if given.is_some() {
            let work = verify::folder().map_err(|f| f.0)?;
            let limits =
                Limits { time: l.check_time.min(TIME), memory_mb: l.check_memory_mb, work: work.path().into() };
            d.warnings.extend(tried(backend, &task(d.files.clone()), &limits));
        }
        Ok(d)
    };

    let mut last: Option<Drafted> = None;
    for n in 1..=TRIES {
        match ask(n, last.as_ref())? {
            Ok(d) if d.warnings.is_empty() || n == TRIES => return done(d),
            Ok(d) => {
                // Not more often: what is still noticed then is for the person, who can ask for another draft.
                warn(&format!("draft {n} can be used, but {}; asking once more", noticed(&d.warnings)));
                let said = d.warnings.iter().map(|w| format!("- {w}\n")).collect();
                let next = ask(n + 1, Some(&Drafted { files: d.files.clone(), usable: true, said }));
                return match next {
                    Ok(Ok(better)) => done(better),
                    Err(why) if stop.load(Ordering::SeqCst) => Err(why),
                    Err(why) | Ok(Err((_, why))) => {
                        warn(&format!("draft {} is not used: {}; draft {n} stays", n + 1, line(&why, 300)));
                        done(d)
                    }
                };
            }
            Err((files, why)) => {
                warn(&format!("draft {n} is refused: {}", line(&why, 300)));
                let files = files.or(last.map(|l| l.files)).unwrap_or_default();
                last = Some(Drafted { files, usable: false, said: why });
            }
        }
    }
    Err(format!("no draft in {TRIES} attempts; the last one failed: {}", last.map_or(String::new(), |l| l.said)))
}

fn noticed(warnings: &[String]) -> String {
    let more = if warnings.len() > 1 { format!(" and {} more", warnings.len() - 1) } else { String::new() };
    format!("the checker says: {}{more}", line(&warnings[0], 300))
}
