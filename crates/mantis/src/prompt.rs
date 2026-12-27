//! What an agent is told: the task, what its last attempt lacks, and how to answer. docs/AGENTS.md describes
//! it for people.

use mantis_core::{Backend, Candidate, Obligation, Outcome, Task, Verdict};
use mantis_lemmas::{Kind, Lemma};
use serde::Serialize;

use crate::judge::Judgement;
use crate::project::Format;
use crate::util::{Files, clip, digits_only, line};

/// How many bytes one token is counted for. Models count differently; this is the budget's own measure.
pub const BYTES_PER_TOKEN: u64 = 4;

pub fn tokens(text: &str) -> u64 {
    (text.len() as u64).div_ceil(BYTES_PER_TOKEN)
}

const FORMAT: &str = "\
Write the complete text of every file of your candidate in this form. The lines that begin with === stand alone.

=== file: path/of/the/file
the text of the file, exactly as it shall be
=== end

- Every file of the candidate, not a patch. For a file that stays exactly as it was in your last candidate you may write
  the one line `=== keep: path/of/the/file` instead.
- After a counterexample say first who is wrong, in one line: `=== fault: implementation: why`, or `=== fault: proof: why`
  if the code is right and an invariant or lemma is not, or `=== fault: specification: why`. The last one calls a person
  and ends your work, because only a person changes the specification. Never send a file of the specification.
- If you see no way, write `=== give up: why`.
Text around these blocks is ignored.
";

/// For a task whose code is given.
const GIVEN: &str = "\
- The code is given and stays as it is; send only what proves it. If you find that it does not do what the specification
  says, do not look for a proof: say that the implementation is at fault, and why. That calls a person too.
";

const FORMAT_JSON: &str = "\
Answer with one JSON object:
{\"files\": {\"path/of/the/file\": \"its complete text\"}}
- `files`: every file of the candidate, not a patch. `keep` (optional): a list of paths of files that stay exactly as they
  were in your last candidate.
- `fault` (after a counterexample): {\"side\": \"implementation\" | \"proof\" | \"specification\", \"reason\": \"why\"}. `proof` means
  that the code is right and an invariant or lemma is not. `specification` calls a person and ends your work, because only
  a person changes the specification. Never send a file of the specification.
- `give_up` (optional): why you see no way.
";

/// The last attempt of a branch.
pub struct Last {
    /// `None` beside a verdict: it is about code that is given, with nothing beside it.
    pub candidate: Option<Candidate>,
    pub verdict: Option<Verdict>,
    pub judgement: Option<Judgement>,
    /// Why the last answer could not be used at all.
    pub unusable: Option<String>,
}

pub struct Situation<'a> {
    pub branch: usize,
    pub branches: usize,
    pub attempt: u32,
    pub hints: &'a str,
    pub last: Option<Last>,
    pub lemmas: Vec<Lemma>,
    /// One line for each earlier attempt.
    pub history: &'a [String],
}

/// What an agent sees that drafts a specification.
#[derive(Default)]
pub struct Sources<'a> {
    /// A draft or specification that is to be changed.
    pub so_far: Option<Files>,
    /// The code, if it is there already: its file in the specification, and its text.
    pub given: Option<(&'a str, String)>,
    /// Whatever else a person has named.
    pub others: Files,
}

/// A request for agents with `format = "json"` (schemas/request.schema.json).
#[derive(Serialize)]
struct Request<'a> {
    mantis: u32,
    kind: &'static str,
    task: &'a Task,
    branch: usize,
    attempt: u32,
    prompt: &'a str,
}

fn fenced(files: &Files) -> String {
    files
        .iter()
        .map(|(p, t)| format!("=== file: {p}\n{t}{}=== end\n", if t.ends_with('\n') { "" } else { "\n" }))
        .collect()
}

/// What an agent must know of the obligations: which are open and why, not all that are done. `said`
/// is what the checker says beside it: what is told there is not told twice.
pub fn obligations(all: &[Obligation], said: &str) -> String {
    let proved = all.iter().filter(|o| o.outcome == Outcome::Proved).count();
    let mut s = format!("{proved} of {} obligations are proved. Open:\n", all.len());
    for o in all.iter().filter(|o| o.outcome != Outcome::Proved).take(20) {
        match &o.outcome {
            Outcome::Proved => {}
            Outcome::Unknown(why) => s.push_str(&format!("- {}: not known, {}\n", o.name, line(why, 400))),
            Outcome::Refuted(c) => {
                let how = if c.confirmed {
                    "false, shown by running the code"
                } else {
                    "false in a state that may not be reachable"
                };
                if said.contains(&o.name) {
                    s.push_str(&format!("- {}: {how}. More below.\n", o.name));
                    continue;
                }
                s.push_str(&format!("- {}: {how}. {}\n", o.name, line(&c.explanation, 800)));
                for (name, value) in c.values.iter().take(40) {
                    s.push_str(&format!("    {} = {}\n", line(name, 100), line(value, 200)));
                }
            }
        }
    }
    s
}

fn feedback(last: &Last, room: usize) -> String {
    let mut s = String::new();
    if let Some(why) = &last.unusable {
        s.push_str(&format!("Your last answer could not be read: {why}.\nNothing in it was checked.\n\n"));
    }
    match &last.verdict {
        Some(Verdict::Rejected { obligations: o, feedback }) => {
            s.push_str(if last.candidate.is_some() {
                "The checker has rejected your last candidate.\n"
            } else {
                "The code was checked with nothing beside it, and the checker does not call it proved. What is missing:\n"
            });
            if !o.is_empty() {
                s.push_str(&obligations(o, clip(feedback.trim(), room).as_ref()));
            }
            s.push_str(&format!("\n{}\n", clip(feedback.trim(), room)));
        }
        Some(Verdict::Forbidden { what }) => s.push_str(&format!(
            "Your last candidate tried what no candidate may: {what}. A person has seen it. Find a way without it.\n"
        )),
        Some(Verdict::Proved(_)) | None => {}
    }
    if let Some(j) = &last.judgement {
        let who = match j.side {
            Some(side) => format!("Probably at fault: the {}", side.word()),
            None => "It is open who is at fault".into(),
        };
        s.push_str(&format!("\n{who}. Why: {}\n", j.reason));
    }
    s
}

/// The prompt, at most `room` bytes long. What does not fit is left out from the least important on: lemmas,
/// history, the last candidate, the length of the feedback. The brief and the form of the answer always stay.
pub fn prove(backend: &dyn Backend, task: &Task, s: &Situation, format: Format, room: usize) -> Result<String, String> {
    let brief = backend.brief(task);
    let mut head = String::from(
        "You write code together with what proves it. A checker decides, not you and not a person: only what it accepts \
         counts.\nEverything you need is in this text, and your folder is empty. Do not run commands and do not write files: nobody \
         looks at them, and only what you print is read. There is no second question; print the whole answer now.\nThe \
         specification is fixed. Do not weaken it, do not add axioms or assumptions, and do not look for a way \
         around the checker: that ends the work and calls a person.\n\n# The task\n\n",
    );
    head.push_str(brief.trim());
    head.push('\n');
    let notes = task.notes.trim();
    if !notes.is_empty() && !brief.contains(notes) {
        head.push_str(&format!("\nNotes of the person who wrote the specification:\n{notes}\n"));
    }
    if !s.hints.trim().is_empty() {
        head.push_str(&format!("\nHints:\n{}\n", s.hints.trim()));
    }
    if s.branches > 1 {
        head.push_str(&format!(
            "\n{} attempts go on side by side, and you are number {}. Prefer an approach that is not the first to come to \
             mind.\n",
            s.branches,
            s.branch + 1
        ));
    }
    let mut tail = String::from("\n# How to answer\n\n");
    tail.push_str(if format == Format::Json { FORMAT_JSON } else { FORMAT });
    if crate::verify::given(backend, task).is_some() {
        tail.push_str(GIVEN);
    }
    let fixed = head.len() + tail.len();
    // Less than this for all the rest would leave an agent blind.
    let Some(mut room) = room.checked_sub(fixed).filter(|r| *r >= 1024 || s.last.is_none()) else {
        return Err(format!(
            "the task alone takes {fixed} bytes of the prompt, and [limits] prompt allows {room}: raise it, or shorten the \
             specification"
        ));
    };
    let mut middle = String::new();
    let mut add = |title: &str, text: String, room: &mut usize| {
        let part = format!("\n# {title}\n\n{text}");
        if *room >= part.len() {
            *room -= part.len();
            middle.push_str(&part);
            true
        } else {
            false
        }
    };
    if let Some(last) = &s.last {
        let text = clip(&feedback(last, (room / 2).min(24_000)), room.saturating_sub(200));
        let of_nobody = last.candidate.is_none() && last.unusable.is_none();
        add(if of_nobody { "What is open" } else { "What is wrong with your last answer" }, text, &mut room);
        if let Some(c) = &last.candidate
            && !add("Your last candidate", fenced(&c.files), &mut room)
        {
            let names: Vec<&str> = c.files.keys().map(String::as_str).collect();
            add(
                "Your last candidate",
                format!("It is too long to repeat here. Its files: {}\n", names.join(", ")),
                &mut room,
            );
        }
    }
    if s.history.len() > 1 {
        let from = s.history.len().saturating_sub(15);
        add("Your attempts so far", s.history[from..].iter().map(|h| format!("- {h}\n")).collect(), &mut room);
    }
    let lemmas: String = s
        .lemmas
        .iter()
        .filter(|l| l.entry.text.len() < 4000)
        .map(|l| {
            let what = if l.entry.kind == Kind::Proven { "proved earlier" } else { "an idiom" };
            format!("{} ({what}):\n{}\n\n", l.entry.name, l.entry.text.trim())
        })
        .collect();
    if !lemmas.is_empty() {
        let text = format!(
            "From earlier proofs. Copy what you use into your candidate; it is checked there again.\n\n{lemmas}"
        );
        add("Lemmas that may help", text, &mut room);
    }
    Ok(head + &middle + &tail)
}

/// The prompt in the form the agent takes it.
pub fn wrap(format: Format, kind: &'static str, task: &Task, branch: usize, attempt: u32, prompt: String) -> String {
    match format {
        Format::Text => prompt,
        Format::Json => {
            serde_json::to_string(&Request { mantis: 1, kind, task, branch, attempt, prompt: &prompt })
                .expect("plain data")
                + "\n"
        }
    }
}

/// What a drafting agent hears of its last draft.
pub struct Drafted {
    pub files: Files,
    /// The draft can be used, and the checker has noticed something about it.
    pub usable: bool,
    pub said: String,
}

/// For an agent that drafts a specification from a description in plain words.
pub fn draft(backend: &dyn Backend, name: &str, wish: &str, from: &Sources, last: Option<&Drafted>) -> String {
    let mut s = format!(
        "You draft a formal specification. Everything you need is in this text. Do not run commands and do not write files: only \
         what you print is read. A person will read it, change it and approve it, and from then on code is \
         proved against it. So it must be short enough to read, say what is wanted and not how it is done, and also what must \
         never happen: no overflow that goes unnoticed, nothing created or lost, nobody who may do what they should not, no \
         input without a defined result. Do not leave out what is hard to prove. Say each thing \
         once: a claim that follows from another one is only more to read. Where the wish is unclear, choose the \
         stricter meaning and say so in a comment.\n\n# The wish, for the task {name:?}\n\n{}\n\n# The language of the \
         specification\n\n{}\n",
        wish.trim(),
        backend.spec_guide().trim()
    );
    if let Some(files) = &from.so_far {
        s.push_str(&format!(
            "\n# The specification so far\n\nThe wish says what shall be different in it. Leave the rest as it is, and send all of \
             it.\n\n{}",
            fenced(files)
        ));
    }
    if let Some((n, text)) = &from.given {
        s.push_str(&format!(
            "\n# The code that is there\n\nThe specification is about code that exists and will not be changed. It is {n}, and \
             a part of the specification: do not send it. It may be wrong. Specify what is wanted, for these functions with \
             these types, and not what the code happens to do.\n\n"
        ));
        // Nobody reads bytecode in digits; its source comes with the other sources, if at all.
        if digits_only(text).is_some() {
            s.push_str("It is bytecode and not shown here.\n");
        } else {
            s.push_str(&fenced(&Files::from([(n.to_string(), clip(text, 60_000).to_string())])));
        }
    }
    if !from.others.is_empty() {
        s.push_str("\n# Existing sources\n\nTheir behaviour may be wrong: specify what is wanted.\n\n");
        s.push_str(&fenced(&from.others));
    }
    if let Some(d) = last {
        let (so, then) = if d.usable {
            (
                "It can be used. This was noticed",
                "Change it where it does not say what the wish wants, and leave what is meant like this. Send the complete \
                 draft again.\n",
            )
        } else {
            ("It was refused", "")
        };
        let said = clip(&d.said, 16_000);
        s.push_str(&format!("\n# Your last draft\n\n{}\n{so}:\n{said}\n{then}", fenced(&d.files)));
    }
    s.push_str(
        "\n# How to answer\n\nWrite the complete text of every file of the specification in this form. The lines that begin \
         with === stand alone.\n\n=== file: path/of/the/file\nthe text of the file\n=== end\n\nText around these blocks is \
         ignored.\n",
    );
    s
}
