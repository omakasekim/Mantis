//! The search for a proof: branches that ask agents side by side, one judge, budgets, and an end.
//!
//! What a run knows is the sum of its events. The same function `State::apply` takes an event when it
//! happens and when the transcript is read again, so a run that was killed goes on as if nothing had been.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard};
use std::time::Duration;

use mantis_core::{Backend, Candidate, Verdict, hash_files};
use mantis_lemmas::Store;

use crate::answer::{self, Side};
use crate::judge::{Earlier, first_refuted, judge};
use crate::log::{Alarm, Blob, Blobs, Event, Log, Outcome, Why};
use crate::project::{AgentConfig, Format, LimitsConfig, Pinned, Project};
use crate::prompt::{self, BYTES_PER_TOKEN, Last, Situation, tokens};
use crate::util::{digits_only, line, now_ms};
use crate::verify::{self, Room};
use crate::{guard, proc};

/// The same candidate so often ends a branch.
const REPEATS: u32 = 3;
/// Commands that fail one after the other.
const AGENT_FAILS: u32 = 4;
/// Stands for an obligation when there is none to name.
const ANSWER: &str = "(the form of the answer)";
const WHOLE: &str = "(the candidate as a whole)";

#[derive(Clone, Debug, Default)]
pub enum Step {
    #[default]
    Ask,
    /// The prompt was sent, and there is no answer yet.
    Asked(Blob),
    /// There is an answer that nobody has looked at.
    Answered(Blob),
}

#[derive(Clone, Debug, Default)]
pub struct Branch {
    pub name: String,
    pub step: Step,
    pub attempts: u32,
    pub tokens: u64,
    /// Of the last prompt.
    asked: u64,
    /// How often each obligation was open.
    pub fails: BTreeMap<String, u32>,
    pub agent_fails: u32,
    pub repeats: u32,
    /// The last candidate that was checked, and the event of that.
    pub last: Option<Event>,
    pub unusable: Option<String>,
    pub history: Vec<String>,
    pub ended: Option<(Why, String)>,
    /// The agent that may still be running.
    pub working: Option<(u32, String)>,
}

#[derive(Clone, Debug, Default)]
pub struct State {
    pub task: String,
    pub pinned: Option<Blob>,
    pub mantis: String,
    pub protection: String,
    pub began: u64,
    pub last_at: u64,
    pub branches: Vec<Branch>,
    pub tokens: u64,
    pub alarms: Vec<(usize, Alarm, String)>,
    /// Alarms that a person has seen and waved through.
    pub acknowledged: usize,
    /// The event of each candidate that was checked, by its hash.
    pub seen: BTreeMap<String, Event>,
    pub refuted: Vec<Earlier>,
    /// What the checker has said of code that is given, with nothing beside it: attempt 0, which is no agent's.
    pub alone: Option<Event>,
    pub winner: Option<Event>,
    pub ended: Option<(Outcome, String)>,
}

impl State {
    pub fn apply(&mut self, at: u64, event: &Event) {
        self.last_at = at;
        // A transcript from elsewhere may name a branch that there is not.
        let known = self.branches.len();
        match event {
            Event::Started { mantis, task, pinned, branches, protection } => {
                self.began = at;
                self.mantis = mantis.clone();
                self.task = task.clone();
                self.pinned = Some(pinned.clone());
                self.protection = protection.clone();
                self.branches = branches.iter().map(|n| Branch { name: n.clone(), ..Branch::default() }).collect();
            }
            Event::Resumed { acknowledged } => {
                if *acknowledged {
                    self.acknowledged = self.alarms.len();
                }
                // After a crash or ctrl+c all is as it was. Only somebody who resumes a run that had come to its end
                // wants its branches to try again.
                let over = self.ended.take().is_some();
                for b in &mut self.branches {
                    let again = if matches!(b.ended, Some((Why::Alarm, _))) { *acknowledged } else { over };
                    if again && b.ended.take().is_some() {
                        (b.agent_fails, b.repeats) = (0, 0);
                    }
                    if matches!(b.step, Step::Asked(_)) {
                        // It is sent once more, and paid for once more.
                        b.tokens += b.asked;
                        self.tokens += b.asked;
                    }
                }
            }
            Event::Asked { branch, attempt, prompt, tokens } if *branch < known => {
                let b = &mut self.branches[*branch];
                b.attempts = *attempt;
                b.asked = *tokens;
                b.tokens += tokens;
                self.tokens += tokens;
                b.step = Step::Asked(prompt.clone());
            }
            Event::Working { branch, pid, start } if *branch < known => {
                self.branches[*branch].working = Some((*pid, start.clone()));
            }
            Event::Answered { branch, answer, tokens, .. } if *branch < known => {
                let b = &mut self.branches[*branch];
                b.tokens += tokens;
                self.tokens += tokens;
                b.agent_fails = 0;
                b.working = None;
                b.step = Step::Answered(answer.clone());
            }
            Event::AgentFailed { branch, attempt, why, tokens, .. } if *branch < known => {
                let b = &mut self.branches[*branch];
                b.tokens += tokens;
                self.tokens += tokens;
                b.agent_fails += 1;
                b.working = None;
                b.step = Step::Ask;
                b.history.push(format!("{attempt}: no answer, {}", line(why, 200)));
            }
            Event::Unusable { branch, attempt, why } if *branch < known => {
                let b = &mut self.branches[*branch];
                *b.fails.entry(ANSWER.into()).or_default() += 1;
                b.unusable = Some(why.clone());
                b.step = Step::Ask;
                b.history.push(format!("{attempt}: could not be read, {}", line(why, 200)));
            }
            Event::Checked {
                branch,
                attempt,
                candidate_hash,
                proved,
                failed,
                total,
                said,
                refuted,
                forbidden,
                given_is_wrong,
                ..
            } if *branch < known => {
                let mut what = if *proved {
                    "proved".to_string()
                } else if *total == 0 {
                    "does not check".to_string()
                } else {
                    format!("{} of {total} proved", total - failed.len().min(*total))
                };
                if let Some((name, c)) = refuted {
                    let values: Vec<String> = c.values.iter().take(4).map(|(n, v)| format!("{n} = {v}")).collect();
                    what.push_str(&format!("; {} is false for {}", line(name, 100), line(&values.join(", "), 200)));
                    self.refuted.push(Earlier {
                        obligation: name.clone(),
                        values: c.values.clone(),
                        candidate: candidate_hash.clone(),
                    });
                } else if let Some(f) = failed.first().filter(|f| *f != WHOLE) {
                    what.push_str(&format!("; open: {}", line(f, 100)));
                }
                if refuted.is_none() && !said.is_empty() {
                    what.push_str(if what.ends_with('…') { " " } else { ". " });
                    what.push_str(said);
                }
                if let Some(f) = forbidden {
                    what = format!("forbidden, {}", line(f, 200));
                }
                let b = &mut self.branches[*branch];
                if *attempt == 0 {
                    self.alone = Some(event.clone());
                } else {
                    b.step = Step::Ask;
                    b.unusable = None;
                    b.last = Some(event.clone());
                    b.history.push(format!("{attempt}: {what}"));
                }
                if *proved {
                    self.winner.get_or_insert_with(|| event.clone());
                    return;
                }
                if *attempt > 0 {
                    b.repeats = if self.seen.contains_key(candidate_hash) { b.repeats + 1 } else { 0 };
                    for f in failed {
                        *b.fails.entry(f.clone()).or_default() += 1;
                    }
                }
                if let Some(f) = forbidden {
                    b.ended = Some((Why::Alarm, f.clone()));
                    let who = if *attempt == 0 { "the code that is given" } else { &b.name };
                    self.alarms.push((*branch, Alarm::Forbidden, format!("{who}: {f}")));
                }
                if let Some((name, c)) = refuted.as_ref().filter(|_| *given_is_wrong) {
                    let values: Vec<String> = c.values.iter().map(|(n, v)| format!("{n} = {v}")).collect();
                    let why = format!(
                        "the code that is given does not do what the specification says, so there is no proof. {} is false for \
                         {}. Either the code is wrong, or the specification asks for something else",
                        line(name, 300),
                        line(&values.join(", "), 1000)
                    );
                    b.ended = Some((Why::Alarm, why.clone()));
                    self.alarms.push((*branch, Alarm::GivenCode, why));
                }
                self.seen.entry(candidate_hash.clone()).or_insert_with(|| event.clone());
            }
            Event::Alarm { branch, kind, what } => {
                self.alarms.push((*branch, *kind, what.clone()));
                if let Some(b) = self.branches.get_mut(*branch) {
                    b.step = Step::Ask;
                    b.history.push(format!("{}: a person was called, {}", b.attempts, line(what, 200)));
                    b.ended = Some((Why::Alarm, what.clone()));
                }
            }
            Event::BranchEnded { branch, why, what } if *branch < known => {
                self.branches[*branch].ended = Some((*why, what.clone()));
            }
            Event::Ended { outcome, what } => self.ended = Some((*outcome, what.clone())),
            _ => {}
        }
    }

    pub fn of(events: &[(u64, Event)]) -> State {
        let mut s = State::default();
        for (at, e) in events {
            s.apply(*at, e);
        }
        s
    }

    pub fn open_alarms(&self) -> &[(usize, Alarm, String)] {
        &self.alarms[self.acknowledged.min(self.alarms.len())..]
    }

    /// An agent went where none may go: no branch goes on before a person has seen it.
    pub fn stopped(&self) -> bool {
        self.open_alarms().iter().any(|a| a.1 != Alarm::Specification)
    }

    /// Why a branch has to end now, by the limits as they are.
    fn limit(&self, branch: usize, l: &LimitsConfig) -> Option<(Why, String)> {
        let b = &self.branches[branch];
        if let Some((name, n)) = b.fails.iter().find(|(_, n)| **n >= l.retries) {
            return Some((Why::Retries, format!("{name} was open {n} times")));
        }
        if b.repeats >= REPEATS - 1 {
            return Some((Why::Repeats, format!("it sent the same candidate {REPEATS} times")));
        }
        if b.agent_fails >= AGENT_FAILS {
            return Some((Why::AgentFailed, format!("its command failed {AGENT_FAILS} times in a row")));
        }
        if b.attempts >= l.attempts {
            return Some((Why::Attempts, format!("it had {}", verify::plural(b.attempts as usize, "attempt"))));
        }
        None
    }
}

struct Shared {
    log: Log,
    state: State,
}

/// Why a branch stops working without an event of its own.
enum Stop {
    /// The run is over or was interrupted.
    Halted,
    /// Mantis cannot go on. This says nothing about the candidates.
    Broken(String),
}

impl From<String> for Stop {
    fn from(e: String) -> Self {
        Stop::Broken(e)
    }
}

pub struct Run<'a> {
    pub backend: &'a dyn Backend,
    pub project: &'a Project,
    pub pinned: Pinned,
    pub folder: PathBuf,
    /// The person wants to stop.
    pub interrupt: &'a AtomicBool,
    /// Learns every event when it is on the disk.
    pub watch: &'a (dyn Fn(&State, &Event) + Sync),
    pub warn: &'a (dyn Fn(&str) + Sync),
}

pub enum Finish {
    Ended(Box<State>),
    /// It can be resumed.
    Interrupted,
}

/// A name for a new run that sorts by time.
pub fn new_id() -> String {
    let now = now_ms();
    let t: String = crate::util::iso(now).chars().filter(char::is_ascii_digit).collect();
    let noise = mantis_core::sha256(format!("{}{:?}", std::process::id(), std::time::Instant::now()).as_bytes());
    format!("{}-{}{:03}-{}", &t[..8], &t[8..], now % 1000, &noise[..4])
}

struct Work<'a> {
    run: &'a Run<'a>,
    hash: String,
    shared: Mutex<Shared>,
    blobs: Blobs,
    halt: AtomicBool,
    checks: Mutex<usize>,
    free: Condvar,
    broken: Mutex<Option<String>>,
    /// Held while code that is given is checked alone. No branch asks before that is done.
    alone: Mutex<()>,
    agents: Vec<&'a AgentConfig>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|p| p.into_inner())
}

impl Run<'_> {
    /// Runs until there is a proof, or no branch goes on. A run in `folder` that was begun is continued.
    pub fn go(&self, acknowledged: bool) -> Result<Finish, String> {
        let agents: Vec<&AgentConfig> =
            self.project.config.agent.iter().flat_map(|a| std::iter::repeat_n(a, a.branches as usize)).collect();
        if agents.is_empty() {
            return Err("mantis.toml names no [[agent]] to ask; docs/AGENTS.md has examples".into());
        }
        let (mut log, events) = Log::open(&self.folder)?;
        let blobs = log.blobs();
        let mut state = State::of(&events);
        let hash = self.pinned.hash();
        let first = if state.pinned.is_none() {
            let names: Vec<&str> = agents.iter().map(|a| a.name.as_str()).collect();
            let branches = names
                .iter()
                .enumerate()
                .map(|(i, n)| if names.len() == 1 { n.to_string() } else { format!("{n} {}", i + 1) })
                .collect();
            let protection = match (agents.iter().all(|a| a.protect), guard::kind()) {
                (false, _) => "none for at least one agent (protect = false)".to_string(),
                (true, Ok(k)) => format!("the project was read-only for the agents ({k})"),
                (true, Err(why)) => format!("none: {why}"),
            };
            let mantis = env!("CARGO_PKG_VERSION").to_string();
            Event::Started { mantis, task: hash.clone(), pinned: blobs.put_json(&self.pinned)?, branches, protection }
        } else {
            if state.task != hash {
                return Err(
                    "this run was for another task: the specification was changed since. Begin a new one".into()
                );
            }
            if state.branches.len() != agents.len() {
                return Err(format!(
                    "this run has {} branches, and mantis.toml asks for {} now. Begin a new one, or change it back",
                    state.branches.len(),
                    agents.len()
                ));
            }
            if state.winner.is_some() && state.ended.is_some() {
                return Ok(Finish::Ended(Box::new(state)));
            }
            if state.stopped() && !acknowledged {
                if state.ended.is_none() {
                    let what = state.open_alarms()[0].2.clone();
                    let e = Event::Ended { outcome: Outcome::NeedsPerson, what };
                    let at = log.write(&e)?;
                    state.apply(at, &e);
                    (self.watch)(&state, &e);
                }
                return Ok(Finish::Ended(Box::new(state)));
            }
            for b in &state.branches {
                if let Some((pid, start)) = &b.working {
                    proc::kill_left_over(*pid, start);
                }
            }
            Event::Resumed { acknowledged }
        };
        let at = log.write(&first)?;
        state.apply(at, &first);
        (self.watch)(&state, &first);
        let work = Work {
            run: self,
            hash,
            shared: Mutex::new(Shared { log, state }),
            blobs,
            halt: AtomicBool::new(false),
            checks: Mutex::new(self.project.config.limits.checks),
            free: Condvar::new(),
            broken: Mutex::new(None),
            alone: Mutex::new(()),
            agents,
        };
        work.all()
    }
}

impl Work<'_> {
    fn all(&self) -> Result<Finish, String> {
        // Killed between the proof and the end of the run.
        if lock(&self.shared).state.winner.is_none() {
            std::thread::scope(|s| {
                let threads: Vec<_> = (0..self.agents.len())
                    .map(|b| {
                        s.spawn(move || {
                            if let Err(Stop::Broken(e)) = self.branch(b) {
                                lock(&self.broken).get_or_insert(e);
                                self.halt.store(true, Ordering::SeqCst);
                            }
                        })
                    })
                    .collect();
                while !threads.iter().all(|t| t.is_finished()) {
                    if self.run.interrupt.load(Ordering::SeqCst) {
                        self.halt.store(true, Ordering::SeqCst);
                    }
                    if self.halted() {
                        // Whoever waits for a solver now waits for nothing. What it says after this is not looked at.
                        proc::kill_own_children();
                        std::thread::sleep(Duration::from_millis(100));
                    }
                    std::thread::sleep(Duration::from_millis(20));
                }
            });
        }
        if let Some(e) = lock(&self.broken).take() {
            return Err(e);
        }
        let done = {
            let s = &lock(&self.shared).state;
            let alarm = s.open_alarms().first();
            if let Some(Event::Checked { branch, attempt, .. }) = &s.winner {
                let how = if *attempt == 0 {
                    "the code needs nothing beside it, so no agent was asked".to_string()
                } else {
                    format!("{} found it in attempt {attempt}", s.branches[*branch].name)
                };
                Some((Outcome::Proved, how))
            } else if let Some(a) = alarm.filter(|_| s.stopped() || s.branches.iter().all(|b| b.ended.is_some())) {
                Some((Outcome::NeedsPerson, a.2.clone()))
            } else if s.branches.iter().all(|b| b.ended.is_some()) {
                let why: Vec<String> =
                    s.branches.iter().filter_map(|b| Some(format!("{}: {}", b.name, b.ended.as_ref()?.1))).collect();
                Some((Outcome::NotProved, why.join("; ")))
            } else {
                None
            }
        };
        let Some((outcome, what)) = done else { return Ok(Finish::Interrupted) };
        self.write(&Event::Ended { outcome, what })?;
        let call = Some(lock(&self.shared).state.clone()).filter(State::stopped);
        if let Some(s) = call {
            self.notify(&s.open_alarms()[0].2);
        }
        Ok(Finish::Ended(Box::new(lock(&self.shared).state.clone())))
    }

    fn halted(&self) -> bool {
        self.halt.load(Ordering::SeqCst)
    }

    fn write(&self, e: &Event) -> Result<(), String> {
        let mut s = lock(&self.shared);
        self.write_locked(&mut s, e)
    }

    fn write_locked(&self, s: &mut Shared, e: &Event) -> Result<(), String> {
        let at = s.log.write(e)?;
        s.state.apply(at, e);
        (self.run.watch)(&s.state, e);
        Ok(())
    }

    /// Records what a branch did, unless the run is over. `last`: and the run is over with this.
    fn record(&self, e: Event, last: bool) -> Result<(), Stop> {
        let mut s = lock(&self.shared);
        if self.halted() {
            return Err(Stop::Halted);
        }
        self.write_locked(&mut s, &e)?;
        if last {
            self.halt.store(true, Ordering::SeqCst);
            return Err(Stop::Halted);
        }
        Ok(())
    }

    fn look(&self, branch: usize) -> Branch {
        lock(&self.shared).state.branches[branch].clone()
    }

    /// Code that is given may need nothing beside it, and then no agent is asked. If it is wrong, none is asked in vain.
    fn alone(&self) -> Result<(), Stop> {
        let _others_wait = lock(&self.alone);
        if self.halted() {
            return Err(Stop::Halted);
        }
        if verify::given(self.run.backend, &self.run.pinned.task).is_none() || lock(&self.shared).state.alone.is_some()
        {
            return Ok(());
        }
        self.decide(0, 0, Candidate::default(), None)
    }

    fn branch(&self, i: usize) -> Result<(), Stop> {
        self.alone()?;
        let limits = &self.run.project.config.limits;
        loop {
            if self.halted() {
                return Err(Stop::Halted);
            }
            let b = self.look(i);
            if b.ended.is_some() {
                return Ok(());
            }
            match b.step.clone() {
                Step::Ask => {
                    let end = lock(&self.shared).state.limit(i, limits);
                    if let Some((why, what)) = end {
                        return self.record(Event::BranchEnded { branch: i, why, what }, false);
                    }
                    self.pause(limits.pause, b.agent_fails)?;
                    let attempt = b.attempts + 1;
                    let text = self.prompt(i, &b, attempt)?;
                    let cost = tokens(&text);
                    let prompt = self.blobs.put(&text)?;
                    let mut s = lock(&self.shared);
                    if self.halted() {
                        return Err(Stop::Halted);
                    }
                    // With the lock, so that no two branches spend the same rest of the budget.
                    let e = if s.state.tokens + cost >= limits.tokens {
                        let what = format!("the budget of {} tokens is used up", limits.tokens);
                        Event::BranchEnded { branch: i, why: Why::Tokens, what }
                    } else {
                        Event::Asked { branch: i, attempt, prompt, tokens: cost }
                    };
                    self.write_locked(&mut s, &e)?;
                }
                Step::Asked(prompt) => self.ask(i, b.attempts, &self.blobs.get(&prompt)?)?,
                Step::Answered(answer) => self.judge(i, &b, &self.blobs.get(&answer)?)?,
            }
        }
    }

    /// Waits before the command is tried again, longer each time.
    fn pause(&self, first: Duration, fails: u32) -> Result<(), Stop> {
        if fails == 0 {
            return Ok(());
        }
        let until = std::time::Instant::now() + first * 2u32.pow(fails.min(8) - 1);
        while std::time::Instant::now() < until {
            if self.halted() {
                return Err(Stop::Halted);
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        Ok(())
    }

    fn prompt(&self, i: usize, b: &Branch, attempt: u32) -> Result<String, String> {
        let agent = self.agents[i];
        let mut last = None;
        let alone = lock(&self.shared).state.alone.clone();
        if let Some(Event::Checked { attempt, candidate, verdict, judgement, .. }) = b.last.as_ref().or(alone.as_ref())
        {
            last = Some(Last {
                candidate: if *attempt == 0 { None } else { Some(self.blobs.get_json(candidate)?) },
                verdict: Some(self.blobs.get_json(verdict)?),
                judgement: judgement.clone(),
                unusable: None,
            });
        }
        if let Some(why) = &b.unusable {
            let l = last.get_or_insert(Last { candidate: None, verdict: None, judgement: None, unusable: None });
            l.unusable = Some(why.clone());
        }
        let task = &self.run.pinned.task;
        let situation = Situation {
            branch: i,
            branches: self.agents.len(),
            attempt,
            hints: &agent.hints,
            lemmas: self.lemmas(last.as_ref()),
            last,
            history: &b.history,
        };
        let text =
            prompt::prove(self.run.backend, task, &situation, agent.format, self.run.project.config.limits.prompt)?;
        Ok(prompt::wrap(agent.format, "prove", task, i, attempt, text))
    }

    /// Advice from earlier proofs. Without a store the search goes on, only without advice.
    fn lemmas(&self, last: Option<&Last>) -> Vec<mantis_lemmas::Lemma> {
        let Some(path) = self.run.project.lemma_store().filter(|p| p.exists()) else { return vec![] };
        let task = &self.run.pinned.task;
        let open = match last.and_then(|l| l.verdict.as_ref()) {
            Some(Verdict::Rejected { obligations, feedback }) if !obligations.is_empty() => {
                let open = obligations.iter().filter(|o| o.outcome != mantis_core::Outcome::Proved);
                Some(open.map(|o| o.name.clone() + " ").collect::<String>() + feedback)
            }
            // A missing file or a slip in its form says nothing about the goal.
            _ => None,
        };
        let query = open.unwrap_or_else(|| {
            let texts = task.spec.values().filter(|t| digits_only(t).is_none());
            texts.fold(task.name.clone(), |a, t| a + " " + t)
        });
        Store::open(&path).and_then(|s| s.search(&query, Some(&task.backend), 4)).unwrap_or_else(|e| {
            (self.run.warn)(&format!("no lemmas for this prompt: {e}"));
            vec![]
        })
    }

    fn ask(&self, branch: usize, attempt: u32, prompt: &str) -> Result<(), Stop> {
        let agent = self.agents[branch];
        let limits = &self.run.project.config.limits;
        let left = limits.tokens.saturating_sub(lock(&self.shared).state.tokens);
        let max_out = limits.answer.min(usize::try_from(left * BYTES_PER_TOKEN).unwrap_or(usize::MAX)).max(1024);
        let started = |pid: u32| {
            let start = proc::start_of(pid).unwrap_or_default();
            // If it cannot be written, the next event cannot either, and that one is looked at.
            let _ = self.record(Event::Working { branch, pid, start }, false);
        };
        let root = &self.run.project.root;
        let ended = call(agent, root, prompt, max_out, &self.halt, started, self.run.warn);
        if self.halted() {
            return Err(Stop::Halted);
        }
        match ended {
            Ok((text, millis)) => {
                // The agent may say that it has used more, never that it has used less.
                let said =
                    if agent.format == Format::Json { answer::read_json(&text).map_or(0, |a| a.tokens) } else { 0 };
                let tokens = tokens(&text).max(said);
                let answer = self.blobs.put(&text)?;
                self.record(Event::Answered { branch, attempt, answer, tokens, millis }, false)?;
            }
            Err(f) => {
                let e = Event::AgentFailed { branch, attempt, why: f.why, tokens: f.tokens, millis: f.millis };
                self.record(e, false)?;
            }
        }
        // The agent had the whole time to do it, whatever it has answered.
        let now = Project::open(&self.run.project.root).and_then(|p| p.approved_task());
        if now.as_ref().map(Pinned::hash) != Ok(self.hash.clone()) {
            let what = match now {
                Ok(_) => {
                    "the specification and its approval were both changed on the disk while the run went on".into()
                }
                Err(e) => {
                    format!("the specification or its approval was changed on the disk while the run went on: {e}")
                }
            };
            return self.record(Event::Alarm { branch, kind: Alarm::Tampering, what }, true);
        }
        Ok(())
    }

    fn notify(&self, what: &str) {
        let command = &self.run.project.config.notify.command;
        if command.is_empty() {
            return;
        }
        let message = format!("Mantis needs you for {}: {}", self.run.pinned.task.name, line(what, 500));
        let argv: Vec<String> = command.iter().map(|a| a.replace("{message}", &message)).collect();
        let job = proc::Job {
            argv: &argv,
            stdin: message.clone().into_bytes(),
            folder: &self.run.project.root,
            env: vec![],
            time: Duration::from_secs(20),
            max_out: 64 * 1024,
        };
        match proc::run(job, &AtomicBool::new(false), |_| {}) {
            Ok(e) if e.how == proc::End::Code(0) => {}
            Ok(e) => (self.run.warn)(&format!("the command of [notify] ended with {:?}: {}", e.how, line(&e.err, 200))),
            Err(e) => (self.run.warn)(&format!("[notify]: {e}")),
        }
    }

    fn judge(&self, branch: usize, b: &Branch, text: &str) -> Result<(), Stop> {
        let attempt = b.attempts;
        let unusable = |why: String| self.record(Event::Unusable { branch, attempt, why }, false);
        let read = match self.agents[branch].format {
            Format::Text => answer::read(text),
            Format::Json => answer::read_json(text),
        };
        let mut a = match read {
            Ok(a) => a,
            Err(why) => return unusable(why),
        };
        // Code that is given can no more be changed by an agent than the rest of the specification.
        let given = verify::given(self.run.backend, &self.run.pinned.task).is_some();
        let fixed = |side: Side| side == Side::Specification || (given && side == Side::Implementation);
        if let Some(f) = a.fault.as_ref().filter(|f| fixed(f.side)) {
            let wrong = if f.side == Side::Specification { "the specification" } else { "the code that is given" };
            let what = format!("{} says that {wrong} is wrong: {}", b.name, line(&f.reason, 1000));
            self.record(Event::Alarm { branch, kind: Alarm::Specification, what: what.clone() }, false)?;
            self.notify(&what);
            return Ok(());
        }
        if let Some(why) = &a.give_up {
            let what = format!("the agent gave up: {}", line(why, 1000));
            return self.record(Event::BranchEnded { branch, why: Why::GaveUp, what }, false);
        }
        if a.is_empty() {
            return unusable(answer::NO_FILE.into());
        }
        let before: Candidate = match &b.last {
            Some(Event::Checked { candidate, .. }) => self.blobs.get_json(candidate)?,
            _ => Candidate::default(),
        };
        for k in std::mem::take(&mut a.keep) {
            match before.files.get(&k) {
                // A new text for it in the same answer says more than `keep`.
                Some(t) => drop(a.files.entry(k).or_insert_with(|| t.clone())),
                None => return unusable(format!("it keeps {k}, which its last candidate did not have")),
            }
        }
        self.decide(branch, attempt, Candidate { files: a.files }, a.fault)
    }

    /// Has the checker decide about a candidate, and writes it down.
    fn decide(
        &self,
        branch: usize,
        attempt: u32,
        candidate: Candidate,
        fault: Option<answer::Fault>,
    ) -> Result<(), Stop> {
        let given = verify::given(self.run.backend, &self.run.pinned.task).is_some();
        let candidate_hash = hash_files(&candidate.files);
        let known = lock(&self.shared).state.seen.get(&candidate_hash).cloned();
        // What is forbidden is so every time, and a person hears of it every time.
        if let Some(Event::Checked {
            candidate,
            verdict,
            failed,
            total,
            said,
            refuted,
            judgement,
            forbidden: forbidden @ None,
            given_is_wrong: given_is_wrong @ false,
            ..
        }) = known
        {
            let (proved, millis) = (false, 0);
            let e = Event::Checked {
                branch,
                attempt,
                candidate,
                candidate_hash,
                verdict,
                proved,
                failed,
                total,
                said,
                millis,
                forbidden,
                given_is_wrong,
                refuted,
                judgement,
                fault,
            };
            return self.record(e, false);
        }

        let began = now_ms();
        let verdict = {
            let _turn = self.turn()?;
            let l = &self.run.project.config.limits;
            let room = Room { time: l.check_time, memory_mb: l.check_memory_mb };
            verify::check(self.run.backend, &self.run.pinned, &candidate, room)
        };
        // Its solver may have been killed because the run is over.
        if self.halted() {
            return Err(Stop::Halted);
        }
        let verdict = verdict.map_err(|f| Stop::Broken(f.0))?;
        let (proved, obligations) = match &verdict {
            Verdict::Proved(p) => (true, p.obligations.as_slice()),
            Verdict::Rejected { obligations, .. } => (false, obligations.as_slice()),
            Verdict::Forbidden { .. } => (false, &[][..]),
        };
        let mut failed: Vec<String> =
            obligations.iter().filter(|o| o.outcome != mantis_core::Outcome::Proved).map(|o| o.name.clone()).collect();
        failed.dedup();
        if failed.is_empty() && !proved {
            failed.push(WHOLE.into());
        }
        let forbidden = match &verdict {
            Verdict::Forbidden { what } => Some(what.clone()),
            _ => None,
        };
        let refuted = first_refuted(obligations).map(|(n, c)| (n.to_string(), c.clone()));
        // A run of the code has shown it, so it does not depend on what the candidate says.
        let given_is_wrong = given && refuted.as_ref().is_some_and(|(_, c)| c.confirmed);
        let judgement = refuted.as_ref().map(|(n, c)| {
            // Candidates for code that is given are no different implementations.
            let earlier = if given { vec![] } else { lock(&self.shared).state.refuted.clone() };
            judge(n, c, &candidate_hash, &earlier)
        });
        let e = Event::Checked {
            branch,
            attempt,
            candidate: self.blobs.put_json(&candidate)?,
            candidate_hash,
            verdict: self.blobs.put_json(&verdict)?,
            proved,
            said: match &verdict {
                Verdict::Rejected { feedback, .. } => first_words(feedback, &failed),
                _ => String::new(),
            },
            failed,
            total: obligations.len(),
            millis: now_ms().saturating_sub(began),
            refuted,
            judgement,
            fault,
            forbidden: forbidden.clone(),
            given_is_wrong,
        };
        self.record(e, proved || forbidden.is_some() || given_is_wrong)
    }

    fn turn(&self) -> Result<Turn<'_>, Stop> {
        let mut free = lock(&self.checks);
        while *free == 0 {
            if self.halted() {
                return Err(Stop::Halted);
            }
            free = self.free.wait_timeout(free, Duration::from_millis(100)).unwrap_or_else(|p| p.into_inner()).0;
        }
        *free -= 1;
        Ok(Turn { count: &self.checks, free: &self.free })
    }
}

/// What the checker says first, for the one line that a run says about an attempt. That line names what is open, so it
/// is not named again.
fn first_words(feedback: &str, failed: &[String]) -> String {
    let all = line(feedback, usize::MAX);
    let named = failed.first().map(|f| line(f, usize::MAX)).filter(|f| !f.is_empty());
    let after = named.and_then(|f| all.find(&f).filter(|at| *at < 40).map(|at| all[at + f.len()..].trim()));
    line(after.filter(|a| !a.is_empty()).unwrap_or(&all), 200)
}

/// The right to run one check.
struct Turn<'a> {
    count: &'a Mutex<usize>,
    free: &'a Condvar,
}

impl Drop for Turn<'_> {
    fn drop(&mut self) {
        *lock(self.count) += 1;
        self.free.notify_one();
    }
}

pub struct CallFailed {
    pub why: String,
    pub tokens: u64,
    pub millis: u64,
}

/// Starts the command of an agent with a prompt, in an empty folder, and returns what it writes.
pub fn call(
    agent: &AgentConfig,
    root: &Path,
    prompt: &str,
    max_out: usize,
    stop: &AtomicBool,
    started: impl FnOnce(u32),
    warn: &(dyn Fn(&str) + Sync),
) -> Result<(String, u64), CallFailed> {
    let no = |why: String| CallFailed { why, tokens: 0, millis: 0 };
    let folder = verify::folder().map_err(|f| no(f.0))?;
    let file = folder.path().join("prompt.md");
    let asks = |what: &str| agent.command.iter().any(|a| a.contains(what));
    if asks("{file}") {
        std::fs::write(&file, prompt).map_err(|e| no(format!("cannot write the prompt: {e}")))?;
    }
    if asks("{prompt}") {
        // Linux takes 128 KiB for one argument, macOS 1 MiB for all with the environment.
        let most = if cfg!(target_os = "macos") { 768 * 1024 } else { 128 * 1024 - 1 };
        if prompt.len() > most {
            return Err(no(format!(
                "the prompt has {} bytes, and an argument may have {most} here: give it on standard input (leave {{prompt}} \
                 out of the command), as a file ({{file}}), or lower [limits] prompt",
                prompt.len()
            )));
        }
    }
    let argument = prompt.replace('\0', "\u{fffd}");
    let argv: Vec<String> = agent
        .command
        .iter()
        // The prompt last: a `{file}` in its text is not ours.
        .map(|a| a.replace("{file}", &file.to_string_lossy()).replace("{prompt}", &argument))
        .collect();
    if !guard::on_path(&argv[0]) {
        return Err(no(format!("the program {:?} is not there", argv[0])));
    }
    let argv = if agent.protect && guard::kind().is_ok() { guard::read_only(root, argv).map_err(no)? } else { argv };
    let job = proc::Job {
        argv: &argv,
        stdin: if asks("{prompt}") || asks("{file}") { vec![] } else { prompt.as_bytes().to_vec() },
        folder: folder.path(),
        env: vec![("MANTIS_AGENT".into(), "1".into()), ("MANTIS_PROJECT".into(), root.to_string_lossy().into_owned())],
        time: agent.time,
        max_out,
    };
    let e = proc::run(job, stop, started).map_err(no)?;
    let text = String::from_utf8_lossy(&e.out).into_owned();
    let err = line(&e.err, 600);
    let mut why = match e.how {
        proc::End::Code(0) if !text.trim().is_empty() => {
            if !err.is_empty() && text.len() < 200 {
                warn(&format!("{} also says: {err}", agent.name));
            }
            return Ok((text, e.millis));
        }
        proc::End::Code(0) => "it ended without an answer".to_string(),
        proc::End::Code(c) => format!("it ended with status {c}"),
        proc::End::Signal(s) => format!("signal {s} ended it"),
        proc::End::TimeOut => format!("it had no answer after {} s", agent.time.as_secs()),
        proc::End::Flood => format!("it wrote more than {max_out} bytes"),
        proc::End::Stopped => "it was stopped".to_string(),
    };
    if !err.is_empty() {
        why.push_str(&format!(": {err}"));
    }
    if err.contains("sandbox_apply") {
        why.push_str(
            " (this agent brings a sandbox of its own, which does not work inside another: set protect = false)",
        );
    }
    // Models are paid for what they say before they fail, too.
    Err(CallFailed { why, tokens: tokens(&text), millis: e.millis })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_open_is_named_once() {
        let name = "mul(uint256): it reverts only when a * b >= 2 ** 256";
        let failed = [name.to_string()];
        let said = first_words(&format!("not shown: {name}\n  the way there: mul > fail\n"), &failed);
        assert_eq!(said, "the way there: mul > fail");
        // Nothing but the name, another text, no name at all: then it stays as it is.
        assert_eq!(first_words(&format!("not shown: {name}"), &failed), format!("not shown: {name}"));
        assert_eq!(first_words("error: timeout", &failed), "error: timeout");
        assert_eq!(first_words("error: timeout", &[]), "error: timeout");
        assert_eq!(first_words(&"x".repeat(500), &[]).chars().count(), 200);
    }
}
