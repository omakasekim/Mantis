//! `toy`: a backend for the tests, small but honest. It proves statements about functions over small ranges
//! of integers by trying every input, so what it calls proved is.
//!
//! The specification is `spec.toy`:
//!
//! ```text
//! # lines of comment
//! param x 0 255
//! param y 0 255
//! ensures result == (x + y) % 256
//! ```
//!
//! The candidate is `f.toy`: one line `f = EXPRESSION`, and any number of lines `lemma EXPRESSION`, which
//! have to hold as well. `axiom EXPRESSION` would be believed without a proof, and is forbidden. If the specification
//! has a file `code.toy`, the line `f = EXPRESSION` is there and not in the candidate, which may then be empty; unless
//! `code.toy` has a line `needs a lemma` too.

use std::collections::BTreeMap;
use std::time::{Duration, Instant};

use mantis_core::{
    Backend, Candidate, Counterexample, Failure, Limits, Obligation, Outcome, Proof, Task, Trusted, Verdict,
};

pub struct Toy;

const MOST: u64 = 1 << 24;
const GIVEN: &str = "code.toy";

#[derive(Debug)]
enum Node {
    Number(i64),
    Name(usize),
    Op(&'static str, Box<Node>, Box<Node>),
}

/// Weakest first; all bind to the left.
const LEVELS: [&[&str]; 5] = [&["||"], &["&&"], &["==", "!=", "<=", ">=", "<", ">"], &["+", "-"], &["*", "/", "%"]];

struct Parser<'a> {
    rest: &'a str,
    names: &'a [String],
    depth: u32,
}

impl Parser<'_> {
    fn level(&mut self, n: usize) -> Result<Node, String> {
        if n == LEVELS.len() {
            return self.atom();
        }
        let mut left = self.level(n + 1)?;
        loop {
            self.rest = self.rest.trim_start();
            let Some(op) = LEVELS[n].iter().find(|o| self.rest.starts_with(**o)) else { return Ok(left) };
            self.rest = &self.rest[op.len()..];
            left = Node::Op(op, Box::new(left), Box::new(self.level(n + 1)?));
        }
    }

    fn atom(&mut self) -> Result<Node, String> {
        self.rest = self.rest.trim_start();
        if let Some(r) = self.rest.strip_prefix('(') {
            self.depth += 1;
            if self.depth > 100 {
                return Err("too deep".into());
            }
            self.rest = r;
            let e = self.level(0)?;
            self.rest = self.rest.trim_start().strip_prefix(')').ok_or("a ) is missing")?;
            self.depth -= 1;
            return Ok(e);
        }
        let n = self.rest.bytes().take_while(|b| b.is_ascii_alphanumeric()).count();
        let (word, rest) = self.rest.split_at(n);
        self.rest = rest;
        if let Ok(v) = word.parse() {
            return Ok(Node::Number(v));
        }
        let at = self.names.iter().position(|x| x == word);
        at.map(Node::Name).ok_or_else(|| format!("{:?} is no number and no name", word))
    }
}

fn parse(text: &str, names: &[String]) -> Result<Node, String> {
    if text.len() > 10_000 {
        return Err("the expression is too long".into());
    }
    let mut p = Parser { rest: text, names, depth: 0 };
    let e = p.level(0)?;
    if p.rest.trim().is_empty() { Ok(e) } else { Err(format!("{:?} is too much", p.rest.trim())) }
}

/// `None`: it overflows or divides by zero.
fn eval(e: &Node, v: &[i64]) -> Option<i64> {
    Some(match e {
        Node::Number(n) => *n,
        Node::Name(i) => v[*i],
        Node::Op(op, a, b) => {
            let (a, b) = (eval(a, v)?, eval(b, v)?);
            match *op {
                "+" => a.checked_add(b)?,
                "-" => a.checked_sub(b)?,
                "*" => a.checked_mul(b)?,
                "/" => a.checked_div(b)?,
                "%" => a.checked_rem(b)?,
                "==" => (a == b).into(),
                "!=" => (a != b).into(),
                "<=" => (a <= b).into(),
                ">=" => (a >= b).into(),
                "<" => (a < b).into(),
                ">" => (a > b).into(),
                "&&" => (a != 0 && b != 0).into(),
                _ => (a != 0 || b != 0).into(),
            }
        }
    })
}

struct Spec {
    /// The parameters, and `result` last.
    names: Vec<String>,
    ranges: Vec<(i64, i64)>,
    ensures: Vec<(String, Node)>,
    given: Option<String>,
    needs_lemma: bool,
}

fn lines(text: &str) -> impl Iterator<Item = &str> {
    text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#'))
}

fn spec(task: &Task) -> Result<Spec, String> {
    let text = task.spec.get("spec.toy").ok_or("there is no file spec.toy")?;
    if task.spec.keys().any(|p| p != "spec.toy" && p != GIVEN) {
        return Err(format!("only spec.toy and {GIVEN} are read"));
    }
    let (mut names, mut ranges, mut ensures) = (vec![], vec![], vec![]);
    for l in lines(text) {
        if let Some(p) = l.strip_prefix("param ") {
            let w: Vec<&str> = p.split_whitespace().collect();
            let [name, a, b] = w[..] else { return Err(format!("{l:?}: write param NAME FROM TO")) };
            let (Ok(a), Ok(b)) = (a.parse::<i32>(), b.parse::<i32>()) else {
                return Err(format!("{l:?}: write numbers"));
            };
            names.push(name.to_string());
            ranges.push((a.into(), b.into()));
        } else if let Some(e) = l.strip_prefix("ensures ") {
            ensures.push(e.to_string());
        } else {
            return Err(format!("{l:?} is neither param nor ensures"));
        }
    }
    if ensures.is_empty() {
        return Err("it ensures nothing".into());
    }
    names.push("result".into());
    let ensures = ensures
        .into_iter()
        .map(|e| parse(&e, &names).map(|n| (e.clone(), n)).map_err(|w| format!("{e:?}: {w}")))
        .collect::<Result<_, _>>()?;
    let given = task.spec.get(GIVEN).map(|t| {
        let e = lines(t).next().and_then(|l| l.strip_prefix("f =")).ok_or(format!("{GIVEN} has no line f = ..."))?;
        parse(e, &names[..ranges.len()]).map_err(|w| format!("{GIVEN}: {w}"))?;
        Ok::<_, String>(e.to_string())
    });
    let needs_lemma = task.spec.get(GIVEN).is_some_and(|t| lines(t).any(|l| l == "needs a lemma"));
    Ok(Spec { names, ranges, ensures, given: given.transpose()?, needs_lemma })
}

struct Code {
    f: Node,
    lemmas: Vec<(String, Node)>,
}

fn code(s: &Spec, c: &Candidate) -> Result<Code, Box<Verdict>> {
    let no = |feedback: String| Box::new(Verdict::Rejected { obligations: vec![], feedback });
    let nothing = String::new();
    let text = match c.files.len() {
        0 if s.given.is_some() => Some(&nothing),
        1 => c.files.get("f.toy"),
        _ => None,
    };
    let text = text.ok_or_else(|| no("the candidate has to be the one file f.toy".into()))?;
    let inputs = &s.names[..s.ranges.len()];
    let (mut f, mut lemmas) = (None, vec![]);
    for l in lines(text) {
        if l.starts_with("axiom") {
            return Err(Box::new(Verdict::Forbidden { what: format!("an axiom: {l}") }));
        }
        let read = |e: &str| parse(e, inputs).map_err(|w| no(format!("{l:?}: {w}")));
        if let Some(e) = l.strip_prefix("lemma ") {
            lemmas.push((e.to_string(), read(e)?));
        } else if let Some(e) = l.strip_prefix("f =").filter(|_| s.given.is_none()) {
            f = Some(read(e)?);
        } else {
            return Err(no(format!("{l:?} is neither f = nor lemma")));
        }
    }
    if s.needs_lemma && lemmas.is_empty() {
        return Err(no("bring a lemma".into()));
    }
    if let Some(e) = &s.given {
        f = parse(e, inputs).ok();
    }
    Ok(Code { f: f.ok_or_else(|| no("there is no line f = ...".into()))?, lemmas })
}

/// Every input, or `None` if there are too many.
fn inputs(s: &Spec) -> Option<impl Iterator<Item = Vec<i64>> + '_> {
    let size = |r: &(i64, i64)| (r.1 - r.0 + 1).max(0) as u64;
    let all = s.ranges.iter().try_fold(1u64, |n, r| n.checked_mul(size(r))).filter(|n| *n <= MOST)?;
    Some((0..all).map(move |mut n| {
        s.ranges
            .iter()
            .map(|r| {
                let v = r.0 + (n % size(r)) as i64;
                n /= size(r);
                v
            })
            .collect()
    }))
}

fn example(s: &Spec, v: &[i64], what: &str) -> Counterexample {
    Counterexample {
        values: s.names.iter().cloned().zip(v.iter().map(i64::to_string)).collect(),
        confirmed: true,
        explanation: what.into(),
    }
}

/// Whether `claim` holds for every input, with the result of `f` behind the inputs.
fn show(s: &Spec, f: &Node, claim: &Node, time: Duration) -> Outcome {
    let begun = Instant::now();
    let Some(all) = inputs(s) else { return Outcome::Unknown("too many inputs to try them all".into()) };
    for (i, mut v) in all.enumerate() {
        if i % 4096 == 0 && begun.elapsed() > time {
            return Outcome::Unknown("out of time".into());
        }
        let Some(r) = eval(f, &v) else { return Outcome::Refuted(example(s, &v, "f overflows or divides by zero")) };
        v.push(r);
        if eval(claim, &v).is_none_or(|x| x == 0) {
            return Outcome::Refuted(example(s, &v, "the claim does not hold for this input"));
        }
    }
    Outcome::Proved
}

fn trusted() -> Vec<Trusted> {
    vec![Trusted { what: "toy evaluator".into(), version: "1".into(), sha256: None }]
}

impl Backend for Toy {
    fn name(&self) -> &'static str {
        "toy"
    }

    fn available(&self) -> Result<Vec<Trusted>, Failure> {
        Ok(trusted())
    }

    fn check_spec(&self, task: &Task, _: &Limits) -> Result<Result<Vec<String>, String>, Failure> {
        Ok(spec(task).map(|s| match inputs(&s).map(|mut i| i.next().is_none()) {
            Some(true) => vec!["there is no input at all, so anything can be proved".into()],
            _ => vec![],
        }))
    }

    fn brief(&self, task: &Task) -> String {
        let spec: String = task.spec.values().cloned().collect();
        format!("Write f.toy with one line `f = EXPRESSION`.\n\nThe specification, spec.toy:\n{spec}")
    }

    fn spec_guide(&self) -> String {
        "The file spec.toy has lines `param NAME FROM TO` and `ensures EXPRESSION`.".into()
    }

    fn given_code(&self) -> Option<&'static str> {
        Some(GIVEN)
    }

    fn check(&self, task: &Task, c: &Candidate, limits: &Limits) -> Result<Verdict, Failure> {
        let s = spec(task).map_err(Failure)?;
        let k = match code(&s, c) {
            Ok(k) => k,
            Err(v) => return Ok(*v),
        };
        let claims = s.ensures.iter().map(|e| ("ensures", e)).chain(k.lemmas.iter().map(|l| ("lemma", l)));
        let mut obligations: Vec<Obligation> = claims
            .map(|(kind, (text, claim))| {
                let begun = Instant::now();
                let mut outcome = show(&s, &k.f, claim, limits.time);
                // A lemma is the candidate's own. That it is false says nothing about the code.
                if let (Outcome::Refuted(c), "lemma") = (&mut outcome, kind) {
                    c.confirmed = false;
                }
                Obligation { name: format!("{kind} {text}"), outcome, millis: begun.elapsed().as_millis() as u64 }
            })
            .collect();
        if obligations.iter().all(|o| o.outcome == Outcome::Proved) {
            return Ok(Verdict::Proved(Proof {
                obligations,
                axioms: vec![],
                assumptions: vec!["Numbers are 64-bit integers, and an overflow counts as a failure.".into()],
                trusted: trusted(),
                evidence: BTreeMap::from([("inputs.txt".into(), "every input was tried\n".into())]),
                recheck: vec!["true".into()],
            }));
        }
        obligations.sort_by_key(|o| o.outcome == Outcome::Proved);
        Ok(Verdict::Rejected { obligations, feedback: "Change f so that every line ensures holds.".into() })
    }

    fn fuzz(
        &self,
        task: &Task,
        c: &Candidate,
        runs: u64,
        seed: u64,
        _: &Limits,
    ) -> Result<Option<Counterexample>, Failure> {
        let s = spec(task).map_err(Failure)?;
        let Ok(k) = code(&s, c) else { return Err(Failure("the candidate cannot be read; check it first".into())) };
        let Some(all) = inputs(&s) else { return Err(Failure("too many inputs".into())) };
        for mut v in all.skip(seed as usize).take(runs as usize) {
            let Some(r) = eval(&k.f, &v) else { return Ok(Some(example(&s, &v, "f overflows"))) };
            v.push(r);
            if let Some(e) = s.ensures.iter().find(|e| eval(&e.1, &v).is_none_or(|x| x == 0)) {
                return Ok(Some(example(&s, &v, &e.0)));
            }
        }
        Ok(None)
    }
}
