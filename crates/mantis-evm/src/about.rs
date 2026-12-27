//! What a person should know about a specification before approving it: that no code can do what it says, which of its
//! words say nothing, and what it leaves open. It is found with calls that are made up, so there is an example for
//! everything found, and not everything is found. Nothing of this takes part in a proof.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use std::time::{Duration, Instant};

use mantis_core::Failure;
use num_bigint::BigUint;

use crate::block::{End, FRAME, Part, any_end, short, show, show_bytes};
use crate::eval::{Eval, Model, Val};
use crate::facts::Facts;
use crate::fuzz::{MadeUp, calls};
use crate::lang::{Call, Diag, Kind, R, Slot, Ty};
use crate::smt::{Answer, Mode, Script, Solver, script};
use crate::spec::{Place, V};
use crate::term::{Arena, Node, T, low64, to_bytes};
use crate::verify::title;

/// So many calls are made up for each part, and looked at in groups as long as there is time.
const CALLS: usize = 48;
const GROUP: usize = 12;
const TIME: Duration = Duration::from_secs(4);
/// For one question. Nearly all are answered at once.
const EACH: Duration = Duration::from_secs(2);
/// Statements about all values are taken apart into one for each of them, if there are no more than so many in a call.
const FEW: usize = 500;

type Statements = Vec<(String, T)>;

/// Warnings, or why the part cannot be meant like this. What is said of the whole contract is looked at with the
/// `first` part. When `time` is over nothing more is looked for.
pub fn about_part(p: &Part, solver: &Solver, first: bool, time: Duration) -> Result<R<Vec<String>>, Failure> {
    let (a, b) = (p.a, p.block);
    let about = About::new(p, solver, time)?;
    let name = title(b);
    let mut w = if first { on_each_other(p) } else { vec![] };
    for d in p.spec.duties.iter().filter(|_| first) {
        if about.ask(&d.hyps, d.goal)? != Answer::Unsat {
            let what = "it could not be shown that this comes to an end, so the definition means nothing";
            return Ok(Err(Diag::new(d.pos, what).help(
                "the number after `decreases` has to be smaller here than where the definition began, and not below zero",
            )));
        }
    }
    for d in p.duties.iter().filter(|_| first) {
        match about.ask(&d.hyps, d.goal)? {
            Answer::Unsat => {}
            Answer::Sat(_) => {
                return Ok(Err(Diag::new(d.pos, format!("it could not be shown that {}", d.name))
                    .help("say `<=` and not `==` where it speaks of `selfbalance` or the time")));
            }
            Answer::Unknown(_) => w.push(format!("it is not known whether {}.", d.name)),
        }
    }
    let no = a.bool(false);
    match about.ask(&p.hyps, no)? {
        Answer::Unsat => {
            return Ok(Err(Diag::new(b.pos, "no call meets everything that is required here, so any code would do")));
        }
        Answer::Unknown(_) => w.push(format!("{name}: it is not known whether any call meets everything it requires.")),
        Answer::Sat(_) => {}
    }
    let mut made = vec![];
    if a.as_bool(p.must_revert) != Some(true) && !about.over() {
        made = calls(p, CALLS).map_err(broken)?;
        if made.is_empty() {
            w.push(format!(
                "{name}: no call could be made up that meets everything required. So it is not known whether its lines fit together, or what they leave open."
            ));
        }
    }
    match about.impossible(&made)? {
        Some((why, true)) => {
            return Ok(Err(
                Diag::new(b.pos, why).help("say what holds in this case, or with `reverts when` that it fails")
            ));
        }
        Some((why, false)) => w.push(format!("{name}: it seems that {why}")),
        None => {}
    }
    let fails = a.or(&[p.must_revert, p.may_revert]);
    let always = a.as_bool(fails) == Some(true);
    let meant = b.reverts.iter().any(|e| e.kind == Kind::Bool(true));
    if !meant && (always || (a.as_bool(fails).is_none() && about.ask(&p.hyps, fails)? == Answer::Unsat)) {
        w.push(format!(
            "{name}: code that always reverts would do. Say `reverts when` for what must fail, and nothing else may."
        ));
    }
    if b.reverts.is_empty() && b.may_revert.is_empty() {
        w.push(format!(
            "{name}: it must never revert, whatever the arguments and the value sent. Say `reverts when` if it should."
        ));
    }
    if !b.requires.is_empty() {
        let r: Vec<String> = b.requires.iter().map(|e| format!("({e})")).collect();
        w.push(format!(
            "{name}: nothing is said about calls for which not {}. If they have to fail, say so with `reverts when`.",
            r.join(" && ")
        ));
    }
    if b.modifies_all {
        w.push(format!("{name}: it may change any storage."));
    }
    if b.emits_all {
        w.push(format!("{name}: it may emit any event."));
    }
    w.extend(about.empty_words(first)?);
    let open = about.left_open(&made)?;
    // One that returns nothing and changes nothing is described by that.
    let nothing = matches!(&b.call, Call::Function { returns, .. } if returns.is_empty()) && b.modifies.is_empty();
    if !meant && !nothing && b.ensures.is_empty() && open.is_empty() {
        w.push(format!("{name}: there is no `ensures`, so nothing is said about what it does when it succeeds."));
    }
    w.extend(open);
    if about.left_out.get() {
        w.push(format!(
            "{name}: time was over before it was known whether its lines fit together, or what they leave open."
        ));
    }
    Ok(Ok(w))
}

/// Variables of the contract that lie in the same place, two by two.
fn on_each_other(p: &Part) -> Vec<String> {
    let mut all: Vec<_> = p.spec.variables().collect();
    all.sort_by_key(|(s, _)| (s.pos.line, s.pos.col));
    let bits = |s: &Slot| s.ty.bits().map_or(0..256, |n| 8 * s.offset..8 * s.offset + n);
    let mut out = vec![];
    for (i, (x, at)) in all.iter().enumerate() {
        for (y, there) in &all[i + 1..] {
            let (p, q) = (bits(x), bits(y));
            if at == there && x.transient == y.transient && p.start < q.end && q.start < p.end {
                out.push(format!(
                    "`{}` and `{}` have the same place in storage. If that is not meant, one of the slots is wrong.",
                    x.name, y.name
                ));
            }
        }
    }
    out
}

/// Everything here was translated once before, when the part was set up.
fn broken(d: Diag) -> Failure {
    Failure(format!("the specification could be read only once: {}", d.msg))
}

/// Something that a specification should fix.
struct Target {
    name: String,
    when: &'static str,
    /// Its value at two ends. Without one it is all of what is returned.
    at: Option<[V; 2]>,
    differ: T,
}

struct About<'x, 's, 'a> {
    p: &'x Part<'s, 'a>,
    a: &'a Arena,
    solver: &'x Solver,
    start: Instant,
    time: Duration,
    /// Whether something was not looked at because time was over.
    left_out: Cell<bool>,
    /// What the specification says nothing about, such as the time, if it does not.
    unsaid: BTreeSet<&'static str>,
}

impl<'x, 's, 'a> About<'x, 's, 'a> {
    fn new(p: &'x Part<'s, 'a>, solver: &'x Solver, time: Duration) -> Result<Self, Failure> {
        let a = p.a;
        let end = any_end(a);
        let mut said = p.hyps.clone();
        said.extend([p.must_revert, p.may_revert]);
        said.extend(p.statements(true, end.0, end.1, None).map_err(broken)?.iter().map(|x| x.1));
        let said: BTreeSet<T> = a.reachable(&said).into_iter().collect();
        let unsaid = p.spec.env.named().into_iter().filter(|x| !said.contains(&x.1)).map(|x| x.0).collect();
        Ok(About { p, a, solver, start: Instant::now(), time, left_out: Cell::new(false), unsaid })
    }

    /// Asked before each piece of the work that would be left out.
    fn over(&self) -> bool {
        let over = self.start.elapsed() >= self.time;
        self.left_out.set(self.left_out.get() || over);
        over
    }

    fn question(&self, hyps: &[T], goal: T, values: bool) -> Script {
        let p = self.p;
        let ready = Facts { arena: self.a, defs: &p.spec.defs, bounded: &p.bounded }.prepare(hyps, goal);
        script(self.a, &[ready.formulas, ready.facts, ready.products].concat(), Mode::Open, values)
    }

    fn ask(&self, hyps: &[T], goal: T) -> Result<Answer, Failure> {
        self.solver.ask(&self.question(hyps, goal, false), self.solver.time)
    }

    fn statements(&self, end: End) -> Result<Statements, Failure> {
        self.p.statements(true, end.0, end.1, None).map_err(broken)
    }

    /// Conditions that never come true, and promises that are true of any code.
    fn empty_words(&self, first: bool) -> Result<Vec<String>, Failure> {
        let (p, a, b) = (self.p, self.a, self.p.block);
        let name = title(b);
        let mut asked: Vec<(String, Script)> = vec![];
        for (word, all) in [("reverts when", &b.reverts), ("may revert when", &b.may_revert)] {
            for e in all.iter().filter(|e| !matches!(e.kind, Kind::Bool(_))) {
                let never = a.not(p.cx.truth(e).map_err(broken)?);
                asked.push((
                    format!("{name}: it never happens that {}, so `{word}` says nothing there.", short(e)),
                    self.question(&p.hyps, never, false),
                ));
            }
        }
        let end = any_end(a);
        let cx = p.at_end(end);
        let mut hyps = p.hyps.clone();
        hyps.push(a.not(p.must_revert));
        for e in &b.ensures {
            asked.push((
                format!("{name}: whatever the code does, `ensures {}` is true, so it promises nothing.", short(e)),
                self.question(&hyps, cx.truth(e).map_err(broken)?, false),
            ));
        }
        if first {
            let all = p.spec.invariants(end.0, false).map_err(broken)?;
            for (e, t) in p.spec.file.invariants.iter().zip(all) {
                asked.push((
                    format!("the invariant {} is true of any storage, so it says nothing.", short(e)),
                    self.question(&[], t, false),
                ));
            }
        }
        let (texts, scripts): (Vec<String>, Vec<Script>) = asked.into_iter().unzip();
        let mut out = vec![];
        for (texts, scripts) in texts.chunks(GROUP).zip(scripts.chunks(GROUP)) {
            if self.over() {
                break;
            }
            for (text, (r, _)) in texts.iter().zip(self.solver.ask_all(scripts, EACH)) {
                if r? == Answer::Unsat {
                    out.push(text.clone());
                }
            }
        }
        Ok(out)
    }

    /// The terms with everything put in that the call fixes, so that only the end is unknown.
    fn put_in(&self, call: &MadeUp, terms: &[T]) -> Vec<T> {
        let a = self.a;
        let mut e = Eval::new(a, &self.p.spec.defs, &call.model);
        let mut few = FEW;
        let terms: Vec<T> = terms.iter().map(|t| self.one_by_one(*t, &mut e, &mut few)).collect();
        let mut known = HashMap::new();
        for t in a.reachable(&terms).into_iter().filter(|t| a.ground(*t)) {
            if let Node::Keccak(parts) = &*a.node(t) {
                // Made anew from its parts, so that it stays known of what it is the hash.
                let parts: Option<Vec<T>> =
                    parts.iter().map(|x| e.bv(*x).ok().map(|v| a.big(v, a.width(*x)))).collect();
                known.extend(parts.map(|v| (t, a.keccak(&v))));
                continue;
            }
            match e.val(t) {
                Ok(Val::Bv(v)) => _ = known.insert(t, a.big(v, a.width(t))),
                Ok(Val::Bool(b)) => _ = known.insert(t, a.bool(b)),
                _ => {}
            }
        }
        terms.iter().map(|t| a.replace(*t, &mut known, &[])).collect()
    }

    /// The term with a statement for each value in place of one about a few of them, such as the elements of a list.
    /// There can be `few` more of these.
    fn one_by_one(&self, t: T, e: &mut Eval, few: &mut usize) -> T {
        let a = self.a;
        let mut with = HashMap::new();
        for x in a.reachable(&[t]).into_iter().filter(|x| a.ground(*x)) {
            let Node::Forall(level, w, body) = &*a.node(x) else { continue };
            let Some(values) = e.range(*level, *w, *body).filter(|v| v.len() <= *few) else { continue };
            *few -= values.len();
            let each = |v| self.one_by_one(a.instantiate(*body, &[(*level, a.big(v, *w))]), e, few);
            let all: Vec<T> = values.into_iter().map(each).collect();
            with.insert(x, a.and(&all));
        }
        if with.is_empty() { t } else { a.replace(t, &mut with, &[]) }
    }

    /// Asks about one call after the other, until there is no time left.
    fn ask_each<X>(
        &self,
        calls: &[&MadeUp],
        question: impl Fn(&MadeUp) -> Script,
        mut look: impl FnMut(&MadeUp, Answer) -> Option<X>,
    ) -> Result<Vec<X>, Failure> {
        let start = Instant::now();
        let mut out = vec![];
        for some in calls.chunks(GROUP) {
            if start.elapsed() > TIME || self.over() {
                break;
            }
            let scripts: Vec<Script> = some.iter().map(|c| question(c)).collect();
            for (c, (r, _)) in some.iter().zip(self.solver.ask_all(&scripts, EACH)) {
                out.extend(look(c, r?));
            }
        }
        Ok(out)
    }

    /// What the specification says of this end after this call. `others` are looked at too.
    fn after(&self, call: &MadeUp, end: End, all: &Statements, others: &[T]) -> (Vec<T>, Vec<T>) {
        let (p, a) = (self.p, self.a);
        let slots = p.may_change();
        let terms: Vec<T> =
            all.iter().map(|x| x.1).chain(others.iter().copied()).chain(slots.iter().flatten().copied()).collect();
        let mut terms = self.put_in(call, &terms);
        let slots = slots.map(|s| terms.split_off(all.len() + others.len()).into_iter().take(s.len()));
        let slots: Option<BTreeSet<T>> = slots.map(|s| s.collect());
        let others = terms.split_off(all.len());
        // Nothing else has changed, so a sum over a mapping has changed by what changed in these slots.
        let mut frame = vec![];
        let mut e = Eval::new(a, &p.spec.defs, &call.model);
        for t in a.reachable(&terms) {
            let Node::MapSum(st, base, key, val, off) = &*a.node(t) else { continue };
            let Some(slots) = slots.as_ref().filter(|_| *st == end.0.storage) else { continue };
            let Ok(before) = e.bv(a.map_sum(p.pre.storage, *base, *key, *val, *off)) else { continue };
            let w = a.width(t) + 16;
            let (mut left, mut right) = (a.zext(t, w), a.big(before, w));
            let mut plain = true;
            for k in slots {
                match a.as_bool(a.member(*k, *base, *key)) {
                    Some(false) => {}
                    Some(true) => {
                        let part = |st: T| a.zext(a.extract(off + val - 1, *off, a.select(st, *k)), w);
                        left = a.add(left, part(p.pre.storage));
                        right = a.add(right, part(*st));
                    }
                    None => plain = false,
                }
            }
            if plain {
                frame.push(a.eq(left, right));
            }
        }
        if let Some(i) = all.iter().position(|x| x.0 == FRAME) {
            frame.push(terms[i]);
            terms[i] = a.and(&frame);
        }
        (terms, others)
    }

    /// What was in the slots that these terms look at.
    fn before(&self, call: &MadeUp, terms: &[T]) -> Vec<T> {
        let (a, pre) = (self.a, self.p.pre);
        let mut out = vec![];
        for t in a.reachable(terms) {
            let Node::Select(_, i) = &*a.node(t) else { continue };
            let Some(at) = a.as_const(*i) else { continue };
            for (arr, words) in [(pre.storage, &call.input.storage), (pre.transient, &call.input.transient)] {
                out.push(a.eq(a.select(arr, *i), a.big(words.get(&at).cloned().unwrap_or_default(), 256)));
            }
        }
        out.sort();
        out.dedup();
        out
    }

    /// A call that must not fail, but after which not everything can be true that has to be, whatever the code does.
    /// And whether it is certain that the specification speaks of this call.
    fn impossible(&self, calls: &[MadeUp]) -> Result<Option<(String, bool)>, Failure> {
        let a = self.a;
        let end = any_end(a);
        let all = self.statements(end)?;
        let calls: Vec<&MadeUp> = calls.iter().filter(|c| !c.may_fail).collect();
        let ask = |c: &MadeUp, terms: &[T]| {
            self.question(&[terms.to_vec(), self.before(c, terms)].concat(), a.bool(false), false)
        };
        let said = |c: &MadeUp| self.after(c, end, &all, &[]).0;
        let mut bad = self.ask_each(&calls, |c| ask(c, &said(c)), |c, r| (r == Answer::Unsat).then(|| c.clone()))?;
        bad.sort_by_key(|c| (!c.sure, self.with(c).len()));
        let Some(call) = bad.first() else { return Ok(None) };
        // Those that contradict each other are enough to see why, and what is said of this call alone is best.
        let said = said(call);
        let mut left: Vec<usize> = (0..all.len()).filter(|i| a.as_bool(said[*i]) != Some(true)).collect();
        for i in left.clone().into_iter().rev() {
            let without: Vec<usize> = left.iter().copied().filter(|k| *k != i).collect();
            let terms: Vec<T> = without.iter().map(|k| said[*k]).collect();
            if self.solver.ask(&ask(call, &terms), EACH)? == Answer::Unsat {
                left = without;
            }
        }
        let names: Vec<String> = left.iter().map(|i| format!("\n  {}", all[*i].0)).collect();
        let text = format!(
            "no code can do this. {} must not fail, but {}:{}",
            self.with(call),
            if names.len() == 1 { "this cannot be true afterwards" } else { "these cannot all be true afterwards" },
            names.concat()
        );
        Ok(Some((text, call.sure)))
    }

    /// The call in words, as the beginning of a sentence.
    fn with(&self, call: &MadeUp) -> String {
        let mut all = self.p.describe(&call.input, &call.model);
        all.retain(|(n, _)| !n.starts_with("storage[") && !self.unsaid.contains(n.as_str()));
        all.truncate(8);
        if all.is_empty() {
            return "It".into();
        }
        // That two accounts are the same one is mostly what matters, and hard to see in forty digits.
        let mut same: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (n, v) in all.iter().filter(|(_, v)| v.starts_with("0x") && v.len() == 42) {
            same.entry(v).or_default().push(n);
        }
        let same: Vec<String> = same.into_values().filter(|n| n.len() > 1).map(|n| n.join(" == ")).collect();
        let same = if same.is_empty() { String::new() } else { format!(" (so {})", same.join(" and ")) };
        let named: Vec<String> = all.iter().map(|(n, v)| format!("{n} = {v}")).collect();
        format!("With {}{same} it", named.join(", "))
    }

    /// The results and what may change in storage. All of a mapping is looked at under a few keys.
    fn targets(&self, ends: [End; 2]) -> Result<Vec<Target>, Failure> {
        let (p, a, b) = (self.p, self.a, self.p.block);
        let cx = ends.map(|e| p.at_end(e));
        let mut out = vec![];
        let mut value = |name: String, when, at: [V; 2]| {
            if let [Some(x), Some(y)] = [&at[0], &at[1]].map(|v| bits(a, v)) {
                out.push(Target { name, when, at: Some(at), differ: a.ne(x, y) });
            }
        };
        let mut returned = None;
        if let Call::Function { returns, .. } = &b.call {
            for r in returns {
                let of = |i: usize| cx[i].names.iter().rev().find(|n| n.0 == r.name).map(|n| n.1.clone());
                if let (Some(x), Some(y)) = (of(0), of(1)) {
                    value(format!("the result `{}` is", r.name), "", [x, y]);
                }
            }
        } else {
            let [(_, (m, o, len)), (_, (n, q, size))] = ends;
            let words = a.and(&[a.ule(a.word(32), len), a.ne(a.read(m, o, 32), a.read(n, q, 32))]);
            let differ = a.or(&[a.ne(len, size), words]);
            returned = Some(Target { name: "what it returns is".into(), when: "", at: None, differ });
        }
        let mut add = |name: String, place: Place| {
            value(name, " afterwards", [0, 1].map(|i| cx[i].load(V::Place(place.clone()))));
        };
        for e in &b.modifies {
            let place = p.cx.place(e).map_err(broken)?;
            let Ty::Map(key, value) = &place.ty else {
                add(format!("`{e}` is"), place);
                continue;
            };
            let mut keys = vec![];
            if **key == Ty::Address {
                keys.push((format!("`{e}[caller]` is"), V::Addr(p.spec.env.caller)));
            }
            keys.extend(p.cx.names.iter().map(|(n, v)| (format!("`{e}[{n}]` is"), v.clone())));
            keys.push((
                format!("other elements of `{e}` are"),
                p.cx.typed(a.num(0x5075, key.bits().unwrap_or(256)), key),
            ));
            for (name, k) in keys {
                // Names of another type are no keys.
                if let Ok(k) = p.cx.as_word(k, key, e.pos) {
                    let (slot, ty) = (a.keccak(&[k, place.slot]), (**value).clone());
                    add(name, Place { slot, offset: 0, ty, ..place.clone() });
                }
            }
        }
        out.extend(returned);
        Ok(out)
    }

    /// Results, and things in storage, for which two different values would do.
    fn left_open(&self, calls: &[MadeUp]) -> Result<Vec<String>, Failure> {
        let (p, a) = (self.p, self.a);
        let calls: Vec<&MadeUp> = calls.iter().collect();
        let ends = [any_end(a), any_end(a)];
        let all = [self.statements(ends[0])?, self.statements(ends[1])?];
        let mut targets = self.targets(ends)?;
        let mut out = vec![];
        // The values found may differ in one of them only, so the others are asked for again.
        while !targets.is_empty() && !calls.is_empty() {
            let differ = [a.or(&targets.iter().map(|t| t.differ).collect::<Vec<_>>())];
            let ask = |c: &MadeUp| {
                let (mut terms, some) = self.after(c, ends[0], &all[0], &differ);
                // The second end is another one with the same said of it.
                terms.extend(self.after(c, ends[1], &all[1], &[]).0);
                terms.extend(some);
                // A short example is as good as a long one.
                terms.extend(ends.map(|(_, (_, _, len))| a.ule(len, a.word(1024))));
                terms.extend(self.before(c, &terms));
                self.question(&terms, a.bool(false), true)
            };
            let mut found: BTreeMap<usize, String> = BTreeMap::new();
            let real = |c: &MadeUp, r: Answer| {
                let Answer::Sat(values) = r else { return None };
                let real = [0, 1].map(|i| self.real_end(c, ends[i], &all[i], &values));
                if let [Some(x), Some(y)] = real { Some((c.clone(), x, y)) } else { None }
            };
            for (c, x, y) in &self.ask_each(&calls, ask, real)? {
                for (n, t) in targets.iter().enumerate() {
                    let one = |m: &Model, i: usize| match &t.at {
                        Some(at) => show(&mut Eval::new(a, &p.spec.defs, m), &at[i], a, p.spec.env.calldata),
                        None => match m.vars.get(&ends[i].1.0) {
                            Some(Val::Bytes(b)) if b.is_empty() => Some("nothing".into()),
                            Some(Val::Bytes(b)) => Some(show_bytes(b)),
                            _ => None,
                        },
                    };
                    if let (Some(x), Some(y)) = (one(x, 0), one(y, 1))
                        && x != y
                    {
                        let (title, with) = (title(p.block), self.with(c));
                        let text = format!("{title}: {} left open. {with} may be {x} or {y}{}.", t.name, t.when);
                        // The shortest example is the easiest to read.
                        if found.get(&n).is_none_or(|t| text.len() < t.len()) {
                            found.insert(n, text);
                        }
                    }
                }
            }
            if found.is_empty() {
                break;
            }
            let mut n = 0;
            targets.retain(|_| {
                n += 1;
                !found.contains_key(&(n - 1))
            });
            out.extend(found.into_values());
        }
        Ok(out)
    }

    /// The end the solver has found, with everything that it says nothing about as it was before, if what the
    /// specification says is really true of it.
    fn real_end(&self, call: &MadeUp, end: End, all: &Statements, values: &HashMap<T, BigUint>) -> Option<Model> {
        let (p, a) = (self.p, self.a);
        let mut m = call.model.clone();
        let (post, (memory, _, len)) = end;
        let mut storage = call.input.storage.clone();
        let mut transient = call.input.transient.clone();
        let mut returned = vec![];
        let known = |t: &T| a.as_const(*t).or_else(|| values.get(t).cloned());
        for (t, v) in values {
            match &*a.node(*t) {
                Node::Select(arr, at) if *arr == post.storage || *arr == post.transient => {
                    let (before, words) = if *arr == post.storage {
                        (p.pre.storage, &mut storage)
                    } else {
                        (p.pre.transient, &mut transient)
                    };
                    // What has not changed is as it was in the call, whatever the solver took that to be.
                    if values.get(&a.select(before, *at)) != Some(v)
                        && let Some(at) = known(at)
                    {
                        words.insert(at, v.clone());
                    }
                }
                Node::Read(arr, at, n) if *arr == memory => {
                    if let Some(at) = known(at).and_then(|at| low64(&at)).filter(|at| *at < 1 << 16) {
                        let (at, n) = (at as usize, *n as usize);
                        returned.resize(returned.len().max(at + n), 0);
                        returned[at..at + n].copy_from_slice(&to_bytes(v, n));
                    }
                }
                _ => {}
            }
        }
        let size = values.get(&len).cloned().unwrap_or_default();
        returned.resize(low64(&size).filter(|n| *n <= 1 << 16)? as usize, 0);
        storage.retain(|_, v| v.bits() > 0);
        transient.retain(|_, v| v.bits() > 0);
        let terms: Vec<T> = all.iter().map(|x| x.1).collect();
        m.vars.insert(post.storage, Val::Words(Rc::new(storage.clone())));
        m.vars.insert(post.transient, Val::Words(Rc::new(transient.clone())));
        m.vars.insert(memory, Val::Bytes(Rc::new(returned)));
        m.vars.insert(len, Val::Bv(size));
        p.note_hashes(&mut m, &terms);
        m.samples = p.samples([&storage, &transient, &call.input.storage, &call.input.transient], &m);
        let mut e = Eval::new(a, &p.spec.defs, &m);
        // Whether only the right slots have changed is decided by those in use, which are among the values tried.
        let holds = all.iter().all(|(name, t)| match e.truth(*t) {
            Ok(r) => r,
            Err(_) => name == FRAME,
        });
        holds.then_some(m)
    }
}

/// A plain value as a number, to compare it with another one of the same type.
fn bits(a: &Arena, v: &V) -> Option<T> {
    match v {
        V::Num(n) => Some(n.t),
        V::Bool(t) => Some(a.flag(*t)),
        V::Addr(t) | V::Word(t) => Some(*t),
        V::Place(_) | V::List(..) | V::Str(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::real_runs::{no_solver, of_right_code, told};
    use crate::run::{Ending, run};

    /// What is said of the end of a call, and what is added to the question about it, is true of the end that right code
    /// comes to. Otherwise it would be called impossible.
    #[test]
    fn a_real_end_is_a_possible_one() {
        let ends = std::sync::atomic::AtomicU64::new(0);
        of_right_code(24, |name, p, program, made| {
            let (a, solver) = (p.a, no_solver());
            let about = About::new(p, &solver, Duration::from_secs(600)).unwrap();
            let end = any_end(a);
            let all = about.statements(end).unwrap();
            for (n, call) in made.iter().enumerate() {
                let out = run(&program.code, &call.input, p.spec.file.fork);
                if out.ending != Ending::Success {
                    continue;
                }
                ends.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let (mut terms, _) = about.after(call, end, &all, &[]);
                terms.extend(about.before(call, &terms));
                let mut m = call.model.clone();
                let (post, (memory, _, len)) = end;
                m.preimages.extend(out.preimages);
                m.samples = p.samples([&call.input.storage, &out.storage, &out.transient], &m);
                m.vars.insert(post.storage, Val::Words(Rc::new(out.storage)));
                m.vars.insert(post.transient, Val::Words(Rc::new(out.transient)));
                m.vars.insert(len, Val::Bv(out.output.len().into()));
                m.vars.insert(memory, Val::Bytes(Rc::new(out.output)));
                p.note_hashes(&mut m, &terms);
                let mut e = Eval::new(a, &p.spec.defs, &m);
                for (i, t) in terms.iter().enumerate() {
                    let what = all.get(i).map_or("the state before", |x| &x.0);
                    assert_ne!(e.truth(*t), Ok(false), "{name}: {what}, with {:?}", call.input);
                }
                told(p, &m, (&terms, a.bool(false)), n, || format!("{name}, with {:?}", call.input));
            }
        });
        assert!(ends.into_inner() > 100);
    }
}
