//! One part of a specification, ready to be compared with runs: symbolic ones for a proof, real ones for a
//! test. Both use the same statements, so that a test tests what is proved.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use num_bigint::BigUint;

use crate::eval::{Eval, Model, Undecided, Val};
use crate::facts::Bounded;
use crate::lang::*;
use crate::run::{Ending, Input, Outcome, run};
use crate::spec::{Cx, Duty, Log, Look, Spec, State, V, show_number, show_value, signature};
use crate::term::{Arena, Fun, Node, Sort, T, keccak, to_bytes};

/// What `modifies` allows to change.
struct Allowed {
    transient: bool,
    slot: T,
    what: Extent,
    /// Whether there can be such a place.
    possible: T,
}

enum Extent {
    /// Offset and number of bits.
    Field(u32, u32),
    /// All keys with so many bits, and the number of bits of each value.
    Mapping(u32, u32),
}

/// The slots where something may change, when it may, and the bits of each that may.
type Place = (T, T, Vec<(u32, u32)>);

pub struct Part<'s, 'a> {
    pub a: &'a Arena,
    pub spec: &'s Spec<'a>,
    pub block: &'s Block,
    pub pre: State,
    /// Looks at the state before the call, with parameters and `let`s as names.
    pub cx: Cx<'s, 'a>,
    /// Which calls it is about, `requires`, and the invariants of the contract.
    pub hyps: Vec<T>,
    /// What the invariants of the contract have to bear between calls.
    pub duties: Vec<Duty>,
    pub must_revert: T,
    pub may_revert: T,
    allowed: Vec<Allowed>,
    pub bounded: Vec<Bounded>,
    /// Stands for the end of a real run.
    after: End,
}

/// The end of a run that succeeded: storage as it is then, and memory, offset and length of what it returned.
pub type End = (State, (T, T, T));

/// The name of the statement that nothing else has changed.
pub const FRAME: &str = "only what `modifies` names has changed";

/// The name of the statement of `reverts` alone, which has no condition that could be named.
pub const FAILS: &str = "it always fails";

/// Whether one of them is `true` as it is written.
pub fn always(conditions: &[Expr]) -> bool {
    conditions.iter().any(|e| e.kind == Kind::Bool(true))
}

/// How a run compares with the specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Judgement {
    Holds,
    /// The statements that are false, and how the run ended.
    Broken(Vec<String>, String),
    /// Not a run the specification speaks of, or not known to be one.
    Aside,
}

pub fn short(e: &Expr) -> String {
    let s = e.to_string();
    if s.chars().count() > 110 { s.chars().take(107).chain("...".chars()).collect() } else { s }
}

impl<'s, 'a> Part<'s, 'a> {
    /// The calldata of the block must have been fixed in `spec` before.
    pub fn new(spec: &'s Spec<'a>, block: &'s Block) -> R<Self> {
        let a = spec.a;
        let words = |n: &str| a.var(n, Sort::Words);
        let pre = State { storage: words("storage_before"), transient: words("transient") };
        let (mut hyps, names) = spec.calls(block)?;
        let mut cx = spec.cx(pre, Look::state(pre));
        cx.names = names;
        for (_, n, e) in &block.lets {
            cx.no_balance(e, "let")?;
            let v = cx.one_value(e, "let")?;
            cx.names.push((n.clone(), v));
        }
        for e in &block.requires {
            hyps.push(cx.truth(e)?);
        }
        // The value of the call has been added to the balance already; the invariants speak of the time before.
        let balance = spec.own_balance();
        let before = a.sub(balance, spec.env.callvalue);
        for t in spec.invariants(pre, true)? {
            let then = a.replace(t, &mut [(balance, before)].into_iter().collect(), &[]);
            if then != t {
                hyps.push(a.ule(spec.env.callvalue, balance));
            }
            hyps.push(then);
        }
        let duties = spec.lasting(pre)?;
        let any = |v: &[Expr]| -> R<T> {
            let mut all = vec![];
            for e in v {
                all.push(cx.truth(e)?);
            }
            Ok(a.or(&all))
        };
        let (must_revert, may_revert) = (any(&block.reverts)?, any(&block.may_revert)?);
        let mut allowed = vec![];
        for e in &block.modifies {
            let p = cx.place(e)?;
            let what = match &p.ty {
                Ty::Map(k, v) if v.bits().is_some() && !matches!(**k, Ty::Int(_)) => {
                    // Of the eight bits a truth value takes, a key has one.
                    let key = if **k == Ty::Bool { 1 } else { k.bits().unwrap_or(256) };
                    Extent::Mapping(key, v.bits().unwrap_or(256))
                }
                Ty::Map(..) | Ty::Array(_) => {
                    return Err(Diag::new(e.pos, format!("`modifies` cannot name all of a {}", p.ty))
                        .help("name its elements, `m[k]`; a whole mapping can be named if its keys are not signed and its values are plain"));
                }
                t => Extent::Field(p.offset, t.bits().unwrap_or(256)),
            };
            allowed.push(Allowed { transient: p.transient, slot: p.slot, what, possible: cx.possible(&p) });
        }
        let env = &spec.env;
        let least = match &block.call {
            Call::Function { params, .. } => 4 + 32 * params.len() as u64,
            _ => 0,
        };
        let bounded = vec![Bounded { arr: env.calldata, size: env.size, least }];
        let after = any_end(a);
        let part = Part { a, spec, block, pre, cx, hyps, must_revert, may_revert, allowed, bounded, after, duties };
        // Errors in what is looked at only after a run should be known before one.
        part.statements(true, after.0, after.1, Some(&[]))?;
        part.statements(false, pre, after.1, Some(&[]))?;
        Ok(part)
    }

    /// Looks at the end of a run that succeeded, with the results as names.
    pub fn at_end(&self, (post, ret): End) -> Cx<'s, 'a> {
        let a = self.a;
        let mut cx = self.cx.clone();
        cx.now = Look { state: post, stack: None, memory: None, ret: Some(ret) };
        if let Call::Function { returns, .. } = &self.block.call {
            for (i, r) in returns.iter().enumerate() {
                let word = a.read(ret.0, a.add_n(ret.1, 32 * i as u64), 32);
                cx.names.push((r.name.clone(), cx.field(word, 0, &r.ty)));
            }
        }
        cx
    }

    /// The slots of storage that may have changed, if `modifies` names each of them.
    pub fn may_change(&self) -> Option<Vec<T>> {
        let one_by_one = |w: &&Allowed| matches!(w.what, Extent::Field(..));
        let all: Vec<&Allowed> = self.allowed.iter().filter(|w| !w.transient).collect();
        (!self.block.modifies_all && all.iter().all(one_by_one)).then(|| all.iter().map(|w| w.slot).collect())
    }

    /// Nothing has changed that may not, or `None` if everything may.
    pub fn frame(&self, now: State) -> Option<T> {
        let a = self.a;
        if self.block.modifies_all {
            return None;
        }
        let s = a.bound(0, 256);
        let mut all = vec![];
        for (transient, old, new) in [(false, self.pre.storage, now.storage), (true, self.pre.transient, now.transient)]
        {
            if old == new {
                continue;
            }
            let (x, y) = (a.select(old, s), a.select(new, s));
            let mut any = vec![a.eq(x, y)];
            // Fields of one slot can change together, so they are one place with several pieces.
            let mut fields: Vec<Place> = vec![];
            let mut places: Vec<Place> = vec![];
            for w in self.allowed.iter().filter(|w| w.transient == transient) {
                match w.what {
                    Extent::Mapping(key, n) => places.push((a.member(s, w.slot, key), w.possible, vec![(0, n)])),
                    Extent::Field(off, n) => match fields.iter_mut().find(|f| f.0 == w.slot && f.1 == w.possible) {
                        Some(f) => f.2.push((off, off + n)),
                        None => fields.push((w.slot, w.possible, vec![(off, off + n)])),
                    },
                }
            }
            places.extend(fields.into_iter().map(|(slot, possible, bits)| (a.eq(s, slot), possible, bits)));
            for (here, possible, mut bits) in places {
                // What lies in the same slot beside it stays as it is.
                let mut same = vec![here, possible];
                bits.sort_unstable();
                let mut at = 0;
                for (from, to) in bits.into_iter().chain([(256, 256)]) {
                    if from > at {
                        same.push(a.eq(a.extract(from - 1, at, x), a.extract(from - 1, at, y)));
                    }
                    at = at.max(to);
                }
                any.push(a.and(&same));
            }
            all.push(a.forall(0, 256, a.or(&any)));
        }
        Some(a.and(&all))
    }

    /// Everything that must be true of a run that ended like this, each with a name.
    pub fn statements(&self, success: bool, post: State, ret: (T, T, T), logs: Option<&[Log]>) -> R<Vec<(String, T)>> {
        let (a, b) = (self.a, self.block);
        let mut out = vec![];
        let (mem, off, len) = ret;
        if !success {
            let mut cx = self.cx.clone();
            cx.now = Look { state: self.pre, stack: None, memory: None, ret: Some(ret) };
            let name = match (&b.reverts[..], &b.may_revert[..]) {
                ([], []) => "it never reverts".to_string(),
                (r, m) => {
                    let all: Vec<String> = r.iter().chain(m).map(short).collect();
                    format!("it reverts only when {}", all.join(" || "))
                }
            };
            // Where it may fail always there is nothing to show when it does.
            if !always(&b.reverts) && !always(&b.may_revert) {
                out.push((name, a.or(&[self.must_revert, self.may_revert])));
            }
            for (i, e) in b.ensures_revert.iter().enumerate() {
                out.push((format!("ensures on revert {}: {}", i + 1, short(e)), cx.truth(e)?));
            }
            return Ok(out);
        }
        let cx = self.at_end((post, ret));
        if !b.reverts.is_empty() {
            let all: Vec<String> = b.reverts.iter().map(short).collect();
            let name = if always(&b.reverts) { FAILS.into() } else { format!("it reverts when {}", all.join(" || ")) };
            out.push((name, a.not(self.must_revert)));
        }
        if let Call::Function { returns, .. } = &b.call {
            let mut form = vec![a.eq(len, a.word(32 * returns.len() as u64))];
            for (i, r) in returns.iter().enumerate() {
                let word = a.read(mem, a.add_n(off, 32 * i as u64), 32);
                let w = r.ty.bits().unwrap_or(256);
                form.push(match r.ty {
                    Ty::Bool => a.ult(word, a.word(2)),
                    Ty::Int(_) => a.eq(word, a.sext(a.extract(w - 1, 0, word), 256)),
                    _ => a.fits(word, w),
                });
            }
            let types: Vec<String> = returns.iter().map(|r| r.ty.to_string()).collect();
            out.push((format!("it returns ({})", types.join(", ")), a.and(&form)));
        }
        for (i, e) in b.ensures.iter().enumerate() {
            out.push((format!("ensures {}: {}", i + 1, short(e)), cx.truth(e)?));
        }
        for (e, t) in self.spec.file.invariants.iter().zip(self.spec.invariants(post, false)?) {
            out.push((format!("invariant of the contract: {}", short(e)), t));
        }
        if let Some(f) = self.frame(post) {
            out.push((FRAME.into(), f));
        }
        if !b.emits_all
            && let Some(logs) = logs
        {
            let name = if b.emits.is_empty() { "it emits nothing" } else { "it emits what `emits` names" };
            out.push((name.into(), self.emitted(&cx, logs)?));
        }
        Ok(out)
    }

    /// The logs are the events named, in their order, without those whose condition is false.
    fn emitted(&self, cx: &Cx<'s, 'a>, logs: &[Log]) -> R<T> {
        let a = self.a;
        let mut wanted = vec![];
        for e in &self.block.emits {
            let Some(ev) = self.spec.file.events.iter().find(|x| x.name == e.event) else {
                let known = self.spec.file.events.iter().map(|x| x.name.as_str());
                let d = Diag::new(e.pos, format!("there is no event `{}`", e.event));
                return Err(match closest(&e.event, known) {
                    Some(k) => d.help(format!("did you mean `{k}`?")),
                    None => {
                        d.help("declare it: `event Transfer(address indexed from, address indexed to, uint256 amount)`")
                    }
                });
            };
            if ev.params.len() != e.args.len() {
                return fail(e.pos, format!("`{}` has {} parameters, not {}", ev.name, ev.params.len(), e.args.len()));
            }
            // As in `ensures`: storage is what it is afterwards, and `old` is what it was.
            let mut topics = vec![a.big(keccak(signature(&ev.name, &ev.params).as_bytes()), 256)];
            let mut data = vec![];
            for (p, x) in ev.params.iter().zip(&e.args) {
                let w = cx.as_word(cx.value(x)?, &p.ty, x.pos)?;
                if p.indexed { topics.push(w) } else { data.push(w) }
            }
            let when = match &e.when {
                Some(c) => cx.truth(c)?,
                None => a.bool(true),
            };
            wanted.push((when, topics, data));
        }
        let equal = |l: &Log, topics: &[T], data: &[T]| {
            if l.topics.len() != topics.len() {
                return a.bool(false);
            }
            let mut all: Vec<T> = l.topics.iter().zip(topics).map(|(x, y)| a.eq(*x, *y)).collect();
            all.push(a.eq(l.len, a.word(32 * data.len() as u64)));
            for (i, d) in data.iter().enumerate() {
                all.push(a.eq(a.read(l.memory, a.add_n(l.off, 32 * i as u64), 32), *d));
            }
            a.and(&all)
        };
        // `row[j]`: the events from here on are the logs from `j` on.
        let mut row: Vec<T> = (0..=logs.len()).map(|j| a.bool(j == logs.len())).collect();
        for (when, topics, data) in wanted.iter().rev() {
            row = (0..=logs.len())
                .map(|j| {
                    let here = match logs.get(j) {
                        Some(l) => a.and(&[equal(l, topics, data), row[j + 1]]),
                        None => a.bool(false),
                    };
                    a.ite(*when, here, row[j])
                })
                .collect();
        }
        Ok(row[0])
    }

    // Real runs.

    /// The values of everything a statement can refer to, for this input.
    pub fn model(&self, input: &Input) -> Model {
        let mut m = Model::default();
        let env = &self.spec.env;
        for (n, t) in env.named() {
            m.vars.insert(t, Val::Bv(input.env.get(n).cloned().unwrap_or_default()));
        }
        m.vars.insert(env.size, Val::Bv(input.calldata.len().into()));
        m.vars.insert(env.calldata, Val::Bytes(Rc::new(input.calldata.clone())));
        m.vars.insert(self.pre.storage, Val::Words(Rc::new(input.storage.clone())));
        m.vars.insert(self.pre.transient, Val::Words(Rc::new(input.transient.clone())));
        for (k, v) in &input.balances {
            m.apps.insert((Fun::Balance, vec![k.clone()]), v.clone());
        }
        m
    }

    /// Adds what is hashed when the terms are evaluated, and nothing where that is not possible.
    pub fn note_hashes(&self, m: &mut Model, terms: &[T]) {
        let a = self.a;
        let mut found = vec![];
        {
            let mut e = Eval::new(a, &self.spec.defs, m);
            for t in a.reachable(terms) {
                if let (Node::Keccak(parts), true) = (&*a.node(t), a.ground(t)) {
                    let mut bytes = vec![];
                    let ok = parts.iter().all(|p| match e.bv(*p) {
                        Ok(v) => {
                            bytes.extend(to_bytes(&v, a.width(*p) as usize / 8));
                            true
                        }
                        Err(_) => false,
                    });
                    if ok {
                        found.push((keccak(&bytes), bytes));
                    }
                }
            }
        }
        m.preimages.extend(found);
    }

    /// Values to try for a statement about all of them: any slot in use could be one it is false for, and any key.
    pub fn samples<'m>(
        &self,
        words: impl IntoIterator<Item = &'m BTreeMap<BigUint, BigUint>>,
        m: &Model,
    ) -> Vec<BigUint> {
        let mut all: BTreeSet<BigUint> = words.into_iter().flat_map(|w| w.keys().cloned()).collect();
        all.extend(m.preimages.values().filter(|b| b.len() == 64).map(|b| BigUint::from_bytes_be(&b[..32])));
        all.extend((0..8u8).map(BigUint::from));
        all.into_iter().take(300).collect()
    }

    /// Whether the call is one the specification speaks of.
    pub fn applies(&self, m: &Model) -> Result<bool, Undecided> {
        let mut e = Eval::new(self.a, &self.spec.defs, m);
        for h in &self.hyps {
            if !e.truth(*h)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Runs the code and compares.
    pub fn judge(&self, code: &[u8], input: &Input, preimages: &BTreeMap<BigUint, Vec<u8>>) -> R<(Judgement, Outcome)> {
        let a = self.a;
        let out = run(code, input, self.spec.file.fork);
        let mut m = self.model(input);
        m.preimages = preimages.clone();
        m.preimages.extend(out.preimages.clone());
        self.note_hashes(&mut m, &self.hyps);
        m.samples = self.samples([&input.storage, &out.storage, &input.transient, &out.transient], &m);
        if self.applies(&m) != Ok(true) {
            return Ok((Judgement::Aside, out));
        }
        let success = match &out.ending {
            Ending::OutOfGas | Ending::Outside => return Ok((Judgement::Aside, out)),
            e => *e == Ending::Success,
        };
        let (post, ret @ (mem, _, len)) = self.after;
        m.vars.insert(post.storage, Val::Words(Rc::new(out.storage.clone())));
        m.vars.insert(post.transient, Val::Words(Rc::new(out.transient.clone())));
        m.vars.insert(mem, Val::Bytes(Rc::new(out.output.clone())));
        m.vars.insert(len, Val::Bv(out.output.len().into()));
        let logs: Vec<Log> = out
            .logs
            .iter()
            .map(|(t, d)| Log {
                topics: t.iter().map(|t| a.big(t.clone(), 256)).collect(),
                memory: a.data(d.clone()),
                off: a.word(0),
                len: a.word(d.len() as u64),
            })
            .collect();
        let all = self.statements(success, post, ret, Some(&logs))?;
        let terms: Vec<T> = all.iter().map(|x| x.1).collect();
        self.note_hashes(&mut m, &terms);
        let mut e = Eval::new(a, &self.spec.defs, &m);
        let broken: Vec<String> =
            all.iter().filter(|(_, t)| e.truth(*t) == Ok(false)).map(|(name, _)| name.clone()).collect();
        if !broken.is_empty() {
            let how = match &out.ending {
                Ending::Success if out.output.is_empty() => "it succeeded and returned nothing".to_string(),
                Ending::Success => format!("it succeeded and returned {}", show_bytes(&out.output)),
                Ending::Revert if out.output.is_empty() => "it reverted".to_string(),
                Ending::Revert => format!("it reverted with {}", show_bytes(&out.output)),
                Ending::Halt(h) => format!("it was stopped by the machine ({h})"),
                _ => String::new(),
            };
            return Ok((Judgement::Broken(broken, how), out));
        }
        Ok((Judgement::Holds, out))
    }

    /// The input in the words of the specification.
    pub fn describe(&self, input: &Input, m: &Model) -> Vec<(String, String)> {
        let a = self.a;
        let mut e = Eval::new(a, &self.spec.defs, m);
        let mut out: Vec<(String, String)> = vec![];
        for (n, v) in &self.cx.names {
            if self.block.lets.iter().any(|l| l.1 == *n) {
                continue;
            }
            if let Some(s) = show(&mut e, v, a, self.spec.env.calldata) {
                out.push((n.clone(), s));
            }
        }
        for (n, v) in &input.env {
            let addr = matches!(n.as_str(), "caller" | "origin" | "self" | "coinbase");
            if n == "caller" || (v.bits() > 0 && !(addr && n != "caller")) {
                out.push((n.clone(), if addr { show_value(v, &Ty::Address) } else { show_number(v) }));
            }
        }
        let mut named = BTreeSet::new();
        let b = self.block;
        let exprs = b
            .requires
            .iter()
            .chain(&b.reverts)
            .chain(&b.may_revert)
            .chain(&b.modifies)
            .chain(&b.ensures)
            .chain(b.lets.iter().map(|l| &l.2))
            .chain(&self.spec.file.invariants);
        for x in exprs.flat_map(places) {
            let Ok(p) = self.cx.place(x) else { continue };
            if p.ty.bits().is_none() || !a.ground(p.slot) || out.len() > 40 {
                continue;
            }
            let Ok(slot) = e.bv(p.slot) else { continue };
            let there = self.cx.there(&p);
            let Some(s) = show(&mut e, &self.cx.load(V::Place(p)), a, self.spec.env.calldata) else { continue };
            let name = x.to_string();
            if !out.iter().any(|v| v.0 == name) {
                out.push((name, s));
            }
            // What is found beyond the end of a list is something else.
            if e.truth(there) == Ok(true) {
                named.insert(slot);
            }
        }
        for (k, v) in input.storage.iter().filter(|(k, _)| !named.contains(*k)).take(12) {
            out.push((format!("storage[{}]", show_number(k)), show_number(v)));
        }
        if matches!(b.call, Call::Entry | Call::Otherwise) || out.is_empty() {
            out.push(("calldata".into(), show_bytes(&input.calldata)));
        }
        out
    }
}

/// The end of some run, of which nothing is known.
pub fn any_end(a: &Arena) -> End {
    let words = |n: &str| a.var(n, Sort::Words);
    let post = State { storage: words("storage_after"), transient: words("transient_after") };
    (post, (a.var("returned", Sort::Bytes), a.word(0), a.var("returned_size", Sort::Bv(256))))
}

pub fn show(e: &mut Eval, v: &V, a: &Arena, calldata: T) -> Option<String> {
    match v {
        V::Num(n) => {
            let w = a.width(n.t);
            e.bv(n.t).ok().map(|x| show_value(&x, &if n.signed { Ty::Int(w) } else { Ty::Uint(w) }))
        }
        V::Addr(t) => e.bv(*t).ok().map(|x| show_value(&x, &Ty::Address)),
        V::Word(t) => e.bv(*t).ok().map(|x| show_value(&x, &Ty::Bytes32)),
        V::Bool(t) => e.truth(*t).ok().map(|x| x.to_string()),
        V::List(len, first, ty) => {
            let n = crate::term::low64(&e.bv(*len).ok()?)?;
            let mut all = vec![];
            for i in 0..n.min(12) {
                let size = if *ty == Ty::Bytes { 1 } else { 32 };
                let at = a.add_n(*first, size * i);
                let x = e.bv(a.read(calldata, at, size as u32)).ok()?;
                all.push(show_value(&x, ty));
            }
            if n > 12 {
                all.push(format!("... {n} in all"));
            }
            Some(format!("[{}]", all.join(", ")))
        }
        V::Place(_) | V::Str(_) => None,
    }
}

pub fn show_bytes(b: &[u8]) -> String {
    let hex: String = b.iter().take(400).map(|x| format!("{x:02x}")).collect();
    if b.len() > 400 { format!("0x{hex}... ({} bytes)", b.len()) } else { format!("0x{hex}") }
}

/// Parts of an expression that may name something in storage, the outermost first.
fn places(e: &Expr) -> Vec<&Expr> {
    let mut out = vec![];
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        match &e.kind {
            Kind::Name(_) => out.push(e),
            Kind::Index(_, i) => {
                out.push(e);
                todo.push(i);
            }
            // Their variables have no value outside.
            Kind::Sum(..) | Kind::Quant(..) => {}
            _ => todo.extend(e.parts().into_iter().rev()),
        }
    }
    out
}
