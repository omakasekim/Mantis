//! Tries the code on calls made up for the specification: of the right form, with storage that meets what is
//! required, and with the numbers at which programs go wrong.

use std::collections::BTreeSet;

use mantis_core::Counterexample;
use num_bigint::BigUint;

use crate::block::{Judgement, Part};
use crate::eval::Eval;
use crate::lang::{Call, R, Ty};
use crate::op;
use crate::rng::Rng;
use crate::run::{Ending, Input};
use crate::spec::{selector, signature};
use crate::term::{Node, T, mask, pow2, to_bytes};

pub struct Tried {
    /// And the statement that is false.
    pub found: Option<(Counterexample, String)>,
    /// Runs the specification speaks of; the others say nothing.
    pub counted: u64,
}

const GAS: u64 = 3_000_000;

struct Maker<'x> {
    r: Rng,
    /// Numbers from the code, and near them.
    numbers: Vec<BigUint>,
    addresses: Vec<BigUint>,
    /// Numbers of this run, so that amounts and balances meet.
    recent: Vec<BigUint>,
    part: &'x Part<'x, 'x>,
}

impl Maker<'_> {
    fn number(&mut self, bits: u32) -> BigUint {
        let v = match self.r.below(10) {
            0..=2 if !self.recent.is_empty() => {
                let v = self.r.pick(&self.recent).clone();
                match self.r.below(4) {
                    0 => v + 1u8,
                    1 if v.bits() > 0 => v - 1u8,
                    _ => v,
                }
            }
            3 if !self.numbers.is_empty() => self.r.pick(&self.numbers).clone(),
            4 => mask(bits) - self.r.below(3),
            5..=6 => BigUint::from(self.r.below(1000)),
            7 => self.r.bits(64),
            _ => self.r.word(),
        } & mask(bits);
        self.recent.push(v.clone());
        v
    }

    fn address(&mut self) -> BigUint {
        if self.r.below(8) == 0 { self.r.bits(160) } else { self.r.pick(&self.addresses).clone() }
    }

    fn value(&mut self, ty: &Ty) -> BigUint {
        match ty {
            Ty::Address => self.address(),
            Ty::Bool => BigUint::from(self.r.below(2)),
            Ty::Int(n) => {
                let v = self.number(*n);
                if v.bit(u64::from(*n) - 1) { v + pow2(256) - pow2(*n) } else { v }
            }
            t => self.number(t.bits().unwrap_or(256)),
        }
    }

    fn calldata(&mut self) -> Vec<u8> {
        let part = self.part;
        let Call::Function { params, .. } = &part.block.call else {
            return self.odd_calldata();
        };
        let mut head = selector(&signature(&part.block.plain, params)).to_be_bytes().to_vec();
        let mut tail: Vec<u8> = vec![];
        for p in params {
            match &p.ty {
                Ty::Array(_) | Ty::Bytes => {
                    head.extend(to_bytes(&BigUint::from(32 * params.len() + tail.len()), 32));
                    let n = self.r.below(6);
                    let n = if p.ty == Ty::Bytes { n * 13 } else { n };
                    tail.extend(to_bytes(&BigUint::from(n), 32));
                    for _ in 0..n {
                        if p.ty == Ty::Bytes {
                            tail.push(self.r.below(256) as u8);
                        } else {
                            let v = self.number(256);
                            tail.extend(to_bytes(&v, 32));
                        }
                    }
                }
                t => {
                    let v = self.value(t);
                    head.extend(to_bytes(&v, 32));
                }
            }
        }
        head.extend(tail);
        head
    }

    /// Anything: of no function, of one with something wrong, or nothing.
    fn odd_calldata(&mut self) -> Vec<u8> {
        let mut d: Vec<u8> = match self.r.below(4) {
            0 => vec![],
            1 => self.r.bits(32).to_bytes_be(),
            _ => {
                let all: Vec<_> = self
                    .part
                    .spec
                    .file
                    .blocks
                    .iter()
                    .filter_map(|b| match &b.call {
                        Call::Function { params, .. } => Some((signature(&b.plain, params), params.len())),
                        _ => None,
                    })
                    .collect();
                if all.is_empty() {
                    self.r.bits(32).to_bytes_be()
                } else {
                    let (s, _) = self.r.pick(&all);
                    selector(s).to_be_bytes().to_vec()
                }
            }
        };
        for _ in 0..self.r.below(5) {
            let v = if self.r.below(2) == 0 { self.address() } else { self.number(256) };
            d.extend(to_bytes(&v, 32));
        }
        let cut = self.r.below(4);
        if cut == 0 {
            let n = self.r.below(d.len() as u64 + 1) as usize;
            d.truncate(n);
        }
        d
    }

    fn input(&mut self, reads: &[T]) -> Input {
        self.recent.clear();
        let mut i = Input { gas: GAS, ..Input::default() };
        i.calldata = self.calldata();
        i.env.insert("caller".into(), self.address());
        i.env.insert("self".into(), BigUint::from(0xc0de_u32));
        i.env.insert("origin".into(), self.address());
        i.env.insert("chainid".into(), BigUint::from(1u8));
        for n in ["timestamp", "blocknumber", "prevrandao", "basefee", "gasprice", "gaslimit", "coinbase"] {
            let v = self.number(if n == "prevrandao" { 256 } else { 40 });
            i.env.insert(n.into(), v);
        }
        if self.r.below(6) == 0 {
            let v = self.number(256);
            i.env.insert("callvalue".into(), v);
        }
        // The value has arrived when the code begins.
        let value = i.env.get("callvalue").cloned().unwrap_or_default();
        let more = if self.r.below(2) == 0 { self.number(80) } else { BigUint::default() };
        i.balances.insert(i.env["self"].clone(), (value + more).min(mask(256)));
        // Slots the specification looks at get values; which slots these are can depend on such values.
        let a = self.part.a;
        for _ in 0..2 {
            for t in reads {
                let Node::Select(arr, at) = &*a.node(*t) else { continue };
                let m = self.part.model(&i);
                let Ok(slot) = Eval::new(a, &self.part.spec.defs, &m).bv(*at) else { continue };
                let here = *arr == self.part.pre.storage;
                if (if here { &i.storage } else { &i.transient }).contains_key(&slot) {
                    continue;
                }
                let v = if self.r.below(5) == 0 { self.address() } else { self.number(256) };
                if v.bits() > 0 {
                    (if here { &mut i.storage } else { &mut i.transient }).insert(slot, v);
                }
            }
        }
        for _ in 0..3 {
            let mut m = self.part.model(&i);
            self.part.note_hashes(&mut m, &self.part.hyps);
            let mut wrong = vec![];
            {
                let mut e = Eval::new(a, &self.part.spec.defs, &m);
                for h in &self.part.hyps {
                    if e.truth(*h) == Ok(false) {
                        wrong.push(*h);
                    }
                }
            }
            if wrong.is_empty() {
                break;
            }
            if self.r.below(2) == 0 {
                i.balances.insert(i.env["self"].clone(), mask(256));
            }
            for h in wrong {
                self.mend(h, &mut i);
            }
        }
        i
    }

    /// Makes a requirement true where that takes only one value: `x == something`.
    fn mend(&mut self, h: T, i: &mut Input) {
        let a = self.part.a;
        match &*a.node(h) {
            Node::And(v) => {
                for x in v {
                    self.mend(*x, i);
                }
            }
            Node::Or(v) => {
                let x = *self.r.pick(v);
                self.mend(x, i);
            }
            Node::Not(x) => {
                if let Node::Ult(p, q) = &*a.node(*x) {
                    // p >= q: make q small or p large.
                    let zero = a.num(0, a.width(*q));
                    if !self.assign(*q, zero, i) {
                        self.assign(*p, *q, i);
                    }
                } else if let Node::Eq(p, q) = &*a.node(*x)
                    && a.sort(*p) == a.sort(*q)
                    && !matches!(a.sort(*p), crate::term::Sort::Bool)
                {
                    let one = a.num(1, a.width(*p));
                    if !self.assign(*p, one, i) {
                        self.assign(*q, one, i);
                    }
                }
            }
            Node::Eq(p, q) if !matches!(a.sort(*p), crate::term::Sort::Bool) => {
                if !self.assign(*p, *q, i) {
                    self.assign(*q, *p, i);
                }
            }
            Node::Ult(p, q) => {
                let zero = a.num(0, a.width(*p));
                self.assign(*p, zero, i);
                if a.as_const(*q).is_none() {
                    let most = a.big(mask(a.width(*q).min(200)), a.width(*q));
                    self.assign(*q, most, i);
                }
            }
            _ => {}
        }
    }

    /// Gives `place` the value of `v`, if it is a slot, a field of one, or a value of the surroundings.
    fn assign(&mut self, place: T, v: T, i: &mut Input) -> bool {
        let a = self.part.a;
        let mut m = self.part.model(i);
        self.part.note_hashes(&mut m, &self.part.hyps);
        let mut e = Eval::new(a, &self.part.spec.defs, &m);
        let Ok(mut v) = e.bv(v) else { return false };
        let (mut t, mut low, mut n) = (place, 0, a.width(place));
        loop {
            match &*a.node(t) {
                Node::Concat(p) if p.len() == 2 && a.as_u64(p[0]) == Some(0) => {
                    t = p[1];
                    n = n.min(a.width(t));
                }
                Node::Extract(_, l, x) => {
                    low += l;
                    t = *x;
                }
                _ => break,
            }
        }
        if v.bits() > u64::from(n) {
            return false;
        }
        match &*a.node(t) {
            Node::Var(..) => {
                let Some((name, _)) = self.part.spec.env.named().into_iter().find(|x| x.1 == t) else { return false };
                if name == "calldata.size" || low > 0 {
                    return false;
                }
                i.env.insert(name.into(), v);
                true
            }
            Node::Select(arr, at) => {
                let Ok(slot) = e.bv(*at) else { return false };
                let m = if *arr == self.part.pre.storage {
                    &mut i.storage
                } else if *arr == self.part.pre.transient {
                    &mut i.transient
                } else {
                    return false;
                };
                let old = m.remove(&slot).unwrap_or_default();
                let hole = mask(n) << low;
                v = (v << low) | (&old - (&old & &hole));
                if v.bits() > 0 {
                    m.insert(slot, v);
                }
                true
            }
            _ => false,
        }
    }
}

/// Numbers that stand in the code.
fn constants(code: &[u8]) -> Vec<BigUint> {
    let mut out = BTreeSet::new();
    let mut pc = 0;
    while pc < code.len() && out.len() < 200 {
        let n = op::push_len(code[pc]);
        if let Some(b) = code.get(pc + 1..pc + 1 + n)
            && n > 0
        {
            out.insert(BigUint::from_bytes_be(b));
        }
        pc += 1 + n;
    }
    out.into_iter().collect()
}

pub fn fuzz_part(part: &Part, code: &[u8], runs: u64, seed: u64) -> R<Tried> {
    let a = part.a;
    let mut r = Rng::new(seed ^ u64::from(selector(&part.block.name)));
    let mut addresses: Vec<BigUint> = (0..3).map(|_| r.bits(160)).collect();
    addresses.extend([BigUint::default(), BigUint::from(1u8), BigUint::from(0xc0de_u32)]);
    let mut maker = Maker { r, numbers: constants(code), addresses, recent: vec![], part };
    // What the statements read from storage before the call.
    let mut roots = part.hyps.clone();
    roots.extend([part.must_revert, part.may_revert]);
    let ret = (a.zeros(), a.word(0), a.word(0));
    roots.extend(part.statements(true, part.pre, ret, Some(&[]))?.iter().map(|x| x.1));
    let reads: Vec<T> = a
        .reachable(&roots)
        .into_iter()
        .filter(|t| {
            a.ground(*t)
                && matches!(&*a.node(*t), Node::Select(s, _) if *s == part.pre.storage || *s == part.pre.transient)
        })
        .collect();
    let mut counted = 0;
    // Code that runs in circles would take all of the time and show nothing.
    let mut wasted = 0;
    for _ in 0..runs {
        if a.exhausted() || wasted > 300 {
            break;
        }
        let mut input = maker.input(&reads);
        if wasted > 20 {
            input.gas = GAS / 30;
        }
        let mut m = part.model(&input);
        part.note_hashes(&mut m, &roots);
        let (mut judged, mut out) = part.judge(code, &input, &m.preimages)?;
        wasted += u32::from(out.ending == Ending::OutOfGas);
        // Slots only the code looks at get values too, one after the other as it finds them.
        for _ in 0..2 {
            let new: Vec<BigUint> =
                out.slots_read.iter().filter(|s| !input.storage.contains_key(*s)).take(8).cloned().collect();
            if judged == Judgement::Aside || matches!(judged, Judgement::Broken(..)) || new.is_empty() {
                break;
            }
            let before = input.clone();
            for s in new {
                let v = maker.number(256);
                if v.bits() > 0 && maker.r.below(2) == 0 {
                    input.storage.insert(s, v);
                }
            }
            let again = part.judge(code, &input, &m.preimages)?;
            if again.0 == Judgement::Aside {
                input = before;
                break;
            }
            (judged, out) = again;
        }
        match judged {
            Judgement::Aside => {}
            Judgement::Holds => counted += 1,
            Judgement::Broken(what, how) => {
                let what = what.into_iter().next().unwrap_or_default();
                let mut m = part.model(&input);
                part.note_hashes(&mut m, &roots);
                return Ok(Tried {
                    found: Some((
                        Counterexample {
                            values: part.describe(&input, &m),
                            confirmed: true,
                            explanation: format!("run in revm with these values, {how}, but it must hold that {what}"),
                        },
                        what,
                    )),
                    counted: counted + 1,
                });
            }
        }
    }
    Ok(Tried { found: None, counted })
}
