//! Tries the code on calls made up for the specification: of the right form, with storage that meets what is
//! required, and with the numbers at which programs go wrong.

use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

use mantis_core::Counterexample;
use num_bigint::BigUint;

use crate::block::{Judgement, Part};
use crate::eval::{Eval, Model};
use crate::lang::{Call, R, Ty};
use crate::op;
use crate::rng::Rng;
use crate::run::{Ending, Input};
use crate::spec::{selector, signature};
use crate::term::{Node, Sort, T, mask, pow2, to_bytes};

pub struct Tried {
    /// And the statement that is false.
    pub found: Option<(Counterexample, String)>,
    /// Runs the specification speaks of; the others say nothing.
    pub counted: u64,
}

const GAS: u64 = 3_000_000;

struct Maker<'x> {
    r: Rng,
    /// Numbers that the code or the specification compares with.
    numbers: Vec<BigUint>,
    addresses: Vec<BigUint>,
    /// Addresses that mean something in this run: those of variables, such as an owner, and the caller.
    known: Vec<BigUint>,
    /// Numbers of this run, so that amounts and balances meet.
    recent: Vec<BigUint>,
    part: &'x Part<'x, 'x>,
    /// What the specification says, and what it reads from storage before the call for it. Where that is an address,
    /// the bit at which it begins.
    said: Vec<T>,
    reads: Vec<(T, Option<u32>)>,
    /// What was hashed to find the slots of this run. A value that was left under a key the call does not name any more
    /// counts in a sum over the mapping all the same.
    hashes: BTreeMap<BigUint, Vec<u8>>,
}

impl<'x> Maker<'x> {
    fn new(part: &'x Part<'x, 'x>, code: &[u8], seed: u64) -> R<Self> {
        let a = part.a;
        let mut r = Rng::new(seed ^ u64::from(selector(&part.block.name)));
        let mut addresses: Vec<BigUint> = (0..3).map(|_| r.bits(160)).collect();
        addresses.extend([BigUint::default(), BigUint::from(1u8), BigUint::from(0xc0de_u32)]);
        let mut said = part.hyps.clone();
        said.extend([part.must_revert, part.may_revert]);
        let ret = (a.zeros(), a.word(0), a.word(0));
        said.extend(part.statements(true, part.pre, ret, Some(&[]))?.iter().map(|x| x.1));
        let mut numbers = constants(code);
        let (mut reads, mut fields) = (vec![], BTreeMap::new());
        for t in a.reachable(&said) {
            match &*a.node(t) {
                Node::Select(s, _) if a.ground(t) && (*s == part.pre.storage || *s == part.pre.transient) => {
                    reads.push(t);
                }
                Node::Extract(high, low, x) if high - low == 159 => _ = fields.insert(*x, *low),
                Node::Eq(x, y) | Node::Ult(x, y) | Node::Slt(x, y) => {
                    numbers.extend([x, y].into_iter().filter_map(|x| a.as_const(*x)).filter(|v| v.bits() > 1));
                }
                _ => {}
            }
        }
        numbers.sort();
        numbers.dedup();
        numbers.truncate(400);
        let reads = reads.into_iter().map(|t| (t, fields.get(&t).copied())).collect();
        let hashes = BTreeMap::new();
        Ok(Maker { r, numbers, addresses, known: vec![], recent: vec![], part, said, reads, hashes })
    }

    /// The values of everything for this input.
    fn model(&self, i: &Input) -> Model {
        let mut m = self.part.model(i);
        m.preimages = self.hashes.clone();
        self.part.note_hashes(&mut m, &self.said);
        m
    }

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
            3 if !self.numbers.is_empty() => {
                let v = self.r.pick(&self.numbers).clone();
                match self.r.below(4) {
                    0 => v + 1u8,
                    1 if v.bits() > 0 => v - 1u8,
                    _ => v,
                }
            }
            4 => mask(bits) - self.r.below(3),
            5 => BigUint::from(self.r.below(3)),
            6 => BigUint::from(self.r.below(1000)),
            7 => self.r.bits(64),
            _ => self.r.word(),
        } & mask(bits);
        self.recent.push(v.clone());
        v
    }

    fn address(&mut self) -> BigUint {
        match self.r.below(9) {
            0 => self.r.bits(160),
            1..=3 if !self.known.is_empty() => self.r.pick(&self.known).clone(),
            _ => self.r.pick(&self.addresses).clone(),
        }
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

    /// Values for the variables of the contract, each of its own kind.
    fn variables(&mut self, i: &mut Input) {
        let part = self.part;
        for (s, at) in part.spec.variables() {
            let Some(at) = part.a.as_const(*at) else { continue };
            let v = match &s.ty {
                Ty::Map(..) => continue,
                // How many elements there are.
                Ty::Array(_) if self.r.below(4) > 0 => BigUint::from(self.r.below(6)),
                t => self.value(t) & mask(t.bits().unwrap_or(256)),
            };
            if s.ty == Ty::Address {
                self.known.push(v.clone());
            }
            let words = if s.transient { &mut i.transient } else { &mut i.storage };
            // Now and then there is something beside the values.
            let old = words
                .remove(&at)
                .unwrap_or_else(|| if self.r.below(6) == 0 { self.r.bits(256) } else { BigUint::default() });
            let low = 8 * s.offset;
            let hole = mask(s.ty.bits().unwrap_or(256)) << low;
            let word = (v << low) | (&old - (&old & &hole));
            if word.bits() > 0 {
                words.insert(at, word);
            }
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

    fn input(&mut self) -> Input {
        self.recent.clear();
        self.known.clear();
        self.hashes.clear();
        let mut i = Input { gas: GAS, ..Input::default() };
        self.variables(&mut i);
        let caller = self.address();
        self.known.push(caller.clone());
        i.env.insert("caller".into(), caller);
        i.calldata = self.calldata();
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
        let part = self.part;
        let a = part.a;
        for _ in 0..2 {
            for (t, address) in self.reads.clone() {
                let Node::Select(arr, at) = &*a.node(t) else { continue };
                let mut m = part.model(&i);
                part.note_hashes(&mut m, &[*at]);
                let Ok(slot) = Eval::new(a, &part.spec.defs, &m).bv(*at) else { continue };
                self.hashes.extend(m.preimages);
                let here = *arr == part.pre.storage;
                if (if here { &i.storage } else { &i.transient }).contains_key(&slot) {
                    continue;
                }
                let v = match address {
                    Some(low) if self.r.below(8) > 0 => self.address() << low,
                    _ => self.number(256),
                };
                if v.bits() > 0 {
                    (if here { &mut i.storage } else { &mut i.transient }).insert(slot, v);
                }
            }
        }
        let mut wanted = part.hyps.clone();
        // What happens when a call succeeds is the greater part of a specification, so most of them should.
        if self.r.below(3) > 0 {
            wanted.extend([a.not(part.must_revert), a.not(part.may_revert)]);
            wanted.retain(|t| a.as_bool(*t).is_none());
        }
        for _ in 0..4 {
            let m = self.model(&i);
            let wrong: Vec<T> = {
                let mut e = Eval::new(a, &part.spec.defs, &m);
                wanted.iter().copied().filter(|h| e.truth(*h) == Ok(false)).collect()
            };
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
            Node::Not(x) => match &*a.node(*x) {
                Node::Or(v) => {
                    for x in v {
                        self.mend(a.not(*x), i);
                    }
                }
                Node::And(v) => {
                    let x = *self.r.pick(v);
                    self.mend(a.not(x), i);
                }
                Node::Ult(p, q) => {
                    // p >= q: make p large or q small.
                    let zero = a.num(0, a.width(*q));
                    if !self.assign(*p, *q, i) {
                        self.assign(*q, zero, i);
                    }
                }
                Node::Eq(p, q) if a.sort(*p) != Sort::Bool => {
                    let one = a.num(1, a.width(*p));
                    if !self.assign(*p, one, i) {
                        self.assign(*q, one, i);
                    }
                }
                _ => {}
            },
            Node::Eq(p, q) if a.sort(*p) != Sort::Bool => {
                if !self.assign(*p, *q, i) {
                    self.assign(*q, *p, i);
                }
            }
            Node::Ult(p, q) => {
                let (zero, one) = (a.num(0, a.width(*p)), a.num(1, a.width(*p)));
                let less = if self.r.below(2) == 0 { zero } else { a.sub(*q, one) };
                self.assign(*p, less, i);
                if a.as_const(*q).is_none() {
                    let most = a.big(mask(a.width(*q).min(200)), a.width(*q));
                    self.assign(*q, most, i);
                }
            }
            _ => {}
        }
    }

    /// Gives `place` the value of `v`, if it is a slot, a field of one, an argument, or a value of the surroundings.
    fn assign(&mut self, place: T, v: T, i: &mut Input) -> bool {
        let a = self.part.a;
        let m = self.model(i);
        self.hashes.clone_from(&m.preimages);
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
            Node::Read(arr, at, len) if *arr == self.part.spec.env.calldata && low == 0 => {
                // Behind the selector, and not where a list says where it is.
                let Some(at) = a.as_offset(*at).filter(|at| *at >= 4) else { return false };
                let Some(bytes) = i.calldata.get_mut(at as usize..at as usize + *len as usize) else { return false };
                bytes.copy_from_slice(&to_bytes(&v, *len as usize));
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

/// A call that was made up, and what everything the specification speaks of is in it.
#[derive(Clone)]
pub struct MadeUp {
    pub input: Input,
    pub model: Model,
    /// Whether it is certain that the specification speaks of it. If not, nothing speaks against it.
    pub sure: bool,
    /// Whether it may fail. None is one that must.
    pub may_fail: bool,
}

/// Calls that are not bound to fail, made up without any code.
pub fn calls(part: &Part, most: usize) -> R<Vec<MadeUp>> {
    let a = part.a;
    let mut maker = Maker::new(part, &[], 1)?;
    let mut out: Vec<MadeUp> = vec![];
    for _ in 0..10 * most {
        if out.len() >= most || a.exhausted() {
            break;
        }
        let input = maker.input();
        let mut model = maker.model(&input);
        model.samples = part.samples([&input.storage, &input.transient], &model);
        let sure = match part.applies(&model) {
            Ok(false) => continue,
            r => r.is_ok(),
        };
        let mut e = Eval::new(a, &part.spec.defs, &model);
        if e.truth(part.must_revert) == Ok(false) && out.iter().all(|x| x.input != input) {
            let may_fail = e.truth(part.may_revert) != Ok(false);
            out.push(MadeUp { input, model, sure, may_fail });
        }
    }
    Ok(out)
}

/// Runs the code on calls that are made up, until something is wrong, there were enough of them, or time is over.
pub fn fuzz_part(part: &Part, code: &[u8], runs: u64, seed: u64, time: Duration) -> R<Tried> {
    let a = part.a;
    let start = Instant::now();
    let mut maker = Maker::new(part, code, seed)?;
    let mut counted = 0;
    // Code that runs in circles would take all of the time and show nothing.
    let mut wasted = 0;
    for _ in 0..runs {
        if a.exhausted() || wasted > 300 || start.elapsed() > time {
            break;
        }
        let mut input = maker.input();
        if wasted > 20 {
            input.gas = GAS / 30;
        }
        maker.hashes = maker.model(&input).preimages;
        let (mut judged, mut out) = part.judge(code, &input, &maker.hashes)?;
        wasted += u32::from(out.ending == Ending::OutOfGas);
        // Slots only the code looks at get values too, one after the other as it finds them.
        for _ in 0..2 {
            let new: Vec<BigUint> =
                out.slots_read.iter().filter(|s| !input.storage.contains_key(*s)).take(8).cloned().collect();
            if judged == Judgement::Aside || matches!(judged, Judgement::Broken(..)) || new.is_empty() {
                break;
            }
            let before = input.clone();
            // The next run may take another way, on which these slots are not looked for.
            maker.hashes.extend(out.preimages.clone());
            for s in new {
                let v = maker.number(256);
                if v.bits() > 0 && maker.r.below(2) == 0 {
                    input.storage.insert(s, v);
                }
            }
            let again = part.judge(code, &input, &maker.hashes)?;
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
                let m = maker.model(&input);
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::parse;
    use crate::verify::with_part;

    /// Of every slot in use it is known what was hashed to find it. A receiver that must not be 0 is drawn as 0 now and
    /// then and gets another value later; what was put under the key 0 before is still there, and counts in the sum.
    #[test]
    fn every_slot_is_known() {
        let file = parse(
            "contract C\nstorage mapping(address => uint256) b at 2\nstorage uint256 total at 1\ninvariant sum(b) == total\n\
             function send(address to, uint256 n)\n  reverts when to == address(0) || n > b[caller]\n  \
             modifies b[caller], b[to]\n  ensures to != caller ==> b[to] == old(b[to]) + n",
        )
        .unwrap();
        let mut others = 0;
        let mut look = |p: &Part| {
            let mut maker = Maker::new(p, &[], 1)?;
            for _ in 0..400 {
                let i = maker.input();
                let m = maker.model(&i);
                let named = [to_bytes(&i.env["caller"], 32), i.calldata[4..36].to_vec()];
                for s in i.storage.keys().filter(|s| s.bits() > 64) {
                    let hashed = m.preimages.get(s).unwrap_or_else(|| panic!("{s:x} in {i:?}"));
                    others += u32::from(!named.contains(&hashed[..32].to_vec()));
                }
            }
            Ok(())
        };
        with_part(&file, &file.blocks[0], &mut look).unwrap();
        assert!(others > 0);
    }
}
