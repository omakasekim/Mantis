//! The value of a term when every variable has one. Used to replay counterexamples, to test runs against a
//! specification, and to test the simplifier.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use num_bigint::BigUint;

use crate::term::{Arena, Fun, Node, T, bin, children, keccak, low64, mask, pow2, slt, to_bytes};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Val {
    Bool(bool),
    Bv(BigUint),
    /// Bytes from offset zero on; zero beyond.
    Bytes(Rc<Vec<u8>>),
    /// Zero where nothing is said.
    Words(Rc<BTreeMap<BigUint, BigUint>>),
}

/// A recursive function of the specification: its parameters are `Bound(level, width)`.
#[derive(Clone, Debug)]
pub struct Def {
    pub name: String,
    pub params: Vec<(u32, u32)>,
    pub body: T,
    pub width: u32,
}

#[derive(Clone, Debug, Default)]
pub struct Model {
    pub vars: HashMap<T, Val>,
    pub apps: HashMap<(Fun, Vec<BigUint>), BigUint>,
    /// What was hashed to which slot, to know the key of a mapping from its slot.
    pub preimages: BTreeMap<BigUint, Vec<u8>>,
    /// Values tried for the variable of a quantifier.
    pub samples: Vec<BigUint>,
}

/// What stopped an evaluation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Undecided(pub &'static str);

type R<X> = Result<X, Undecided>;

const MAX_STEPS: u64 = 400_000;
const MAX_CALLS: u32 = 400;
/// So many values are gone through for a statement about all of them.
const MAX_VALUES: usize = 4096;

pub struct Eval<'a> {
    arena: &'a Arena,
    defs: &'a [Def],
    model: &'a Model,
    memo: HashMap<T, Val>,
    steps: u64,
    calls: u32,
    bound: Vec<(u32, BigUint)>,
}

impl<'a> Eval<'a> {
    pub fn new(arena: &'a Arena, defs: &'a [Def], model: &'a Model) -> Self {
        Eval { arena, defs, model, memo: HashMap::new(), steps: 0, calls: 0, bound: vec![] }
    }

    pub fn truth(&mut self, t: T) -> R<bool> {
        match self.val(t)? {
            Val::Bool(b) => Ok(b),
            _ => Err(Undecided("a term is not a truth value")),
        }
    }

    pub fn bv(&mut self, t: T) -> R<BigUint> {
        match self.val(t)? {
            Val::Bv(b) => Ok(b),
            _ => Err(Undecided("a term is not a number")),
        }
    }

    fn with_bound<X>(&mut self, b: Vec<(u32, BigUint)>, f: impl FnOnce(&mut Self) -> R<X>) -> R<X> {
        let old = self.bound.len();
        self.bound.extend(b);
        let r = f(self);
        self.bound.truncate(old);
        r
    }

    pub fn val(&mut self, t: T) -> R<Val> {
        let ground = self.arena.ground(t);
        if ground && let Some(v) = self.memo.get(&t) {
            return Ok(v.clone());
        }
        self.steps += 1;
        if self.steps > MAX_STEPS {
            return Err(Undecided("the evaluation takes too many steps"));
        }
        let v = self.compute(t)?;
        if ground {
            self.memo.insert(t, v.clone());
        }
        Ok(v)
    }

    fn compute(&mut self, t: T) -> R<Val> {
        let node = self.arena.node(t);
        let b = Val::Bool;
        Ok(match &*node {
            Node::Bool(x) => b(*x),
            Node::Const(v, _) => Val::Bv(v.clone()),
            Node::Var(..) => self.model.vars.get(&t).cloned().ok_or(Undecided("a value is not known"))?,
            Node::Bound(l, _) => {
                let v = self.bound.iter().rev().find(|x| x.0 == *l).ok_or(Undecided("a variable is free"))?;
                Val::Bv(v.1.clone())
            }
            Node::Not(a) => b(!self.truth(*a)?),
            // One side may decide where the other cannot.
            Node::And(v) | Node::Or(v) => {
                let stop = matches!(&*node, Node::Or(_));
                let mut open = None;
                for x in v {
                    match self.truth(*x) {
                        Ok(r) if r == stop => return Ok(b(stop)),
                        Ok(_) => {}
                        Err(e) => open = Some(e),
                    }
                }
                if let Some(e) = open {
                    return Err(e);
                }
                b(!stop)
            }
            Node::Eq(x, y) => b(self.val(*x)? == self.val(*y)?),
            Node::Ult(x, y) => b(self.bv(*x)? < self.bv(*y)?),
            Node::Slt(x, y) => b(slt(&self.bv(*x)?, &self.bv(*y)?, self.arena.width(*x))),
            Node::Ite(c, x, y) => {
                let c = self.truth(*c)?;
                self.val(if c { *x } else { *y })?
            }
            Node::Bin(op, x, y) => Val::Bv(bin(*op, &self.bv(*x)?, &self.bv(*y)?, self.arena.width(*x))),
            Node::Lin(v, c, w) => {
                let mut sum = c.clone();
                for (x, k) in v {
                    sum += self.bv(*x)? * k;
                }
                Val::Bv(sum & mask(*w))
            }
            Node::Prod(x, y) => Val::Bv(self.bv(*x)? * self.bv(*y)?),
            Node::Concat(v) => {
                let mut r = BigUint::default();
                for x in v {
                    r = (r << self.arena.width(*x)) | self.bv(*x)?;
                }
                Val::Bv(r)
            }
            Node::Extract(h, l, x) => Val::Bv((self.bv(*x)? >> *l) & mask(h - l + 1)),
            Node::SExt(x, w) => {
                let (n, v) = (self.arena.width(*x), self.bv(*x)?);
                Val::Bv(if v.bit(u64::from(n) - 1) { v + pow2(*w) - pow2(n) } else { v })
            }
            Node::Read(a, o, n) => {
                let at = self.bv(*o)?;
                if *n > 1 && &at + *n > pow2(256) {
                    // For the solver they go on at 0. Whoever makes the term has to see to it that nothing depends on them.
                    return Err(Undecided("bytes are read across the last offset"));
                }
                let mut r = BigUint::default();
                for i in 0..*n {
                    r = (r << 8u8) | BigUint::from(self.byte(*a, &(&at + i))?);
                }
                Val::Bv(r)
            }
            Node::Zeros | Node::Data(_) | Node::MemStore(..) | Node::MemCopy(..) | Node::MemMix(..) => {
                return Err(Undecided("memory as a whole has no value"));
            }
            Node::Select(a, i) => {
                let mut a = *a;
                let i = self.bv(*i)?;
                loop {
                    let n = self.arena.node(a);
                    let Node::Store(below, k, v) = &*n else { break };
                    if self.bv(*k)? == i {
                        return self.val(*v);
                    }
                    a = *below;
                }
                match self.val(a)? {
                    Val::Words(m) => Val::Bv(m.get(&i).cloned().unwrap_or_default()),
                    _ => return Err(Undecided("a term is not storage")),
                }
            }
            Node::Store(a, i, v) => {
                let Val::Words(m) = self.val(*a)? else { return Err(Undecided("a term is not storage")) };
                let (i, v) = (self.bv(*i)?, self.bv(*v)?);
                let mut m = (*m).clone();
                if v.bits() == 0 {
                    m.remove(&i)
                } else {
                    m.insert(i, v)
                };
                Val::Words(Rc::new(m))
            }
            Node::Keccak(v) => {
                let mut bytes = vec![];
                for x in v {
                    bytes.extend(to_bytes(&self.bv(*x)?, self.arena.width(*x) as usize / 8));
                }
                Val::Bv(keccak(&bytes))
            }
            Node::App(Fun::Exp, v, _) => Val::Bv(self.bv(v[0])?.modpow(&self.bv(v[1])?, &pow2(256))),
            Node::App(Fun::Def(i), v, _) => {
                let def = &self.defs[*i as usize];
                let mut args = vec![];
                for (x, p) in v.iter().zip(&def.params) {
                    args.push((p.0, self.bv(*x)?));
                }
                self.calls += 1;
                if self.calls > MAX_CALLS {
                    return Err(Undecided("a recursive function goes too deep to be evaluated"));
                }
                let r = self.with_bound(args, |e| e.val(def.body));
                self.calls -= 1;
                r?
            }
            Node::App(f, v, _) => {
                let mut args = vec![];
                for x in v {
                    args.push(self.bv(*x)?);
                }
                Val::Bv(self.model.apps.get(&(*f, args)).cloned().unwrap_or_default())
            }
            Node::Member(s, base, key) => {
                let (s, base) = (self.bv(*s)?, self.bv(*base)?);
                b(self.key_of(&s, &base, *key).is_some())
            }
            Node::MapSum(st, base, key, val, off) => {
                let Val::Words(m) = self.val(*st)? else { return Err(Undecided("a term is not storage")) };
                let base = self.bv(*base)?;
                let mut sum = BigUint::default();
                for (slot, v) in m.iter() {
                    if self.key_of(slot, &base, *key).is_some() {
                        sum += (v >> *off) & mask(*val);
                    }
                }
                Val::Bv(sum)
            }
            Node::Sum(l, body, lo, hi) => {
                let (lo, hi) = (self.bv(*lo)?, self.bv(*hi)?);
                if hi <= lo {
                    return Ok(Val::Bv(BigUint::default()));
                }
                match low64(&(&hi - &lo)) {
                    Some(n) if n <= 20_000 => {}
                    _ => return Err(Undecided("a sum has too many terms to be evaluated")),
                }
                let (mut i, mut sum) = (lo, BigUint::default());
                while i < hi {
                    sum += self.with_bound(vec![(*l, i.clone())], |e| e.bv(*body))?;
                    i += 1u8;
                }
                Val::Bv(sum)
            }
            Node::Forall(l, w, body) => b(self.for_all(*l, *w, *body)?),
        })
    }

    /// Whether a statement is true for all values of its variable.
    fn for_all(&mut self, level: u32, w: u32, body: T) -> R<bool> {
        let (values, all) = match self.range(level, w, body).or_else(|| self.special(level, w, body)) {
            Some(v) => (v, true),
            // Values can only refute it then.
            None => (self.model.samples.clone(), false),
        };
        let mut open = None;
        for v in values.into_iter().filter(|v| v.bits() <= u64::from(w)) {
            match self.with_bound(vec![(level, v)], |e| e.truth(body)) {
                Ok(true) => {}
                Ok(false) => return Ok(false),
                Err(e) => open = Some(e),
            }
        }
        match open {
            Some(e) => Err(e),
            None if all => Ok(true),
            None => Err(Undecided("a statement about all values cannot be decided by trying some")),
        }
    }

    /// Whether the variable of this level, or one inside of it, occurs.
    fn inside(&self, t: T, level: u32) -> bool {
        let a = self.arena;
        !a.ground(t) && a.reachable(&[t]).iter().any(|x| matches!(&*a.node(*x), Node::Bound(l, _) if *l >= level))
    }

    /// Whether this is such a variable alone, perhaps made wider with zeros.
    fn variable(&self, t: T, level: u32) -> bool {
        let a = self.arena;
        match &*a.node(t) {
            Node::Bound(l, _) => *l >= level,
            Node::Concat(v) => v
                .split_last()
                .is_some_and(|(x, zeros)| zeros.iter().all(|z| a.as_u64(*z) == Some(0)) && self.variable(*x, level)),
            _ => false,
        }
    }

    /// All values there are, or all below an end from which on the body is plainly true: `i < end ==> ...`.
    pub fn range(&mut self, level: u32, w: u32, body: T) -> Option<Vec<BigUint>> {
        let a = self.arena;
        let mut end = (w < 64).then(|| 1u64 << w);
        let node = a.node(body);
        let parts = if let Node::Or(v) = &*node { &v[..] } else { &[body] };
        for p in parts {
            let Node::Not(x) = &*a.node(*p) else { continue };
            let guard = a.node(*x);
            let guards = if let Node::And(v) = &*guard { &v[..] } else { std::slice::from_ref(x) };
            for x in guards {
                // Variables further inside are not free here, so this is the one of this level.
                if let Node::Ult(i, n) = &*a.node(*x)
                    && self.variable(*i, level)
                    && !self.inside(*n, level)
                    && let Ok(n) = self.bv(*n)
                    && let Some(n) = low64(&n)
                {
                    end = Some(end.map_or(n, |e| e.min(n)));
                }
            }
        }
        end.filter(|n| *n <= MAX_VALUES as u64).map(|n| (0..n).map(BigUint::from).collect())
    }

    /// Values of which one stands for all the others. That there are such is certain if the variable, and those inside
    /// of it, are only compared with something or used as a key: then two values can be exchanged for each other, unless
    /// one of them is something they are compared with, or something is stored under it.
    fn special(&mut self, level: u32, w: u32, body: T) -> Option<Vec<BigUint>> {
        let a = self.arena;
        let mut out: BTreeSet<BigUint> = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut todo = vec![body];
        while let Some(t) = todo.pop() {
            if !self.inside(t, level) || !seen.insert(t) {
                continue;
            }
            let node = a.node(t);
            match &*node {
                // A variable with fewer values than this one could not take the place of all of them.
                Node::Forall(_, n, _) if *n < w => return None,
                Node::Eq(x, y) => match (self.variable(*x, level), self.variable(*y, level)) {
                    (true, true) => {}
                    (true, false) if !self.inside(*y, level) => _ = out.insert(self.bv(*y).ok()?),
                    (false, true) if !self.inside(*x, level) => _ = out.insert(self.bv(*x).ok()?),
                    (false, false) => todo.extend([*x, *y]),
                    _ => return None,
                },
                Node::Select(st, i) => {
                    if !matches!(&*a.node(*st), Node::Var(..)) || !self.is_key(*i, level) {
                        return None;
                    }
                }
                // What is found under a key can be used in any way.
                Node::Concat(_) if self.variable(t, level) => return None,
                Node::Not(_)
                | Node::And(_)
                | Node::Or(_)
                | Node::Ite(..)
                | Node::Forall(..)
                | Node::Ult(..)
                | Node::Slt(..)
                | Node::Extract(..)
                | Node::SExt(..)
                | Node::Concat(_)
                | Node::Lin(..)
                | Node::Prod(..)
                | Node::Bin(..) => todo.extend(children(&node)),
                _ => return None,
            }
        }
        let mut add = |input: &[u8]| out.extend(input.chunks(32).map(BigUint::from_bytes_be));
        self.model.preimages.values().for_each(|input| add(input));
        for v in self.model.vars.values() {
            if let Val::Words(m) = v {
                for slot in m.keys() {
                    add(&to_bytes(slot, 32));
                    if let Some(input) = a.hash_input(slot) {
                        add(&input);
                    }
                }
            }
        }
        out.retain(|v| v.bits() <= u64::from(w));
        if out.len() > MAX_VALUES {
            return None;
        }
        let mut other = mask(w);
        while out.contains(&other) {
            other -= 1u8;
        }
        out.insert(other);
        Some(out.into_iter().collect())
    }

    /// Whether this is a slot to which every value of the variables leads in the same way.
    fn is_key(&self, t: T, level: u32) -> bool {
        self.variable(t, level)
            || !self.inside(t, level)
            || matches!(&*self.arena.node(t), Node::Keccak(v) if v.iter().all(|x| self.is_key(*x, level)))
    }

    /// The key whose value lives in the slot, if the slot is one of the mapping. A slot of which it is not known what
    /// was hashed to find it counts as none, so a model has to know that of every slot that is in use.
    fn key_of(&self, slot: &BigUint, base: &BigUint, key: u32) -> Option<BigUint> {
        let input = self.model.preimages.get(slot).cloned().or_else(|| self.arena.hash_input(slot))?;
        if input.len() != 64 || BigUint::from_bytes_be(&input[32..]) != *base {
            return None;
        }
        let k = BigUint::from_bytes_be(&input[..32]);
        (k.bits() <= u64::from(key)).then_some(k)
    }

    fn byte(&mut self, arr: T, at: &BigUint) -> R<u8> {
        let mut arr = arr;
        loop {
            self.steps += 1;
            if self.steps > MAX_STEPS {
                return Err(Undecided("the evaluation takes too many steps"));
            }
            let node = self.arena.node(arr);
            let pick = |d: &[u8]| low64(at).and_then(|i| d.get(usize::try_from(i).ok()?).copied()).unwrap_or(0);
            match &*node {
                Node::Zeros => return Ok(0),
                Node::Data(d) => return Ok(pick(d)),
                Node::Var(..) => {
                    let Val::Bytes(d) = self.val(arr)? else { return Err(Undecided("a term is not memory")) };
                    return Ok(pick(&d));
                }
                Node::MemStore(m, o, v) => {
                    let (o, n) = (self.bv(*o)?, self.arena.width(*v) / 8);
                    if *at >= o && *at < &o + n {
                        let i = low64(&(at - &o)).unwrap_or(0) as usize;
                        return Ok(to_bytes(&self.bv(*v)?, n as usize)[i]);
                    }
                    arr = *m;
                }
                Node::MemCopy(m, d, s, o, l) => {
                    let (d, l) = (self.bv(*d)?, self.bv(*l)?);
                    if *at >= d && *at < &d + l {
                        let from = self.bv(*o)? + (at - d);
                        return self.byte(*s, &from);
                    }
                    arr = *m;
                }
                Node::MemMix(f, p, r) => {
                    let i = low64(at);
                    let inside = i.is_some_and(|i| r.iter().any(|(a, b)| *a <= i && i < *b));
                    arr = if inside { *f } else { *p };
                }
                Node::Ite(c, x, y) => arr = if self.truth(*c)? { *x } else { *y },
                _ => return Err(Undecided("a term is not memory")),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::Rng;
    use crate::term::{Bin, Sort};

    /// Builds a random term twice: as a term, and as the value it must have.
    fn grow(a: &Arena, r: &mut Rng, leaves: &[(T, BigUint)], w: u32, depth: u32) -> (T, BigUint) {
        let m = mask(w);
        if depth == 0 || r.below(8) == 0 {
            return match r.below(3) {
                0 => {
                    let v = r.word() & &m;
                    (a.big(v.clone(), w), v)
                }
                _ => {
                    let (t, v) = &leaves[r.below(leaves.len() as u64) as usize];
                    (a.resize(*t, w), v & &m)
                }
            };
        }
        let mut sub = |w: u32| grow(a, r, leaves, w, depth - 1);
        let ((x, vx), (y, vy)) = (sub(w), sub(w));
        let truth = |c: bool| if c { BigUint::from(1u8) } else { BigUint::default() };
        let (t, v) = match r.below(22) {
            0 => (a.add(x, y), (vx + vy) & &m),
            1 => (a.sub(x, y), (vx + pow2(w) - vy) & &m),
            2 => (a.mul(x, y), (vx * vy) & &m),
            3 => (a.bvnot(x), vx ^ &m),
            n @ 4..=13 => {
                let ops = [
                    Bin::UDiv,
                    Bin::URem,
                    Bin::SDiv,
                    Bin::SRem,
                    Bin::And,
                    Bin::Or,
                    Bin::Xor,
                    Bin::Shl,
                    Bin::Lshr,
                    Bin::Ashr,
                ];
                let op = ops[n as usize - 4];
                let (y, vy) = if n >= 11 && r.below(4) > 0 {
                    let k = r.below(u64::from(w) + 2);
                    (a.num(k, w), BigUint::from(k) & &m)
                } else {
                    (y, vy)
                };
                (a.bin(op, x, y), bin(op, &vx, &vy, w))
            }
            14 => (a.flag(a.eq(x, y)), truth(vx == vy)),
            15 => (a.flag(a.ult(x, y)), truth(vx < vy)),
            16 => (a.flag(a.slt(x, y)), truth(slt(&vx, &vy, w))),
            17 => (a.ite(a.ule(x, y), x, y), vx.clone().min(vy)),
            18 => {
                let lo = r.below(u64::from(w)) as u32;
                let hi = lo + r.below(u64::from(w - lo)) as u32;
                (a.extract(hi, lo, x), (vx >> lo) & mask(hi - lo + 1))
            }
            19 => (a.concat(&[x, y]), (vx << w) | vy),
            20 => {
                let s = a.sext(x, w + 40);
                (s, if vx.bit(u64::from(w) - 1) { vx + pow2(w + 40) - pow2(w) } else { vx })
            }
            _ => (a.prod(x, y), vx * vy),
        };
        (a.resize(t, w), v & m)
    }

    #[test]
    fn simplifying_changes_no_value() {
        let mut r = Rng::new(7);
        for round in 0..6000 {
            let a = Arena::new();
            let mut model = Model::default();
            let leaves: Vec<(T, BigUint)> = (0..3)
                .map(|i| {
                    let (t, v) = (a.var(&format!("x{i}"), Sort::Bv(256)), r.word());
                    model.vars.insert(t, Val::Bv(v.clone()));
                    (t, v)
                })
                .collect();
            let w = *r.pick(&[1, 8, 31, 160, 256, 256, 256]);
            let (t, v) = grow(&a, &mut r, &leaves, w, 4);
            assert_eq!(Eval::new(&a, &[], &model).bv(t), Ok(v), "round {round}: {:?}", a.node(t));
        }
    }

    #[test]
    fn memory_reads_what_was_written() {
        let mut r = Rng::new(11);
        for round in 0..3000 {
            let a = Arena::new();
            let mut model = Model::default();
            let base = a.var("mem", Sort::Bytes);
            let start: Vec<u8> = (0..96).map(|_| r.below(256) as u8).collect();
            model.vars.insert(base, Val::Bytes(Rc::new(start.clone())));
            let from = a.var("src", Sort::Bytes);
            let source: Vec<u8> = (0..96).map(|_| r.below(256) as u8).collect();
            model.vars.insert(from, Val::Bytes(Rc::new(source.clone())));
            let mut real = start;
            real.resize(400, 0);
            let mut mem = base;
            // An offset is a number, or a variable that has this number as its value.
            let offset = |r: &mut Rng, model: &mut Model, a: &Arena| {
                let v = r.below(100);
                let t = match r.below(3) {
                    0 => {
                        let t = a.var("o", Sort::Bv(256));
                        model.vars.insert(t, Val::Bv(BigUint::from(v)));
                        t
                    }
                    _ => a.word(v),
                };
                (t, v as usize)
            };
            for _ in 0..4 {
                let (o, at) = offset(&mut r, &mut model, &a);
                match r.below(4) {
                    0 => {
                        let (s, sv) = offset(&mut r, &mut model, &a);
                        let (l, lv) = offset(&mut r, &mut model, &a);
                        mem = a.mem_copy(mem, o, from, s, l);
                        for i in 0..lv {
                            real[at + i] = source.get(sv + i).copied().unwrap_or(0);
                        }
                    }
                    1 => {
                        let fresh = a.var("fresh", Sort::Bytes);
                        let f: Vec<u8> = (0..200).map(|_| r.below(256) as u8).collect();
                        model.vars.insert(fresh, Val::Bytes(Rc::new(f.clone())));
                        mem = a.mem_mix(fresh, mem, vec![(at as u64, at as u64 + 40)]);
                        real[at..at + 40].copy_from_slice(&f[at..at + 40]);
                    }
                    k => {
                        let n = if k == 2 { 32 } else { 1 + r.below(40) as usize };
                        let v = r.word() & mask(8 * n as u32);
                        let x = a.var("v", Sort::Bv(8 * n as u32));
                        model.vars.insert(x, Val::Bv(v.clone()));
                        mem = a.mem_store(mem, o, x);
                        real[at..at + n].copy_from_slice(&to_bytes(&v, n));
                    }
                }
            }
            let (o, at) = offset(&mut r, &mut model, &a);
            let n = 1 + r.below(40) as u32;
            let t = a.read(mem, o, n);
            let want = BigUint::from_bytes_be(&real[at..at + n as usize]);
            assert_eq!(Eval::new(&a, &[], &model).bv(t), Ok(want), "round {round}");
            // Far away nothing was written, and an offset near the end of 64 bits is one like the others.
            for at in [pow2(62) - 8u8, pow2(64) - 16u8, pow2(64), pow2(255), pow2(256) - n] {
                let t = a.read(mem, a.big(at.clone(), 256), n);
                assert_eq!(Eval::new(&a, &[], &model).bv(t), Ok(BigUint::default()), "round {round}, at {at}");
            }
            if n > 1 {
                let t = a.read(base, a.big(pow2(256) - n + 1u8, 256), n);
                assert!(Eval::new(&a, &[], &model).bv(t).is_err(), "round {round}");
            }
        }
    }

    /// To try a few values says as much of a statement about all of them as to go through every one.
    #[test]
    fn a_few_values_stand_for_all() {
        const W: u32 = 6;
        let mut r = Rng::new(3);
        let (mut told, mut left) = ([0, 0], 0);
        for round in 0..3000 {
            let a = Arena::new();
            let (st, c, base) = (a.var("st", Sort::Words), a.var("c", Sort::Bv(W)), a.word(1));
            let mut m = Model::default();
            m.vars.insert(c, Val::Bv(r.below(6).into()));
            let mut words = BTreeMap::new();
            for _ in 0..r.below(4) {
                let mut input = to_bytes(&r.below(6).into(), 32);
                input.extend(to_bytes(&1u8.into(), 32));
                let slot = if r.below(3) == 0 { r.below(6).into() } else { keccak(&input) };
                m.preimages.insert(keccak(&input), input);
                words.insert(slot, BigUint::from(1 + r.below(3)));
            }
            m.vars.insert(st, Val::Words(Rc::new(words)));
            let vars = [a.bound(0, W), a.bound(1, W)];
            let at = |x: T| a.select(st, a.keccak(&[a.zext(x, 256), base]));
            // With the last ones, values are not all alike.
            let kinds = if r.below(4) == 0 { 9 } else { 7 };
            let formula = |r: &mut Rng, inner: bool| {
                let mut all = vec![];
                for _ in 0..2 + r.below(3) {
                    let (x, y) = (*r.pick(&vars[..1 + usize::from(inner)]), vars[0]);
                    let t = match r.below(kinds) {
                        0 => a.eq(x, a.num(r.below(6), W)),
                        1 => a.eq(x, c),
                        2 => a.eq(x, y),
                        3 => a.eq(at(x), a.word(r.below(3))),
                        4 => a.ule(at(x), at(y)),
                        5 => a.eq(a.select(st, a.zext(x, 256)), a.word(r.below(3))),
                        6 => a.ult(a.add(at(x), at(y)), a.word(r.below(5))),
                        7 => a.ult(x, a.num(r.below(60), W)),
                        _ => a.eq(x, a.extract(W - 1, 0, at(y))),
                    };
                    all.push(if r.below(2) == 0 { a.not(t) } else { t });
                }
                if r.below(3) == 0 { a.and(&all) } else { a.or(&all) }
            };
            let mut body = formula(&mut r, false);
            if r.below(2) == 0 {
                let inner = a.forall(1, W, formula(&mut r, true));
                body = a.or(&[body, if r.below(2) == 0 { a.not(inner) } else { inner }]);
            }
            let Some(few) = Eval::new(&a, &[], &m).special(0, W, body) else {
                left += 1;
                continue;
            };
            assert!(few.len() < 40);
            let truth = |v: Vec<BigUint>| {
                let mut e = Eval::new(&a, &[], &m);
                v.into_iter().all(|x| e.with_bound(vec![(0, x)], |e| e.truth(body)).unwrap())
            };
            let real = truth((0..1u32 << W).map(BigUint::from).collect());
            assert_eq!(truth(few), real, "round {round}: {:?}", a.node(body));
            told[usize::from(real)] += 1;
        }
        assert!(told[0] > 400 && told[1] > 400 && left > 200, "{told:?} {left}");
    }

    #[test]
    fn storage_keeps_slots_apart() {
        let a = Arena::new();
        let st = a.var("st", Sort::Words);
        let (x, y) = (a.var("x", Sort::Bv(256)), a.var("y", Sort::Bv(256)));
        let slot = |k: T, p: u64| a.keccak(&[k, a.word(p)]);
        let s = a.store(st, slot(x, 1), a.word(5));
        assert_eq!(a.select(s, slot(x, 1)), a.word(5));
        // Another mapping and a plain slot are not touched, another key of the same mapping may be the same.
        assert_eq!(a.select(s, slot(x, 2)), a.select(st, slot(x, 2)));
        assert_eq!(a.select(s, a.word(7)), a.select(st, a.word(7)));
        assert_ne!(a.select(s, slot(y, 1)), a.select(st, slot(y, 1)));
        // A large constant could be anything.
        let far = a.big(pow2(200), 256);
        assert_ne!(a.select(s, far), a.select(st, far));
    }
}
