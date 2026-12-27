//! Turns a claim with quantifiers, sums, hashes and products into one the solver can decide, by adding true
//! statements about the terms that occur in it.
//!
//! A claim is refuted when its hypotheses hold and its goal does not, so everything here may only make the set
//! of formulas easier to satisfy than the claim's own negation (dropping a hypothesis, keeping some instances
//! of a statement about all values) or say what is true anyway. Then "unsatisfiable" still means proved.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use num_bigint::BigUint;

use crate::eval::{Def, Eval, Model};
use crate::term::{Arena, Bin, Fun, Node, Sort, T, children, pow2};

/// An array of which everything from `size` on is zero.
#[derive(Clone, Copy, Debug)]
pub struct Bounded {
    pub arr: T,
    pub size: T,
    /// The size is at least this in every case looked at.
    pub least: u64,
}

pub struct Facts<'a> {
    pub arena: &'a Arena,
    pub defs: &'a [Def],
    pub bounded: &'a [Bounded],
}

pub struct Prepared {
    /// The hypotheses and the negated goal, without quantifiers.
    pub formulas: Vec<T>,
    /// True statements about sums, hashes, calldata and recursive functions.
    pub facts: Vec<T>,
    /// True statements about products and quotients, for when these are left open.
    pub products: Vec<T>,
    /// Whether a model may exist although the claim is true.
    pub approximate: bool,
}

/// The same said in fewer words. What is asserted on its own is true wherever else it stands, and with that put in, the
/// two sides of an equation are often the same term: an element of a list, say, that is there because the code has
/// compared its number with the length.
pub fn settle(a: &Arena, all: &[T]) -> Vec<T> {
    let plain = |t: T| match &*a.node(t) {
        Node::Not(x) => (*x, a.bool(false)),
        _ => (t, a.bool(true)),
    };
    let (mut each, mut todo) = (BTreeSet::new(), all.to_vec());
    while let Some(f) = todo.pop() {
        match &*a.node(f) {
            Node::And(v) => todo.extend(v),
            Node::Not(x) => match &*a.node(*x) {
                Node::Or(v) => todo.extend(v.iter().map(|x| a.not(*x))),
                _ => _ = each.insert(f),
            },
            _ => _ = each.insert(f),
        }
    }
    let mut known: HashMap<T, T> = each.iter().map(|t| plain(*t)).collect();
    known.retain(|t, _| matches!(&*a.node(*t), Node::Ult(..) | Node::Slt(..) | Node::Eq(..) | Node::Var(..)));
    let (mut with, mut out) = (known.clone(), BTreeSet::new());
    for t in a.reachable(&each.iter().copied().collect::<Vec<_>>()) {
        // Nothing can be put in here.
        if !known.contains_key(&t) && children(&a.node(t)).iter().all(|x| with.get(x) == Some(x)) {
            with.insert(t, t);
        }
    }
    for t in each {
        // Where it is asserted it has to stay. In its parts others can be put in, as nothing is a part of its own part:
        // going from the small ones to the large, each follows from what is left.
        let (x, _) = plain(t);
        with.remove(&x);
        let less = a.replace(x, &mut with, &[]);
        with.extend(known.get(&x).map(|v| (x, *v)));
        out.insert(if x == t { less } else { a.not(less) });
    }
    out.remove(&a.bool(true));
    out.into_iter().collect()
}

const MAX_INSTANCES: usize = 40;
const MAX_HASHES: usize = 70;
/// Hashes are taken to be at least this far from each other and from both ends of the slots.
pub const HASH_GAP_BITS: u32 = 64;

struct Strip<'a> {
    a: &'a Arena,
    skolem: HashMap<T, T>,
    all_skolems: Vec<T>,
    ground: Vec<T>,
    instances: bool,
    approximate: bool,
}

impl Strip<'_> {
    fn has_quantifier(&self, f: T) -> bool {
        self.a.reachable(&[f]).iter().any(|t| matches!(&*self.a.node(*t), Node::Forall(..)))
    }

    /// `f` stands where making it true more often is harmless if `pos`, less often otherwise.
    fn go(&mut self, f: T, pos: bool) -> T {
        if !self.has_quantifier(f) {
            return f;
        }
        let a = self.a;
        match &*a.node(f) {
            Node::Not(x) => a.not(self.go(*x, !pos)),
            Node::And(v) => {
                let v: Vec<T> = v.iter().map(|x| self.go(*x, pos)).collect();
                a.and(&v)
            }
            Node::Or(v) => {
                let v: Vec<T> = v.iter().map(|x| self.go(*x, pos)).collect();
                a.or(&v)
            }
            Node::Eq(x, y) if a.sort(*x) == Sort::Bool => {
                let (x1, y1) = (self.go(*x, !pos), self.go(*y, pos));
                let (x2, y2) = (self.go(*x, pos), self.go(*y, !pos));
                a.and(&[a.or(&[a.not(x1), y1]), a.or(&[a.not(y2), x2])])
            }
            Node::Forall(l, w, body) if pos => {
                self.approximate = true;
                if !self.instances {
                    return a.bool(true);
                }
                let mut all = vec![];
                for c in self.candidates(*l, *w, *body) {
                    let one = a.instantiate(*body, &[(*l, c)]);
                    all.push(self.go(one, pos));
                }
                a.and(&all)
            }
            Node::Forall(l, w, body) => {
                let c = *self.skolem.entry(f).or_insert_with(|| {
                    let c = a.var("some", Sort::Bv(*w));
                    self.all_skolems.push(c);
                    c
                });
                let one = a.instantiate(*body, &[(*l, c)]);
                self.go(one, pos)
            }
            // Inside of a number: leave the truth value open.
            _ => {
                self.approximate = true;
                a.var("open", Sort::Bool)
            }
        }
    }

    /// Terms worth trying for the variable: those that make a part of the body one that occurs elsewhere.
    fn candidates(&self, level: u32, w: u32, body: T) -> Vec<T> {
        let a = self.a;
        let mut out: BTreeSet<T> = BTreeSet::new();
        let mentions = |t: T| {
            !a.ground(t) && a.reachable(&[t]).iter().any(|x| matches!(&*a.node(*x), Node::Bound(l, _) if *l == level))
        };
        for p in a.reachable(&[body]) {
            if !mentions(p) {
                continue;
            }
            let node = a.node(p);
            for g in &self.ground {
                let other = a.node(*g);
                let pairs: Vec<(T, T)> = match (&*node, &*other) {
                    (Node::Keccak(x), Node::Keccak(y)) if x.len() == y.len() => {
                        x.iter().copied().zip(y.iter().copied()).collect()
                    }
                    (Node::Select(_, x), Node::Select(_, y) | Node::Store(_, y, _)) => vec![(*x, *y)],
                    (Node::Read(m, x, _), Node::Read(n, y, _)) if m == n => vec![(*x, *y)],
                    (Node::App(f, x, _), Node::App(g, y, _)) if f == g => {
                        x.iter().copied().zip(y.iter().copied()).collect()
                    }
                    (Node::Sum(_, _, _, x), Node::Sum(_, _, _, y)) => vec![(*x, *y)],
                    _ => continue,
                };
                for (x, y) in pairs {
                    if a.sort(x) == a.sort(y)
                        && mentions(x)
                        && let Some(c) = self.solve(level, x, y)
                    {
                        out.insert(c);
                    }
                }
            }
        }
        for s in &self.all_skolems {
            if a.sort(*s) == Sort::Bv(w) {
                out.insert(*s);
            }
        }
        if out.len() < 4 {
            out.extend(self.ground.iter().copied().filter(|t| {
                a.sort(*t) == Sort::Bv(w) && matches!(&*a.node(*t), Node::Var(..) | Node::Read(..) | Node::Select(..))
            }));
        }
        out.into_iter().take(MAX_INSTANCES).collect()
    }

    /// What the variable must be for the pattern to become `g`.
    fn solve(&self, level: u32, p: T, g: T) -> Option<T> {
        let a = self.a;
        match &*a.node(p) {
            Node::Bound(l, _) if *l == level => Some(g),
            Node::Concat(v) => {
                let (last, rest) = v.split_last()?;
                if !rest.iter().all(|t| a.as_const(*t).is_some()) {
                    return None;
                }
                self.solve(level, *last, a.extract(a.width(*last) - 1, 0, g))
            }
            Node::Lin(v, c, n) => {
                let open: Vec<_> = v.iter().filter(|(t, _)| !a.ground(*t)).collect();
                let [(t, k)] = open[..] else { return None };
                let mut left = a.sub(g, a.big(c.clone(), *n));
                for (x, f) in v.iter().filter(|(x, _)| a.ground(*x)) {
                    left = a.sub(left, a.scale(*x, f));
                }
                let (terms, c) = a.as_lin(left);
                if (&c % k).bits() > 0 || terms.iter().any(|(_, f)| (f % k).bits() > 0) {
                    return None;
                }
                let mut quotient = a.big(c / k, *n);
                for (x, f) in terms {
                    quotient = a.add(quotient, a.scale(x, &(f / k)));
                }
                self.solve(level, *t, quotient)
            }
            Node::Keccak(v) => {
                // The hash of bytes that are known, cut into the same parts.
                let input = a.hash_input(&a.as_const(g)?)?;
                let mut at: u32 = v.iter().map(|x| a.width(*x)).sum();
                if input.len() * 8 != at as usize {
                    return None;
                }
                let (input, mut found) = (a.big(BigUint::from_bytes_be(&input), at), None);
                for x in v {
                    let part = a.extract(at - 1, at - a.width(*x), input);
                    at -= a.width(*x);
                    if !a.ground(*x) {
                        found = found.or_else(|| self.solve(level, *x, part));
                    } else if a.as_const(*x).is_some() && *x != part {
                        return None;
                    }
                }
                found
            }
            _ => None,
        }
    }
}

/// All ground terms that occur, not looking into bodies of sums.
fn ground_terms(a: &Arena, roots: &[T]) -> Vec<T> {
    let mut seen = BTreeSet::new();
    let mut todo = roots.to_vec();
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        match &*a.node(t) {
            Node::Forall(..) => {}
            Node::Sum(_, _, lo, hi) => todo.extend([*lo, *hi]),
            n => todo.extend(children(n)),
        }
    }
    seen.into_iter().filter(|t| a.ground(*t)).collect()
}

impl Facts<'_> {
    /// Formulas that can be satisfied if the hypotheses do not imply the goal.
    pub fn prepare(&self, hyps: &[T], goal: T) -> Prepared {
        let a = self.arena;
        let mut roots = hyps.to_vec();
        roots.push(a.not(goal));
        let mut strip = Strip {
            a,
            skolem: HashMap::new(),
            all_skolems: vec![],
            ground: vec![],
            instances: false,
            approximate: false,
        };
        let mut formulas: Vec<T> = roots.iter().map(|f| strip.go(*f, true)).collect();
        if strip.approximate {
            strip.instances = true;
            for _ in 0..3 {
                strip.ground = ground_terms(a, &formulas);
                let next: Vec<T> = roots.iter().map(|f| strip.go(*f, true)).collect();
                if next == formulas {
                    break;
                }
                formulas = next;
            }
        }
        let mut approximate = strip.approximate;
        let facts = self.saturate(&formulas, &mut approximate);
        let mut all = formulas.clone();
        all.extend(&facts);
        let products = self.products(&all);
        Prepared { formulas, facts, products, approximate }
    }

    fn saturate(&self, formulas: &[T], approximate: &mut bool) -> Vec<T> {
        let a = self.arena;
        let mut facts: Vec<T> = vec![];
        // How often a sum or a recursive function may still be unfolded.
        let mut fuel: BTreeMap<T, u32> = BTreeMap::new();
        let mut done: BTreeSet<T> = BTreeSet::new();
        for round in 0..5 {
            let mut roots = formulas.to_vec();
            roots.extend(&facts);
            let ground = ground_terms(a, &roots);
            let mut new = vec![];
            for t in ground {
                if done.contains(&t) {
                    continue;
                }
                match &*a.node(t) {
                    Node::Sum(l, body, lo, hi) => {
                        *approximate = true;
                        done.insert(t);
                        let w = a.width(t);
                        let zero = a.num(0, w);
                        new.push(a.or(&[a.ult(*lo, *hi), a.eq(t, zero)]));
                        if fuel.get(&t).copied().unwrap_or(1) > 0 {
                            let before = a.sub(*hi, a.word(1));
                            let less = a.sum(*l, *body, *lo, before);
                            let last = a.zext(a.instantiate(*body, &[(*l, before)]), w);
                            new.push(a.implies(a.ult(*lo, *hi), a.eq(t, a.add(less, last))));
                            fuel.entry(less).or_insert(0);
                        }
                    }
                    Node::App(Fun::Def(i), args, w) => {
                        *approximate = true;
                        done.insert(t);
                        // Of numbers that are known it can simply be computed.
                        if args.iter().all(|x| a.as_const(*x).is_some())
                            && let Ok(v) = Eval::new(a, self.defs, &Model::default()).bv(t)
                        {
                            new.push(a.eq(t, a.big(v, *w)));
                            continue;
                        }
                        let left = fuel.get(&t).copied().unwrap_or(2);
                        if left > 0 {
                            let def = &self.defs[*i as usize];
                            let with: Vec<(u32, T)> =
                                def.params.iter().map(|p| p.0).zip(args.iter().copied()).collect();
                            let body = a.instantiate(def.body, &with);
                            debug_assert_eq!(a.width(body), *w);
                            for x in ground_terms(a, &[body]) {
                                if matches!(&*a.node(x), Node::App(Fun::Def(_), ..)) {
                                    fuel.entry(x).or_insert(left - 1);
                                }
                            }
                            new.push(a.eq(t, body));
                        }
                    }
                    Node::App(Fun::Exp, v, _) => {
                        *approximate = true;
                        done.insert(t);
                        let (x, y, zero, one) = (v[0], v[1], a.word(0), a.word(1));
                        new.push(a.implies(a.eq(y, zero), a.eq(t, one)));
                        new.push(a.implies(a.eq(y, one), a.eq(t, x)));
                        new.push(a.implies(a.eq(x, one), a.eq(t, one)));
                        new.push(a.implies(a.and(&[a.eq(x, zero), a.ne(y, zero)]), a.eq(t, zero)));
                    }
                    Node::Read(arr, off, n) => {
                        done.insert(t);
                        if let Some(b) = self.bounded.iter().find(|b| b.arr == *arr) {
                            new.push(self.zero_beyond(b, *arr, *off, *n));
                        }
                    }
                    _ => {}
                }
            }
            if new.is_empty() {
                break;
            }
            if round == 4 {
                *approximate = true;
            }
            facts.extend(new);
        }
        for b in self.bounded {
            // Reads at places the solver chooses must see the bytes the precondition fixes.
            let mut roots = formulas.to_vec();
            roots.extend(&facts);
            let moving = ground_terms(a, &roots)
                .into_iter()
                .any(|t| matches!(&*a.node(t), Node::Read(x, off, _) if *x == b.arr && a.as_const(*off).is_none()));
            if moving {
                let known = a.known_bytes(b.arr);
                a.set_known(b.arr, BTreeMap::new());
                for (at, v) in &known {
                    facts.push(a.eq(a.read(b.arr, a.word(*at), 1), a.num(u64::from(*v), 8)));
                }
                a.set_known(b.arr, known);
            }
        }
        let mut roots = formulas.to_vec();
        roots.extend(&facts);
        let ground = ground_terms(a, &roots);
        self.sums_grow(&ground, &mut facts);
        self.map_sums(&ground, &mut facts, approximate);
        roots.extend(&facts);
        let ground = ground_terms(a, &roots);
        self.hashes(&ground, &mut facts, approximate);
        facts.retain(|f| a.as_bool(*f) != Some(true));
        facts.sort();
        facts.dedup();
        facts
    }

    fn zero_beyond(&self, b: &Bounded, arr: T, off: T, n: u32) -> T {
        let a = self.arena;
        if let Some(o) = a.as_offset(off)
            && o + u64::from(n) <= b.least
        {
            return a.bool(true);
        }
        let mut all = vec![];
        for i in 0..n {
            let at = a.add_n(off, u64::from(i));
            all.push(a.or(&[a.ult(at, b.size), a.eq(a.read(arr, at, 1), a.num(0, 8))]));
        }
        a.or(&[a.ule(a.add_n(off, u64::from(n)), b.size), a.and(&all)])
    }

    /// Sums of things that are not negative only grow with the upper end.
    fn sums_grow(&self, ground: &[T], facts: &mut Vec<T>) {
        let a = self.arena;
        // Upper end, the sum itself, level; by body and lower end.
        type Ends = Vec<(T, T, u32)>;
        let mut by: BTreeMap<(T, T), Ends> = BTreeMap::new();
        for t in ground {
            if let Node::Sum(l, body, lo, hi) = &*a.node(*t) {
                by.entry((*body, *lo)).or_default().push((*hi, *t, *l));
            }
        }
        for ((body, lo), v) in by {
            for (h1, s1, l) in v.iter().take(16) {
                for (h2, s2, _) in v.iter().take(16) {
                    if s1 == s2 {
                        continue;
                    }
                    facts.push(a.implies(a.ule(*h1, *h2), a.ule(*s1, *s2)));
                    let next = a.zext(a.instantiate(body, &[(*l, *h1)]), a.width(*s1));
                    facts.push(a.implies(
                        a.and(&[a.ule(lo, *h1), a.ult(*h1, *h2)]),
                        a.and(&[a.ule(a.add(*s1, next), *s2), a.ule(next, a.sub(*s2, *s1))]),
                    ));
                }
            }
        }
    }

    /// The values under some different keys of a mapping together are at most the sum over all its keys.
    fn map_sums(&self, ground: &[T], facts: &mut Vec<T>, approximate: &mut bool) {
        let a = self.arena;
        for t in ground {
            let Node::MapSum(st, base, key, val, off) = &*a.node(*t) else { continue };
            *approximate = true;
            let root = |mut s: T| {
                while let Node::Store(x, ..) = &*a.node(s) {
                    s = *x;
                }
                s
            };
            let mut slots = BTreeSet::new();
            for g in ground {
                if let Node::Select(s, i) | Node::Store(s, i, _) = &*a.node(*g)
                    && root(*s) == *st
                    && a.as_bool(a.member(*i, *base, *key)) != Some(false)
                {
                    slots.insert(*i);
                }
            }
            let slots: Vec<T> = slots.into_iter().take(10).collect();
            let w = a.width(*t);
            let mut total = a.num(0, w);
            for (n, s) in slots.iter().enumerate() {
                let mut when = vec![a.member(*s, *base, *key)];
                when.extend(slots[..n].iter().map(|x| a.ne(*x, *s)));
                let v = a.zext(a.extract(off + val - 1, *off, a.select(*st, *s)), w);
                total = a.add(total, a.ite(a.and(&when), v, a.num(0, w)));
                // Said for each number of keys, so that no sum on the way can wrap around.
                facts.push(a.ule(total, *t));
            }
        }
    }

    /// The assumptions about keccak256, for the hashes that occur.
    fn hashes(&self, ground: &[T], facts: &mut Vec<T>, approximate: &mut bool) {
        let a = self.arena;
        let mut open: Vec<T> = vec![];
        let mut known: BTreeMap<BigUint, Vec<u8>> = BTreeMap::new();
        let mut offsets = false;
        let gap = pow2(HASH_GAP_BITS);
        for t in ground {
            match &*a.node(*t) {
                Node::Keccak(_) => open.push(*t),
                Node::Lin(v, c, 256) => {
                    offsets |= v.iter().any(|(x, _)| matches!(&*a.node(*x), Node::Keccak(_)));
                    if c.bits() > 200 {
                        for k in 0..2u8 {
                            // The hash itself, or a hash with something added that was folded into it.
                            if let Some((h, i)) = self.near(c, &gap, k == 0) {
                                offsets = true;
                                known.insert(h, i);
                            }
                        }
                    }
                }
                Node::Const(c, 256) if c.bits() > 200 => {
                    if let Some((h, i)) = self.near(c, &gap, false) {
                        offsets |= h != *c;
                        known.insert(h, i);
                    }
                }
                _ => {}
            }
        }
        if open.len() > MAX_HASHES {
            *approximate = true;
            open.truncate(MAX_HASHES);
        }
        let parts = |t: T| match &*a.node(t) {
            Node::Keccak(p) => p.clone(),
            _ => vec![],
        };
        let far = |x: T, y: T| {
            let g = a.big(gap.clone(), 256);
            a.and(&[a.ule(g, a.sub(x, y)), a.ule(g, a.sub(y, x))])
        };
        let same = |p: &[T], q: &[T]| {
            let alike = p.len() == q.len() && p.iter().zip(q).all(|(x, y)| a.sort(*x) == a.sort(*y));
            if alike { a.and(&p.iter().zip(q).map(|(x, y)| a.eq(*x, *y)).collect::<Vec<_>>()) } else { a.bool(false) }
        };
        for (n, h) in open.iter().enumerate() {
            let g = a.big(gap.clone(), 256);
            facts.push(a.ule(g, *h));
            facts.push(a.ule(*h, a.big(pow2(256) - &gap - 1u8, 256)));
            let p = parts(*h);
            for k in &open[..n] {
                let s = same(&p, &parts(*k));
                facts.push(a.or(&[s, a.ne(*h, *k)]));
                if offsets {
                    facts.push(a.or(&[s, far(*h, *k)]));
                }
            }
            for (v, input) in &known {
                let c = a.big(v.clone(), 256);
                let q: Vec<T> =
                    input.chunks(32).map(|b| a.big(BigUint::from_bytes_be(b), 8 * b.len() as u32)).collect();
                let s = same(&p, &q);
                facts.push(a.eq(s, a.eq(*h, c)));
                if offsets {
                    facts.push(a.or(&[s, far(*h, c)]));
                }
            }
        }
        // Whether a slot nobody can place belongs to a mapping follows from what it is equal to.
        for t in ground {
            let Node::Member(s, base, key) = &*a.node(*t) else { continue };
            *approximate = true;
            facts.push(a.implies(a.fits(*s, HASH_GAP_BITS), a.not(*t)));
            for h in &open {
                facts.push(a.implies(a.eq(*s, *h), a.eq(*t, a.member(*h, *base, *key))));
            }
            for v in known.keys() {
                let c = a.big(v.clone(), 256);
                facts.push(a.implies(a.eq(*s, c), a.eq(*t, a.member(c, *base, *key))));
            }
        }
    }

    /// The nearest hash we have computed that is at most `gap` below the number (or above it).
    fn near(&self, c: &BigUint, gap: &BigUint, above: bool) -> Option<(BigUint, Vec<u8>)> {
        self.arena.hash_near(c, gap, above)
    }

    /// What is true of products and quotients of unknown numbers, enough for the usual checks against overflow.
    fn products(&self, roots: &[T]) -> Vec<T> {
        let a = self.arena;
        let mut facts = vec![];
        let mut roots = roots.to_vec();
        let mut done = BTreeSet::new();
        for _ in 0..2 {
            let ground = ground_terms(a, &roots);
            let before = facts.len();
            for t in &ground {
                if !done.insert(*t) {
                    continue;
                }
                let node = a.node(*t);
                match &*node {
                    Node::Prod(x, y) => {
                        let w = a.width(*t);
                        let (zx, zy) = (a.num(0, a.width(*x)), a.num(0, a.width(*y)));
                        let none = a.or(&[a.eq(*x, zx), a.eq(*y, zy)]);
                        facts.push(a.eq(none, a.eq(*t, a.num(0, w))));
                        facts.push(a.or(&[none, a.and(&[a.ule(a.zext(*x, w), *t), a.ule(a.zext(*y, w), *t)])]));
                        facts.push(a.implies(a.eq(*x, a.num(1, a.width(*x))), a.eq(*t, a.zext(*y, w))));
                        facts.push(a.implies(a.eq(*y, a.num(1, a.width(*y))), a.eq(*t, a.zext(*x, w))));
                    }
                    Node::Bin(op @ (Bin::UDiv | Bin::URem), x, y) if a.as_const(*y).is_none() => {
                        let w = a.width(*x);
                        let (q, r) = (a.bin(Bin::UDiv, *x, *y), a.bin(Bin::URem, *x, *y));
                        let some = a.ne(*y, a.num(0, w));
                        if *op == Bin::UDiv {
                            facts.push(a.implies(some, a.ule(q, *x)));
                            // Dividing a product by one factor gives the other, exactly if nothing was cut off.
                            let (p, cut) = match &*a.node(*x) {
                                Node::Extract(_, 0, p) => (*p, true),
                                Node::Concat(v) if v.len() == 2 && a.as_u64(v[0]) == Some(0) => (v[1], false),
                                _ => (*x, false),
                            };
                            if let Node::Prod(u, v) = &*a.node(p) {
                                for (one, other) in [(*u, *v), (*v, *u)] {
                                    if a.resize(one, w) != *y || a.width(one) > w || a.width(other) > w {
                                        continue;
                                    }
                                    let whole = if cut { a.fits(p, w) } else { a.bool(true) };
                                    facts.push(a.implies(some, a.eq(whole, a.eq(q, a.zext(other, w)))));
                                }
                            }
                        }
                        let (whole, back) = (a.zext(*x, 2 * w), a.prod(q, *y));
                        // The second says that the sum in the third does not wrap around.
                        facts.push(a.implies(
                            some,
                            a.and(&[a.ult(r, *y), a.ule(back, whole), a.eq(whole, a.add(back, a.zext(r, 2 * w)))]),
                        ));
                        // It follows from these, but to see it takes the solver seconds.
                        let up = |t: T| a.zext(t, 2 * w + 1);
                        facts.push(a.implies(some, a.ult(up(*x), a.add(up(back), up(*y)))));
                    }
                    _ => {}
                }
            }
            if facts.len() == before {
                break;
            }
            roots.extend(&facts[before..]);
        }
        let ground = ground_terms(a, &roots);
        let prods: Vec<(T, T, T)> = ground
            .iter()
            .filter_map(|t| match &*a.node(*t) {
                Node::Prod(x, y) => Some((*t, *x, *y)),
                _ => None,
            })
            .take(14)
            .collect();
        for (p, px, py) in &prods {
            for (q, qx, qy) in &prods {
                if p == q {
                    continue;
                }
                for (x, y) in [(px, py), (py, px)] {
                    for (u, v) in [(qx, qy), (qy, qx)] {
                        if x != u {
                            continue;
                        }
                        let (wy, wv) = (a.width(*y), a.width(*v));
                        let (n, w) = (wy.max(wv), a.width(*p).max(a.width(*q)));
                        let (yy, vv) = (a.zext(*y, n), a.zext(*v, n));
                        let (pp, qq) = (a.zext(*p, w), a.zext(*q, w));
                        facts.push(a.implies(a.ule(yy, vv), a.ule(pp, qq)));
                        // Where one factor is larger, the product is by at least the other. A bit wider, so that
                        // the sum cannot wrap around.
                        let up = |t: T| a.zext(t, w + 1);
                        facts.push(a.implies(a.ult(vv, yy), a.ule(a.add(up(*q), up(*x)), up(*p))));
                        // x * (v + d) = x * v + d * x, if v + d did not wrap.
                        if let Some(d) = a.as_u64(a.sub(yy, vv))
                            && d < 1 << 16
                        {
                            let more = a.prod(*x, a.num(d, n));
                            let w = w.max(a.width(more));
                            facts.push(a.implies(
                                a.ule(a.num(d, n), yy),
                                a.eq(a.zext(*p, w), a.add(a.zext(*q, w), a.zext(more, w))),
                            ));
                        }
                    }
                }
            }
        }
        facts.retain(|f| a.as_bool(*f) != Some(true));
        facts.sort();
        facts.dedup();
        facts
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::Val;
    use crate::rng::Rng;

    /// What `settle` makes of a question holds for the same values. For small variables all of them can be tried.
    #[test]
    fn fewer_words_say_the_same() {
        let (mut r, mut shorter) = (Rng::new(5), 0);
        for round in 0..600 {
            let a = Arena::new();
            let vars = ["x", "y", "z"].map(|n| a.var(n, Sort::Bv(2)));
            let flag = a.var("p", Sort::Bool);
            let mut numbers = [&vars[..], &[a.num(1, 2), a.num(2, 2)]].concat();
            let mut truths = vec![flag];
            for _ in 0..14 {
                let (x, y) = (*r.pick(&numbers), *r.pick(&numbers));
                let (p, q) = (*r.pick(&truths), *r.pick(&truths));
                match r.below(9) {
                    0 | 1 => numbers.push(a.ite(p, x, y)),
                    2 => numbers.push(a.add(x, y)),
                    3 => truths.push(a.ult(x, y)),
                    4 => truths.push(a.slt(x, y)),
                    5 => truths.push(a.eq(x, y)),
                    6 => truths.push(a.and(&[a.not(p), q])),
                    7 => truths.push(a.or(&[p, a.not(q)])),
                    _ => truths.push(a.eq(p, q)),
                }
            }
            let some = |r: &mut Rng| if r.below(2) == 0 { *r.pick(&truths) } else { a.not(*r.pick(&truths)) };
            let all: Vec<T> = (0..2 + r.below(4)).map(|_| some(&mut r)).collect();
            let less = settle(&a, &all);
            shorter += u32::from(a.reachable(&less).len() < a.reachable(&all).len());
            for n in 0..128u32 {
                let mut m = Model::default();
                for (i, v) in vars.iter().enumerate() {
                    m.vars.insert(*v, Val::Bv((n >> (2 * i) & 3).into()));
                }
                m.vars.insert(flag, Val::Bool(n >> 6 == 1));
                let mut e = Eval::new(&a, &[], &m);
                let mut holds = |v: &[T]| v.iter().all(|t| e.truth(*t).unwrap());
                assert_eq!(holds(&all), holds(&less), "round {round}, values {n:#b}");
            }
        }
        assert!(shorter > 100, "{shorter}");
    }
}
