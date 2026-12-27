//! Terms over bit vectors of any width, byte arrays and storage, each kept once and simplified as it is built.
//!
//! Every simplification is an identity for all values, with one exception that is part of what a proof
//! assumes: two storage slots that are hashes of different things, or a hash and a small number, are different
//! (see `slots_differ`).

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use num_bigint::BigUint;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct T(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Sort {
    Bool,
    Bv(u32),
    /// From a 256-bit index to a byte.
    Bytes,
    /// From a 256-bit index to a 256-bit word.
    Words,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Bin {
    UDiv,
    URem,
    SDiv,
    SRem,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
}

/// Functions the solver knows nothing about but the facts we add.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Fun {
    Balance,
    ExtCodeSize,
    ExtCodeHash,
    BlockHash,
    BlobHash,
    Exp,
    /// A recursive function of the specification, by number.
    Def(u32),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Node {
    Bool(bool),
    Const(BigUint, u32),
    Var(u32, Sort),
    /// The variable of the quantifier or sum at this level of nesting, and its width.
    Bound(u32, u32),
    Not(T),
    And(Vec<T>),
    Or(Vec<T>),
    Eq(T, T),
    Ult(T, T),
    Slt(T, T),
    Ite(T, T, T),
    Bin(Bin, T, T),
    /// The sum of terms with factors, and a constant, modulo two to the width.
    Lin(Vec<(T, BigUint)>, BigUint, u32),
    /// The full product: its width is the sum of the widths.
    Prod(T, T),
    /// The first is the most significant.
    Concat(Vec<T>),
    Extract(u32, u32, T),
    SExt(T, u32),
    /// `n` bytes of an array from an offset on, the first being the most significant.
    Read(T, T, u32),
    Zeros,
    Data(Rc<Vec<u8>>),
    /// Memory after a value of whole bytes was written at an offset.
    MemStore(T, T, T),
    /// Memory after `len` bytes were copied: memory, target, source, offset in the source, length.
    MemCopy(T, T, T, T, T),
    /// The first array inside of the given ranges, the second elsewhere.
    MemMix(T, T, Vec<(u64, u64)>),
    Select(T, T),
    Store(T, T, T),
    /// Hash of the parts put together; the first part comes first.
    Keccak(Vec<T>),
    App(Fun, Vec<T>, u32),
    /// Whether a slot belongs to the mapping with this base slot, whose keys have so many bits.
    Member(T, T, u32),
    /// The sum over all keys of a mapping: storage, base slot, bits of a key, bits and offset of a value.
    MapSum(T, T, u32, u32, u32),
    /// The sum of a body, in which `Bound(level)` runs from `lo` to below `hi`.
    Sum(u32, T, T, T),
    /// Level, width of the variable, body.
    Forall(u32, u32, T),
}

struct Info {
    node: Rc<Node>,
    sort: Sort,
    depth: u32,
    /// The levels of bound variables that occur free, plus one; zero if there is none.
    bound: u32,
}

/// Beyond these a program is refused rather than followed further.
const MAX_NODES: usize = 3_000_000;
pub const MAX_DEPTH: u32 = 3000;
pub const MAX_WIDTH: u32 = 40_000;

pub struct Arena {
    info: RefCell<Vec<Info>>,
    map: RefCell<HashMap<Rc<Node>, T>>,
    names: RefCell<Vec<String>>,
    /// Hashes of known bytes that were computed: output to input.
    hashes: RefCell<BTreeMap<BigUint, Vec<u8>>>,
    /// Bytes of an array of which the precondition says what they are.
    known: RefCell<HashMap<T, BTreeMap<u64, u8>>>,
    /// Slots taken to be different while a case is looked at in which they are.
    apart: RefCell<std::collections::HashSet<(T, T)>>,
    /// Whether something was simplified because hashes are taken to be different, and so without the solver.
    trusts_hashes: Cell<bool>,
    exhausted: Cell<bool>,
}

impl Default for Arena {
    fn default() -> Self {
        Self::new()
    }
}

pub fn mask(w: u32) -> BigUint {
    (BigUint::from(1u8) << w) - 1u8
}

pub fn pow2(n: u32) -> BigUint {
    BigUint::from(1u8) << n
}

pub fn low64(v: &BigUint) -> Option<u64> {
    (v.bits() <= 64).then(|| v.iter_u64_digits().next().unwrap_or(0))
}

/// Value of a two's complement number, as sign and magnitude.
fn signed(v: &BigUint, w: u32) -> (bool, BigUint) {
    if w > 0 && v.bit(u64::from(w) - 1) { (true, pow2(w) - v) } else { (false, v.clone()) }
}

fn from_signed(neg: bool, m: BigUint, w: u32) -> BigUint {
    let m = m & mask(w);
    if neg && m.bits() > 0 { pow2(w) - m } else { m }
}

/// What the operation yields. Division by zero as in SMT-LIB: all ones, the remainder is the dividend.
pub fn bin(op: Bin, a: &BigUint, b: &BigUint, w: u32) -> BigUint {
    let zero = BigUint::default();
    match op {
        Bin::UDiv => {
            if *b == zero {
                mask(w)
            } else {
                a / b
            }
        }
        Bin::URem => {
            if *b == zero {
                a.clone()
            } else {
                a % b
            }
        }
        Bin::SDiv => {
            let ((sa, ma), (sb, mb)) = (signed(a, w), signed(b, w));
            if mb == zero {
                return if sa { BigUint::from(1u8) } else { mask(w) };
            }
            from_signed(sa != sb, ma / mb, w)
        }
        Bin::SRem => {
            let ((sa, ma), (_, mb)) = (signed(a, w), signed(b, w));
            if mb == zero {
                return a.clone();
            }
            from_signed(sa, ma % mb, w)
        }
        Bin::And => a & b,
        Bin::Or => a | b,
        Bin::Xor => a ^ b,
        Bin::Shl => match low64(b) {
            Some(n) if n < u64::from(w) => (a << n) & mask(w),
            _ => zero,
        },
        Bin::Lshr => match low64(b) {
            Some(n) if n < u64::from(w) => a >> n,
            _ => zero,
        },
        Bin::Ashr => {
            let neg = a.bit(u64::from(w) - 1);
            match low64(b) {
                Some(n) if n < u64::from(w) => {
                    let r = a >> n;
                    if neg { r | (mask(w) ^ mask(w - n as u32)) } else { r }
                }
                _ if neg => mask(w),
                _ => zero,
            }
        }
    }
}

pub fn slt(a: &BigUint, b: &BigUint, w: u32) -> bool {
    let top = pow2(w - 1);
    (a ^ &top) < (b ^ &top)
}

pub fn keccak(bytes: &[u8]) -> BigUint {
    BigUint::from_bytes_be(revm_primitives::keccak256(bytes).as_slice())
}

pub fn to_bytes(v: &BigUint, n: usize) -> Vec<u8> {
    let b = v.to_bytes_be();
    let mut out = vec![0; n];
    let k = b.len().min(n);
    out[n - k..].copy_from_slice(&b[b.len() - k..]);
    out
}

impl Arena {
    pub fn new() -> Self {
        Arena {
            info: RefCell::default(),
            map: RefCell::default(),
            names: RefCell::default(),
            hashes: RefCell::default(),
            known: RefCell::default(),
            apart: RefCell::default(),
            trusts_hashes: Cell::new(false),
            exhausted: Cell::new(false),
        }
    }

    /// Whether the program has made terms beyond what is followed. What was built since is still correct.
    pub fn exhausted(&self) -> bool {
        self.exhausted.get()
    }

    /// Whether a term is as simple as it is only by what is assumed about keccak256. What is proved with it rests on
    /// that, although no question to the solver has a hash in it.
    pub fn trusts_hashes(&self) -> bool {
        self.trusts_hashes.get()
    }

    pub fn len(&self) -> usize {
        self.info.borrow().len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn node(&self, t: T) -> Rc<Node> {
        self.info.borrow()[t.0 as usize].node.clone()
    }

    pub fn sort(&self, t: T) -> Sort {
        self.info.borrow()[t.0 as usize].sort
    }

    pub fn width(&self, t: T) -> u32 {
        match self.sort(t) {
            Sort::Bv(w) => w,
            s => unreachable!("a term of sort {s:?} has no width"),
        }
    }

    /// Whether no variable of a quantifier or sum occurs free.
    pub fn ground(&self, t: T) -> bool {
        self.info.borrow()[t.0 as usize].bound == 0
    }

    pub fn var_name(&self, id: u32) -> String {
        self.names.borrow()[id as usize].clone()
    }

    pub fn hash_input(&self, v: &BigUint) -> Option<Vec<u8>> {
        self.hashes.borrow().get(v).cloned()
    }

    /// The nearest computed hash at most `gap` below the number, or above it: output and input.
    pub fn hash_near(&self, c: &BigUint, gap: &BigUint, above: bool) -> Option<(BigUint, Vec<u8>)> {
        let all = self.hashes.borrow();
        let hit = if above {
            all.range(c.clone()..=(c + gap)).next()
        } else {
            let from = if c > gap { c - gap } else { BigUint::default() };
            all.range(from..=c.clone()).next_back()
        };
        hit.map(|(h, i)| (h.clone(), i.clone()))
    }

    pub fn known_bytes(&self, arr: T) -> BTreeMap<u64, u8> {
        self.known.borrow().get(&arr).cloned().unwrap_or_default()
    }

    /// From now on reads of `arr` at these places give these bytes. The caller sees to it that this is assumed.
    pub fn set_known(&self, arr: T, bytes: BTreeMap<u64, u8>) {
        self.known.borrow_mut().insert(arr, bytes);
    }

    fn mk(&self, node: Node) -> T {
        if let Some(t) = self.map.borrow().get(&node) {
            return *t;
        }
        let kids = children(&node);
        let (mut depth, mut bound) = (0, 0);
        {
            let info = self.info.borrow();
            for k in &kids {
                depth = depth.max(info[k.0 as usize].depth);
                bound = bound.max(info[k.0 as usize].bound);
            }
        }
        match &node {
            Node::Bound(l, _) => bound = bound.max(l + 1),
            // Levels nest from the outside, so what stays free below a binder has a smaller level.
            Node::Forall(l, _, b) => bound = self.free_below(*b, *l),
            Node::Sum(l, b, lo, hi) => {
                let i = self.info.borrow();
                let outer = i[lo.0 as usize].bound.max(i[hi.0 as usize].bound);
                drop(i);
                bound = outer.max(self.free_below(*b, *l));
            }
            _ => {}
        }
        let sort = self.sort_of(&node);
        let node = Rc::new(node);
        let mut info = self.info.borrow_mut();
        let t = T(info.len() as u32);
        info.push(Info { node: node.clone(), sort, depth: depth + 1, bound });
        if info.len() > MAX_NODES || depth > MAX_DEPTH {
            self.exhausted.set(true);
        }
        self.map.borrow_mut().insert(node, t);
        t
    }

    fn free_below(&self, body: T, level: u32) -> u32 {
        if self.info.borrow()[body.0 as usize].bound <= level {
            return self.info.borrow()[body.0 as usize].bound;
        }
        let (mut seen, mut todo, mut best) = (std::collections::HashSet::new(), vec![body], 0);
        while let Some(t) = todo.pop() {
            if !seen.insert(t) || self.info.borrow()[t.0 as usize].bound == 0 {
                continue;
            }
            match &*self.node(t) {
                Node::Bound(l, _) if *l < level => best = best.max(l + 1),
                n => todo.extend(children(n)),
            }
        }
        best
    }

    fn sort_of(&self, n: &Node) -> Sort {
        match n {
            Node::Bool(_)
            | Node::Not(_)
            | Node::And(_)
            | Node::Or(_)
            | Node::Eq(..)
            | Node::Ult(..)
            | Node::Slt(..)
            | Node::Member(..)
            | Node::Forall(..) => Sort::Bool,
            Node::Const(_, w) | Node::Bound(_, w) | Node::Lin(_, _, w) | Node::SExt(_, w) | Node::App(_, _, w) => {
                Sort::Bv(*w)
            }
            Node::Var(_, s) => *s,
            Node::Ite(_, a, _) => self.sort(*a),
            Node::Bin(_, a, _) => self.sort(*a),
            Node::Prod(a, b) => Sort::Bv(self.width(*a) + self.width(*b)),
            Node::Concat(p) => Sort::Bv(p.iter().map(|t| self.width(*t)).sum()),
            Node::Extract(h, l, _) => Sort::Bv(h - l + 1),
            Node::Read(_, _, n) => Sort::Bv(8 * n),
            Node::Zeros | Node::Data(_) | Node::MemStore(..) | Node::MemCopy(..) | Node::MemMix(..) => Sort::Bytes,
            Node::Select(..) | Node::Keccak(_) => Sort::Bv(256),
            Node::Store(..) => Sort::Words,
            Node::MapSum(_, _, k, v, _) => Sort::Bv(k + v),
            Node::Sum(_, b, _, _) => Sort::Bv(self.width(*b) + 256),
        }
    }

    // Leaves.

    pub fn bool(&self, b: bool) -> T {
        self.mk(Node::Bool(b))
    }

    pub fn big(&self, v: BigUint, w: u32) -> T {
        self.mk(Node::Const(v & mask(w), w))
    }

    pub fn num(&self, v: u64, w: u32) -> T {
        self.big(BigUint::from(v), w)
    }

    /// A word of the machine.
    pub fn word(&self, v: u64) -> T {
        self.num(v, 256)
    }

    /// A new variable, different from all others even if the name is the same.
    pub fn var(&self, name: &str, sort: Sort) -> T {
        let id = {
            let mut names = self.names.borrow_mut();
            names.push(name.to_string());
            names.len() as u32 - 1
        };
        self.mk(Node::Var(id, sort))
    }

    pub fn bound(&self, level: u32, w: u32) -> T {
        self.mk(Node::Bound(level, w))
    }

    pub fn zeros(&self) -> T {
        self.mk(Node::Zeros)
    }

    pub fn data(&self, d: Vec<u8>) -> T {
        self.mk(Node::Data(Rc::new(d)))
    }

    pub fn as_const(&self, t: T) -> Option<BigUint> {
        match &*self.node(t) {
            Node::Const(v, _) => Some(v.clone()),
            _ => None,
        }
    }

    pub fn as_u64(&self, t: T) -> Option<u64> {
        self.as_const(t).and_then(|v| low64(&v))
    }

    /// The number if it is so small that lengths can be added to it without care.
    pub fn as_offset(&self, t: T) -> Option<u64> {
        self.as_u64(t).filter(|v| *v < 1 << 62)
    }

    pub fn as_bool(&self, t: T) -> Option<bool> {
        match &*self.node(t) {
            Node::Bool(b) => Some(*b),
            _ => None,
        }
    }

    fn is_const(&self, t: T) -> bool {
        matches!(&*self.node(t), Node::Const(..))
    }

    /// No value of the term needs more bits than this.
    pub fn bits(&self, t: T) -> u32 {
        self.bits_to(t, 12)
    }

    fn bits_to(&self, t: T, fuel: u32) -> u32 {
        let w = self.width(t);
        if fuel == 0 {
            return w;
        }
        match &*self.node(t) {
            Node::Const(v, _) => v.bits() as u32,
            Node::Concat(p) => {
                let mut rest = w;
                for x in p {
                    rest -= self.width(*x);
                    let b = self.bits_to(*x, fuel - 1);
                    if b > 0 {
                        return rest + b;
                    }
                }
                0
            }
            Node::Ite(_, a, b) => self.bits_to(*a, fuel - 1).max(self.bits_to(*b, fuel - 1)),
            Node::Extract(_, l, x) => self.bits_to(*x, fuel - 1).saturating_sub(*l).min(w),
            Node::Prod(a, b) => self.bits_to(*a, fuel - 1) + self.bits_to(*b, fuel - 1),
            Node::Bin(Bin::And, a, b) => self.bits_to(*a, fuel - 1).min(self.bits_to(*b, fuel - 1)),
            Node::Bin(Bin::Or | Bin::Xor, a, b) => self.bits_to(*a, fuel - 1).max(self.bits_to(*b, fuel - 1)),
            Node::Bin(Bin::Lshr, a, _) => self.bits_to(*a, fuel - 1),
            Node::Bin(Bin::UDiv, a, b) if self.as_const(*b).is_some_and(|v| v.bits() > 0) => self.bits_to(*a, fuel - 1),
            Node::Bin(Bin::URem, a, _) => self.bits_to(*a, fuel - 1),
            Node::Lin(ts, c, w) => {
                let mut max = c.clone();
                for (x, k) in ts {
                    max += mask(self.bits_to(*x, fuel - 1)) * k;
                }
                (max.bits() as u32).min(*w)
            }
            _ => w,
        }
    }

    // Truth values.

    pub fn not(&self, a: T) -> T {
        match &*self.node(a) {
            Node::Bool(b) => self.bool(!b),
            Node::Not(x) => *x,
            _ => self.mk(Node::Not(a)),
        }
    }

    pub fn and(&self, ts: &[T]) -> T {
        self.junction(ts, true)
    }

    pub fn or(&self, ts: &[T]) -> T {
        self.junction(ts, false)
    }

    fn junction(&self, ts: &[T], is_and: bool) -> T {
        let mut out = std::collections::BTreeSet::new();
        for t in ts {
            match (&*self.node(*t), is_and) {
                (Node::Bool(b), _) if *b == is_and => {}
                (Node::Bool(_), _) => return *t,
                (Node::And(x), true) | (Node::Or(x), false) => out.extend(x.iter().copied()),
                _ => {
                    out.insert(*t);
                }
            }
        }
        if out.iter().any(|t| matches!(&*self.node(*t), Node::Not(x) if out.contains(x))) {
            return self.bool(!is_and);
        }
        let v: Vec<T> = out.into_iter().collect();
        match v.len() {
            0 => self.bool(is_and),
            1 => v[0],
            _ if is_and => self.mk(Node::And(v)),
            _ => self.mk(Node::Or(v)),
        }
    }

    pub fn implies(&self, a: T, b: T) -> T {
        self.or(&[self.not(a), b])
    }

    pub fn iff(&self, a: T, b: T) -> T {
        self.eq(a, b)
    }

    pub fn eq(&self, a: T, b: T) -> T {
        if a == b {
            return self.bool(true);
        }
        let (a, b) = if a < b { (a, b) } else { (b, a) };
        match self.sort(a) {
            Sort::Bool => match (self.as_bool(a), self.as_bool(b)) {
                (Some(x), _) => return if x { b } else { self.not(b) },
                (_, Some(y)) => return if y { a } else { self.not(a) },
                _ => {
                    if self.not(a) == b {
                        return self.bool(false);
                    }
                }
            },
            Sort::Bv(w) => {
                if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
                    return self.bool(x == y);
                }
                // A choice between constants compared with a constant is a question about the condition.
                for (x, y) in [(a, b), (b, a)] {
                    if let (Node::Ite(c, p, q), true) = (&*self.node(x), self.is_const(y)) {
                        let (p, q) = (self.eq(*p, y), self.eq(*q, y));
                        if let (Some(p), Some(q)) = (self.as_bool(p), self.as_bool(q)) {
                            return match (p, q) {
                                (true, true) => self.bool(true),
                                (true, false) => *c,
                                (false, true) => self.not(*c),
                                (false, false) => self.bool(false),
                            };
                        }
                    }
                    if let (Node::Lin(ts, c, _), Some(k)) = (&*self.node(x), self.as_const(y))
                        && c.bits() > 0
                    {
                        let left = self.lin(ts.clone(), BigUint::default(), w);
                        return self.eq(left, self.big(k + pow2(w) - c, w));
                    }
                    if let (Node::Concat(p), true) = (&*self.node(x), self.is_const(y)) {
                        let (mut at, mut all) = (w, vec![]);
                        for t in p {
                            let n = self.width(*t);
                            all.push(self.eq(*t, self.extract(at - 1, at - n, y)));
                            at -= n;
                        }
                        return self.and(&all);
                    }
                }
                if let (Node::Lin(..), _) | (_, Node::Lin(..)) = (&*self.node(a), &*self.node(b))
                    && let Some(d) = self.as_const(self.sub(a, b))
                {
                    return self.bool(d.bits() == 0);
                }
                if let (Node::Concat(p), Node::Concat(q)) = (&*self.node(a), &*self.node(b))
                    && p.len() == q.len()
                    && p.iter().zip(q).all(|(x, y)| self.width(*x) == self.width(*y))
                {
                    return self.and(&p.iter().zip(q).map(|(x, y)| self.eq(*x, *y)).collect::<Vec<_>>());
                }
            }
            _ => {}
        }
        self.mk(Node::Eq(a, b))
    }

    pub fn ne(&self, a: T, b: T) -> T {
        self.not(self.eq(a, b))
    }

    pub fn ult(&self, a: T, b: T) -> T {
        if a == b {
            return self.bool(false);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.bool(x < y);
        }
        if let Some(y) = self.as_const(b) {
            if y.bits() == 0 {
                return self.bool(false);
            }
            if y.bits() == 1 {
                return self.eq(a, self.num(0, self.width(a)));
            }
            if mask(self.bits(a)) < y {
                return self.bool(true);
            }
        }
        if let Some(x) = self.as_const(a) {
            if mask(self.bits(b)) <= x {
                return self.bool(false);
            }
            if x.bits() == 0 {
                return self.ne(b, a);
            }
        }
        // The same bits above do not matter.
        let n = self.bits(a).max(self.bits(b)).max(1);
        if n < self.width(a) {
            return self.ult(self.extract(n - 1, 0, a), self.extract(n - 1, 0, b));
        }
        self.mk(Node::Ult(a, b))
    }

    pub fn ule(&self, a: T, b: T) -> T {
        self.not(self.ult(b, a))
    }

    pub fn slt(&self, a: T, b: T) -> T {
        let w = self.width(a);
        if a == b {
            return self.bool(false);
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return self.bool(slt(&x, &y, w));
        }
        if self.bits(a) < w && self.bits(b) < w {
            return self.ult(a, b);
        }
        self.mk(Node::Slt(a, b))
    }

    pub fn ite(&self, c: T, a: T, b: T) -> T {
        if a == b {
            return a;
        }
        match &*self.node(c) {
            Node::Bool(x) => return if *x { a } else { b },
            Node::Not(x) => return self.ite(*x, b, a),
            _ => {}
        }
        if self.sort(a) == Sort::Bool {
            return self.and(&[self.implies(c, a), self.or(&[c, b])]);
        }
        self.mk(Node::Ite(c, a, b))
    }

    /// One or zero, as the machine has it.
    pub fn flag(&self, c: T) -> T {
        self.ite(c, self.word(1), self.word(0))
    }

    /// `c` if the term is `flag(c)`.
    fn as_flag(&self, t: T) -> Option<T> {
        match &*self.node(t) {
            Node::Ite(c, a, b) => match (self.as_u64(*a), self.as_u64(*b)) {
                (Some(1), Some(0)) => Some(*c),
                (Some(0), Some(1)) => Some(self.not(*c)),
                _ => None,
            },
            _ => None,
        }
    }

    // Arithmetic.

    fn lin(&self, terms: Vec<(T, BigUint)>, c: BigUint, w: u32) -> T {
        let m = mask(w);
        let mut all: BTreeMap<T, BigUint> = BTreeMap::new();
        for (t, k) in terms {
            *all.entry(t).or_default() += k;
        }
        let v: Vec<(T, BigUint)> = all.into_iter().map(|(t, k)| (t, k & &m)).filter(|(_, k)| k.bits() > 0).collect();
        let c = c & m;
        if v.is_empty() {
            return self.big(c, w);
        }
        if c.bits() == 0 && v.len() == 1 {
            let (t, k) = &v[0];
            if k.bits() == 1 {
                return *t;
            }
            // Large powers of two move fields about in a word, small ones count things.
            if k.count_ones() == 1 && k.bits() > 9 {
                let n = k.bits() as u32 - 1;
                return self.concat(&[self.extract(w - 1 - n, 0, *t), self.num(0, n)]);
            }
        }
        self.mk(Node::Lin(v, c, w))
    }

    /// The term as a sum: terms with factors, and a constant.
    pub fn as_lin(&self, t: T) -> (Vec<(T, BigUint)>, BigUint) {
        match &*self.node(t) {
            Node::Lin(v, c, _) => (v.clone(), c.clone()),
            Node::Const(c, _) => (vec![], c.clone()),
            _ => (vec![(t, BigUint::from(1u8))], BigUint::default()),
        }
    }

    pub fn add(&self, a: T, b: T) -> T {
        let ((mut x, c), (y, d)) = (self.as_lin(a), self.as_lin(b));
        x.extend(y);
        self.lin(x, c + d, self.width(a))
    }

    pub fn add_n(&self, a: T, n: u64) -> T {
        self.add(a, self.num(n, self.width(a)))
    }

    /// `a * k` for a constant.
    pub fn scale(&self, a: T, k: &BigUint) -> T {
        let (v, c) = self.as_lin(a);
        self.lin(v.into_iter().map(|(t, f)| (t, f * k)).collect(), c * k, self.width(a))
    }

    pub fn sub(&self, a: T, b: T) -> T {
        let w = self.width(a);
        self.add(a, self.scale(b, &mask(w)))
    }

    /// The full product, as wide as both together.
    pub fn prod(&self, a: T, b: T) -> T {
        let w = self.width(a) + self.width(b);
        for (x, y) in [(a, b), (b, a)] {
            if let Some(k) = self.as_const(x) {
                return self.scale(self.zext(y, w), &k);
            }
        }
        let strip = |t: T| {
            let n = self.bits(t).max(1);
            if n < self.width(t) { self.extract(n - 1, 0, t) } else { t }
        };
        let (x, y) = (strip(a), strip(b));
        let (x, y) = if x < y { (x, y) } else { (y, x) };
        let p = self.mk(Node::Prod(x, y));
        self.zext(p, w)
    }

    pub fn mul(&self, a: T, b: T) -> T {
        let w = self.width(a);
        self.extract(w - 1, 0, self.prod(a, b))
    }

    pub fn bin(&self, op: Bin, a: T, b: T) -> T {
        let w = self.width(a);
        let (x, y) = (self.as_const(a), self.as_const(b));
        if let (Some(x), Some(y)) = (&x, &y) {
            return self.big(bin(op, x, y, w), w);
        }
        match op {
            Bin::And | Bin::Or | Bin::Xor => return self.bitwise(op, a, b),
            Bin::Shl | Bin::Lshr | Bin::Ashr => {
                if let Some(n) = &y {
                    let n = low64(n).filter(|n| *n < u64::from(w)).unwrap_or(u64::from(w)) as u32;
                    return match op {
                        _ if n == 0 => a,
                        Bin::Ashr if n == w => self.sext(self.extract(w - 1, w - 1, a), w),
                        Bin::Ashr => self.sext(self.extract(w - 1, n, a), w),
                        _ if n == w => self.num(0, w),
                        Bin::Shl => self.scale(a, &pow2(n)),
                        _ => self.zext(self.extract(w - 1, n, a), w),
                    };
                }
            }
            Bin::UDiv => {
                if let Some(k) = &y
                    && k.count_ones() == 1
                {
                    return self.bin(Bin::Lshr, a, self.num(k.bits() - 1, w));
                }
            }
            Bin::URem => {
                if let Some(k) = &y
                    && k.count_ones() == 1
                {
                    let n = k.bits() as u32 - 1;
                    return if n == 0 { self.num(0, w) } else { self.zext(self.extract(n - 1, 0, a), w) };
                }
            }
            _ => {}
        }
        self.mk(Node::Bin(op, a, b))
    }

    pub fn bvnot(&self, a: T) -> T {
        // -a - 1
        let w = self.width(a);
        self.bin(Bin::Xor, a, self.big(mask(w), w))
    }

    fn bitwise(&self, op: Bin, a: T, b: T) -> T {
        let w = self.width(a);
        if a == b {
            return if op == Bin::Xor { self.num(0, w) } else { a };
        }
        if w == 256
            && let (Some(x), Some(y)) = (self.as_flag(a), self.as_flag(b))
        {
            return self.flag(match op {
                Bin::And => self.and(&[x, y]),
                Bin::Or => self.or(&[x, y]),
                _ => self.not(self.eq(x, y)),
            });
        }
        if let Some(r) = self.bitwise_const(op, a, b) {
            return r;
        }
        // Where masks and fields meet, each piece is mostly one side or nothing.
        let mut cuts = std::collections::BTreeSet::from([0, w]);
        for t in [a, b] {
            match &*self.node(t) {
                Node::Const(v, _) => {
                    let mut last = v.bit(0);
                    for i in 1..w {
                        let now = v.bit(u64::from(i));
                        if now != last {
                            cuts.insert(i);
                            last = now;
                        }
                    }
                }
                Node::Concat(p) => {
                    let mut at = w;
                    for x in p {
                        at -= self.width(*x);
                        cuts.insert(at);
                        if let Node::Const(v, n) = &*self.node(*x) {
                            for i in 1..*n {
                                if v.bit(u64::from(i)) != v.bit(u64::from(i) - 1) {
                                    cuts.insert(at + i);
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if cuts.len() > 2 && cuts.len() <= 34 {
            let c: Vec<u32> = cuts.into_iter().rev().collect();
            let parts: Vec<T> = c
                .windows(2)
                .map(|r| {
                    let (x, y) = (self.extract(r[0] - 1, r[1], a), self.extract(r[0] - 1, r[1], b));
                    self.bitwise_piece(op, x, y)
                })
                .collect();
            return self.concat(&parts);
        }
        self.bitwise_piece(op, a, b)
    }

    fn bitwise_const(&self, op: Bin, a: T, b: T) -> Option<T> {
        let w = self.width(a);
        for (x, y) in [(a, b), (b, a)] {
            let Some(k) = self.as_const(x) else { continue };
            let (none, all) = (k.bits() == 0, k == mask(w));
            return match op {
                Bin::And if none => Some(x),
                Bin::And if all => Some(y),
                Bin::Or if none => Some(y),
                Bin::Or if all => Some(x),
                Bin::Xor if none => Some(y),
                // Not of not.
                Bin::Xor if all => match &*self.node(y) {
                    Node::Bin(Bin::Xor, p, q) if *p == x => Some(*q),
                    Node::Bin(Bin::Xor, p, q) if *q == x => Some(*p),
                    _ => None,
                },
                _ => None,
            };
        }
        None
    }

    fn bitwise_piece(&self, op: Bin, a: T, b: T) -> T {
        if a == b {
            return if op == Bin::Xor { self.num(0, self.width(a)) } else { a };
        }
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            let w = self.width(a);
            return self.big(bin(op, &x, &y, w), w);
        }
        self.bitwise_const(op, a, b).unwrap_or_else(|| {
            let (a, b) = if a < b { (a, b) } else { (b, a) };
            self.mk(Node::Bin(op, a, b))
        })
    }

    pub fn zext(&self, a: T, w: u32) -> T {
        let n = self.width(a);
        if n == w { a } else { self.concat(&[self.num(0, w - n), a]) }
    }

    pub fn sext(&self, a: T, w: u32) -> T {
        let n = self.width(a);
        if n == w {
            return a;
        }
        if let Some(v) = self.as_const(a) {
            let v = if v.bit(u64::from(n) - 1) { v | (mask(w) ^ mask(n)) } else { v };
            return self.big(v, w);
        }
        if self.bits(a) < n {
            return self.zext(a, w);
        }
        if let Node::SExt(x, _) = &*self.node(a) {
            return self.sext(*x, w);
        }
        self.mk(Node::SExt(a, w))
    }

    /// Keeps the low bits, or puts zeros above.
    pub fn resize(&self, a: T, w: u32) -> T {
        if self.width(a) > w { self.extract(w - 1, 0, a) } else { self.zext(a, w) }
    }

    pub fn concat(&self, parts: &[T]) -> T {
        let mut out: Vec<T> = vec![];
        let mut todo: Vec<T> = parts.iter().rev().copied().collect();
        while let Some(t) = todo.pop() {
            if let Node::Concat(p) = &*self.node(t) {
                todo.extend(p.iter().rev());
                continue;
            }
            if let Some(last) = out.last().copied()
                && let Some(both) = self.join(last, t)
            {
                out.pop();
                todo.push(both);
                continue;
            }
            out.push(t);
        }
        if out.len() == 1 {
            return out[0];
        }
        // A choice between constants among constants stays one choice.
        let choices: Vec<usize> = (0..out.len()).filter(|i| !self.is_const(out[*i])).collect();
        if let [i] = choices[..]
            && let Node::Ite(c, a, b) = &*self.node(out[i])
            && self.is_const(*a)
            && self.is_const(*b)
        {
            let with = |x: T| {
                let mut v = out.clone();
                v[i] = x;
                self.concat(&v)
            };
            return self.ite(*c, with(*a), with(*b));
        }
        self.mk(Node::Concat(out))
    }

    fn join(&self, a: T, b: T) -> Option<T> {
        match (&*self.node(a), &*self.node(b)) {
            (Node::Const(x, n), Node::Const(y, m)) => Some(self.big((x << *m) | y, n + m)),
            (Node::Extract(h, l, x), Node::Extract(h2, l2, y)) if x == y && *l == h2 + 1 => {
                Some(self.extract(*h, *l2, *x))
            }
            (Node::Read(x, o, n), Node::Read(y, p, m))
                if x == y && n + m <= MAX_WIDTH / 8 && self.add_n(*o, u64::from(*n)) == *p =>
            {
                Some(self.mk(Node::Read(*x, *o, n + m)))
            }
            _ => None,
        }
    }

    pub fn extract(&self, hi: u32, lo: u32, a: T) -> T {
        let (w, n) = (self.width(a), hi - lo + 1);
        if n == w {
            return a;
        }
        match &*self.node(a) {
            Node::Const(v, _) => return self.big(v >> lo, n),
            Node::Extract(_, l, x) => return self.extract(hi + l, lo + l, *x),
            Node::Concat(p) => {
                let (mut at, mut out) = (w, vec![]);
                for t in p {
                    let (top, bottom) = (at - 1, at - self.width(*t));
                    at = bottom;
                    if bottom > hi || top < lo {
                        continue;
                    }
                    out.push(self.extract(hi.min(top) - bottom, lo.max(bottom) - bottom, *t));
                }
                return self.concat(&out);
            }
            Node::Read(x, o, len) if lo.is_multiple_of(8) && (hi + 1).is_multiple_of(8) => {
                return self.mk(Node::Read(*x, self.add_n(*o, u64::from(len - hi.div_ceil(8))), n / 8));
            }
            Node::Ite(c, x, y) if self.is_const(*x) || self.is_const(*y) => {
                return self.ite(*c, self.extract(hi, lo, *x), self.extract(hi, lo, *y));
            }
            Node::Bin(op @ (Bin::And | Bin::Or | Bin::Xor), x, y) => {
                return self.bitwise(*op, self.extract(hi, lo, *x), self.extract(hi, lo, *y));
            }
            Node::SExt(x, _) if hi < self.width(*x) => return self.extract(hi, lo, *x),
            // The low bits of a sum are the sum of the low bits.
            Node::Lin(ts, c, _) if lo == 0 && ts.len() <= 8 => {
                let v = ts.iter().map(|(t, k)| (self.extract(hi, 0, *t), k & mask(n))).collect();
                return self.lin(v, c.clone(), n);
            }
            _ => {}
        }
        if lo >= self.bits(a) {
            return self.num(0, n);
        }
        self.mk(Node::Extract(hi, lo, a))
    }

    /// The byte `i` of a value, counted from the most significant one.
    fn byte_of(&self, v: T, i: u32) -> T {
        let w = self.width(v);
        self.extract(w - 1 - 8 * i, w - 8 - 8 * i, v)
    }

    // Byte arrays.

    pub fn mem_store(&self, mem: T, off: T, v: T) -> T {
        if let Node::MemStore(m, o, old) = &*self.node(mem)
            && *o == off
            && self.width(*old) <= self.width(v)
        {
            return self.mem_store(*m, off, v);
        }
        self.mk(Node::MemStore(mem, off, v))
    }

    pub fn mem_copy(&self, mem: T, dst: T, src: T, off: T, len: T) -> T {
        self.mk(Node::MemCopy(mem, dst, src, off, len))
    }

    pub fn mem_mix(&self, fresh: T, prev: T, ranges: Vec<(u64, u64)>) -> T {
        if ranges.is_empty() { prev } else { self.mk(Node::MemMix(fresh, prev, ranges)) }
    }

    /// `n` bytes from `off` on. They must not go on at 0 after the last number there is: whoever comes here has made
    /// sure that the offset is not so large, or that the value does not matter if it is.
    pub fn read(&self, arr: T, off: T, n: u32) -> T {
        let mut arr = arr;
        let at = self.as_offset(off);
        loop {
            match &*self.node(arr) {
                Node::Zeros => return self.num(0, 8 * n),
                Node::Data(d) => {
                    if let Some(at) = self.as_u64(off) {
                        let b: Vec<u8> = (0..u64::from(n))
                            .map(|i| at.checked_add(i).and_then(|k| d.get(k as usize)).copied().unwrap_or(0))
                            .collect();
                        return self.big(BigUint::from_bytes_be(&b), 8 * n);
                    }
                }
                Node::MemStore(m, o, v) => {
                    let len = self.width(*v) / 8;
                    if let Some((neg, d)) = self.distance(off, *o) {
                        // The read begins `d` bytes after the start of what was written, or before it.
                        if (!neg && d >= u64::from(len)) || (neg && d >= u64::from(n)) {
                            arr = *m;
                            continue;
                        }
                        let (from, to) = if neg { (0, n - d as u32) } else { (d as u32, d as u32 + n) };
                        let to = to.min(len);
                        let w = self.width(*v);
                        let mut parts = vec![];
                        if neg {
                            parts.push(self.read(*m, off, d as u32));
                        }
                        parts.push(self.extract(w - 1 - 8 * from, w - 8 * to, *v));
                        let done = if neg { d as u32 } else { 0 } + (to - from);
                        if done < n {
                            parts.push(self.read(*m, self.add_n(off, u64::from(done)), n - done));
                        }
                        return self.concat(&parts);
                    }
                    if n > 1 {
                        let below = self.read(*m, off, n);
                        let whole = if len == n { *v } else { self.bytewise(arr, off, n) };
                        let same = self.eq(off, *o);
                        let apart = self.or(&[
                            self.ule(self.add_n(off, u64::from(n)), *o),
                            self.ule(self.add_n(*o, u64::from(len)), off),
                        ]);
                        let mixed = self.bytewise(arr, off, n);
                        return self.ite(same, whole, self.ite(apart, below, mixed));
                    }
                    let d = self.sub(off, *o);
                    let inside = self.ult(d, self.word(u64::from(len)));
                    let w = self.width(*v);
                    let sh = self.scale(self.resize(d, w.max(16)), &BigUint::from(8u8));
                    let sh = self.resize(sh, w);
                    // Counted from the most significant byte: shift the wanted one to the top.
                    let b = if len == 1 { *v } else { self.byte_of(self.bin(Bin::Shl, *v, sh), 0) };
                    return self.ite(inside, b, self.read(*m, off, 1));
                }
                Node::MemCopy(m, dst, src, so, l) => {
                    if n > 1 {
                        let end = self.add(*dst, *l);
                        let inside = self.and(&[self.ule(*dst, off), self.ule(self.add_n(off, u64::from(n)), end)]);
                        let apart = self.or(&[self.ule(self.add_n(off, u64::from(n)), *dst), self.ule(end, off)]);
                        let from = self.add(*so, self.sub(off, *dst));
                        if self.as_bool(apart) == Some(true) {
                            arr = *m;
                            continue;
                        }
                        let copied = self.read(*src, from, n);
                        if self.as_bool(inside) == Some(true) {
                            return copied;
                        }
                        let mixed = self.bytewise(arr, off, n);
                        return self.ite(inside, copied, self.ite(apart, self.read(*m, off, n), mixed));
                    }
                    let d = self.sub(off, *dst);
                    let inside = self.and(&[self.ule(*dst, off), self.ult(d, *l)]);
                    let copied = self.read(*src, self.add(*so, d), 1);
                    return self.ite(inside, copied, self.read(*m, off, 1));
                }
                Node::MemMix(fresh, prev, ranges) => {
                    if let Some(at) = at {
                        let end = at + u64::from(n);
                        if ranges.iter().any(|(a, b)| *a <= at && end <= *b) {
                            arr = *fresh;
                            continue;
                        }
                        if ranges.iter().all(|(a, b)| end <= *a || *b <= at) {
                            arr = *prev;
                            continue;
                        }
                    }
                    if n > 1 {
                        return self.bytewise(arr, off, n);
                    }
                    let inside: Vec<T> = ranges
                        .iter()
                        .map(|(a, b)| self.and(&[self.ule(self.word(*a), off), self.ult(off, self.word(*b))]))
                        .collect();
                    return self.ite(self.or(&inside), self.read(*fresh, off, 1), self.read(*prev, off, 1));
                }
                _ => {}
            }
            break;
        }
        if let (Some(at), Some(known)) = (at, self.known.borrow().get(&arr).cloned()) {
            let end = at + u64::from(n);
            if known.range(at..end).next().is_some() {
                let (mut parts, mut k) = (vec![], at);
                while k < end {
                    if let Some(b) = known.get(&k) {
                        parts.push(self.num(u64::from(*b), 8));
                        k += 1;
                    } else {
                        let to = known.range(k..end).next().map_or(end, |x| *x.0);
                        parts.push(self.mk(Node::Read(arr, self.word(k), (to - k) as u32)));
                        k = to;
                    }
                }
                return self.concat(&parts);
            }
        }
        self.mk(Node::Read(arr, off, n))
    }

    fn bytewise(&self, arr: T, off: T, n: u32) -> T {
        self.concat(&(0..n).map(|i| self.read(arr, self.add_n(off, u64::from(i)), 1)).collect::<Vec<_>>())
    }

    /// `a - b` where that is a number of moderate size: whether it is negative, and how much.
    fn distance(&self, a: T, b: T) -> Option<(bool, u64)> {
        let d = self.as_const(self.sub(a, b))?;
        if d.bits() <= 62 { Some((false, low64(&d)?)) } else { low64(&(pow2(256) - d)).map(|d| (true, d)) }
    }

    // Storage.

    /// Whether two slots are different for certain, given that hashes of different things differ and are not
    /// small numbers.
    fn slots_differ(&self, a: T, b: T) -> bool {
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            return x != y;
        }
        if self.as_const(self.sub(a, b)).is_some_and(|d| d.bits() > 0) {
            return true;
        }
        if self.apart.borrow().contains(&(a, b)) {
            return true;
        }
        let differ = match (&*self.node(a), &*self.node(b)) {
            (Node::Keccak(p), Node::Keccak(q)) => {
                let len = |v: &[T]| v.iter().map(|t| self.width(*t)).sum::<u32>();
                len(p) != len(q)
                    || (p.len() == q.len()
                        && p.iter().zip(q).any(|(x, y)| self.as_bool(self.eq(*x, *y)) == Some(false)))
            }
            (Node::Keccak(_), Node::Const(v, _)) | (Node::Const(v, _), Node::Keccak(_)) => v.bits() <= 64,
            _ => false,
        };
        if differ {
            self.trusts_hashes.set(true);
        }
        differ
    }

    /// The slot with this number, which has more bits than a slot, if it is one of the first behind a hash. It is
    /// taken for granted that there are enough of them: `keccak256.far_apart`.
    pub fn behind_hash(&self, number: T) -> Option<T> {
        let (parts, more) = self.as_lin(number);
        let [(t, k)] = &parts[..] else { return None };
        let (hash, more) = (self.resize(*t, 256), low64(&more)?);
        if *k != BigUint::from(1u8) || self.bits(*t) > 256 || !matches!(&*self.node(hash), Node::Keccak(_)) {
            return None;
        }
        self.trusts_hashes.set(true);
        Some(self.add_n(hash, more))
    }

    /// What `f` makes of terms in the case that these pairs of slots are different.
    pub fn while_apart<X>(&self, pairs: &[(T, T)], f: impl FnOnce() -> X) -> X {
        for (x, y) in pairs {
            self.apart.borrow_mut().extend([(*x, *y), (*y, *x)]);
        }
        let r = f();
        self.apart.borrow_mut().clear();
        r
    }

    pub fn select(&self, arr: T, i: T) -> T {
        let mut arr = arr;
        while let Node::Store(a, k, v) = &*self.node(arr) {
            if *k == i {
                return *v;
            }
            if !self.slots_differ(*k, i) {
                break;
            }
            arr = *a;
        }
        self.mk(Node::Select(arr, i))
    }

    pub fn store(&self, arr: T, i: T, v: T) -> T {
        if let Node::Store(a, k, _) = &*self.node(arr)
            && *k == i
        {
            return self.store(*a, i, v);
        }
        self.mk(Node::Store(arr, i, v))
    }

    pub fn keccak(&self, parts: &[T]) -> T {
        // In words, so that the same bytes are the same term however they came together.
        let all = if parts.is_empty() { None } else { Some(self.concat(parts)) };
        let Some(all) = all else {
            return self.known_hash(vec![]);
        };
        let w = self.width(all);
        if let Some(v) = self.as_const(all) {
            return self.known_hash(to_bytes(&v, w as usize / 8));
        }
        let (mut at, mut out) = (w, vec![]);
        while at > 0 {
            let to = at.saturating_sub(256);
            out.push(self.extract(at - 1, to, all));
            at = to;
        }
        self.mk(Node::Keccak(out))
    }

    fn known_hash(&self, bytes: Vec<u8>) -> T {
        let h = keccak(&bytes);
        self.hashes.borrow_mut().insert(h.clone(), bytes);
        self.big(h, 256)
    }

    pub fn app(&self, f: Fun, args: &[T], w: u32) -> T {
        self.mk(Node::App(f, args.to_vec(), w))
    }

    /// Whether the slot is that of a key in the mapping at `base`, of a key with so many bits.
    pub fn member(&self, slot: T, base: T, key: u32) -> T {
        // To say no, or for which key, one has to believe that there is no second input with this hash.
        self.trusts_hashes.set(true);
        if let Node::Keccak(p) = &*self.node(slot) {
            let [k, b] = p[..] else { return self.bool(false) };
            if self.width(b) != 256 {
                return self.bool(false);
            }
            return self.and(&[self.eq(b, base), self.fits(k, key)]);
        }
        if let Some(v) = self.as_const(slot) {
            if v.bits() <= 64 {
                return self.bool(false);
            }
            if let Some(input) = self.hash_input(&v) {
                if input.len() != 64 {
                    return self.bool(false);
                }
                let k = self.big(BigUint::from_bytes_be(&input[..32]), 256);
                let b = self.big(BigUint::from_bytes_be(&input[32..]), 256);
                return self.and(&[self.eq(b, base), self.fits(k, key)]);
            }
        }
        self.mk(Node::Member(slot, base, key))
    }

    /// Whether the value needs no more than `n` bits.
    pub fn fits(&self, t: T, n: u32) -> T {
        let w = self.width(t);
        if n >= w { self.bool(true) } else { self.eq(self.extract(w - 1, n, t), self.num(0, w - n)) }
    }

    pub fn map_sum(&self, st: T, base: T, key: u32, val: u32, off: u32) -> T {
        self.mk(Node::MapSum(st, base, key, val, off))
    }

    pub fn sum(&self, level: u32, body: T, lo: T, hi: T) -> T {
        if lo == hi {
            return self.num(0, self.width(body) + 256);
        }
        self.mk(Node::Sum(level, body, lo, hi))
    }

    pub fn forall(&self, level: u32, w: u32, body: T) -> T {
        if self.as_bool(body).is_some() {
            return body;
        }
        self.mk(Node::Forall(level, w, body))
    }

    /// The same term with other terms in place of some.
    pub fn replace(&self, t: T, with: &mut HashMap<T, T>, levels: &[(u32, T)]) -> T {
        if let Some(r) = with.get(&t) {
            return *r;
        }
        let node = self.node(t);
        // Inside of a binder of the same level its own variable is meant. That does not happen for terms from
        // a specification, where levels grow inwards.
        let mut go = |x: T| self.replace(x, with, levels);
        let r = match &*node {
            Node::Bound(l, w) => levels.iter().find(|(k, x)| k == l && self.width(*x) == *w).map_or(t, |(_, x)| *x),
            Node::Bool(_) | Node::Const(..) | Node::Var(..) | Node::Zeros | Node::Data(_) => t,
            Node::Not(a) => self.not(go(*a)),
            Node::And(v) => {
                let v: Vec<T> = v.iter().map(|x| go(*x)).collect();
                self.and(&v)
            }
            Node::Or(v) => {
                let v: Vec<T> = v.iter().map(|x| go(*x)).collect();
                self.or(&v)
            }
            Node::Eq(a, b) => self.eq(go(*a), go(*b)),
            Node::Ult(a, b) => self.ult(go(*a), go(*b)),
            Node::Slt(a, b) => self.slt(go(*a), go(*b)),
            Node::Ite(c, a, b) => self.ite(go(*c), go(*a), go(*b)),
            Node::Bin(op, a, b) => self.bin(*op, go(*a), go(*b)),
            Node::Lin(v, c, w) => {
                let mut sum = self.big(c.clone(), *w);
                for (x, k) in v {
                    sum = self.add(sum, self.scale(go(*x), k));
                }
                sum
            }
            Node::Prod(a, b) => self.prod(go(*a), go(*b)),
            Node::Concat(v) => {
                let v: Vec<T> = v.iter().map(|x| go(*x)).collect();
                self.concat(&v)
            }
            Node::Extract(h, l, a) => self.extract(*h, *l, go(*a)),
            Node::SExt(a, w) => self.sext(go(*a), *w),
            Node::Read(a, o, n) => self.read(go(*a), go(*o), *n),
            Node::MemStore(m, o, v) => self.mem_store(go(*m), go(*o), go(*v)),
            Node::MemCopy(m, d, s, o, l) => self.mem_copy(go(*m), go(*d), go(*s), go(*o), go(*l)),
            Node::MemMix(f, p, r) => self.mem_mix(go(*f), go(*p), r.clone()),
            Node::Select(a, i) => self.select(go(*a), go(*i)),
            Node::Store(a, i, v) => self.store(go(*a), go(*i), go(*v)),
            Node::Keccak(p) => {
                let p: Vec<T> = p.iter().map(|x| go(*x)).collect();
                self.keccak(&p)
            }
            Node::App(f, a, w) => {
                let a: Vec<T> = a.iter().map(|x| go(*x)).collect();
                self.app(*f, &a, *w)
            }
            Node::Member(s, b, k) => self.member(go(*s), go(*b), *k),
            Node::MapSum(s, b, k, v, o) => self.map_sum(go(*s), go(*b), *k, *v, *o),
            Node::Sum(l, b, lo, hi) => self.sum(*l, go(*b), go(*lo), go(*hi)),
            Node::Forall(l, w, b) => self.forall(*l, *w, go(*b)),
        };
        with.insert(t, r);
        r
    }

    /// Puts terms in place of bound variables.
    pub fn instantiate(&self, body: T, levels: &[(u32, T)]) -> T {
        if self.ground(body) { body } else { self.replace(body, &mut HashMap::new(), levels) }
    }

    /// All terms that occur in the given ones, each once, parts before the whole.
    pub fn reachable(&self, roots: &[T]) -> Vec<T> {
        let mut seen = std::collections::BTreeSet::new();
        let mut todo = roots.to_vec();
        while let Some(t) = todo.pop() {
            if seen.insert(t) {
                todo.extend(children(&self.node(t)));
            }
        }
        // A term is made after its parts, so the order of numbers will do.
        seen.into_iter().collect()
    }
}

pub fn children(n: &Node) -> Vec<T> {
    match n {
        Node::Bool(_) | Node::Const(..) | Node::Var(..) | Node::Bound(..) | Node::Zeros | Node::Data(_) => vec![],
        Node::Not(a) | Node::Extract(_, _, a) | Node::SExt(a, _) | Node::Forall(_, _, a) => vec![*a],
        Node::And(v) | Node::Or(v) | Node::Concat(v) | Node::Keccak(v) | Node::App(_, v, _) => v.clone(),
        Node::Eq(a, b)
        | Node::Ult(a, b)
        | Node::Slt(a, b)
        | Node::Bin(_, a, b)
        | Node::Prod(a, b)
        | Node::Read(a, b, _)
        | Node::Select(a, b)
        | Node::Member(a, b, _)
        | Node::MapSum(a, b, ..)
        | Node::MemMix(a, b, _) => vec![*a, *b],
        Node::Ite(a, b, c) | Node::MemStore(a, b, c) | Node::Store(a, b, c) | Node::Sum(_, a, b, c) => {
            vec![*a, *b, *c]
        }
        Node::Lin(v, _, _) => v.iter().map(|x| x.0).collect(),
        Node::MemCopy(a, b, c, d, e) => vec![*a, *b, *c, *d, *e],
    }
}
