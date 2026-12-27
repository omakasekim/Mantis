//! One expression, one meaning. Here every operator and every name of the specification language gets its value a second
//! time, straight from the text and in the plainest way. Everything that reads an expression has to come to the same:
//! the translation, with numbers that are known and with others, the evaluator for real runs, `spec check`, which puts
//! numbers in later, and the solver with all it is told. Two that differ are enough to prove something false.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::time::{Duration, Instant};

use num_bigint::{BigInt, BigUint, Sign};

use crate::about::put_in;
use crate::block::Part;
use crate::eval::{Eval, Model, Undecided, Val};
use crate::facts::{Facts, settle};
use crate::lang::*;
use crate::rng::Rng;
use crate::run::Input;
use crate::smt::{Answer, Mode, Script, Solver, find, script};
use crate::spec::{Cx, Look, N, State, V, same, selector};
use crate::term::{Arena, Fun, Node, Sort, T, keccak, low64, mask, pow2, to_bytes};
use crate::verify::{with_part, with_stack};

const FILE: &str = "contract C
storage uint256 n at 0
storage uint8 small at 1 offset 3
storage int64 neg at 1 offset 8
storage bool flag at 2
storage address who at 2 offset 1
storage mapping(address => uint256) m at 3
storage mapping(address => mapping(uint256 => uint128)) mm at 4
storage uint256[] list at 5
storage uint256[][] lists at 6
storage bytes32[] hs at 7
transient uint256 tn at 0
define half(uint256 v) = v / 2
define was(address k) = old(m[k])
define kept(mapping(address => uint256) all, address k) = all[k] == old(all[k])
define tri(uint8 v) returns uint256 decreases v = if v == 0 then 0 else wrap(v + tri(wrap(v - 1, 8)))
function f(uint256 x, uint256 y, int256 s, int64 t, address a, address b, bool c, bytes32 h, uint256[] xs, int256[] ys, bytes bs)
  may revert
  modifies everything
  emits anything";

/// The capital letters stand for the arguments: for their names, or for their values as numbers in the text.
const BOTH: &str = "X + Y; X - Y; X * Y; X / Y; X % Y; X & Y; X | Y; X ^ Y; X >> Y; ~X; -X; -S; S + T; S - X; S * T; S * Y; T ** 3; \
    X << 0; X << 1; X << 31; X << 255; X << 256; X << 1000; X >> 0; X >> 1; X >> 255; X >> 256; X >> 257; X ** 0; \
    X ** 1; X ** 2; X ** 3; 2 ** 255 - X; 2 ** 256 - 1 - X; X / 0; X % 0; X % 32; X / 32; 0 / X; (X + Y) / 2; \
    (X * Y) / Y; (X * Y) % 2 ** 256; (X * Y) >> 256; (X + Y) >> X; (X - Y) * (X - Y); min(X, Y); max(X, S); \
    min(S, T); wrap(X + Y); wrap(X - Y); wrap(X * Y, 8); wrap(X, 255); wrap(S, 1); wrap(S); wrap(-X); \
    wrap(S * T, 160); signed(X); signed(S); signed(wrap(X - Y)); int256(wrap(X, 255)); if X < Y then X else S; \
    if C then A else B; X < Y; X <= Y; X > Y; X >= Y; X == Y; X != Y; S < T; S < X; S == X; S >= Y; S != T; -X < S; \
    C == (X < Y); C <==> X < Y; C ==> X == Y; C && X < Y; C || X < Y; !C; uint256(A); uint256(H); address(X); \
    address(H); bytes32(X); bytes32(A); A == B; A == 0; H == bytes32(X); H == 0; calldata.size; calldata.word(X); \
    calldata.byte(X); calldata.word(wrap(calldata.size - X)); memory.word(X); memory.byte(X); entry(memory.word(X)); \
    returndata.size; returndata.word(X); returndata.byte(X); returndata.word(wrap(returndata.size - X)); xs.length; \
    xs[X]; xs[wrap(xs.length - X)]; ys[X]; bs.length; bs.byte(X); sum(xs); n + small + neg; flag; who; m[A]; \
    mm[A][X]; list.length; list[X]; lists[X].length; lists[X][Y]; hs[X]; storage[X]; storage[H]; storage[slot(mm[A][X]) + 1]; \
    transient[X] + tn; old(n) + entry(n); old(m[A]); old(list[X]); entry(list[X]); \
    stack[0] + stack[2] + entry(stack[1]); slot(mm[A][X]); slot(list[X]); slot(lists[X][Y]); hash(X, Y); \
    hash(A, S, C, H); balance(A) + selfbalance; sum(m); sum(mm[A]); old(sum(m)); sum(i in X..wrap(X + 3): i); \
    sum(i in 0..xs.length: xs[i]); sum(i in 1..5: list[i]); forall i in wrap(X, 255)..wrap(X, 255) + 3: i != Y; forall i in 5..Y + 1: i <= Y && i != X; \
    exists int256 i in T..T + 4: i == S; forall uint8 i: i < X; forall i in 0..xs.length: xs[i] <= X; \
    half(X) + tri(wrap(X, 6)); was(A) + was(caller); kept(m, B)";

/// Here the second number has to be known.
const KNOWN: &str =
    "X << Y; X ** Y; wrap(X, Y); wrap(S, Y); Y ** X; caller == self || callvalue < timestamp + chainid * Y";

fn each(all: &'static str) -> impl Iterator<Item = &'static str> {
    all.split(';').map(|t| t.trim())
}

/// All of them, each with whether the arguments are named.
fn all_texts() -> impl Iterator<Item = (&'static str, bool)> {
    each(BOTH).flat_map(|t| [(t, true), (t, false)]).chain(each(KNOWN).map(|t| (t, false)))
}

/// Offsets, lengths, divisors, shifts and exponents at which something could go over an end.
fn edges() -> Vec<BigUint> {
    let mut v: Vec<BigUint> = [0u8, 1, 2, 3, 31, 32, 33].map(BigUint::from).to_vec();
    v.extend([62, 64, 160, 251, 255].into_iter().flat_map(|n| [pow2(n) - 1u8, pow2(n)]));
    v.push(pow2(64) - 16u8);
    v.extend((1..=33u8).map(|k| pow2(256) - k));
    v
}

type Words = BTreeMap<BigUint, BigUint>;

#[derive(Clone, Debug, PartialEq)]
enum Is {
    Num(BigInt),
    Bool(bool),
    Addr(BigUint),
    Word(BigUint),
    Str(String),
    /// In storage: transient or not, slot, offset in bits, type, and the lists it lies in, each with the slot of its
    /// length and which element it is.
    Place(bool, BigUint, u32, Ty, Vec<(BigUint, BigUint)>),
    /// In calldata: how many, where the first begins, of which type.
    List(BigUint, BigUint, Ty),
}

#[derive(Clone, Default, Debug)]
struct Moment {
    storage: Words,
    transient: Words,
    memory: Vec<u8>,
    /// The top comes last.
    stack: Vec<BigUint>,
    returned: Vec<u8>,
}

/// Everything an expression can speak of.
#[derive(Default, Debug)]
struct World {
    input: Input,
    /// What was hashed to find a slot.
    hashed: BTreeMap<BigUint, Vec<u8>>,
    old: Moment,
    entry: Moment,
    now: Moment,
}

/// Two's complement in so many bits.
fn wrapped(v: &BigInt, bits: u32) -> BigUint {
    let all = BigInt::from(pow2(bits));
    (((v % &all) + &all) % all).to_biguint().unwrap()
}

/// So many bytes from an offset on. Offsets are whole numbers, and where nothing is there are zeros.
fn bytes_at(d: &[u8], at: &BigUint, n: usize) -> BigUint {
    let byte = |i: usize| usize::try_from(at + i).ok().and_then(|k| d.get(k)).copied().unwrap_or(0);
    BigUint::from_bytes_be(&(0..n).map(byte).collect::<Vec<_>>())
}

fn typed(v: BigUint, ty: &Ty) -> Is {
    match ty {
        Ty::Int(n) if v.bit(u64::from(*n) - 1) => Is::Num(BigInt::from(v) - BigInt::from(pow2(*n))),
        Ty::Address => Is::Addr(v),
        Ty::Bytes32 => Is::Word(v),
        Ty::Bool => Is::Bool(v.bits() > 0),
        _ => Is::Num(v.into()),
    }
}

/// The hash of these words, and their bytes.
fn hash_of(words: &[&BigUint]) -> (BigUint, Vec<u8>) {
    let bytes: Vec<u8> = words.iter().flat_map(|w| to_bytes(w, 32)).collect();
    (keccak(&bytes), bytes)
}

/// The numbers from one to below another, if they are few.
fn between(lo: BigInt, hi: BigInt) -> Option<Vec<BigInt>> {
    let n = u32::try_from((&hi - &lo).max(BigInt::default())).ok().filter(|n| *n <= 300)?;
    Some((0..n).map(|i| &lo + i).collect())
}

/// Values from the text. `None` where there are more of them to go through than anybody would.
#[derive(Clone)]
struct Plain<'w> {
    file: &'w File,
    w: &'w World,
    at: &'w Moment,
    names: Vec<(String, Is)>,
}

impl<'w> Plain<'w> {
    fn new(file: &'w File, w: &'w World) -> Self {
        let mut p = Plain { file, w, at: &w.now, names: vec![] };
        let Call::Function { params, .. } = &file.blocks[0].call else { panic!("no function") };
        let word = |at: &BigUint| bytes_at(&w.input.calldata, at, 32);
        for (i, x) in params.iter().enumerate() {
            let v = word(&(4 + 32 * i).into());
            let is = match &x.ty {
                Ty::Array(_) | Ty::Bytes => {
                    let of = if let Ty::Array(t) = &x.ty { (**t).clone() } else { Ty::Bytes };
                    Is::List(word(&(&v + 4u8)), v + 36u8, of)
                }
                ty => typed(v & mask(if *ty == Ty::Bool { 256 } else { ty.bits().unwrap() }), ty),
            };
            p.names.push((x.name.clone(), is));
        }
        p
    }

    fn words(&self, transient: bool) -> &'w Words {
        if transient { &self.at.transient } else { &self.at.storage }
    }

    fn get(&self, transient: bool, slot: &BigUint) -> BigUint {
        self.words(transient).get(slot).cloned().unwrap_or_default()
    }

    fn value(&self, e: &Expr) -> Option<Is> {
        Some(match self.raw(e)? {
            Is::Place(transient, slot, offset, ty, within) if ty.bits().is_some() => {
                let there = within.iter().all(|(length, i)| *i < self.get(transient, length));
                let word = if there { self.get(transient, &slot) } else { BigUint::default() };
                typed((word >> offset) & mask(ty.bits()?), &ty)
            }
            v => v,
        })
    }

    fn truth(&self, e: &Expr) -> Option<bool> {
        match self.value(e)? {
            Is::Bool(b) => Some(b),
            v => panic!("{e} is {v:?}"),
        }
    }

    fn num(&self, e: &Expr) -> Option<BigInt> {
        match self.value(e)? {
            Is::Num(n) => Some(n),
            v => panic!("{e} is {v:?}"),
        }
    }

    /// A number that is not negative.
    fn nat(&self, e: &Expr) -> Option<BigUint> {
        Some(self.num(e)?.to_biguint().unwrap_or_else(|| panic!("{e} is negative")))
    }

    /// The word of the machine that stands for the value.
    fn word(&self, e: &Expr) -> Option<BigUint> {
        Some(match self.value(e)? {
            Is::Num(n) => wrapped(&n, 256),
            Is::Bool(b) => u8::from(b).into(),
            Is::Addr(v) | Is::Word(v) => v,
            v => panic!("{e} is {v:?}"),
        })
    }

    /// The same with one more name.
    fn with(&self, name: &str, is: Is) -> Self {
        let mut p = self.clone();
        p.names.push((name.into(), is));
        p
    }

    fn raw(&self, e: &Expr) -> Option<Is> {
        Some(match &e.kind {
            Kind::Num(n) => Is::Num(n.clone().into()),
            Kind::Str(s) => Is::Str(s.clone()),
            Kind::Bool(b) => Is::Bool(*b),
            Kind::Name(n) => self.name(n)?,
            Kind::Not(x) => Is::Bool(!self.truth(x)?),
            Kind::Neg(x) => Is::Num(-self.num(x)?),
            Kind::BitNot(x) => Is::Num((mask(256) - self.nat(x)?).into()),
            Kind::Old(x) => Plain { at: &self.w.old, ..self.clone() }.value(x)?,
            Kind::Entry(x) => Plain { at: &self.w.entry, ..self.clone() }.value(x)?,
            Kind::If(c, x, y) => self.value(if self.truth(c)? { x } else { y })?,
            Kind::Bin(op, x, y) => self.operation(*op, x, y)?,
            Kind::Index(x, i) => self.element(x, i)?,
            Kind::Field(x, f, v) => self.field(x, f, v.first())?,
            Kind::Call(f, v) => self.call(f, v)?,
            Kind::Quant(all, n, ty, range, body) => {
                let bits = ty.bits()?;
                let (mut lo, mut hi) = match ty {
                    Ty::Int(_) => (-BigInt::from(pow2(bits - 1)), BigInt::from(pow2(bits - 1))),
                    _ => (BigInt::default(), pow2(bits).into()),
                };
                if let Some((x, y)) = range {
                    (lo, hi) = (self.num(x)?, self.num(y)?);
                }
                let mut open = false;
                for i in between(lo, hi)? {
                    let value = typed(wrapped(&i, bits), ty);
                    assert!(value == Is::Num(i.clone()) || !matches!(value, Is::Num(_)), "{e}: {i} is no {ty}");
                    match self.with(n, value).truth(body) {
                        Some(r) if r != *all => return Some(Is::Bool(!all)),
                        Some(_) => {}
                        None => open = true,
                    }
                }
                if open {
                    return None;
                }
                Is::Bool(*all)
            }
            Kind::Sum(n, lo, hi, body) => {
                let mut sum = BigInt::default();
                for i in between(self.num(lo)?, self.num(hi)?)? {
                    sum += self.with(n, Is::Num(i)).num(body)?;
                }
                Is::Num(sum)
            }
        })
    }

    fn name(&self, n: &str) -> Option<Is> {
        if let Some((_, v)) = self.names.iter().rev().find(|x| x.0 == n) {
            return Some(v.clone());
        }
        if let Some(s) = self.file.slots.iter().find(|s| s.name == n) {
            return Some(Is::Place(s.transient, self.nat(&s.at)?, 8 * s.offset, s.ty.clone(), vec![]));
        }
        if n == "selfbalance" {
            return Some(Is::Num(self.balance(&self.w.input.env["self"]).into()));
        }
        let v = self.w.input.env[n].clone();
        Some(if matches!(n, "caller" | "origin" | "self" | "coinbase") { Is::Addr(v) } else { Is::Num(v.into()) })
    }

    fn balance(&self, of: &BigUint) -> BigUint {
        self.w.input.balances.get(of).cloned().unwrap_or_default()
    }

    fn operation(&self, op: Op, x: &Expr, y: &Expr) -> Option<Is> {
        let truth = match op {
            Op::Iff => Some(self.truth(x)? == self.truth(y)?),
            Op::Implies => Some(!self.truth(x)? || self.truth(y)?),
            Op::And => Some(self.truth(x)? && self.truth(y)?),
            Op::Or => Some(self.truth(x)? || self.truth(y)?),
            Op::Eq | Op::Ne => {
                let same = match (self.value(x)?, self.value(y)?) {
                    // A number that is written there can stand for an address or a word.
                    (Is::Num(n), Is::Addr(v) | Is::Word(v)) | (Is::Addr(v) | Is::Word(v), Is::Num(n)) => {
                        n == BigInt::from(v)
                    }
                    (p, q) => p == q,
                };
                Some(same == (op == Op::Eq))
            }
            _ => None,
        };
        if let Some(b) = truth {
            return Some(Is::Bool(b));
        }
        let (p, q) = (self.num(x)?, self.num(y)?);
        let zero = BigInt::default();
        let bits = |f: fn(BigUint, BigUint) -> BigUint| Some(BigInt::from(f(self.nat(x)?, self.nat(y)?)));
        Some(Is::Num(match op {
            Op::Lt => return Some(Is::Bool(p < q)),
            Op::Le => return Some(Is::Bool(p <= q)),
            Op::Gt => return Some(Is::Bool(p > q)),
            Op::Ge => return Some(Is::Bool(p >= q)),
            Op::Add => p + q,
            Op::Sub => p - q,
            Op::Mul => p * q,
            Op::Div | Op::Mod if q == zero => zero,
            Op::Div => p / q,
            Op::Mod => p % q,
            Op::BitAnd => bits(|a, b| a & b)?,
            Op::BitOr => bits(|a, b| a | b)?,
            Op::BitXor => bits(|a, b| a ^ b)?,
            Op::Shl => p * BigInt::from(pow2(u32::try_from(q).unwrap())),
            // Nothing here has so many bits.
            Op::Shr => u32::try_from(q).ok().filter(|k| *k < 1 << 16).map_or(zero, |k| p / BigInt::from(pow2(k))),
            _ => p.pow(u32::try_from(q).unwrap()),
        }))
    }

    fn element(&self, x: &Expr, i: &Expr) -> Option<Is> {
        match &x.kind {
            Kind::Name(n) if n == "storage" || n == "transient" => {
                return Some(Is::Place(n == "transient", self.word(i)?, 0, Ty::Uint(256), vec![]));
            }
            Kind::Name(n) if n == "stack" => {
                let k = usize::try_from(self.nat(i)?).unwrap();
                return Some(Is::Num(self.at.stack.iter().rev().nth(k).unwrap().clone().into()));
            }
            _ => {}
        }
        Some(match self.raw(x)? {
            Is::Place(transient, slot, _, Ty::Map(_, v), within) => {
                Is::Place(transient, hash_of(&[&self.word(i)?, &slot]).0, 0, *v, within)
            }
            Is::Place(transient, slot, _, Ty::Array(t), mut within) => {
                let i = self.nat(i)?;
                let at = (hash_of(&[&slot]).0 + &i) & mask(256);
                within.push((slot, i));
                Is::Place(transient, at, 0, *t, within)
            }
            Is::List(length, first, ty) => {
                let i = self.nat(i)?;
                let there = i < length;
                let word = bytes_at(&self.w.input.calldata, &(first + i * 32u8), 32);
                typed(if there { word } else { BigUint::default() }, &ty)
            }
            v => panic!("{x} is {v:?}"),
        })
    }

    fn field(&self, x: &Expr, f: &str, i: Option<&Expr>) -> Option<Is> {
        let some = match &x.kind {
            Kind::Name(n) if n == "calldata" => Some(&self.w.input.calldata),
            Kind::Name(n) if n == "memory" => Some(&self.at.memory),
            Kind::Name(n) if n == "returndata" => Some(&self.at.returned),
            _ => None,
        };
        let v = match (some, f) {
            (Some(d), "size") => d.len().into(),
            (Some(d), _) => bytes_at(d, &self.nat(i?)?, if f == "word" { 32 } else { 1 }),
            _ => match (self.raw(x)?, f) {
                (Is::List(length, ..), "length") => length,
                (Is::List(length, first, _), "byte") => {
                    let i = self.nat(i?)?;
                    if i < length { bytes_at(&self.w.input.calldata, &(first + i), 1) } else { BigUint::default() }
                }
                (Is::Place(transient, slot, _, _, within), "length") => {
                    return Some(Is::Place(transient, slot, 0, Ty::Uint(256), within));
                }
                (v, _) => panic!("{x} is {v:?}"),
            },
        };
        Some(Is::Num(v.into()))
    }

    fn call(&self, f: &str, args: &[Expr]) -> Option<Is> {
        if let Some(d) = self.file.defines.iter().find(|d| d.name == f) {
            let mut p = Plain { names: vec![], ..self.clone() };
            for (x, e) in d.params.iter().zip(args) {
                p.names.push((x.name.clone(), self.value(e)?));
            }
            return p.value(&d.body);
        }
        let num = |v: BigUint| Some(Is::Num(v.into()));
        match (f, args) {
            ("min", [x, y]) => Some(Is::Num(self.num(x)?.min(self.num(y)?))),
            ("max", [x, y]) => Some(Is::Num(self.num(x)?.max(self.num(y)?))),
            ("wrap", [x]) => num(wrapped(&self.num(x)?, 256)),
            ("wrap", [x, n]) => num(wrapped(&self.num(x)?, u32::try_from(self.nat(n)?).unwrap())),
            ("signed" | "int256", [x]) => match self.num(x)? {
                n if n.sign() == Sign::Minus => Some(Is::Num(n)),
                n => Some(typed(wrapped(&n, 256), &Ty::Int(256))),
            },
            ("hash", _) => {
                let words: Option<Vec<BigUint>> = args.iter().map(|e| self.word(e)).collect();
                Some(Is::Word(hash_of(&words?.iter().collect::<Vec<_>>()).0))
            }
            ("slot", [x]) => match self.raw(x)? {
                Is::Place(_, slot, ..) => num(slot),
                v => panic!("{x} is {v:?}"),
            },
            ("balance", [x]) => num(self.balance(&self.word(x)?)),
            ("uint256", [x]) => num(self.word(x)?),
            ("bytes32", [x]) => Some(Is::Word(self.word(x)?)),
            ("address", [x]) => Some(Is::Addr(self.word(x)? & mask(160))),
            ("sum", [x]) => match self.raw(x)? {
                Is::List(length, first, _) => {
                    let all = between(BigInt::default(), length.into())?.into_iter().map(|i| i.to_biguint().unwrap());
                    num(all.map(|i| bytes_at(&self.w.input.calldata, &(&first + i * 32u8), 32)).sum())
                }
                Is::Place(transient, base, _, Ty::Map(k, v), within) => {
                    if within.iter().any(|(length, i)| *i >= self.get(transient, length)) {
                        return num(BigUint::default());
                    }
                    let (key, value) = (k.bits()?, v.bits()?);
                    let ours = |slot: &BigUint| {
                        self.w.hashed.get(slot).is_some_and(|i| {
                            i.len() == 64
                                && BigUint::from_bytes_be(&i[32..]) == base
                                && BigUint::from_bytes_be(&i[..32]).bits() <= u64::from(key)
                        })
                    };
                    let all = self.words(transient).iter().filter(|(slot, _)| ours(slot));
                    num(all.map(|(_, w)| w & mask(value)).sum())
                }
                v => panic!("{x} is {v:?}"),
            },
            _ => panic!("{f} is not known here"),
        }
    }
}

/// The values of the arguments that are not lists.
#[derive(Clone)]
struct Args {
    x: BigUint,
    y: BigUint,
    s: BigInt,
    t: BigInt,
    a: BigUint,
    b: BigUint,
    c: bool,
    h: BigUint,
}

impl Args {
    fn new(r: &mut Rng, few: &[BigUint], x: &BigUint, y: &BigUint) -> Self {
        let signed = |bits: u32, r: &mut Rng| {
            let edge = [BigUint::default(), 1u8.into(), mask(bits), pow2(bits - 1), pow2(bits - 1) - 1u8];
            let v = if r.below(2) == 0 { r.pick(&edge).clone() } else { r.word() & mask(bits) };
            let Is::Num(n) = typed(v, &Ty::Int(bits)) else { panic!("no number") };
            n
        };
        let (s, t) = (signed(256, r), signed(64, r));
        let (a, b, c) = (r.pick(few).clone(), r.pick(few).clone(), r.below(2) == 0);
        // Sometimes the slot of a variable, to be looked up by its number.
        let h = match r.below(3) {
            0 => hash_of(&[&a, &3u8.into()]).0,
            1 => hash_of(&[&5u8.into()]).0 + r.below(4),
            _ => r.word(),
        };
        Args { x: x.clone(), y: y.clone(), s, t, a, b, c, h }
    }

    /// The expression with the names of the arguments, or with their values, in place of the capital letters.
    fn write(&self, text: &str, names: bool) -> String {
        let mut out = String::new();
        for k in text.chars() {
            match k {
                'X' | 'Y' | 'S' | 'T' | 'A' | 'B' | 'C' | 'H' if names => out.push(k.to_ascii_lowercase()),
                'X' => out += &self.x.to_string(),
                'Y' => out += &self.y.to_string(),
                'S' => out += &format!("({})", self.s),
                'T' => out += &format!("({})", self.t),
                'A' => out += &format!("address({})", self.a),
                'B' => out += &format!("address({})", self.b),
                'C' => out += &self.c.to_string(),
                'H' => out += &format!("bytes32({})", self.h),
                k => out.push(k),
            }
        }
        out
    }

    /// A call of the function, with lists that lie anywhere behind the arguments.
    fn calldata(&self, r: &mut Rng) -> Vec<u8> {
        let sig = "f(uint256,uint256,int256,int64,address,address,bool,bytes32,uint256[],int256[],bytes)";
        let mut out = selector(sig).to_be_bytes().to_vec();
        let word = |out: &mut Vec<u8>, v: &BigUint| out.extend(to_bytes(v, 32));
        for v in [&self.x, &self.y, &wrapped(&self.s, 256), &wrapped(&self.t, 256), &self.a, &self.b] {
            word(&mut out, v);
        }
        word(&mut out, &u8::from(self.c).into());
        word(&mut out, &self.h);
        let mut tail: Vec<u8> = vec![];
        for each in [32usize, 32, 1] {
            tail.extend((0..r.below(40)).map(|_| r.below(256) as u8));
            word(&mut out, &(11 * 32 + tail.len()).into());
            let n = r.below(if each == 1 { 40 } else { 5 }) as usize;
            word(&mut tail, &n.into());
            match each {
                1 => tail.extend((0..n).map(|_| r.below(256) as u8)),
                _ => (0..n).for_each(|_| tail.extend(to_bytes(&r.word(), 32))),
            }
        }
        out.extend(tail);
        // Something may follow, and is no element of any list.
        out.extend((0..r.below(70)).map(|_| r.below(256) as u8));
        out
    }
}

/// Makes the moments of a world twice: as they are, and as terms like those of a program that has come there.
struct Twice<'x, 's, 'a> {
    p: &'x Part<'s, 'a>,
    a: &'a Arena,
    m: Model,
    r: &'x mut Rng,
    keys: Vec<BigUint>,
    numbers: Vec<BigUint>,
}

impl Twice<'_, '_, '_> {
    /// The number itself, or a variable that has this value.
    fn term(&mut self, v: &BigUint, w: u32) -> T {
        if self.r.below(3) == 0 { self.a.big(v.clone(), w) } else { self.var(Sort::Bv(w), Val::Bv(v.clone())) }
    }

    fn var(&mut self, sort: Sort, v: Val) -> T {
        let t = self.a.var("v", sort);
        self.m.vars.insert(t, v);
        t
    }

    fn hash(&mut self, parts: &[(T, BigUint)]) -> (T, BigUint) {
        let (h, bytes) = hash_of(&parts.iter().map(|x| &x.1).collect::<Vec<_>>());
        self.m.preimages.insert(h.clone(), bytes);
        (self.a.keccak(&parts.iter().map(|x| x.0).collect::<Vec<_>>()), h)
    }

    /// A slot: a small one, that of a key in one of the mappings, or that of an element of a list.
    fn slot(&mut self) -> (T, BigUint) {
        let a = self.a;
        let known = |n: u64| (a.word(n), BigUint::from(n));
        match self.r.below(5) {
            0 => {
                let v = BigUint::from(self.r.below(8));
                (self.term(&v, 256), v)
            }
            1 => {
                let k = self.r.pick(&self.keys).clone();
                let key = (self.term(&k, 256), k);
                self.hash(&[key, known(3)])
            }
            2 => {
                let first = self.keys[0].clone();
                let base = self.hash(&[(a.big(first.clone(), 256), first), known(4)]);
                let k = self.r.pick(&self.numbers).clone();
                let key = (self.term(&k, 256), k);
                self.hash(&[key, base])
            }
            n => {
                let (of, h) = self.hash(&[known(if n == 3 { 5 } else { 7 })]);
                let i = BigUint::from(self.r.below(6));
                (a.add(of, self.term(&i, 256)), h + i)
            }
        }
    }

    /// Storage after some writes to what it was before.
    fn written(&mut self, (mut t, mut words): (T, Words)) -> (T, Words) {
        for _ in 0..self.r.below(6) {
            let (at, slot) = self.slot();
            let v = if slot.bits() < 4 && self.r.below(2) == 0 { self.r.below(6).into() } else { self.r.word() };
            t = self.a.store(t, at, self.term(&v, 256));
            words.insert(slot, v);
        }
        (t, words)
    }

    /// Storage of which nothing is known but what it is, and storage after some writes.
    fn storage(&mut self, before: (T, Words)) -> (T, Words) {
        let start = if self.r.below(2) == 0 {
            before
        } else {
            let mut words = before.1;
            for _ in 0..4 {
                let (_, slot) = self.slot();
                words.insert(slot, self.r.word());
            }
            (self.var(Sort::Words, Val::Words(Rc::new(words.clone()))), words)
        };
        self.written(start)
    }

    fn bytes(&mut self, n: u64) -> Vec<u8> {
        (0..self.r.below(n)).map(|_| self.r.below(256) as u8).collect()
    }

    /// Memory after some instructions that write to it, and after a loop.
    fn memory(&mut self, calldata: &[u8]) -> (T, Vec<u8>) {
        let a = self.a;
        let mut real = self.bytes(200);
        let mut t = self.var(Sort::Bytes, Val::Bytes(Rc::new(real.clone())));
        if self.r.below(4) == 0 {
            (t, real) = (a.zeros(), vec![]);
        }
        let put = |real: &mut Vec<u8>, at: usize, bytes: &[u8]| {
            real.resize(real.len().max(at + bytes.len()), 0);
            real[at..at + bytes.len()].copy_from_slice(bytes);
        };
        for _ in 0..self.r.below(6) {
            let to = self.r.below(150);
            let at = self.term(&to.into(), 256);
            match self.r.below(4) {
                0 | 1 => {
                    let n = *self.r.pick(&[1u32, 4, 20, 32, 32, 32]);
                    let v = self.r.bits(8 * n);
                    t = a.mem_store(t, at, self.term(&v, 8 * n));
                    put(&mut real, to as usize, &to_bytes(&v, n as usize));
                }
                2 => {
                    // Either from memory itself, or from calldata, where the source may begin anywhere.
                    let len = self.r.below(70);
                    let own = self.r.below(3) == 0;
                    let from: BigUint = if own { self.r.below(150).into() } else { self.r.pick(&self.numbers).clone() };
                    let source = match (own, low64(&from)) {
                        (true, _) => t,
                        (_, Some(_)) => self.p.spec.env.calldata,
                        _ => a.zeros(),
                    };
                    let bytes =
                        to_bytes(&bytes_at(if own { &real } else { calldata }, &from, len as usize), len as usize);
                    let (so, l) = (self.term(&from, 256), self.term(&len.into(), 256));
                    t = a.mem_copy(t, at, source, so, l);
                    put(&mut real, to as usize, &bytes);
                }
                _ => {
                    let end = to + 1 + self.r.below(70);
                    let new = self.bytes(200);
                    let fresh = self.var(Sort::Bytes, Val::Bytes(Rc::new(new.clone())));
                    t = a.mem_mix(fresh, t, vec![(to, end)]);
                    let n = (end - to) as usize;
                    put(&mut real, to as usize, &to_bytes(&bytes_at(&new, &to.into(), n), n));
                }
            }
        }
        (t, real)
    }

    /// Everything of one moment but what was returned.
    fn moment(&mut self, before: (T, Words), calldata: &[u8]) -> (Look, Moment) {
        let (st, storage) = self.storage(before.clone());
        let tr = (self.p.pre.transient, self.m.vars[&self.p.pre.transient].clone());
        let Val::Words(words) = tr.1 else { panic!("no words") };
        let (tt, transient) = self.written((tr.0, (*words).clone()));
        let (mem, memory) = self.memory(calldata);
        let stack: Vec<BigUint> = (0..3).map(|_| self.r.word()).collect();
        let terms = stack.iter().map(|v| self.term(v, 256)).collect();
        let state = State { storage: st, transient: tt };
        let look = Look { state, stack: Some(Rc::new(terms)), memory: Some(mem), ret: None };
        (look, Moment { storage, transient, memory, stack, returned: vec![] })
    }
}

/// A call at random with these two arguments, and what storage is before it.
fn input(r: &mut Rng, args: &Args, few: &[BigUint]) -> Input {
    let mut i = Input { calldata: args.calldata(r), ..Input::default() };
    for n in ["caller", "origin", "self", "coinbase"] {
        i.env.insert(n.into(), r.pick(few).clone());
    }
    for n in [
        "callvalue",
        "gasprice",
        "timestamp",
        "blocknumber",
        "chainid",
        "basefee",
        "prevrandao",
        "gaslimit",
        "blobbasefee",
    ] {
        i.env.insert(n.into(), r.word());
    }
    i.balances = few.iter().map(|a| (a.clone(), r.word())).collect();
    for n in 0..3u8 {
        i.storage.insert(n.into(), r.bits(256));
        i.transient.insert(n.into(), r.word());
    }
    // How long the lists are: some elements, none, or more than there can be.
    let mut lists: Vec<BigUint> = [5u8, 6, 7].map(BigUint::from).to_vec();
    let lists_at = hash_of(&[&6u8.into()]).0;
    lists.extend((0..3u8).map(|k| (&lists_at + k) & mask(256)));
    for (n, at) in lists.iter().enumerate() {
        let long = [args.x.clone(), pow2(64), mask(256)];
        let len = if r.below(4) == 0 { r.pick(&long).clone() } else { r.below(5).into() };
        i.storage.insert(at.clone(), len);
        // Behind the end there is something too, and it is none of the elements.
        if n != 1 {
            let first = hash_of(&[at]).0;
            for k in [0u8.into(), 1u8.into(), 2u8.into(), 4u8.into(), args.x.clone(), args.y.clone()] {
                i.storage.insert((&first + k) & mask(256), r.word());
            }
        }
    }
    i
}

/// One of these worlds, with everything that the function's own names and `cx` know of it.
struct Scene<'x, 's, 'a> {
    p: &'x Part<'s, 'a>,
    cx: Cx<'s, 'a>,
    m: Model,
    w: World,
}

impl<'x, 's, 'a> Scene<'x, 's, 'a> {
    fn new(p: &'x Part<'s, 'a>, r: &mut Rng, args: &Args, few: &[BigUint]) -> Self {
        let mut input = input(r, args, few);
        // Values under some keys, one of which no address has.
        let mut hashed = BTreeMap::new();
        let (three, four, high) = (BigUint::from(3u8), BigUint::from(4u8), pow2(200) + 1u8);
        let inner = hash_of(&[&args.a, &four]);
        hashed.insert(inner.0.clone(), inner.1);
        let keys = few.iter().chain([&high]).map(|k| (k, &three));
        for (k, base) in keys.chain([&args.x, &args.y, &high].map(|k| (k, &inner.0))) {
            let (h, bytes) = hash_of(&[k, base]);
            input.storage.insert(h.clone(), r.word());
            hashed.insert(h, bytes);
        }
        let mut m = p.model(&input);
        m.preimages = hashed;
        let calldata = input.calldata.clone();
        let old = Moment { storage: input.storage.clone(), transient: input.transient.clone(), ..Moment::default() };
        let numbers = vec![args.x.clone(), args.y.clone(), 0u8.into(), 1u8.into(), 40u8.into(), 200u8.into()];
        let keys = [&[args.a.clone()][..], few].concat();
        let mut two = Twice { p, a: p.a, m, r, keys, numbers };
        let before = (p.pre.storage, old.storage.clone());
        let (entry_look, entry) = two.moment(before.clone(), &calldata);
        let start = if two.r.below(2) == 0 { before } else { (entry_look.state.storage, entry.storage.clone()) };
        let (mut look, mut now) = two.moment(start, &calldata);
        let (from, len) = (two.r.below(60), two.r.below(100));
        now.returned = to_bytes(&bytes_at(&now.memory, &from.into(), len as usize), len as usize);
        look.ret = Some((look.memory.unwrap(), two.term(&from.into(), 256), two.term(&len.into(), 256)));
        let m = two.m;
        let w = World { input, hashed: m.preimages.clone(), old, entry, now };
        let mut cx = p.cx.clone();
        (cx.now, cx.entry) = (look, Some(entry_look));
        Scene { p, cx, m, w }
    }
}

/// What the translation has come to, with the values of this world.
fn read(e: &mut Eval, a: &Arena, v: &V) -> Result<Is, Undecided> {
    Ok(match v {
        V::Num(N { t, signed }) => {
            let w = a.width(*t);
            typed(e.bv(*t)?, &if *signed { Ty::Int(w) } else { Ty::Uint(w) })
        }
        V::Bool(t) => Is::Bool(e.truth(*t)?),
        V::Addr(t) => Is::Addr(e.bv(*t)?),
        V::Word(t) => Is::Word(e.bv(*t)?),
        v => panic!("{v:?} is not one value"),
    })
}

/// That the value is this one.
fn says(a: &Arena, v: &V, is: &Is) -> T {
    match (v, is) {
        (V::Num(n), Is::Num(x)) => {
            let w = x.bits() as u32 + 1;
            same(a, *n, N { t: a.big(wrapped(x, w), w), signed: x.sign() == Sign::Minus })
        }
        (V::Bool(t), Is::Bool(b)) => a.iff(*t, a.bool(*b)),
        (V::Addr(t), Is::Addr(x)) | (V::Word(t), Is::Word(x)) => a.eq(*t, a.big(x.clone(), a.width(*t))),
        _ => panic!("{v:?} is {is:?}"),
    }
}

/// How often there was something to compare, and how often not, because the evaluator could not tell or nobody could.
#[derive(Default, Debug)]
struct Count {
    same: u64,
    open: u64,
    refused: u64,
}

/// Reads the expression in every way there is without a solver. Gives what it says and that this is so, if there is one
/// value for it.
fn compare(s: &Scene, text: &str, n: &mut Count) -> Option<T> {
    let a = s.p.a;
    let e =
        Parser::new(text, Pos::default()).and_then(|mut p| p.only_expr()).unwrap_or_else(|d| panic!("{text}: {d:?}"));
    let Ok(v) = s.cx.value(&e) else {
        n.refused += 1;
        return None;
    };
    let plain = Plain::new(s.p.spec.file, &s.w);
    let Some(is) = plain.value(&e) else {
        n.open += 1;
        return None;
    };
    // The name of a statement is all that most people read of it.
    let shown = e.to_string();
    let again = Parser::new(&shown, Pos::default()).and_then(|mut p| p.only_expr());
    let again = again.unwrap_or_else(|d| panic!("{text} is shown as {shown}: {d:?}"));
    assert_eq!(plain.value(&again).as_ref(), Some(&is), "{text} is shown as {shown}");
    let mut m = s.m.clone();
    let terms = match &v {
        V::Num(N { t, .. }) | V::Bool(t) | V::Addr(t) | V::Word(t) => [*t],
        v => panic!("{text} is {v:?}"),
    };
    s.p.note_hashes(&mut m, &terms);
    m.samples = s.p.samples([&s.w.old.storage, &s.w.now.storage], &m);
    match read(&mut Eval::new(a, &s.p.spec.defs, &m), a, &v) {
        Ok(x) => {
            assert_eq!(x, is, "{text}, with {:?}", s.w);
            n.same += 1;
        }
        Err(_) => n.open += 1,
    }
    // As `spec check` does it: with everything put in that is known, no matter how the term was made.
    let put = put_in(s.p, &m, &terms)[0];
    let known = match v {
        V::Num(x) => V::Num(N { t: put, ..x }),
        V::Bool(_) => V::Bool(put),
        V::Addr(_) => V::Addr(put),
        _ => V::Word(put),
    };
    match read(&mut Eval::new(a, &s.p.spec.defs, &m), a, &known) {
        Ok(x) => assert_eq!(x, is, "{text} with its values put in, with {:?}", s.w),
        Err(_) => n.open += 1,
    }
    Some(says(a, &v, &is))
}

fn few_addresses(r: &mut Rng) -> Vec<BigUint> {
    vec![BigUint::default(), r.bits(160), r.bits(160), mask(160)]
}

/// Makes worlds with these pairs of numbers and looks at something in each of them.
fn worlds(seed: u64, pairs: &[(BigUint, BigUint)], look: impl Fn(&Scene, &Args, &mut Rng) + Sync) {
    let file = parse(FILE).unwrap();
    std::thread::scope(|scope| {
        for (k, some) in pairs.chunks(pairs.len().div_ceil(2)).enumerate() {
            let (file, look) = (&file, &look);
            scope.spawn(move || {
                let mut r = Rng::new(seed + k as u64);
                with_stack(|| {
                    for (x, y) in some {
                        let few = few_addresses(&mut r);
                        let args = Args::new(&mut r, &few, x, y);
                        let one = |p: &Part| {
                            let s = Scene::new(p, &mut r, &args, &few);
                            assert_eq!(p.applies(&s.m), Ok(true));
                            look(&s, &args, &mut r);
                            Ok(())
                        };
                        with_part(file, &file.blocks[0], one).unwrap();
                    }
                })
                .unwrap();
            });
        }
    });
}

/// Expressions made at random, one in another. The letters in braces say what stands there: a number that fits into a
/// word, one that is not negative, any number, a truth value, an address, or 32 bytes.
struct Grow<'r> {
    r: &'r mut Rng,
    /// Whether there are memory and a stack here, which `old` has not, and something that was returned.
    run: bool,
    end: bool,
    names: Vec<String>,
}

const LEAVES: [(char, &str); 6] = [
    ('w', "X Y X Y n small tn callvalue timestamp calldata.size xs.length bs.length list.length # # #"),
    ('n', "X Y sum(m) sum(xs) #"),
    ('i', "S T S T neg X -X #"),
    ('b', "C flag true false"),
    ('a', "A B caller self who"),
    ('h', "H H bytes32(X) hash(X,A) hash(S)"),
];

const NODES: [(char, &str); 6] = [
    (
        'w',
        "wrap({i});wrap({i});wrap({i}, 8);wrap({n}, 160);({w} / {w});({w} % {w});({w} & {w});({w} | {w});({w} ^ {w});(~{w});\
         ({w} >> {w});min({w}, {w});max({w}, {w});xs[{w}];list[{w}];lists[{w}][{w}];lists[{w}].length;storage[{w}];\
         transient[{w}];calldata.word({w});calldata.byte({w});bs.byte({w});uint256({a});uint256({h});\
         (if {b} then {w} else {w});slot(list[{w}]);mm[{a}][{w}];m[{a}];balance({a});half({w});storage[{h}]",
    ),
    (
        'n',
        "({w} + {w});({n} + {n});({n} * {n});({n} / {n});({n} % {n});({n} << 3);({n} << 255);({w} ** 2);({n} & {n});\
         ({n} | {n});({n} >> {n});sum(mm[{a}]);{w};(if {b} then {n} else {n})",
    ),
    (
        'i',
        "(-{i});({i} + {i});({i} - {i});({n} - {n});({i} * {i});signed({w});(if {b} then {i} else {i});min({i}, {i});\
         max({i}, {n});ys[{w}];{n}",
    ),
    (
        'b',
        "({i} < {i});({i} <= {i});({i} > {n});({n} >= {i});({i} == {i});({w} != {w});({a} == {a});({h} == {h});\
         ({b} && {b});({b} || {b});({b} ==> {b});({b} <==> {b});({b} == {b});(!{b})",
    ),
    ('a', "address({w});address({h});(if {b} then {a} else {a});{a}"),
    ('h', "bytes32({w});bytes32({a});hash({w}, {a});hash({b}, {h});hs[{w}];(if {b} then {h} else {h})"),
];

impl Grow<'_> {
    fn of(&mut self, kind: char, depth: u32) -> String {
        let of = |all: &[(char, &'static str)]| all.iter().find(|x| x.0 == kind).unwrap().1;
        if depth == 0 {
            if kind == 'w' && !self.names.is_empty() && self.r.below(2) == 0 {
                return self.r.pick(&self.names).clone();
            }
            let leaf = match self.r.below(8) {
                0 if self.run && kind == 'w' => "stack[1]",
                1 if self.end && kind == 'w' => "returndata.size",
                _ => *self.r.pick(&of(&LEAVES).split(' ').collect::<Vec<_>>()),
            };
            return if leaf == "#" { self.r.pick(&edges()).to_string() } else { leaf.into() };
        }
        let few = self.names.len() < 2;
        match (kind, self.r.below(12)) {
            ('n', 0) if few => return format!("sum({})", self.about_some('w', depth, true)),
            ('b', 0) if few => return format!("(forall {})", self.about_some('b', depth, false)),
            ('b', 1) if few => return format!("(exists {})", self.about_some('b', depth, false)),
            ('w', 0) if self.run => return self.fill("memory.word({w})", depth),
            ('w', 1) if self.end => return self.fill("returndata.word({w})", depth),
            // Another moment, in which there is less to look at.
            (k, n @ 2..4) => {
                let (run, end) = (self.run, self.end);
                (self.run, self.end) = (n == 2, false);
                let x = self.of(k, depth - 1);
                (self.run, self.end) = (run, end);
                return format!("{}({x})", if n == 2 { "entry" } else { "old" });
            }
            _ => {}
        }
        let node = *self.r.pick(&of(&NODES).split(';').collect::<Vec<_>>());
        self.fill(node, depth)
    }

    fn fill(&mut self, text: &str, depth: u32) -> String {
        let mut parts = text.split(['{', '}']);
        let mut out = parts.next().unwrap().to_string();
        while let (Some(kind), Some(rest)) = (parts.next(), parts.next()) {
            let less = depth - 1 - self.r.below(u64::from(depth.min(2))) as u32;
            out += &self.of(kind.chars().next().unwrap(), less);
            out += rest;
        }
        out
    }

    /// `k in from..to: body`, where the end of a sum has to fit into a word.
    fn about_some(&mut self, kind: char, depth: u32, fits: bool) -> String {
        let (mut from, n) = (self.of('w', 0), self.r.below(5));
        let mut to = format!("wrap({from} + {n})");
        if !fits {
            from = format!("wrap({from}, 255)");
            to = format!("{from} + {n}");
        }
        let name = format!("k{}", self.names.len());
        self.names.push(name.clone());
        let body = self.of(kind, depth - 1);
        self.names.pop();
        format!("{name} in {from}..{to}: {body}")
    }
}

fn at_random(r: &mut Rng) -> String {
    let (kind, depth) = (*r.pick(&['w', 'n', 'i', 'i', 'b', 'b', 'a', 'h']), 1 + r.below(5) as u32);
    Grow { r, run: true, end: true, names: vec![] }.of(kind, depth)
}

/// Every operator and every name, with numbers at which something goes over an end if it does so anywhere: each of them
/// as an argument, and written into the text.
#[test]
fn at_the_edges() {
    let all = &edges();
    let with = |x: usize, k: usize| (all[x].clone(), all[(x * (k + 1) + k) % all.len()].clone());
    let pairs: Vec<_> = (0..5).flat_map(|k| (0..all.len()).map(move |x| with(x, k))).collect();
    let done = std::sync::Mutex::new((Count::default(), BTreeSet::new()));
    worlds(1, &pairs, |s, args, _| {
        let mut n = Count::default();
        let mut read = BTreeSet::new();
        for (text, names) in all_texts() {
            let same = n.same;
            compare(s, &args.write(text, names), &mut n);
            if n.same > same {
                read.insert((text, names));
            }
        }
        // Once with all the others.
        if args.x == args.y {
            for y in all {
                let args = Args { y: y.clone(), ..args.clone() };
                for text in each(BOTH).chain(each(KNOWN)).filter(|t| t.contains('X') && t.contains('Y')) {
                    compare(s, &args.write(text, false), &mut n);
                }
            }
        }
        let mut done = done.lock().unwrap();
        (done.0.same, done.0.open, done.0.refused) =
            (done.0.same + n.same, done.0.open + n.open, done.0.refused + n.refused);
        done.1.extend(read);
    });
    let (n, read) = done.into_inner().unwrap();
    println!("{n:?}");
    let never: Vec<_> = all_texts().filter(|x| !read.contains(x)).collect();
    assert_eq!(never, [], "never compared");
    assert!(n.same > 100_000 && n.open + n.refused < n.same / 5, "{n:?}");
}

/// The same for expressions in expressions.
#[test]
fn one_in_another() {
    let mut r = Rng::new(2);
    let pairs: Vec<_> = (0..200).map(|_| (r.pick(&edges()).clone(), r.pick(&edges()).clone())).collect();
    let done = std::sync::Mutex::new(Count::default());
    worlds(3, &pairs, |s, args, r| {
        let mut n = Count::default();
        for _ in 0..25 {
            let text = at_random(r);
            for names in [true, false] {
                compare(s, &args.write(&text, names), &mut n);
            }
        }
        let mut done = done.lock().unwrap();
        (done.same, done.open, done.refused) = (done.same + n.same, done.open + n.open, done.refused + n.refused);
    });
    let n = done.into_inner().unwrap();
    println!("{n:?}");
    assert!(n.same > 6000 && n.open + n.refused < n.same / 5, "{n:?}");
}

/// Fixes everything the terms look at to what it is in this world, place by place, and not as the evaluator reads it:
/// what a term means is left to the solver.
fn fixed(s: &Scene, terms: &[T]) -> Vec<T> {
    let a = s.p.a;
    let mut m = s.m.clone();
    s.p.note_hashes(&mut m, terms);
    let mut e = Eval::new(a, &s.p.spec.defs, &m);
    let (mut out, mut places) = (vec![], BTreeSet::new());
    for t in a.reachable(terms).into_iter().filter(|t| a.ground(*t)) {
        let mut known = |t: &T| e.bv(*t).ok().map(|v| a.big(v, a.width(*t)));
        let node = a.node(t);
        let same = match &*node {
            Node::Var(_, Sort::Bv(_)) | Node::Keccak(_) => Some(t),
            Node::App(f, v, w) if *f != Fun::Exp => {
                v.iter().map(&mut known).collect::<Option<Vec<T>>>().map(|v| a.app(*f, &v, *w))
            }
            Node::Sum(l, body, lo, hi) => known(lo).and_then(|lo| known(hi).map(|hi| a.sum(*l, *body, lo, hi))),
            Node::MapSum(st, base, key, val, off) => known(base).map(|b| a.map_sum(*st, b, *key, *val, *off)),
            Node::Member(slot, base, key) => {
                let of = known(slot).and_then(|slot| known(base).map(|base| a.member(slot, base, *key)));
                out.extend(of.and_then(|x| e.truth(t).ok().map(|v| a.iff(x, a.bool(v)))));
                None
            }
            Node::Read(arr, at, n) => {
                if let Ok(at) = e.bv(*at) {
                    places.extend((0..*n).map(|i| (*arr, (&at + i) & mask(256), true)));
                }
                None
            }
            Node::Select(arr, at) => {
                let mut arr = *arr;
                while let Node::Store(below, ..) = &*a.node(arr) {
                    arr = *below;
                }
                places.extend(e.bv(*at).ok().map(|at| (arr, at, false)));
                None
            }
            _ => None,
        };
        if let (Some(x), Ok(v)) = (same, e.bv(t)) {
            out.push(a.eq(x, a.big(v, a.width(t))));
        }
    }
    for (arr, at, byte) in places {
        let i = a.big(at.clone(), 256);
        out.push(match &m.vars[&arr] {
            Val::Bytes(d) if byte => a.eq(a.read(arr, i, 1), a.big(bytes_at(d, &at, 1), 8)),
            Val::Words(w) if !byte => a.eq(a.select(arr, i), a.big(w.get(&at).cloned().unwrap_or_default(), 256)),
            v => panic!("{v:?} at {at}"),
        });
    }
    out
}

/// What the solver is told of all this has the same meaning again: with everything fixed that the expressions look at,
/// no other value is possible than the plain one, and that one is, whatever else is said of the terms. All numbers
/// take many minutes, so a few of them stand for the others unless `MANTIS_EVM_WORLDS` asks for more.
#[test]
fn the_solver_is_told_the_same() {
    let few = std::env::var("MANTIS_EVM_WORLDS").ok().and_then(|n| n.parse().ok()).unwrap_or(4);
    let time = Duration::from_secs(60);
    let solver = Solver { program: find().expect("z3"), time, memory_mb: 1000 };
    let mut r = Rng::new(4);
    let mut pairs: Vec<_> = edges().into_iter().map(|x| (x, r.pick(&edges()).clone())).collect();
    while pairs.len() > few {
        pairs.swap_remove(r.below(pairs.len() as u64) as usize);
    }
    let (done, start) = (std::sync::Mutex::new([0; 4]), Instant::now());
    worlds(5, &pairs, |s, args, r| {
        let (p, a) = (s.p, s.p.a);
        let mut n = Count::default();
        let mut said: Vec<(String, T)> = vec![];
        for text in each(BOTH).map(String::from).chain((0..40).map(|_| at_random(r))) {
            let text = args.write(&text, true);
            said.extend(compare(s, &text, &mut n).filter(|t| a.as_bool(*t).is_none()).map(|t| (text, t)));
        }
        let all: Vec<T> = said.iter().map(|x| x.1).collect();
        let hyps = [p.hyps.clone(), fixed(s, &all)].concat();
        let ask = |some: &[T], goal: T, mode: Mode| -> Answer {
            let ready =
                Facts { arena: a, defs: &p.spec.defs, bounded: &p.bounded }.prepare(&[&hyps[..], some].concat(), goal);
            let mut told = [ready.formulas, ready.facts].concat();
            if mode == Mode::Open {
                told.extend(ready.products);
            }
            let q: Script = script(a, &settle(a, &told), mode, false);
            solver.ask(&q, time).unwrap()
        };
        let mut possible = 0;
        for mode in [Mode::Open, Mode::Exact] {
            match ask(&all, a.bool(false), mode) {
                Answer::Sat(_) => possible += 1,
                Answer::Unknown(_) => {}
                Answer::Unsat => {
                    let bad = said.iter().find(|x| ask(&[x.1], a.bool(false), mode) == Answer::Unsat);
                    panic!("{:?} cannot have the value it has, in {:?}", bad.map(|x| &x.0), s.w);
                }
            }
        }
        // A statement about all values is told only in part, so there more is possible.
        let plain = |t: &T| !a.reachable(&[*t]).iter().any(|x| matches!(&*a.node(*x), Node::Forall(..)));
        let sure: Vec<&(String, T)> = said.iter().filter(|x| plain(&x.1)).collect();
        let (mut todo, mut one) = (sure.chunks(16).collect::<Vec<_>>(), 0);
        while let Some(some) = todo.pop() {
            match ask(&[], a.and(&some.iter().map(|x| x.1).collect::<Vec<_>>()), Mode::Exact) {
                Answer::Unsat => one += some.len(),
                _ if some.len() > 1 => todo.extend(some.chunks(some.len().div_ceil(2))),
                Answer::Unknown(why) => println!("not decided: {} ({why})", some[0].0),
                Answer::Sat(_) => panic!("{} may have another value, in {:?}", some[0].0, s.w),
            }
        }
        let mut done = done.lock().unwrap();
        *done = [done[0] + all.len(), done[1] + sure.len(), done[2] + one, done[3] + possible];
        println!("x = {}, y = {}: {done:?} after {} s", args.x, args.y, start.elapsed().as_secs());
    });
    let [all, sure, one, possible] = done.into_inner().unwrap();
    let n = pairs.len();
    println!("{all} expressions, {one} of {sure} have one value only, and {possible} times of {n} all are possible");
    assert!(
        all > 100 * n && sure > 90 * n && sure - one < sure / 50 && 2 * possible >= n,
        "{all} {sure} {one} {possible}"
    );
}
