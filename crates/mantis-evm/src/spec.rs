//! What a specification means: types are checked, and expressions become terms.
//!
//! Numbers in a specification are whole numbers, not machine words: each operation gives as many bits as its
//! result can need, so nothing ever wraps around unless the specification says `wrap`.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use num_bigint::BigUint;

use crate::eval::Def;
use crate::lang::*;
use crate::term::{Arena, Bin, Fun, Node, Sort, T, keccak, low64, mask, pow2};

/// Calldata is taken to be no longer than this; the gas for more has never existed.
pub const MAX_CALLDATA: u64 = 1 << 32;
/// A list in storage has less than two to the power of this many elements. The slots of more would reach those of other
/// variables, and go on at 0 after the last one.
pub const LIST_BITS: u32 = 64;
const MAX_WIDTH: u32 = 4096;
const PARAM_LEVEL: u32 = 1000;
const MAX_DEFINITIONS: u32 = 200;

/// The surroundings of a call: variables that nothing in it changes.
#[derive(Clone, Debug)]
pub struct Env {
    pub caller: T,
    pub origin: T,
    pub this: T,
    pub coinbase: T,
    pub callvalue: T,
    pub gasprice: T,
    pub timestamp: T,
    pub number: T,
    pub chainid: T,
    pub basefee: T,
    pub prevrandao: T,
    pub gaslimit: T,
    pub blobbasefee: T,
    pub calldata: T,
    pub size: T,
}

impl Env {
    pub fn new(a: &Arena) -> Self {
        let addr = |n: &str| a.var(n, Sort::Bv(160));
        let word = |n: &str| a.var(n, Sort::Bv(256));
        Env {
            caller: addr("caller"),
            origin: addr("origin"),
            this: addr("self"),
            coinbase: addr("coinbase"),
            callvalue: word("callvalue"),
            gasprice: word("gasprice"),
            timestamp: word("timestamp"),
            number: word("blocknumber"),
            chainid: word("chainid"),
            basefee: word("basefee"),
            prevrandao: word("prevrandao"),
            gaslimit: word("gaslimit"),
            blobbasefee: word("blobbasefee"),
            calldata: a.var("calldata", Sort::Bytes),
            size: word("calldata_size"),
        }
    }

    /// Every variable but calldata itself, with the name a specification has for it.
    pub fn named(&self) -> [(&'static str, T); 14] {
        [
            ("caller", self.caller),
            ("callvalue", self.callvalue),
            ("calldata.size", self.size),
            ("self", self.this),
            ("origin", self.origin),
            ("coinbase", self.coinbase),
            ("gasprice", self.gasprice),
            ("timestamp", self.timestamp),
            ("blocknumber", self.number),
            ("chainid", self.chainid),
            ("basefee", self.basefee),
            ("prevrandao", self.prevrandao),
            ("gaslimit", self.gaslimit),
            ("blobbasefee", self.blobbasefee),
        ]
    }

    /// Bytes of calldata from any offset, zero from the end on.
    pub fn read(&self, a: &Arena, off: T, n: u32) -> T {
        if let Some(o) = a.as_const(off) {
            return if o >= BigUint::from(MAX_CALLDATA) { a.num(0, 8 * n) } else { a.read(self.calldata, off, n) };
        }
        // Beyond this nothing is there, and below it the offsets of the bytes cannot wrap around.
        let near = a.fits(off, 64);
        a.ite(near, a.read(self.calldata, off, n), a.num(0, 8 * n))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    pub storage: T,
    pub transient: T,
}

/// Where values are looked up: a moment of the run.
#[derive(Clone, Debug)]
pub struct Look {
    pub state: State,
    /// The top comes last.
    pub stack: Option<Rc<Vec<T>>>,
    pub memory: Option<T>,
    /// Memory, offset and length of what was returned.
    pub ret: Option<(T, T, T)>,
}

impl Look {
    pub fn state(state: State) -> Self {
        Look { state, stack: None, memory: None, ret: None }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct N {
    pub t: T,
    pub signed: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum V {
    Num(N),
    Bool(T),
    Addr(T),
    Word(T),
    /// In storage.
    Place(Place),
    /// In calldata: how many, where the first begins, of which type.
    List(T, T, Ty),
    Str(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub transient: bool,
    pub slot: T,
    /// In bits.
    pub offset: u32,
    pub ty: Ty,
    /// The elements of lists it lies in: the slot with the length of the list, and which element it is.
    pub within: Vec<(T, T)>,
}

#[derive(Clone, Debug)]
pub struct Log {
    pub topics: Vec<T>,
    pub memory: T,
    pub off: T,
    pub len: T,
}

pub type Names = Vec<(String, V)>;

struct Rec {
    index: u32,
    measure: Option<Expr>,
    params: Vec<Param>,
    returns: Ty,
}

/// Something about the specification itself that has to hold.
pub struct Duty {
    pub pos: Pos,
    pub name: String,
    pub hyps: Vec<T>,
    pub goal: T,
}

pub struct Spec<'a> {
    pub a: &'a Arena,
    pub file: &'a File,
    pub env: Env,
    slots: BTreeMap<String, (Slot, T)>,
    pub defs: Vec<Def>,
    recs: BTreeMap<String, Rec>,
    pub duties: Vec<Duty>,
    /// The parameters of definitions that are looked at in `old(...)` and in `entry(...)`.
    back: BTreeMap<(String, usize), [bool; 2]>,
}

/// Everything an expression may refer to.
#[derive(Clone)]
pub struct Cx<'s, 'a> {
    pub spec: &'s Spec<'a>,
    pub pre: State,
    pub now: Look,
    /// When the loop was entered.
    pub entry: Option<Look>,
    pub names: Names,
    level: u32,
    depth: u32,
    guards: Vec<T>,
    calls: Option<Rc<RefCell<Vec<Found>>>>,
    in_def: bool,
}

/// A call of a recursive function: under which conditions, of what, with what.
struct Found {
    guards: Vec<T>,
    name: String,
    args: Vec<T>,
    pos: Pos,
}

fn kind_name(v: &V) -> String {
    match v {
        V::Num(_) => "a number".into(),
        V::Bool(_) => "a truth value".into(),
        V::Addr(_) => "an address".into(),
        V::Word(_) => "a bytes32".into(),
        V::Place(p) => format!("a {}", p.ty),
        V::List(_, _, t) => format!("a list of {t}"),
        V::Str(_) => "a string".into(),
    }
}

pub fn signature(name: &str, params: &[Param]) -> String {
    format!("{name}({})", params.iter().map(|p| p.ty.to_string()).collect::<Vec<_>>().join(","))
}

/// Whether a signature is written the way it is hashed. With a space in it, or `uint` for `uint256`, it would be that
/// of a function nobody has, and a statement about its calls would be about nothing.
fn canonical(sig: &str) -> Result<(), String> {
    let Some((name, types)) = sig.split_once('(') else { return Err("there are no parentheses".into()) };
    let word = |s: &str| s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$');
    if name.is_empty() || !word(name) || name.starts_with(|c: char| c.is_ascii_digit()) {
        return Err(format!("{name:?} is not a name"));
    }
    // Types come between parentheses and commas; behind one there can be sizes of lists.
    let mut depth = 1;
    let (mut rest, mut before) = (types, '(');
    while depth > 0 {
        let n = rest.find([',', '(', ')']).ok_or("a parenthesis is not closed")?;
        let (ty, c) = (&rest[..n], rest[n..].chars().next().unwrap_or(')'));
        rest = &rest[n + 1..];
        let (base, list) = ty.find('[').map_or((ty, ""), |i| ty.split_at(i));
        let sizes = list.split_inclusive(']').all(|x| {
            x.strip_prefix('[').and_then(|x| x.strip_suffix(']')).is_some_and(|n| n.chars().all(|c| c.is_ascii_digit()))
        });
        let known = match (before, c) {
            // A tuple begins here, or has ended just before.
            (_, '(') => ty.is_empty() && before != ')',
            (')', _) => base.is_empty(),
            ('(', ')') if ty.is_empty() && rest.len() + 1 == types.len() => true,
            _ => abi_type(base),
        };
        if !known || !sizes {
            return Err(match base {
                "uint" | "int" => format!("`{base}` is written `{base}256` there"),
                "" => "a type is missing".into(),
                _ => format!("{ty:?} is not a type there"),
            });
        }
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        before = c;
    }
    if rest.is_empty() { Ok(()) } else { Err(format!("nothing can follow, but there is {rest:?}")) }
}

fn abi_type(w: &str) -> bool {
    let size = |s: &str, by: u32, most: u32| {
        s.starts_with(|c: char| ('1'..='9').contains(&c)) && s.parse::<u32>().is_ok_and(|n| n <= most && n % by == 0)
    };
    matches!(w, "address" | "bool" | "string" | "bytes" | "function")
        || w.strip_prefix("uint").or(w.strip_prefix("int")).is_some_and(|n| size(n, 8, 256))
        || w.strip_prefix("bytes").is_some_and(|n| size(n, 1, 32))
}

/// The number that `selector("...")` or `topic("...")` stands for.
pub fn of_signature(f: &str, sig: &str, pos: Pos) -> R<BigUint> {
    canonical(sig).map_err(|why| {
        Diag::new(pos, format!("{sig:?} is not a signature as it is hashed: {why}"))
            .help("the name, and in parentheses the types with commas between them: \"transfer(address,uint256)\"")
    })?;
    let h = keccak(sig.as_bytes());
    Ok(if f == "selector" { h >> 224u32 } else { h })
}

pub fn selector(sig: &str) -> u32 {
    let h = keccak(sig.as_bytes()) >> 224u32;
    h.iter_u32_digits().next().unwrap_or(0)
}

impl<'a> Spec<'a> {
    pub fn new(a: &'a Arena, file: &'a File) -> R<Self> {
        let env = Env::new(a);
        old_is_of_state(file)?;
        let (slots, defs, recs, duties, back) = (BTreeMap::new(), vec![], BTreeMap::new(), vec![], looked_back(file));
        let mut s = Spec { a, file, env, slots, defs, recs, duties, back };
        for slot in &file.slots {
            let v = s.plain_cx().num(&slot.at)?;
            let Some(v) = a.as_const(v.t).filter(|x| !v.signed && x.bits() <= 256) else {
                return fail(slot.at.pos, "a slot must be a number that is known, below 2**256");
            };
            s.slots.insert(slot.name.clone(), (slot.clone(), a.big(v, 256)));
        }
        Ok(s)
    }

    /// The variables of the contract and their slots.
    pub fn variables(&self) -> impl Iterator<Item = &(Slot, T)> {
        self.slots.values()
    }

    fn plain_cx(&self) -> Cx<'_, 'a> {
        let a = self.a;
        // Never looked at: expressions that may use this context have no state.
        let state = State { storage: a.var("none", Sort::Words), transient: a.var("none", Sort::Words) };
        self.cx(state, Look::state(state))
    }

    pub fn cx(&self, pre: State, now: Look) -> Cx<'_, 'a> {
        Cx {
            spec: self,
            pre,
            now,
            entry: None,
            names: vec![],
            level: 0,
            depth: 0,
            guards: vec![],
            calls: None,
            in_def: false,
        }
    }

    /// Finds recursive definitions, translates them and notes what shows that they end. The bytes of calldata
    /// that are known must have been set before.
    pub fn translate_defines(&mut self) -> R<()> {
        let file = self.file;
        let by_name: BTreeMap<&str, &Define> = file.defines.iter().map(|d| (d.name.as_str(), d)).collect();
        let a = self.a;
        for d in file.defines.iter().filter(|d| mentions(file, &d.body, &[d.name.as_str()])) {
            let Some(returns) = d.returns.clone() else {
                return Err(Diag::new(d.pos, format!("`{}` is recursive, so it needs a type", d.name))
                    .help("write `define f(uint256 n) returns uint256 decreases n = ...`"));
            };
            if d.decreases.is_none() {
                return Err(Diag::new(d.pos, format!("`{}` is recursive, so it must be shown to end", d.name))
                    .help("add `decreases` and a number that gets smaller with every call"));
            }
            for t in d.params.iter().map(|p| &p.ty).chain([&returns]) {
                if !matches!(t, Ty::Uint(_) | Ty::Address | Ty::Bytes32) {
                    return fail(d.pos, format!("a recursive definition cannot have the type {t}"));
                }
            }
            let index = self.recs.len() as u32;
            self.recs
                .insert(d.name.clone(), Rec { index, measure: d.decreases.clone(), params: d.params.clone(), returns });
        }
        let mut defs: BTreeMap<u32, Def> = BTreeMap::new();
        let mut duties = vec![];
        for (name, rec) in &self.recs {
            let d = by_name[name.as_str()];
            let mut cx = self.plain_cx();
            cx.in_def = true;
            let found = Rc::new(RefCell::new(vec![]));
            cx.calls = Some(found.clone());
            let mut params = vec![];
            for (i, p) in d.params.iter().enumerate() {
                let (level, w) = (PARAM_LEVEL + i as u32, p.ty.bits().unwrap_or(256));
                params.push((level, w));
                cx.names.push((p.name.clone(), cx.typed(a.bound(level, w), &p.ty)));
            }
            let body = cx.value(&d.body)?;
            let width = rec.returns.bits().unwrap_or(256);
            let body = cx.pack(body, &rec.returns, d.body.pos)?;
            // Any values will do for the parameters to show that it ends.
            let some: Vec<(u32, T)> = params.iter().map(|(l, w)| (*l, a.var("some", Sort::Bv(*w)))).collect();
            let measure_of = |r: &Rec, args: &[T]| -> R<N> {
                let mut cx = self.plain_cx();
                cx.in_def = true;
                for (p, t) in r.params.iter().zip(args) {
                    cx.names.push((p.name.clone(), cx.typed(*t, &p.ty)));
                }
                match &r.measure {
                    Some(m) => cx.num(m),
                    None => fail(d.pos, "a measure is missing"),
                }
            };
            let here = measure_of(rec, &some.iter().map(|x| x.1).collect::<Vec<_>>())?;
            for f in found.borrow().iter() {
                let args: Vec<T> = f.args.iter().map(|t| a.instantiate(*t, &some)).collect();
                if args.iter().any(|t| !a.ground(*t)) {
                    return fail(f.pos, "a recursive call cannot depend on the variable of a sum or quantifier");
                }
                let there = measure_of(&self.recs[&f.name], &args)?;
                let hyps: Vec<T> = f.guards.iter().map(|t| a.instantiate(*t, &some)).collect();
                let zero = N { t: a.num(0, 1), signed: false };
                duties.push(Duty {
                    pos: f.pos,
                    name: format!("define {name} ends: line {}", f.pos.line),
                    hyps,
                    goal: a.and(&[less(a, there, here), a.not(less(a, there, zero))]),
                });
            }
            defs.insert(rec.index, Def { name: name.clone(), params, body, width });
        }
        self.defs = defs.into_values().collect();
        self.duties = duties;
        Ok(())
    }

    /// What it takes for calldata to be a call of the function, and the parameters.
    fn shape(&self, b: &Block) -> R<(Vec<T>, Names)> {
        let Call::Function { params, .. } = &b.call else { return Ok((vec![], vec![])) };
        let (a, env) = (self.a, &self.env);
        let mut all = vec![
            a.ule(a.word(4 + 32 * params.len() as u64), env.size),
            a.eq(a.read(env.calldata, a.word(0), 4), a.num(u64::from(selector(&signature(&b.plain, params))), 32)),
        ];
        let mut names = vec![];
        for (i, p) in params.iter().enumerate() {
            let word = a.read(env.calldata, a.word(4 + 32 * i as u64), 32);
            let v = match &p.ty {
                Ty::Map(..) => return fail(p.pos, "a mapping cannot be a parameter"),
                Ty::Array(_) | Ty::Bytes => {
                    let each = match &p.ty {
                        Ty::Bytes => 1,
                        Ty::Array(t) if matches!(**t, Ty::Uint(256) | Ty::Int(256) | Ty::Bytes32) => 32,
                        t => {
                            return Err(Diag::new(p.pos, format!("a parameter of type {t} is not supported"))
                                .help("lists of uint256, int256 and bytes32 are, and so are bytes"));
                        }
                    };
                    let el = if let Ty::Array(t) = &p.ty { (**t).clone() } else { Ty::Bytes };
                    let near = a.word(MAX_CALLDATA);
                    // Offsets count from behind the selector.
                    let start = a.add_n(word, 4);
                    let len = env.read(a, start, 32);
                    let first = a.add_n(start, 32);
                    all.push(a.ult(word, near));
                    all.push(a.ule(first, env.size));
                    all.push(a.ult(len, near));
                    all.push(a.ule(a.add(first, a.scale(len, &BigUint::from(each as u32))), env.size));
                    V::List(len, first, el)
                }
                ty => {
                    let w = ty.bits().unwrap_or(256);
                    match ty {
                        Ty::Int(_) => all.push(a.eq(word, a.sext(a.extract(w - 1, 0, word), 256))),
                        Ty::Bool => all.push(a.ult(word, a.word(2))),
                        _ => all.push(a.fits(word, w)),
                    }
                    self.plain_cx().field(word, 0, ty)
                }
            };
            names.push((p.name.clone(), v));
        }
        Ok((all, names))
    }

    /// Fixes the bytes of calldata a block is about, so that later terms are simple. The same is said again as
    /// a hypothesis, which is then plainly true.
    pub fn fix_calldata(&self, b: &Block) {
        let Call::Function { params, .. } = &b.call else { return };
        let mut known = BTreeMap::new();
        for (i, x) in selector(&signature(&b.plain, params)).to_be_bytes().into_iter().enumerate() {
            known.insert(i as u64, x);
        }
        for (i, p) in params.iter().enumerate() {
            let used = match &p.ty {
                Ty::Uint(n) => n / 8,
                Ty::Address => 20,
                Ty::Bool => 1,
                _ => 32,
            };
            for k in 0..32 - u64::from(used) {
                known.insert(4 + 32 * i as u64 + k, 0);
            }
        }
        self.a.set_known(self.env.calldata, known);
    }

    /// Which calls the block is about, and the names of the parameters.
    pub fn calls(&self, b: &Block) -> R<(Vec<T>, Names)> {
        let a = self.a;
        let mut hyps = vec![a.ule(self.env.size, a.word(MAX_CALLDATA))];
        let mut names = vec![];
        match &b.call {
            Call::Function { .. } => {
                let (h, n) = self.shape(b)?;
                hyps.extend(h);
                names = n;
            }
            Call::Entry => {}
            Call::Otherwise => {
                for f in self.file.blocks.iter().filter(|f| matches!(f.call, Call::Function { .. })) {
                    hyps.push(a.not(a.and(&self.shape(f)?.0)));
                }
            }
        }
        Ok((hyps, names))
    }
}

/// The invariants of the contract. What is shown after one call is taken for granted before the next, by anybody
/// and at any time, so they may speak only of what is still there then.
impl<'a> Spec<'a> {
    /// The invariants in a state, with the balance the contract has at that time. In the state `before` a call
    /// nothing else is in the terms, so that what they speak of can be seen there.
    pub fn invariants(&self, now: State, before: bool) -> R<Vec<T>> {
        let a = self.a;
        let other = State { storage: a.var("old_storage", Sort::Words), transient: a.var("old", Sort::Words) };
        // Without names: a parameter called like a variable of the contract is something else.
        let cx = self.cx(other, Look::state(now));
        let mut out = vec![];
        for e in &self.file.invariants {
            let t = cx.truth(e)?;
            for x in if before { self.inside_definitions(t) } else { vec![] } {
                // Neither the check below nor what happens between two calls would reach it there.
                let named = self.env.named().into_iter().find(|n| n.1 == x).map(|n| n.0);
                let what = match &*a.node(x) {
                    Node::App(Fun::Balance, ..) => "a balance".to_string(),
                    _ if x == self.env.calldata => "calldata".to_string(),
                    _ => match named {
                        Some(n) if n != "self" => format!("`{n}`"),
                        _ => continue,
                    },
                };
                return Err(Diag::new(e.pos, format!("a definition that calls itself looks at {what} here"))
                    .help("in an invariant it may know only what it is given: hand the value to it as a parameter"));
            }
            for x in if before { a.reachable(&[t]) } else { vec![] } {
                let named = self.env.named().into_iter().find(|n| n.1 == x).map(|n| n.0);
                let no = |what: String, help: &str| {
                    let d = "an invariant is taken to hold before the next call as well";
                    Err(Diag::new(e.pos, format!("{what}, but {d}")).help(help.to_string()))
                };
                if let Some(n) = named.filter(|n| !["self", "timestamp", "blocknumber"].contains(n)) {
                    return no(
                        format!("`{n}` is another one in each call"),
                        "say it in `requires`, `reverts when` or `ensures`",
                    );
                }
                if x == self.env.calldata {
                    return no("calldata is another one in each call".into(), "say it in `requires` or `reverts when`");
                }
                if x == now.transient {
                    return no("transient storage is empty after a transaction".into(), "say it in `ensures`");
                }
                if x == other.storage || x == other.transient {
                    return no("`old` is a moment of one call".into(), "say it in `ensures`");
                }
                if let Node::App(Fun::Balance, v, _) = &*a.node(x)
                    && v[0] != self.env.this
                {
                    return no("the balance of others can change at any time".into(), "only `selfbalance` can be used");
                }
            }
            out.push(t);
        }
        Ok(out)
    }

    /// What the recursive definitions look at that `t` depends on. The term itself has only their names.
    fn inside_definitions(&self, t: T) -> Vec<T> {
        let a = self.a;
        let (mut out, mut seen, mut todo) = (vec![], BTreeSet::new(), vec![t]);
        while let Some(t) = todo.pop() {
            for x in a.reachable(&[t]) {
                if let Node::App(Fun::Def(i), ..) = &*a.node(x)
                    && seen.insert(*i)
                {
                    let body = self.defs[*i as usize].body;
                    out.extend(a.reachable(&[body]));
                    todo.push(body);
                }
            }
        }
        out
    }

    pub fn own_balance(&self) -> T {
        self.a.app(Fun::Balance, &[self.env.this], 256)
    }

    /// Between two calls time goes on, and anybody can send ether without a call. The invariants must bear that.
    pub fn lasting(&self, now: State) -> R<Vec<Duty>> {
        let a = self.a;
        let all = self.invariants(now, true)?;
        let grows = [self.own_balance(), self.env.timestamp, self.env.number];
        let later: Vec<(T, T)> = grows.iter().map(|t| (*t, a.var("later", Sort::Bv(256)))).collect();
        let mut hyps = all.clone();
        hyps.extend(later.iter().map(|(x, y)| a.ule(*x, *y)));
        let mut out = vec![];
        for (e, t) in self.file.invariants.iter().zip(&all) {
            let goal = a.replace(*t, &mut later.iter().copied().collect(), &[]);
            if goal != *t {
                out.push(Duty {
                    pos: e.pos,
                    name: format!("invariant {e} stays true when time goes on and when ether is sent without a call"),
                    hyps: hyps.clone(),
                    goal,
                });
            }
        }
        Ok(out)
    }
}

/// Every name that is used anywhere in the expression. If only `now` counts, then not those in `old` and `entry`.
fn called(e: &Expr, now: bool) -> Vec<&str> {
    let mut out = vec![];
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        match &e.kind {
            Kind::Name(n) | Kind::Call(n, _) => out.push(n.as_str()),
            Kind::Old(_) | Kind::Entry(_) if now => continue,
            _ => {}
        }
        todo.extend(e.parts());
    }
    out
}

/// Whether the expression, or a definition it uses, has a name in it that is one of these.
fn names_one(file: &File, e: &Expr, now: bool, wanted: impl Fn(&str) -> bool) -> bool {
    let (mut seen, mut todo) = (BTreeSet::new(), called(e, now));
    while let Some(n) = todo.pop() {
        if wanted(n) {
            return true;
        }
        if let Some(d) = file.defines.iter().find(|d| d.name == n)
            && seen.insert(n)
        {
            todo.extend(called(&d.body, now));
        }
    }
    false
}

pub fn mentions(file: &File, e: &Expr, names: &[&str]) -> bool {
    names_one(file, e, false, |n| names.contains(&n))
}

/// Whether it looks at something that a run changes. If only `now` counts, then not in `old` and `entry`.
fn looks_at_state(file: &File, e: &Expr, now: bool) -> bool {
    let changing = ["storage", "transient", "memory", "stack", "returndata"];
    names_one(file, e, now, |n| changing.contains(&n) || file.slots.iter().any(|s| s.name == n))
}

/// Whether it can be something else at another moment. For a mapping or a list that is which one it is, and not what
/// is in it.
fn moves(file: &File, e: &Expr, plain: bool) -> bool {
    match &e.kind {
        Kind::Name(n) if !plain && file.defines.iter().all(|d| d.name != *n) => false,
        Kind::Index(x, i) if !plain => moves(file, x, false) || looks_at_state(file, i, true),
        _ => looks_at_state(file, e, true),
    }
}

/// Which parameters of definitions stand in `old(...)` or in `entry(...)` there, or in a definition that is used there.
fn looked_back(file: &File) -> BTreeMap<(String, usize), [bool; 2]> {
    let mut out: BTreeMap<(&str, usize), [bool; 2]> = BTreeMap::new();
    for _ in 0..MAX_DEFINITIONS {
        let before = out.clone();
        for d in &file.defines {
            let mut todo = vec![(&d.body, [false; 2])];
            while let Some((e, back)) = todo.pop() {
                match &e.kind {
                    Kind::Name(n) => {
                        if let Some(i) = d.params.iter().position(|p| p.name == *n) {
                            let is = out.entry((&d.name, i)).or_default();
                            *is = [is[0] || back[0], is[1] || back[1]];
                        }
                    }
                    Kind::Old(x) => todo.push((x, [true, back[1]])),
                    Kind::Entry(x) => todo.push((x, [back[0], true])),
                    Kind::Call(f, args) => {
                        for (i, x) in args.iter().enumerate() {
                            let there = out.get(&(f.as_str(), i)).copied().unwrap_or_default();
                            todo.push((x, [back[0] || there[0], back[1] || there[1]]));
                        }
                    }
                    _ => todo.extend(e.parts().into_iter().map(|x| (x, back))),
                }
            }
        }
        if out == before {
            break;
        }
    }
    out.into_iter().map(|((f, i), back)| ((f.to_string(), i), back)).collect()
}

/// `old(x)` of a result, or of a number that was handed to a definition, is that very result or number. A line that
/// says `total >= old(total)` with it is true of any code, and looks like a promise.
fn old_is_of_state(file: &File) -> R<()> {
    let check = |all: Vec<&Expr>, names: &[Param], what: &str, help: &str| {
        let mut todo = all;
        while let Some(e) = todo.pop() {
            if let Kind::Old(x) | Kind::Entry(x) = &e.kind {
                let used = called(x, false);
                let mut of = names.iter().filter(|p| used.contains(&p.name.as_str()));
                let looks = looks_at_state(file, x, false) || of.clone().any(|p| p.ty.bits().is_none());
                if let Some(p) = of.next().filter(|_| !looks) {
                    let word = if matches!(e.kind, Kind::Old(_)) { "old" } else { "entry" };
                    let d = Diag::new(x.pos, format!("`{}` is {what}, and `{word}(...)` of it is the same", p.name));
                    return Err(d.help(help));
                }
            }
            todo.extend(e.parts());
        }
        Ok(())
    };
    for d in &file.defines {
        let help = "hand over the value from before as well, or name the variable of the contract in the definition";
        check(vec![&d.body], &d.params, "a value that is handed over", help)?;
    }
    for b in &file.blocks {
        if let Call::Function { returns, .. } = &b.call {
            let logged = b.emits.iter().flat_map(|e| e.args.iter().chain(&e.when));
            let help = "there is no result before the call; name a variable of the contract";
            check(b.ensures.iter().chain(logged).collect(), returns, "a result", help)?;
        }
    }
    Ok(())
}

// Numbers.

/// As few bits as are surely enough, and unsigned where it cannot be negative.
fn tidy(a: &Arena, n: N) -> N {
    let (w, b) = (a.width(n.t), a.bits(n.t));
    if n.signed && b >= w {
        return n;
    }
    N { t: a.resize(n.t, b.max(1)), signed: false }
}

/// How far this number may be below zero, and how far above.
fn reach(a: &Arena, n: N) -> (BigUint, BigUint) {
    let zero = BigUint::default();
    if !n.signed {
        return (zero, most(a, n.t, &mut 300));
    }
    let half = pow2(a.width(n.t) - 1);
    match a.as_const(n.t) {
        Some(v) if v < half => (zero, v),
        Some(v) => (half * 2u8 - v, zero),
        None => (half.clone(), half - 1u8),
    }
}

/// Looks at so many terms, and takes the others to be as large as their bits allow.
fn most(a: &Arena, t: T, terms: &mut u32) -> BigUint {
    let any = mask(a.bits(t));
    if *terms == 0 {
        return any;
    }
    *terms -= 1;
    let mut of = |t: T| most(a, t, terms);
    let above_zero = |t: T| a.as_const(t).filter(|v| v.bits() > 0);
    let less = match &*a.node(t) {
        Node::Const(v, _) => Some(v.clone()),
        // If this is too much for the width, the bits say so.
        Node::Lin(parts, more, _) => Some(parts.iter().map(|(t, k)| of(*t) * k).sum::<BigUint>() + more),
        Node::Ite(_, x, y) => Some(of(*x).max(of(*y))),
        Node::Concat(v) => v.split_last().filter(|(_, v)| v.iter().all(|x| a.bits(*x) == 0)).map(|(x, _)| of(*x)),
        Node::Extract(_, 0, x) => Some(of(*x)),
        Node::Bin(Bin::And, x, y) => Some(of(*x).min(of(*y))),
        Node::Bin(Bin::UDiv, x, y) => above_zero(*y).map(|y| of(*x) / y),
        Node::Bin(Bin::URem, _, y) => above_zero(*y).map(|y| y - 1u8),
        _ => None,
    };
    less.map_or(any.clone(), |x| x.min(any))
}

/// The number with at least one more bit than it needs, as two's complement.
fn widen(a: &Arena, n: N, w: u32) -> T {
    if n.signed { a.sext(n.t, w) } else { a.zext(n.t, w) }
}

fn both(a: &Arena, x: N, y: N) -> (T, T, bool) {
    let signed = x.signed || y.signed;
    let need = |n: N| a.width(n.t) + u32::from(signed && !n.signed);
    let w = need(x).max(need(y));
    (widen(a, x, w), widen(a, y, w), signed)
}

pub fn less(a: &Arena, x: N, y: N) -> T {
    let (p, q, signed) = both(a, x, y);
    if signed { a.slt(p, q) } else { a.ult(p, q) }
}

pub fn same(a: &Arena, x: N, y: N) -> T {
    let (p, q, _) = both(a, x, y);
    a.eq(p, q)
}

fn plus(a: &Arena, x: N, y: N, minus: bool) -> N {
    let (p, q, signed) = both(a, x, y);
    let w = a.width(p) + 1;
    let up = |t: T| if signed { a.sext(t, w) } else { a.zext(t, w) };
    if minus {
        tidy(a, N { t: a.sub(up(p), up(q)), signed: true })
    } else {
        tidy(a, N { t: a.add(up(p), up(q)), signed })
    }
}

fn times(a: &Arena, x: N, y: N) -> N {
    if !x.signed && !y.signed {
        return tidy(a, N { t: a.prod(x.t, y.t), signed: false });
    }
    let w = a.width(x.t) + a.width(y.t) + 1;
    tidy(a, N { t: a.mul(widen(a, x, w), widen(a, y, w)), signed: true })
}

impl<'s, 'a> Cx<'s, 'a> {
    fn a(&self) -> &'a Arena {
        self.spec.a
    }

    /// The same, looking at the state before the call.
    pub fn before(&self) -> Self {
        let mut c = self.clone();
        c.now = Look::state(self.pre);
        c
    }

    /// A value of the type from its bits.
    pub fn typed(&self, t: T, ty: &Ty) -> V {
        let a = self.a();
        match ty {
            Ty::Int(_) => V::Num(N { t, signed: true }),
            Ty::Address => V::Addr(t),
            Ty::Bool => V::Bool(a.ne(t, a.num(0, a.width(t)))),
            Ty::Bytes32 => V::Word(t),
            _ => V::Num(N { t, signed: false }),
        }
    }

    /// A value of the type that lies in a word, `offset` bits from the low end.
    pub fn field(&self, word: T, offset: u32, ty: &Ty) -> V {
        let n = ty.bits().unwrap_or(256);
        self.typed(self.a().extract(offset + n - 1, offset, word), ty)
    }

    /// The bits of a value of this type; an error if it may not fit.
    fn pack(&self, v: V, ty: &Ty, pos: Pos) -> R<T> {
        let a = self.a();
        let v = self.load(v);
        match (ty, v) {
            (Ty::Uint(w), V::Num(n)) => {
                if n.signed || a.width(n.t) > *w {
                    return Err(Diag::new(pos, format!("this number may not fit into {ty}")).help(
                        "arithmetic in a specification is exact; write `wrap(...)` for the value modulo 2**256",
                    ));
                }
                Ok(a.zext(n.t, *w))
            }
            (Ty::Int(w), V::Num(n)) => {
                if a.width(n.t) + u32::from(!n.signed) > *w {
                    return Err(Diag::new(pos, format!("this number may not fit into {ty}"))
                        .help("write `signed(wrap(...))` for the value modulo 2**256"));
                }
                Ok(widen(a, n, *w))
            }
            (Ty::Address, V::Addr(t)) | (Ty::Bytes32, V::Word(t)) => Ok(t),
            (Ty::Bool, V::Bool(t)) => Ok(a.resize(a.flag(t), 8)),
            (Ty::Address | Ty::Bytes32, V::Num(n)) => {
                let w = ty.bits().unwrap_or(256);
                match a.as_const(n.t) {
                    Some(c) if !n.signed && c.bits() <= u64::from(w) => Ok(a.big(c, w)),
                    _ => Err(Diag::new(pos, format!("expected {ty}, found a number"))
                        .help(format!("write `{ty}(...)` to convert it"))),
                }
            }
            (_, v) => fail(pos, format!("expected {ty}, found {}", kind_name(&v))),
        }
    }

    /// As a word of the machine, the way it is hashed, logged and returned.
    pub fn as_word(&self, v: V, ty: &Ty, pos: Pos) -> R<T> {
        let a = self.a();
        let t = self.pack(v, ty, pos)?;
        Ok(if matches!(ty, Ty::Int(_)) { a.sext(t, 256) } else { a.zext(t, 256) })
    }

    /// What is there at the moment looked at, if it is something plain in storage. That is 0 beyond the end of a list.
    pub fn load(&self, v: V) -> V {
        match v {
            V::Place(p) if p.ty.bits().is_some() => {
                let a = self.a();
                let word = a.ite(self.there(&p), a.select(self.words(&p), p.slot), a.word(0));
                self.field(word, p.offset, &p.ty)
            }
            v => v,
        }
    }

    fn words(&self, p: &Place) -> T {
        if p.transient { self.now.state.transient } else { self.now.state.storage }
    }

    /// Whether the lists it lies in are long enough at the moment looked at.
    pub fn there(&self, p: &Place) -> T {
        let a = self.a();
        a.and(&p.within.iter().map(|(len, i)| a.ult(*i, a.select(self.words(p), *len))).collect::<Vec<_>>())
    }

    /// Whether it can be there at all, however long the lists are.
    pub fn possible(&self, p: &Place) -> T {
        let a = self.a();
        a.and(&p.within.iter().map(|(_, i)| a.fits(*i, LIST_BITS)).collect::<Vec<_>>())
    }

    pub fn truth(&self, e: &Expr) -> R<T> {
        match self.value(e)? {
            V::Bool(t) => Ok(t),
            v => fail(e.pos, format!("expected a truth value, found {}", kind_name(&v))),
        }
    }

    pub fn num(&self, e: &Expr) -> R<N> {
        match self.value(e)? {
            V::Num(n) => Ok(n),
            v @ (V::Addr(_) | V::Word(_)) => {
                Err(Diag::new(e.pos, format!("expected a number, found {}", kind_name(&v)))
                    .help("write `uint256(...)` to convert it"))
            }
            v => fail(e.pos, format!("expected a number, found {}", kind_name(&v))),
        }
    }

    /// A number that is an offset, an index or a bound.
    fn index(&self, e: &Expr) -> R<T> {
        let n = V::Num(self.num(e)?);
        self.pack(n, &Ty::Uint(256), e.pos)
    }

    pub fn value(&self, e: &Expr) -> R<V> {
        let v = self.raw(e)?;
        Ok(self.load(v))
    }

    /// A value to be kept, or taken from another moment. A whole mapping is none: it would be looked up later, when
    /// one of its elements is, and then give what is there at that time.
    pub fn one_value(&self, e: &Expr, word: &str) -> R<V> {
        match self.value(e)? {
            V::Place(p) => {
                let d = Diag::new(e.pos, format!("`{word}` is about one value, and this is a whole {}", p.ty));
                Err(d.help(match word {
                    "let" | "@let" => format!("name the element here: `{word} x = m[k]`"),
                    _ => format!("name the element here: `{word}(m[k])` and not `{word}(m)[k]`"),
                }))
            }
            v => Ok(v),
        }
    }

    /// The ether that came with the call is there from its beginning on. Whoever reads of a balance before the call
    /// would not count it.
    pub fn no_balance(&self, e: &Expr, word: &str) -> R<()> {
        if mentions(self.spec.file, e, &["selfbalance", "balance"]) {
            let d =
                Diag::new(e.pos, format!("a balance in `{word}` could be meant with the value of the call or without"));
            return Err(d.help(
                "it is the same all through the call, so name it outside; before it was `selfbalance - callvalue`",
            ));
        }
        Ok(())
    }

    /// A definition gets what its arguments are now. Where it asks what one of them was before, it would get the same
    /// again, and not what somebody expects who reads it as an abbreviation.
    fn handed_over(&self, d: &Define, i: usize, e: &Expr) -> R<()> {
        let back = self.spec.back.get(&(d.name.clone(), i)).copied().unwrap_or_default();
        let at = |l: &Look| l.state != self.now.state || l.stack != self.now.stack || l.memory != self.now.memory;
        let word = match back {
            [true, _] if self.now.state != self.pre => "old",
            [_, true] if self.entry.as_ref().is_some_and(at) => "entry",
            _ => return Ok(()),
        };
        let p = &d.params[i];
        if !moves(self.spec.file, e, p.ty.bits().is_some()) {
            return Ok(());
        }
        let what = format!("`{}` uses `{}` in `{word}(...)`, but gets the value that this has now", d.name, p.name);
        Err(Diag::new(e.pos, what).help(format!(
            "hand over what does not change, such as `{word}(...)`, or name the variable of the contract in the definition"
        )))
    }

    /// Something in storage: a variable, an element, or a whole mapping.
    pub fn place(&self, e: &Expr) -> R<Place> {
        match self.raw(e)? {
            V::Place(p) => Ok(p),
            v => fail(e.pos, format!("expected something in storage, found {}", kind_name(&v))),
        }
    }

    fn raw(&self, e: &Expr) -> R<V> {
        let mut cx = self.clone();
        cx.depth += 1;
        if cx.depth > MAX_DEFINITIONS {
            return fail(e.pos, "definitions are nested too deeply here");
        }
        if self.a().exhausted() {
            return fail(e.pos, "the specification becomes too large here");
        }
        cx.raw_in(e)
    }

    fn state_allowed(&self, pos: Pos, what: &str) -> R<()> {
        if self.in_def {
            return Err(Diag::new(pos, format!("a recursive definition cannot look at {what}"))
                .help("hand the value to it as a parameter"));
        }
        Ok(())
    }

    fn raw_in(&self, e: &Expr) -> R<V> {
        let (a, pos) = (self.a(), e.pos);
        let num = |t: T| V::Num(tidy(a, N { t, signed: false }));
        match &e.kind {
            Kind::Num(n) => {
                if n.bits() > u64::from(MAX_WIDTH) {
                    return fail(pos, "this number is too large");
                }
                Ok(num(a.big(n.clone(), (n.bits() as u32).max(1))))
            }
            Kind::Str(s) => Ok(V::Str(s.clone())),
            Kind::Bool(b) => Ok(V::Bool(a.bool(*b))),
            Kind::Name(n) => self.name(n, pos),
            Kind::Not(x) => Ok(V::Bool(a.not(self.truth(x)?))),
            Kind::Neg(x) => {
                let zero = N { t: a.num(0, 1), signed: false };
                Ok(V::Num(plus(a, zero, self.num(x)?, true)))
            }
            Kind::BitNot(x) => {
                let t = self.pack(V::Num(self.num(x)?), &Ty::Uint(256), x.pos)?;
                Ok(num(a.bvnot(t)))
            }
            Kind::Old(x) => {
                self.state_allowed(pos, "the state")?;
                self.no_balance(x, "old(...)")?;
                self.before().one_value(x, "old")
            }
            Kind::Entry(x) => {
                let Some(look) = &self.entry else {
                    return Err(Diag::new(pos, "`entry` has a meaning only in the invariant of a loop")
                        .help("write `old(...)` for the state before the call"));
                };
                let mut c = self.clone();
                c.now = look.clone();
                c.one_value(x, "entry")
            }
            Kind::If(c, x, y) => {
                let c = self.truth(c)?;
                let (mut yes, mut no) = (self.clone(), self.clone());
                yes.guards.push(c);
                no.guards.push(a.not(c));
                let (p, q) = (yes.value(x)?, no.value(y)?);
                self.choose(c, p, q, pos)
            }
            Kind::Bin(op, x, y) => self.operation(*op, x, y, pos),
            Kind::Index(x, i) => self.element(x, i, pos),
            Kind::Field(x, f, args) => self.member(x, f, args, pos),
            Kind::Call(f, args) => self.call(f, args, pos),
            Kind::Quant(all, name, ty, range, body) => {
                let Some(w) = ty.bits().filter(|_| *ty != Ty::Bool) else {
                    return fail(pos, format!("a statement about all values of type {ty} is not supported"));
                };
                let x = a.bound(self.level, w);
                let mut c = self.clone();
                c.level += 1;
                c.names.push((name.clone(), c.typed(x, ty)));
                let mut guard = a.bool(true);
                if let Some((lo, hi)) = range {
                    let V::Num(i) = c.typed(x, ty) else {
                        return fail(pos, format!("there is no range of type {ty}"));
                    };
                    let (from, to) = (self.num(lo)?, self.num(hi)?);
                    // Numbers of the range that are none of the type would be left out without a word.
                    let (below, above) = (reach(a, from).0, reach(a, to).1);
                    let (low, end) = if i.signed { (pow2(w - 1), pow2(w - 1)) } else { (0u8.into(), pow2(w)) };
                    if below > low || above > end {
                        let which = if below > low { lo } else { hi };
                        return Err(Diag::new(which.pos, format!("this may go beyond {ty}, and `{name}` is one"))
                            .help(format!(
                                "write a condition and no range: `{ty} {name}: ... <= {name} && {name} < ...`"
                            )));
                    }
                    guard = a.and(&[a.not(less(a, i, from)), less(a, i, to)]);
                }
                let b = c.truth(body)?;
                Ok(V::Bool(if *all {
                    a.forall(self.level, w, a.implies(guard, b))
                } else {
                    a.not(a.forall(self.level, w, a.implies(guard, a.not(b))))
                }))
            }
            Kind::Sum(name, lo, hi, body) => {
                let (lo, hi) = (self.index(lo)?, self.index(hi)?);
                let mut c = self.clone();
                c.level += 1;
                c.names.push((name.clone(), num(a.bound(self.level, 256))));
                let v = c.num(body)?;
                if v.signed || a.width(v.t) > 512 {
                    return Err(Diag::new(
                        body.pos,
                        "the terms of a sum must be numbers that are not negative, of at most 512 bits",
                    )
                    .help("write two sums, one for what is added and one for what is taken away"));
                }
                Ok(num(a.sum(self.level, v.t, lo, hi)))
            }
        }
    }

    fn name(&self, n: &str, pos: Pos) -> R<V> {
        let (a, env) = (self.a(), &self.spec.env);
        if let Some((_, v)) = self.names.iter().rev().find(|x| x.0 == n) {
            return Ok(v.clone());
        }
        let num = |t: T| Ok(V::Num(N { t, signed: false }));
        if let Some((s, at)) = self.spec.slots.get(n) {
            self.state_allowed(pos, "storage")?;
            let (offset, ty) = (8 * s.offset, s.ty.clone());
            return Ok(V::Place(Place { transient: s.transient, slot: *at, offset, ty, within: vec![] }));
        }
        if let Some(d) = self.spec.file.defines.iter().find(|d| d.name == n) {
            if !d.params.is_empty() {
                return fail(pos, format!("`{n}` needs {} arguments", d.params.len()));
            }
            return self.call(n, &[], pos);
        }
        match n {
            "caller" => Ok(V::Addr(env.caller)),
            "origin" => Ok(V::Addr(env.origin)),
            "self" => Ok(V::Addr(env.this)),
            "coinbase" => Ok(V::Addr(env.coinbase)),
            "callvalue" => num(env.callvalue),
            "gasprice" => num(env.gasprice),
            "timestamp" => num(env.timestamp),
            "blocknumber" => num(env.number),
            "chainid" => num(env.chainid),
            "basefee" => num(env.basefee),
            "prevrandao" => num(env.prevrandao),
            "gaslimit" => num(env.gaslimit),
            "blobbasefee" => num(env.blobbasefee),
            "selfbalance" => num(a.app(Fun::Balance, &[env.this], 256)),
            "storage" | "transient" | "calldata" | "returndata" | "memory" | "stack" => {
                let how = match n {
                    "storage" | "transient" | "stack" => format!("{n}[i]"),
                    _ => format!("{n}.word(i)`, `{n}.byte(i)` or `{n}.size"),
                };
                Err(Diag::new(pos, format!("`{n}` is not a value")).help(format!("write `{how}`")))
            }
            _ => {
                let mut all: Vec<&str> = self.names.iter().map(|x| x.0.as_str()).collect();
                all.extend(self.spec.slots.keys().map(|k| k.as_str()));
                all.extend(self.spec.file.defines.iter().map(|d| d.name.as_str()));
                all.extend(BUILTIN);
                let d = Diag::new(pos, format!("there is nothing called `{n}` here"));
                let of =
                    self.spec.file.blocks.iter().find(
                        |b| matches!(&b.call, Call::Function { params, .. } if params.iter().any(|p| p.name == n)),
                    );
                Err(match n {
                    _ if of.is_some() => {
                        let f = of.map_or("", |b| b.plain.as_str());
                        d.help(format!(
                            "`{n}` is a parameter of `{f}`, but this place is also reached by calls that are none of `{f}`: \
                             another function, or calldata that is too short or has bits or offsets it may not have. \
                             Turn those away before, or write `@invariant[{f}]`, `@let[{f}]`"
                        ))
                    }
                    "msg" | "tx" | "block" => {
                        d.help("write `caller`, `callvalue`, `origin`, `timestamp` or `blocknumber`")
                    }
                    _ => match closest(n, all) {
                        Some(k) => d.help(format!("did you mean `{k}`?")),
                        None => d,
                    },
                })
            }
        }
    }

    fn choose(&self, c: T, x: V, y: V, pos: Pos) -> R<V> {
        let a = self.a();
        let (x, y) = self.alike(x, y, pos)?;
        Ok(match (x, y) {
            (V::Num(x), V::Num(y)) => {
                let (p, q, signed) = both(a, x, y);
                V::Num(tidy(a, N { t: a.ite(c, p, q), signed }))
            }
            (V::Bool(x), V::Bool(y)) => V::Bool(a.ite(c, x, y)),
            (V::Addr(x), V::Addr(y)) => V::Addr(a.ite(c, x, y)),
            (V::Word(x), V::Word(y)) => V::Word(a.ite(c, x, y)),
            (x, _) => return fail(pos, format!("a choice between two of {} is not supported", kind_name(&x))),
        })
    }

    /// Two values of the same kind, or an error.
    fn alike(&self, x: V, y: V, pos: Pos) -> R<(V, V)> {
        let a = self.a();
        let as_like = |v: V, like: &V| -> V {
            let (V::Num(n), Some(w)) = (
                &v,
                match like {
                    V::Addr(_) => Some(160u32),
                    V::Word(_) => Some(256),
                    _ => None,
                },
            ) else {
                return v;
            };
            match a.as_const(n.t) {
                Some(c) if !n.signed && c.bits() <= u64::from(w) => {
                    if w == 160 {
                        V::Addr(a.big(c, w))
                    } else {
                        V::Word(a.big(c, w))
                    }
                }
                _ => v,
            }
        };
        let (x, y) = (as_like(x.clone(), &y), as_like(y, &x));
        if std::mem::discriminant(&x) != std::mem::discriminant(&y) {
            let mut d = Diag::new(pos, format!("{} and {} do not go together", kind_name(&x), kind_name(&y)));
            if matches!(x, V::Num(_)) || matches!(y, V::Num(_)) {
                d = d.help("write `uint256(...)`, `address(...)` or `bytes32(...)` to convert one of them");
            }
            return Err(d);
        }
        Ok((x, y))
    }

    fn operation(&self, op: Op, x: &Expr, y: &Expr, pos: Pos) -> R<V> {
        let a = self.a();
        match op {
            Op::Iff => return Ok(V::Bool(a.iff(self.truth(x)?, self.truth(y)?))),
            // The left side guards the right one, which matters for recursive definitions.
            Op::Implies | Op::And | Op::Or => {
                let p = self.truth(x)?;
                let mut c = self.clone();
                c.guards.push(if op == Op::Or { a.not(p) } else { p });
                let q = c.truth(y)?;
                return Ok(V::Bool(match op {
                    Op::Implies => a.implies(p, q),
                    Op::And => a.and(&[p, q]),
                    _ => a.or(&[p, q]),
                }));
            }
            Op::Eq | Op::Ne => {
                let (p, q) = self.alike(self.value(x)?, self.value(y)?, pos)?;
                let t = match (p, q) {
                    (V::Num(p), V::Num(q)) => same(a, p, q),
                    (V::Bool(p), V::Bool(q)) | (V::Addr(p), V::Addr(q)) | (V::Word(p), V::Word(q)) => a.eq(p, q),
                    (p, _) => {
                        return Err(Diag::new(pos, format!("{} cannot be compared as a whole", kind_name(&p)))
                            .help("say it of every element: `forall address a: x[a] == ...`"));
                    }
                };
                return Ok(V::Bool(if op == Op::Eq { t } else { a.not(t) }));
            }
            _ => {}
        }
        let (p, q) = (self.num(x)?, self.num(y)?);
        let wide = a.width(p.t) + a.width(q.t);
        if wide > MAX_WIDTH {
            return fail(pos, "the numbers become too large here");
        }
        let positive = |n: N, e: &Expr| {
            if n.signed {
                return Err(Diag::new(e.pos, "this number could be negative, and that is not defined here")
                    .help("write `wrap(...)` to take it modulo 2**256"));
            }
            Ok(n)
        };
        let n = match op {
            Op::Lt => return Ok(V::Bool(less(a, p, q))),
            Op::Gt => return Ok(V::Bool(less(a, q, p))),
            Op::Le => return Ok(V::Bool(a.not(less(a, q, p)))),
            Op::Ge => return Ok(V::Bool(a.not(less(a, p, q)))),
            Op::Add => plus(a, p, q, false),
            Op::Sub => plus(a, p, q, true),
            Op::Mul => times(a, p, q),
            Op::Div | Op::Mod => {
                let (s, t, _) = both(a, positive(p, x)?, positive(q, y)?);
                let zero = a.num(0, a.width(s));
                let r = a.bin(if op == Op::Div { Bin::UDiv } else { Bin::URem }, s, t);
                // As the machine has it.
                N { t: a.ite(a.eq(t, zero), zero, r), signed: false }
            }
            Op::BitAnd | Op::BitOr | Op::BitXor => {
                let (s, t, _) = both(a, positive(p, x)?, positive(q, y)?);
                let op = match op {
                    Op::BitAnd => Bin::And,
                    Op::BitOr => Bin::Or,
                    _ => Bin::Xor,
                };
                N { t: a.bin(op, s, t), signed: false }
            }
            Op::Shl => {
                let Some(k) = a.as_u64(q.t).filter(|k| !q.signed && *k <= 1024) else {
                    return fail(y.pos, "the number of bits to shift by must be known and at most 1024");
                };
                let p = positive(p, x)?;
                N { t: a.scale(a.zext(p.t, a.width(p.t) + k as u32), &pow2(k as u32)), signed: false }
            }
            Op::Shr => {
                let (s, t, _) = both(a, positive(p, x)?, positive(q, y)?);
                N { t: a.bin(Bin::Lshr, s, t), signed: false }
            }
            _ => {
                let Some(k) = a.as_u64(q.t).filter(|_| !q.signed) else {
                    return fail(y.pos, "the exponent must be a number that is known");
                };
                if let Some(c) = a.as_const(p.t).filter(|_| !p.signed) {
                    let Some(k) =
                        u32::try_from(k).ok().filter(|k| u64::from(*k) * c.bits().max(1) <= u64::from(MAX_WIDTH))
                    else {
                        return fail(pos, "this number is too large");
                    };
                    let v = c.pow(k);
                    let w = (v.bits() as u32).max(1);
                    return Ok(V::Num(N { t: a.big(v, w), signed: false }));
                }
                if k > 8 || k as u32 * a.width(p.t) > MAX_WIDTH {
                    return fail(pos, "this power is too large");
                }
                (0..k).fold(N { t: a.num(1, 1), signed: false }, |r, _| times(a, r, p))
            }
        };
        Ok(V::Num(tidy(a, n)))
    }

    fn element(&self, x: &Expr, i: &Expr, pos: Pos) -> R<V> {
        let a = self.a();
        if let Kind::Name(n) = &x.kind
            && !self.names.iter().any(|v| v.0 == *n)
        {
            match n.as_str() {
                "storage" | "transient" => {
                    self.state_allowed(pos, "storage")?;
                    let v = match self.value(i)? {
                        V::Word(t) => t,
                        V::Num(N { t, signed: false }) => a.behind_hash(t).map_or_else(|| self.index(i), Ok)?,
                        _ => self.index(i)?,
                    };
                    let (transient, ty) = (n == "transient", Ty::Uint(256));
                    return Ok(V::Place(Place { transient, slot: v, offset: 0, ty, within: vec![] }));
                }
                "stack" => {
                    let Some(s) = &self.now.stack else {
                        return fail(pos, "the stack can be named only in the invariant of a loop, and not in `old`");
                    };
                    let Some(k) = a.as_u64(self.index(i)?) else {
                        return fail(i.pos, "which place of the stack is meant must be a number that is known");
                    };
                    return match (s.len() as u64).checked_sub(k.saturating_add(1)) {
                        Some(at) => Ok(V::Num(N { t: s[at as usize], signed: false })),
                        None => fail(pos, format!("the stack has only {} places here; stack[0] is the top", s.len())),
                    };
                }
                _ => {}
            }
        }
        match self.raw(x)? {
            V::Place(p) => match &p.ty {
                Ty::Map(k, v) => {
                    let key = self.as_word(self.value(i)?, k, i.pos)?;
                    let slot = a.keccak(&[key, p.slot]);
                    Ok(V::Place(Place { slot, offset: 0, ty: (**v).clone(), ..p }))
                }
                Ty::Array(t) => {
                    if t.bits().is_some_and(|b| b != 256) {
                        return Err(Diag::new(
                            pos,
                            format!("elements of {} share slots, which is not supported", p.ty),
                        )
                        .help("name the slot yourself: `storage[...]`"));
                    }
                    let i = self.index(i)?;
                    let (slot, ty) = (a.add(a.keccak(&[p.slot]), i), (**t).clone());
                    let mut within = p.within;
                    within.push((p.slot, i));
                    Ok(V::Place(Place { transient: p.transient, slot, offset: 0, ty, within }))
                }
                t => fail(pos, format!("{t} has no elements")),
            },
            V::List(len, first, ty) if ty != Ty::Bytes => {
                Ok(self.typed(self.argument(len, first, self.index(i)?, 32), &ty))
            }
            V::List(..) => Err(Diag::new(pos, "bytes have no elements of this kind").help("write `x.byte(i)`")),
            v => fail(pos, format!("{} has no elements", kind_name(&v))),
        }
    }

    /// Element `i` of a list in calldata, each of so many bytes, and 0 beyond its end: what lies there belongs to
    /// something else.
    fn argument(&self, len: T, first: T, i: T, bytes: u32) -> T {
        let a = self.a();
        let at = a.add(first, a.scale(i, &BigUint::from(bytes)));
        a.ite(a.ult(i, len), self.spec.env.read(a, at, bytes), a.num(0, 8 * bytes))
    }

    fn member(&self, x: &Expr, f: &str, args: &[Expr], pos: Pos) -> R<V> {
        let a = self.a();
        let num = |t: T| Ok(V::Num(tidy(a, N { t, signed: false })));
        let one = || match args {
            [i] => self.index(i),
            _ => fail(pos, format!("`{f}` needs one argument, an offset in bytes")),
        };
        if let Kind::Name(n) = &x.kind
            && !self.names.iter().any(|v| v.0 == *n)
        {
            let env = &self.spec.env;
            match (n.as_str(), f) {
                ("calldata", "size") => return num(env.size),
                ("calldata", "word") => return num(env.read(a, one()?, 32)),
                ("calldata", "byte") => return num(env.read(a, one()?, 1)),
                ("memory", "word" | "byte") => {
                    let Some(m) = self.now.memory else {
                        return fail(pos, "memory can be named only in the invariant of a loop, and not in `old`");
                    };
                    let (at, n) = (one()?, if f == "word" { 32 } else { 1 });
                    // No run gets so far, so nothing is there. The bytes of a word near the end of all numbers would
                    // go on at 0, and that is not how `read` takes it.
                    return num(a.ite(a.fits(at, 64), a.read(m, at, n), a.num(0, 8 * n)));
                }
                ("returndata", "size" | "word" | "byte") => {
                    let Some((m, off, len)) = self.now.ret else {
                        return fail(pos, "the returned data can be named only in `ensures`, and not in `old`");
                    };
                    if f == "size" {
                        return num(len);
                    }
                    let i = one()?;
                    let k = if f == "word" { 32 } else { 1 };
                    // Zero from the end on, byte by byte.
                    let bytes: Vec<T> = (0..k)
                        .map(|j| {
                            let at = a.add_n(i, j);
                            let there = a.and(&[a.ult(at, len), a.ule(i, at)]);
                            a.ite(there, a.read(m, a.add(off, at), 1), a.num(0, 8))
                        })
                        .collect();
                    let whole = a.and(&[a.ule(a.add_n(i, k), len), a.ule(i, a.add_n(i, k))]);
                    let word = a.read(m, a.add(off, i), k as u32);
                    return num(a.ite(whole, word, a.concat(&bytes)));
                }
                ("calldata" | "memory" | "returndata", _) => {
                    return Err(Diag::new(pos, format!("`{n}` has no `{f}`"))
                        .help("there are `size`, `word(offset)` and `byte(offset)`"));
                }
                _ => {}
            }
        }
        match (self.raw(x)?, f) {
            (V::List(len, ..), "length") => num(len),
            (V::List(len, first, Ty::Bytes), "byte") => num(self.argument(len, first, one()?, 1)),
            (V::Place(p), "length") if matches!(p.ty, Ty::Array(_)) => Ok(V::Place(Place { ty: Ty::Uint(256), ..p })),
            (v, _) => fail(pos, format!("{} has no `{f}`", kind_name(&v))),
        }
    }

    fn call(&self, f: &str, args: &[Expr], pos: Pos) -> R<V> {
        let a = self.a();
        let num = |t: T| Ok(V::Num(tidy(a, N { t, signed: false })));
        let need = |n: usize| {
            if args.len() == n { Ok(()) } else { fail(pos, format!("`{f}` needs {n} arguments, not {}", args.len())) }
        };
        if let Some(d) = self.spec.file.defines.iter().find(|d| d.name == f) {
            need(d.params.len())?;
            let mut names = vec![];
            for (i, (p, e)) in d.params.iter().zip(args).enumerate() {
                self.handed_over(d, i, e)?;
                let v = self.raw(e)?;
                let v = if p.ty.bits().is_some() {
                    self.typed(self.pack(v, &p.ty, e.pos)?, &p.ty)
                } else {
                    let same = match &v {
                        V::Place(q) => q.ty == p.ty,
                        V::List(_, _, Ty::Bytes) => p.ty == Ty::Bytes,
                        V::List(_, _, t) => p.ty == Ty::Array(Box::new(t.clone())),
                        _ => false,
                    };
                    if !same {
                        return fail(e.pos, format!("expected {}, found {}", p.ty, kind_name(&v)));
                    }
                    v
                };
                names.push((p.name.clone(), v));
            }
            if let Some(r) = self.spec.recs.get(f) {
                let mut ts = vec![];
                for ((_, v), p) in names.into_iter().zip(&d.params) {
                    ts.push(self.pack(v, &p.ty, pos)?);
                }
                if let Some(c) = &self.calls {
                    c.borrow_mut().push(Found { guards: self.guards.clone(), name: f.into(), args: ts.clone(), pos });
                }
                return Ok(self.typed(a.app(Fun::Def(r.index), &ts, r.returns.bits().unwrap_or(256)), &r.returns));
            }
            let mut c = self.clone();
            c.names = names;
            let v = c.raw(&d.body)?;
            return match &d.returns {
                Some(t) if t.bits().is_some() => Ok(self.typed(self.pack(c.load(v), t, d.body.pos)?, t)),
                _ => Ok(v),
            };
        }
        match f {
            "min" | "max" => {
                need(2)?;
                let (x, y) = (self.num(&args[0])?, self.num(&args[1])?);
                let c = if f == "min" { less(a, x, y) } else { less(a, y, x) };
                self.choose(c, V::Num(x), V::Num(y), pos)
            }
            "wrap" => {
                let bits = match args {
                    [_] => 256,
                    [_, b] => match a.as_u64(self.index(b)?) {
                        Some(n) if (1..=256).contains(&n) => n as u32,
                        _ => return fail(b.pos, "the number of bits must be known, from 1 to 256"),
                    },
                    _ => return fail(pos, "`wrap` needs a number, and may be given a number of bits"),
                };
                let n = self.num(&args[0])?;
                let w = a.width(n.t).max(bits);
                num(a.extract(bits - 1, 0, widen(a, n, w)))
            }
            "signed" | "int256" => {
                need(1)?;
                let n = self.num(&args[0])?;
                if n.signed && a.width(n.t) <= 256 {
                    return Ok(V::Num(n));
                }
                let t = self.pack(V::Num(n), &Ty::Uint(256), args[0].pos)?;
                Ok(V::Num(tidy(a, N { t, signed: true })))
            }
            "hash" => {
                let mut words = vec![];
                for e in args {
                    let v = self.value(e)?;
                    let ty = match &v {
                        V::Num(n) if n.signed => Ty::Int(256),
                        V::Num(_) => Ty::Uint(256),
                        V::Addr(_) => Ty::Address,
                        V::Bool(_) => Ty::Bool,
                        _ => Ty::Bytes32,
                    };
                    words.push(self.as_word(v, &ty, e.pos)?);
                }
                Ok(V::Word(a.keccak(&words)))
            }
            "slot" => {
                need(1)?;
                num(self.place(&args[0])?.slot)
            }
            "selector" | "topic" => {
                need(1)?;
                let Kind::Str(s) = &args[0].kind else {
                    return fail(args[0].pos, format!("`{f}` needs a signature: {f}(\"transfer(address,uint256)\")"));
                };
                let v = of_signature(f, s, args[0].pos)?;
                if f == "selector" { num(a.big(v, 32)) } else { Ok(V::Word(a.big(v, 256))) }
            }
            "balance" => {
                need(1)?;
                let t = self.pack(self.value(&args[0])?, &Ty::Address, args[0].pos)?;
                num(a.app(Fun::Balance, &[t], 256))
            }
            "sum" => {
                need(1)?;
                match self.raw(&args[0])? {
                    V::Place(p) => self.map_sum(&p, pos),
                    V::List(len, first, Ty::Uint(256)) => {
                        let each = self.argument(len, first, a.bound(self.level, 256), 32);
                        num(a.sum(self.level, each, a.word(0), len))
                    }
                    v => fail(pos, format!("{} has no sum", kind_name(&v))),
                }
            }
            "uint256" | "address" | "bytes32" => {
                need(1)?;
                let v = self.value(&args[0])?;
                let t = match &v {
                    // Whoever knows Solidity would read `uint256(x)` of a negative number as a large one.
                    V::Num(_) => self.pack(v, &Ty::Uint(256), args[0].pos)?,
                    V::Addr(t) | V::Word(t) => a.zext(*t, 256),
                    v => return fail(pos, format!("{} cannot be converted to {f}", kind_name(v))),
                };
                match f {
                    "uint256" => num(t),
                    "bytes32" => Ok(V::Word(t)),
                    _ => Ok(V::Addr(a.extract(159, 0, t))),
                }
            }
            _ => {
                let mut all: Vec<&str> = self.spec.file.defines.iter().map(|d| d.name.as_str()).collect();
                all.extend(["min", "max", "wrap", "signed", "hash", "slot", "selector", "topic", "balance", "sum"]);
                all.extend(["uint256", "address", "bytes32", "old", "entry"]);
                let d = Diag::new(pos, format!("there is no function called `{f}`"));
                if let Some(Ty::Uint(n)) = parse_plain(f) {
                    return Err(d.help(format!("write `wrap(x, {n})` for the low {n} bits")));
                }
                Err(match closest(f, all) {
                    Some(k) => d.help(format!("did you mean `{k}`?")),
                    None => d.help("write `define` to make one"),
                })
            }
        }
    }

    /// The sum over all keys, following what was written since a state of which nothing is known.
    fn map_sum(&self, p: &Place, pos: Pos) -> R<V> {
        let a = self.a();
        let (Ty::Map(k, v), true) = (&p.ty, true) else {
            return fail(pos, format!("{} has no sum", p.ty));
        };
        let (Ty::Uint(val), Ty::Address | Ty::Uint(_) | Ty::Bytes32) = (&**v, &**k) else {
            return Err(Diag::new(pos, format!("a sum over {} is not supported", p.ty))
                .help("the values must be unsigned numbers; for a mapping of mappings, sum one of the inner ones"));
        };
        let key = k.bits().unwrap_or(256);
        let mut writes = vec![];
        let mut arr = if p.transient { self.now.state.transient } else { self.now.state.storage };
        while let Node::Store(below, slot, v) = &*a.node(arr) {
            writes.push((*below, *slot, *v));
            arr = *below;
        }
        // Wide enough for the sum and for every change on the way, so that all of it is one plain sum.
        let w = key + val + 2 + writes.len().next_power_of_two().trailing_zeros();
        if writes.len() > 200 {
            return fail(pos, "there are too many writes to follow this sum");
        }
        let start = a.map_sum(arr, p.slot, key, *val, 0);
        let there = self.there(p);
        if writes.is_empty() {
            return Ok(V::Num(N { t: a.ite(there, start, a.num(0, a.width(start))), signed: false }));
        }
        let mut total = a.zext(start, w);
        for (below, slot, v) in writes.into_iter().rev() {
            let inside = a.member(slot, p.slot, key);
            let part = |x: T| a.ite(inside, a.zext(a.extract(val - 1, 0, x), w), a.num(0, w));
            total = a.sub(a.add(total, part(v)), part(a.select(below, slot)));
        }
        Ok(V::Num(N { t: a.ite(there, total, a.num(0, w)), signed: true }))
    }
}

/// The value as a person writes it, for the type it has.
pub fn show_value(v: &BigUint, ty: &Ty) -> String {
    match ty {
        Ty::Address => format!("0x{:0>40}", v.to_str_radix(16)),
        Ty::Bytes32 => format!("0x{:0>64}", v.to_str_radix(16)),
        Ty::Bool => (v.bits() > 0).to_string(),
        Ty::Int(w) if v.bit(u64::from(*w) - 1) => format!("-{}", show_number(&(pow2(*w) - v))),
        _ => show_number(v),
    }
}

/// Large numbers near a power of two are easier to read as such.
pub fn show_number(v: &BigUint) -> String {
    let n = v.bits() as u32;
    if n < 60 {
        return v.to_string();
    }
    for (p, up) in [(n, false), (n - 1, true)] {
        let e = pow2(p);
        let d = if up { v - &e } else { e - v };
        if let Some(d) = low64(&d).filter(|d| *d < 1 << 20) {
            return match (d, up) {
                (0, _) => format!("2**{p}"),
                (_, true) => format!("2**{p} + {d}"),
                (_, false) => format!("2**{p} - {d}"),
            };
        }
    }
    format!("0x{}", v.to_str_radix(16))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signatures_as_they_are_hashed() {
        for s in [
            "f()",
            "transfer(address,uint256)",
            "a_1$(uint8[],bytes32[4][],string,bytes,bool,int24,function)",
            "swap((address,(uint256,bytes)[2],int8)[],bytes)",
        ] {
            assert_eq!(canonical(s), Ok(()), "{s}");
        }
        for (s, why) in [
            ("transfer(address, uint256)", "is not a type"),
            ("transfer(address,uint)", "written `uint256`"),
            ("f(int[])", "written `int256`"),
            ("transfer(address to)", "is not a type"),
            ("f(IERC20)", "is not a type"),
            ("f(uint7)", "is not a type"),
            ("f(uint08)", "is not a type"),
            ("f(uint+8)", "is not a type"),
            ("f(bytes33)", "is not a type"),
            ("f(uint256[)", "is not a type"),
            ("f(uint256[n])", "is not a type"),
            ("f(,)", "a type is missing"),
            ("f(uint256,)", "a type is missing"),
            ("f(())", "a type is missing"),
            ("f((uint256)bool)", "is not a type"),
            ("f(uint256", "not closed"),
            ("f((uint256)", "not closed"),
            ("f() ", "nothing can follow"),
            ("f()(uint256)", "nothing can follow"),
            (" f()", "is not a name"),
            ("()", "is not a name"),
            ("1f()", "is not a name"),
            ("transfer", "no parentheses"),
            ("", "no parentheses"),
        ] {
            let e = canonical(s).expect_err(s);
            assert!(e.contains(why), "{s}: {e}");
        }
        assert_eq!(selector("transfer(address,uint256)"), 0xa9059cbb);
        let pos = Pos::default();
        assert_eq!(of_signature("selector", "transfer(address,uint256)", pos).unwrap(), 0xa9059cbb_u32.into());
        assert!(of_signature("topic", "Transfer(address,address, uint256)", pos).is_err());
    }
}
