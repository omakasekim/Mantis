//! The language of specifications: its words, its grammar, and errors that say what to write instead.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use num_bigint::BigUint;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default, PartialOrd, Ord)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

/// Something wrong with a text, and where.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Diag {
    pub pos: Pos,
    pub msg: String,
    pub help: String,
}

pub type R<X> = Result<X, Diag>;

impl Diag {
    pub fn new(pos: Pos, msg: impl Into<String>) -> Self {
        Diag { pos, msg: msg.into(), help: String::new() }
    }

    pub fn help(mut self, help: impl Into<String>) -> Self {
        self.help = help.into();
        self
    }

    /// The error with the line it is about.
    pub fn show(&self, file: &str, text: &str) -> String {
        let mut s = format!("{file}:{}:{}: {}", self.pos.line, self.pos.col, self.msg);
        if let Some(line) = text.lines().nth(self.pos.line.saturating_sub(1) as usize) {
            let line: String = line.chars().map(|c| if c == '\t' { ' ' } else { c }).take(200).collect();
            let n = self.pos.line.to_string();
            let pad = " ".repeat(n.len());
            s += &format!("\n{n} | {line}\n{pad} | {}^", " ".repeat(self.pos.col.saturating_sub(1).min(200) as usize));
        }
        if !self.help.is_empty() {
            s += &format!("\nhelp: {}", self.help);
        }
        s
    }
}

pub fn fail<X>(pos: Pos, msg: impl Into<String>) -> R<X> {
    Err(Diag::new(pos, msg))
}

/// The word among `all` that was probably meant.
pub fn closest<'a>(word: &str, all: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let dist = |a: &str, b: &str| {
        let (a, b): (Vec<char>, Vec<char>) = (a.to_lowercase().chars().collect(), b.to_lowercase().chars().collect());
        let mut row: Vec<usize> = (0..=b.len()).collect();
        for (i, x) in a.iter().enumerate() {
            let mut last = i;
            row[0] = i + 1;
            for (j, y) in b.iter().enumerate() {
                let next = (last + usize::from(x != y)).min(row[j] + 1).min(row[j + 1] + 1);
                last = row[j + 1];
                row[j + 1] = next;
            }
        }
        row[b.len()]
    };
    if word.len() > 40 {
        return None;
    }
    all.into_iter().map(|w| (dist(word, w), w)).min().filter(|(d, _)| *d <= 1 + word.len() / 4).map(|x| x.1)
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Tok {
    Word(String),
    Num(BigUint),
    Str(String),
    Sym(&'static str),
    End,
}

const SYMS: [&str; 41] = [
    "<==>", "==>", "...", "&&", "||", "==", "!=", "<=", ">=", "<<", ">>", "**", "=>", "..", "+", "-", "*", "/", "%",
    "&", "|", "^", "~", "!", "<", ">", "=", "(", ")", "[", "]", "{", "}", ",", ":", ";", ".", "?", "@", "#", "'",
];

/// Characters that cannot be seen and change how the text around them looks: they end a line for an editor, and not
/// here, or turn the order of letters around. With them a comment could look like a promise.
fn hides(c: char, next: Option<char>) -> bool {
    match c {
        '\n' | '\t' => false,
        '\r' => next != Some('\n'),
        '\u{61c}' | '\u{200b}'..='\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2060}'..='\u{206f}' | '\u{feff}' => true,
        c => c.is_control(),
    }
}

/// Splits a text into words. Positions count from `at`.
pub fn lex(text: &str, at: Pos) -> R<Vec<(Pos, Tok)>> {
    let c: Vec<char> = text.chars().collect();
    let mut seen = at;
    for (i, x) in c.iter().enumerate() {
        if hides(*x, c.get(i + 1).copied()) {
            return Err(Diag::new(
                seen,
                format!("here is the character U+{:04X}, which cannot be seen", u32::from(*x)),
            )
            .help("take it out: with it the text can look different from what it says"));
        }
        seen = if *x == '\n' { Pos { line: seen.line + 1, col: 1 } } else { Pos { col: seen.col + 1, ..seen } };
    }
    let (mut i, mut line, mut start) = (0, at.line, 0usize);
    let mut shift = at.col;
    let mut out = vec![];
    while i < c.len() {
        let pos = Pos { line, col: (i - start) as u32 + shift };
        let rest = |n: usize| c.get(i + n).copied().unwrap_or('\0');
        match c[i] {
            '\n' => {
                line += 1;
                start = i + 1;
                shift = 1;
                i += 1;
            }
            x if x.is_whitespace() => i += 1,
            '/' if rest(1) == '/' => {
                while i < c.len() && c[i] != '\n' {
                    i += 1;
                }
            }
            '/' if rest(1) == '*' => {
                i += 2;
                while i < c.len() && !(c[i] == '*' && c.get(i + 1) == Some(&'/')) {
                    if c[i] == '\n' {
                        line += 1;
                        start = i + 1;
                        shift = 1;
                    }
                    i += 1;
                }
                if i >= c.len() {
                    return fail(pos, "this comment has no end");
                }
                i += 2;
            }
            '"' => {
                let from = i + 1;
                i += 1;
                while i < c.len() && c[i] != '"' && c[i] != '\n' {
                    i += 1;
                }
                if c.get(i) != Some(&'"') {
                    return fail(pos, "this string has no end");
                }
                out.push((pos, Tok::Str(c[from..i].iter().collect())));
                i += 1;
            }
            x if x.is_ascii_digit() => {
                let hex = x == '0' && matches!(rest(1), 'x' | 'X');
                let from = if hex { i + 2 } else { i };
                i = from;
                while i < c.len() && (c[i].is_ascii_alphanumeric() || c[i] == '_') {
                    i += 1;
                }
                let digits: String = c[from..i].iter().filter(|x| **x != '_').collect();
                if digits.len() > 700 {
                    return fail(pos, "this number is too long");
                }
                if !hex && digits.len() > 1 && digits.starts_with('0') {
                    return Err(Diag::new(pos, "a number does not begin with 0")
                        .help("in some languages it would count in eights; leave the 0 out, or write `0x...`"));
                }
                match BigUint::parse_bytes(digits.as_bytes(), if hex { 16 } else { 10 }) {
                    Some(v) => out.push((pos, Tok::Num(v))),
                    None => return fail(pos, "this is not a number"),
                }
            }
            x if x.is_ascii_alphabetic() || x == '_' => {
                let from = i;
                while i < c.len() && (c[i].is_ascii_alphanumeric() || c[i] == '_') {
                    i += 1;
                }
                out.push((pos, Tok::Word(c[from..i].iter().collect())));
            }
            x => {
                let sym = SYMS.iter().find(|s| s.chars().enumerate().all(|(n, k)| c.get(i + n) == Some(&k)));
                let Some(s) = sym else {
                    return fail(pos, format!("the character {x:?} has no meaning here"));
                };
                out.push((pos, Tok::Sym(s)));
                i += s.len();
            }
        }
    }
    out.push((Pos { line, col: (i - start) as u32 + shift }, Tok::End));
    Ok(out)
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Ty {
    Uint(u32),
    Int(u32),
    Address,
    Bool,
    Bytes32,
    /// Bytes in calldata.
    Bytes,
    Map(Box<Ty>, Box<Ty>),
    Array(Box<Ty>),
}

impl std::fmt::Display for Ty {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Ty::Uint(n) => write!(f, "uint{n}"),
            Ty::Int(n) => write!(f, "int{n}"),
            Ty::Address => write!(f, "address"),
            Ty::Bool => write!(f, "bool"),
            Ty::Bytes32 => write!(f, "bytes32"),
            Ty::Bytes => write!(f, "bytes"),
            Ty::Map(k, v) => write!(f, "mapping({k} => {v})"),
            Ty::Array(t) => write!(f, "{t}[]"),
        }
    }
}

impl Ty {
    /// Bits a value takes in storage, if it is a plain value.
    pub fn bits(&self) -> Option<u32> {
        match self {
            Ty::Uint(n) | Ty::Int(n) => Some(*n),
            Ty::Address => Some(160),
            Ty::Bool => Some(8),
            Ty::Bytes32 => Some(256),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    Iff,
    Implies,
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitOr,
    BitXor,
    BitAnd,
    Shl,
    Shr,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Expr {
    pub pos: Pos,
    pub kind: Kind,
}

type B = Box<Expr>;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Kind {
    Num(BigUint),
    Str(String),
    Bool(bool),
    Name(String),
    Index(B, B),
    /// `a.f` or `a.f(x)`.
    Field(B, String, Vec<Expr>),
    Call(String, Vec<Expr>),
    Not(B),
    Neg(B),
    BitNot(B),
    Bin(Op, B, B),
    If(B, B, B),
    /// For all, or there is: name, type, bounds, body.
    Quant(bool, String, Ty, Option<(B, B)>, B),
    Sum(String, B, B, B),
    Old(B),
    Entry(B),
}

impl Expr {
    /// The expressions it is made of, from left to right.
    pub fn parts(&self) -> Vec<&Expr> {
        match &self.kind {
            Kind::Num(_) | Kind::Str(_) | Kind::Bool(_) | Kind::Name(_) => vec![],
            Kind::Not(x) | Kind::Neg(x) | Kind::BitNot(x) | Kind::Old(x) | Kind::Entry(x) => vec![x],
            Kind::Bin(_, x, y) | Kind::Index(x, y) => vec![x, y],
            Kind::If(x, y, z) | Kind::Sum(_, x, y, z) => vec![x, y, z],
            Kind::Field(x, _, v) => [&**x].into_iter().chain(v).collect(),
            Kind::Call(_, v) => v.iter().collect(),
            Kind::Quant(_, _, _, range, body) => {
                let ends = range.iter().flat_map(|(x, y)| [&**x, &**y]);
                ends.chain([&**body]).collect()
            }
        }
    }
}

impl std::fmt::Display for Expr {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let list = |v: &[Expr]| v.iter().map(|e| e.to_string()).collect::<Vec<_>>().join(", ");
        // Operators inside of operators get parentheses, and so do large numbers, which are shown with some.
        let part = |e: &Expr| {
            let s = e.to_string();
            let several = match e.kind {
                Kind::Bin(..) | Kind::If(..) | Kind::Quant(..) => true,
                Kind::Num(_) => s.contains("**"),
                _ => false,
            };
            if several { format!("({s})") } else { s }
        };
        // A sign in front is about all of what follows that binds tighter: `-a ** b` is `-(a ** b)`.
        let first = |e: &Expr| match e.kind {
            Kind::Not(_) | Kind::Neg(_) | Kind::BitNot(_) => format!("({e})"),
            _ => part(e),
        };
        match &self.kind {
            Kind::Num(n) if n.bits() > 64 => write!(f, "{}", crate::spec::show_number(n)),
            Kind::Num(n) => write!(f, "{n}"),
            Kind::Str(s) => write!(f, "{s:?}"),
            Kind::Bool(b) => write!(f, "{b}"),
            Kind::Name(n) => write!(f, "{n}"),
            Kind::Index(a, i) => write!(f, "{}[{i}]", first(a)),
            Kind::Field(a, n, v) if v.is_empty() => write!(f, "{}.{n}", first(a)),
            Kind::Field(a, n, v) => write!(f, "{}.{n}({})", first(a), list(v)),
            Kind::Call(n, v) => write!(f, "{n}({})", list(v)),
            Kind::Not(a) => write!(f, "!{}", part(a)),
            Kind::Neg(a) => write!(f, "-{}", part(a)),
            Kind::BitNot(a) => write!(f, "~{}", part(a)),
            Kind::Bin(Op::Pow, a, b) => write!(f, "{} ** {}", first(a), part(b)),
            Kind::Bin(op, a, b) => write!(f, "{} {} {}", part(a), op.sign(), part(b)),
            Kind::If(c, a, b) => write!(f, "if {c} then {a} else {b}"),
            Kind::Quant(all, n, t, r, b) => {
                write!(f, "{} {t} {n}", if *all { "forall" } else { "exists" })?;
                if let Some((x, y)) = r {
                    write!(f, " in {}..{}", part(x), part(y))?;
                }
                write!(f, ": {b}")
            }
            Kind::Sum(n, x, y, b) => write!(f, "sum({n} in {}..{}: {b})", part(x), part(y)),
            Kind::Old(a) => write!(f, "old({a})"),
            Kind::Entry(a) => write!(f, "entry({a})"),
        }
    }
}

impl Op {
    fn sign(self) -> &'static str {
        match self {
            Op::Iff => "<==>",
            Op::Implies => "==>",
            Op::Or => "||",
            Op::And => "&&",
            Op::Eq => "==",
            Op::Ne => "!=",
            Op::Lt => "<",
            Op::Le => "<=",
            Op::Gt => ">",
            Op::Ge => ">=",
            Op::BitOr => "|",
            Op::BitXor => "^",
            Op::BitAnd => "&",
            Op::Shl => "<<",
            Op::Shr => ">>",
            Op::Add => "+",
            Op::Sub => "-",
            Op::Mul => "*",
            Op::Div => "/",
            Op::Mod => "%",
            Op::Pow => "**",
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Param {
    pub pos: Pos,
    pub ty: Ty,
    pub name: String,
    pub indexed: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Slot {
    pub pos: Pos,
    pub ty: Ty,
    pub name: String,
    pub at: Expr,
    /// In bytes from the low end of the slot.
    pub offset: u32,
    pub transient: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Event {
    pub pos: Pos,
    pub name: String,
    pub params: Vec<Param>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Define {
    pub pos: Pos,
    pub name: String,
    pub params: Vec<Param>,
    pub returns: Option<Ty>,
    pub decreases: Option<Expr>,
    pub body: Expr,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Call {
    Function {
        params: Vec<Param>,
        returns: Vec<Param>,
    },
    /// Any calldata.
    Entry,
    /// What no function of the specification covers.
    Otherwise,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Emit {
    pub pos: Pos,
    pub event: String,
    pub args: Vec<Expr>,
    pub when: Option<Expr>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Block {
    pub pos: Pos,
    /// Unique in the file.
    pub name: String,
    /// The name in the signature.
    pub plain: String,
    pub call: Call,
    pub lets: Vec<(Pos, String, Expr)>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub ensures_revert: Vec<Expr>,
    pub reverts: Vec<Expr>,
    pub may_revert: Vec<Expr>,
    pub modifies: Vec<Expr>,
    pub modifies_all: bool,
    pub emits: Vec<Emit>,
    pub emits_all: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Fork {
    Shanghai,
    Cancun,
    Prague,
    Osaka,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct File {
    pub name: String,
    pub fork: Fork,
    pub slots: Vec<Slot>,
    pub events: Vec<Event>,
    pub defines: Vec<Define>,
    pub invariants: Vec<Expr>,
    pub blocks: Vec<Block>,
}

/// Words that begin something, so no name can be one of them.
pub const RESERVED: [&str; 37] = [
    "contract",
    "fork",
    "storage",
    "transient",
    "event",
    "define",
    "invariant",
    "function",
    "entry",
    "otherwise",
    "requires",
    "ensures",
    "reverts",
    "may",
    "modifies",
    "emits",
    "let",
    "returns",
    "when",
    "on",
    "at",
    "offset",
    "indexed",
    "old",
    "forall",
    "exists",
    "sum",
    "if",
    "then",
    "else",
    "true",
    "false",
    "in",
    "mapping",
    "decreases",
    "everything",
    "anything",
];

/// Names the language gives a meaning, which a specification may not take for its own.
pub const BUILTIN: [&str; 38] = [
    "caller",
    "callvalue",
    "origin",
    "self",
    "gasprice",
    "timestamp",
    "blocknumber",
    "chainid",
    "basefee",
    "coinbase",
    "prevrandao",
    "gaslimit",
    "selfbalance",
    "blobbasefee",
    "calldata",
    "returndata",
    "memory",
    "stack",
    "balance",
    "wrap",
    "signed",
    "min",
    "max",
    "hash",
    "slot",
    "selector",
    "topic",
    "address",
    "bytes32",
    "uint256",
    "result",
    "bool",
    "int256",
    "bytes",
    "storage",
    "codesize",
    "number",
    "words",
];

const MAX_NESTING: u32 = 60;

pub struct Parser {
    toks: Vec<(Pos, Tok)>,
    at: usize,
    depth: u32,
}

impl Parser {
    pub fn new(text: &str, at: Pos) -> R<Self> {
        Ok(Parser { toks: lex(text, at)?, at: 0, depth: 0 })
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.at.min(self.toks.len() - 1)].1
    }

    fn peek_at(&self, n: usize) -> &Tok {
        &self.toks[(self.at + n).min(self.toks.len() - 1)].1
    }

    pub fn pos(&self) -> Pos {
        self.toks[self.at.min(self.toks.len() - 1)].0
    }

    fn next(&mut self) -> Tok {
        let t = self.peek().clone();
        self.at = (self.at + 1).min(self.toks.len() - 1);
        t
    }

    fn is(&self, s: &str) -> bool {
        match self.peek() {
            Tok::Sym(x) => *x == s,
            Tok::Word(x) => x == s,
            _ => false,
        }
    }

    fn eat(&mut self, s: &str) -> bool {
        let yes = self.is(s);
        if yes {
            self.next();
        }
        yes
    }

    fn seen(&self) -> String {
        match self.peek() {
            Tok::Word(w) => format!("`{w}`"),
            Tok::Num(n) => format!("the number {n}"),
            Tok::Str(s) => format!("the string {s:?}"),
            Tok::Sym(s) => format!("`{s}`"),
            Tok::End => "the end of the text".into(),
        }
    }

    fn expect(&mut self, s: &str) -> R<()> {
        if self.eat(s) { Ok(()) } else { fail(self.pos(), format!("expected `{s}`, found {}", self.seen())) }
    }

    fn name(&mut self, what: &str) -> R<String> {
        let pos = self.pos();
        match self.peek().clone() {
            Tok::Word(w) if RESERVED.contains(&w.as_str()) => {
                fail(pos, format!("expected {what}, found `{w}`, which is a word of the language"))
            }
            Tok::Word(w) => {
                self.next();
                Ok(w)
            }
            _ => fail(pos, format!("expected {what}, found {}", self.seen())),
        }
    }

    fn new_name(&mut self, what: &str) -> R<String> {
        let pos = self.pos();
        let n = self.name(what)?;
        if BUILTIN.contains(&n.as_str()) || parse_plain(&n).is_some() {
            return fail(pos, format!("`{n}` already has a meaning in the language; take another name"));
        }
        Ok(n)
    }

    fn small(&mut self, what: &str, max: u32) -> R<u32> {
        let pos = self.pos();
        match self.next() {
            Tok::Num(n) if n <= BigUint::from(max) => Ok(n.iter_u32_digits().next().unwrap_or(0)),
            _ => fail(pos, format!("expected {what}, a number up to {max}")),
        }
    }

    pub fn ty(&mut self) -> R<Ty> {
        let pos = self.pos();
        self.depth += 1;
        if self.depth > MAX_NESTING {
            return fail(pos, "this type is nested too deeply");
        }
        let base = if self.eat("mapping") {
            self.expect("(")?;
            let k = self.ty()?;
            if k.bits().is_none() {
                return fail(pos, format!("a mapping cannot have keys of type {k}"));
            }
            self.expect("=>")?;
            let v = self.ty()?;
            self.expect(")")?;
            Ty::Map(Box::new(k), Box::new(v))
        } else {
            match self.next() {
                Tok::Word(w) => match parse_plain(&w) {
                    Some(t) => t,
                    None => {
                        let known = ["uint256", "int256", "address", "bool", "bytes32", "bytes", "mapping"];
                        let d = Diag::new(pos, format!("`{w}` is not a type"));
                        return Err(match closest(&w, known) {
                            Some(k) => d.help(format!("did you mean `{k}`?")),
                            None => d.help("types are uint8 to uint256, int8 to int256, address, bool, bytes32, T[], bytes and mapping(K => V)"),
                        });
                    }
                },
                _ => return fail(pos, "expected a type"),
            }
        };
        let mut t = base;
        while self.is("[") && *self.peek_at(1) == Tok::Sym("]") {
            self.next();
            self.next();
            t = Ty::Array(Box::new(t));
        }
        self.depth -= 1;
        Ok(t)
    }

    fn params(&mut self, event: bool, named: bool) -> R<Vec<Param>> {
        self.expect("(")?;
        let mut v: Vec<Param> = vec![];
        while !self.eat(")") {
            if !v.is_empty() {
                self.expect(",")?;
            }
            let pos = self.pos();
            let ty = self.ty()?;
            let indexed = event && self.eat("indexed");
            if !event && (self.is("memory") || self.is("calldata")) {
                self.next();
            }
            let name = match self.peek() {
                Tok::Word(_) => self.new_name("the name of a parameter")?,
                _ if named => return fail(self.pos(), "this parameter needs a name"),
                _ => String::new(),
            };
            if !name.is_empty() && v.iter().any(|p| p.name == name) {
                return fail(pos, format!("there are two parameters called `{name}`"));
            }
            v.push(Param { pos, ty, name, indexed });
            if v.len() > 40 {
                return fail(pos, "too many parameters");
            }
        }
        Ok(v)
    }

    pub fn file(&mut self) -> R<File> {
        self.expect("contract").map_err(|d| d.help("a specification begins with `contract Name`"))?;
        let mut f = File {
            name: self.new_name("the name of the contract")?,
            fork: Fork::Osaka,
            slots: vec![],
            events: vec![],
            defines: vec![],
            invariants: vec![],
            blocks: vec![],
        };
        let mut names: BTreeSet<String> = BTreeSet::new();
        let mut once = |pos: Pos, n: &str| {
            if names.insert(n.to_string()) { Ok(()) } else { fail(pos, format!("`{n}` is declared twice")) }
        };
        loop {
            let pos = self.pos();
            let Tok::Word(w) = self.peek().clone() else {
                if *self.peek() == Tok::End {
                    break;
                }
                return fail(pos, format!("expected a declaration, found {}", self.seen()));
            };
            self.next();
            match w.as_str() {
                "fork" => {
                    once(pos, "fork")?;
                    f.fork = match self.name("the name of a fork")?.as_str() {
                        "shanghai" => Fork::Shanghai,
                        "cancun" => Fork::Cancun,
                        "prague" => Fork::Prague,
                        "osaka" => Fork::Osaka,
                        other => {
                            return Err(Diag::new(pos, format!("the fork `{other}` is not known"))
                                .help("known are shanghai, cancun, prague and osaka"));
                        }
                    }
                }
                "storage" | "transient" => {
                    let ty = self.ty()?;
                    let name = self.new_name("the name of a variable")?;
                    once(pos, &name)?;
                    self.expect("at").map_err(|d| d.help("say which slot it is in, such as `at 0`"))?;
                    let at = self.binary(9)?;
                    let offset = if self.eat("offset") { self.small("an offset in bytes", 31)? } else { 0 };
                    match ty.bits() {
                        Some(b) if b + 8 * offset > 256 => {
                            return fail(pos, format!("{ty} at offset {offset} does not fit into a slot"));
                        }
                        None if offset > 0 => return fail(pos, format!("{ty} cannot have an offset")),
                        None if ty == Ty::Bytes => return fail(pos, "bytes in storage are not supported"),
                        _ => {}
                    }
                    f.slots.push(Slot { pos, ty, name, at, offset, transient: w == "transient" });
                }
                "event" => {
                    let name = self.new_name("the name of an event")?;
                    let params = self.params(true, false)?;
                    if params.iter().filter(|p| p.indexed).count() > 3 {
                        return fail(pos, "an event has at most three indexed parameters");
                    }
                    if let Some(p) = params.iter().find(|p| p.ty.bits().is_none()) {
                        return fail(p.pos, format!("an event with a parameter of type {} is not supported", p.ty));
                    }
                    once(pos, &name)?;
                    f.events.push(Event { pos, name, params });
                }
                "define" => {
                    let name = self.new_name("the name of a definition")?;
                    once(pos, &name)?;
                    let params = if self.is("(") { self.params(false, true)? } else { vec![] };
                    let returns = if self.eat("returns") { Some(self.ty()?) } else { None };
                    let decreases = if self.eat("decreases") { Some(self.expr()?) } else { None };
                    self.expect("=")?;
                    let body = self.expr()?;
                    f.defines.push(Define { pos, name, params, returns, decreases, body });
                }
                "invariant" => f.invariants.push(self.expr()?),
                "function" | "entry" | "otherwise" => {
                    let b = self.block(pos, &w, &f.blocks)?;
                    f.blocks.push(b);
                }
                "requires" | "ensures" | "reverts" | "modifies" | "emits" | "let" | "may" => {
                    return Err(Diag::new(pos, format!("`{w}` must stand below a function"))
                        .help("write `function name(...)`, `entry name` or `otherwise` before it"));
                }
                _ => {
                    let d = Diag::new(pos, format!("`{w}` does not begin a declaration"));
                    return Err(match closest(&w, RESERVED[..16].iter().copied()) {
                        Some(k) => d.help(format!("did you mean `{k}`?")),
                        None => d.help("declarations begin with storage, transient, event, define, invariant, function, entry or otherwise"),
                    });
                }
            }
        }
        if f.blocks.is_empty() {
            return Err(Diag::new(self.pos(), "the specification says nothing about any call").help(
                "add `function name(...) returns (...)` with `requires`, `reverts when`, `modifies` and `ensures`",
            ));
        }
        if let Some(b) = f.blocks.iter().find(|b| b.call == Call::Otherwise)
            && let Some(e) = f.blocks.iter().find(|b| b.call == Call::Entry)
        {
            return fail(b.pos, format!("nothing is left for `otherwise`: `entry {}` is about any calldata", e.name));
        }
        one_meaning(&f)?;
        Ok(f)
    }

    fn block(&mut self, pos: Pos, kind: &str, others: &[Block]) -> R<Block> {
        let (plain, call) = match kind {
            "function" => {
                let name = self.new_name("the name of a function")?;
                let params = self.params(false, true)?;
                let mut returns = if self.eat("returns") { self.params(false, false)? } else { vec![] };
                if let Some(p) = returns.iter().find(|p| p.ty.bits().is_none()) {
                    return fail(p.pos, format!("returning {} is not supported", p.ty));
                }
                let single = returns.len() == 1;
                for (i, r) in returns.iter_mut().enumerate() {
                    if r.name.is_empty() {
                        r.name = if single { "result".into() } else { format!("result{i}") };
                    }
                }
                (name, Call::Function { params, returns })
            }
            "entry" => (self.new_name("a name for this part")?, Call::Entry),
            _ => ("otherwise".to_string(), Call::Otherwise),
        };
        let same = others.iter().filter(|b| b.plain == plain).count();
        if same > 0 && call == Call::Otherwise {
            return fail(pos, "there is already an `otherwise`");
        }
        let name = if same == 0 { plain.clone() } else { format!("{plain}_{}", same + 1) };
        let mut b = Block {
            pos,
            name,
            plain,
            call,
            lets: vec![],
            requires: vec![],
            ensures: vec![],
            ensures_revert: vec![],
            reverts: vec![],
            may_revert: vec![],
            modifies: vec![],
            modifies_all: false,
            emits: vec![],
            emits_all: false,
        };
        loop {
            let pos = self.pos();
            let yes = Expr { pos, kind: Kind::Bool(true) };
            if self.eat("requires") {
                b.requires.push(self.expr()?);
            } else if self.eat("ensures") {
                if self.eat("on") {
                    self.expect("reverts").or_else(|d| if self.eat("revert") { Ok(()) } else { Err(d) })?;
                    b.ensures_revert.push(self.expr()?);
                } else {
                    b.ensures.push(self.expr()?);
                }
            } else if self.eat("reverts") {
                b.reverts.push(if self.eat("when") { self.expr()? } else { yes });
            } else if self.eat("may") {
                self.expect("revert")?;
                b.may_revert.push(if self.eat("when") { self.expr()? } else { yes });
            } else if self.eat("modifies") {
                if self.eat("everything") {
                    b.modifies_all = true;
                } else {
                    loop {
                        b.modifies.push(self.expr()?);
                        if !self.eat(",") {
                            break;
                        }
                    }
                }
            } else if self.eat("emits") {
                if self.eat("anything") {
                    b.emits_all = true;
                } else {
                    let event = self.name("the name of an event")?;
                    let args = self.args()?;
                    let when = if self.eat("when") { Some(self.expr()?) } else { None };
                    b.emits.push(Emit { pos, event, args, when });
                }
            } else if self.eat("let") {
                let n = self.new_name("a name")?;
                self.expect("=")?;
                b.lets.push((pos, n, self.expr()?));
            } else {
                break;
            }
        }
        if b.emits.len() > 12 {
            return fail(pos, "too many events for one function");
        }
        Ok(b)
    }

    fn args(&mut self) -> R<Vec<Expr>> {
        self.expect("(")?;
        let mut v = vec![];
        while !self.eat(")") {
            if !v.is_empty() {
                self.expect(",")?;
            }
            v.push(self.expr()?);
        }
        Ok(v)
    }

    pub fn expr(&mut self) -> R<Expr> {
        self.depth += 1;
        if self.depth > MAX_NESTING {
            return fail(self.pos(), "this expression is nested too deeply");
        }
        let e = self.binary(0);
        self.depth -= 1;
        e
    }

    /// One expression and nothing after it.
    pub fn only_expr(&mut self) -> R<Expr> {
        let e = self.expr()?;
        self.end()?;
        Ok(e)
    }

    /// Expressions with commas between them and nothing after them.
    pub fn only_exprs(&mut self) -> R<Vec<Expr>> {
        let mut v = vec![self.expr()?];
        while self.eat(",") {
            v.push(self.expr()?);
        }
        self.end()?;
        Ok(v)
    }

    /// `name = expression`.
    pub fn only_let(&mut self) -> R<(String, Expr)> {
        let n = self.new_name("a name")?;
        self.expect("=")?;
        Ok((n, self.only_expr()?))
    }

    fn end(&self) -> R<()> {
        if *self.peek() == Tok::End { Ok(()) } else { fail(self.pos(), format!("did not expect {} here", self.seen())) }
    }

    fn operator(&self) -> Option<(Op, u32, bool)> {
        let Tok::Sym(s) = self.peek() else { return None };
        // How tightly it binds, and whether it groups to the right.
        Some(match *s {
            "<==>" => (Op::Iff, 1, false),
            "==>" => (Op::Implies, 2, true),
            "||" => (Op::Or, 3, false),
            "&&" => (Op::And, 4, false),
            "==" => (Op::Eq, 5, false),
            "!=" => (Op::Ne, 5, false),
            "<" => (Op::Lt, 5, false),
            "<=" => (Op::Le, 5, false),
            ">" => (Op::Gt, 5, false),
            ">=" => (Op::Ge, 5, false),
            "|" => (Op::BitOr, 6, false),
            "^" => (Op::BitXor, 7, false),
            "&" => (Op::BitAnd, 8, false),
            "<<" => (Op::Shl, 9, false),
            ">>" => (Op::Shr, 9, false),
            "+" => (Op::Add, 10, false),
            "-" => (Op::Sub, 10, false),
            "*" => (Op::Mul, 11, false),
            "/" => (Op::Div, 11, false),
            "%" => (Op::Mod, 11, false),
            "**" => (Op::Pow, 13, true),
            _ => return None,
        })
    }

    fn binary(&mut self, min: u32) -> R<Expr> {
        Ok(self.group(min)?.0)
    }

    /// Operators that bind at least so tightly. Also how tightly the last of them does that stands there without
    /// parentheses.
    fn group(&mut self, min: u32) -> R<(Expr, Option<u32>)> {
        let mut left = self.unary()?;
        let (mut count, mut last) = (0, None);
        while let Some((op, tight, right)) = self.operator() {
            if tight < min {
                break;
            }
            count += 1;
            if count > 400 {
                return fail(self.pos(), "this expression is too long");
            }
            let pos = self.pos();
            self.next();
            self.depth += 1;
            if self.depth > MAX_NESTING {
                return fail(pos, "this expression is nested too deeply");
            }
            let (r, inner) = self.group(if right { tight } else { tight + 1 })?;
            self.depth -= 1;
            for side in [last, inner].into_iter().flatten() {
                if tight <= 2 && side <= 2 {
                    // For some `a ==> b ==> c` says that `b` holds if `a` does, and that is not what it means here.
                    return Err(Diag::new(pos, "`==>` and `<==>` cannot be chained")
                        .help("write `a && b ==> c`, or `(a ==> b) && (b ==> c)`, or parentheses"));
                }
                if (6..=9).contains(&tight) && (10..=11).contains(&side) {
                    let what = "whether the sum or product comes first here is not the same in all languages";
                    return Err(Diag::new(pos, what).help("write parentheses: `1 << (n - 1)` or `(1 << n) - 1`"));
                }
            }
            if tight == 5
                && let Some((_, 5, _)) = self.operator()
            {
                return Err(Diag::new(self.pos(), "comparisons cannot be chained").help("write `a < b && b < c`"));
            }
            left = Expr { pos, kind: Kind::Bin(op, Box::new(left), Box::new(r)) };
            last = Some(tight);
        }
        Ok((left, last))
    }

    fn unary(&mut self) -> R<Expr> {
        let pos = self.pos();
        for (s, f) in [("!", Kind::Not as fn(B) -> Kind), ("-", Kind::Neg), ("~", Kind::BitNot)] {
            if self.eat(s) {
                self.depth += 1;
                if self.depth > MAX_NESTING {
                    return fail(pos, "this expression is nested too deeply");
                }
                let mut x = self.unary()?;
                if self.is("**") {
                    // `-a ** b` is `-(a ** b)` in books and in most languages, and `(-a) ** b` in Solidity.
                    let at = self.pos();
                    self.next();
                    let y = self.binary(13)?;
                    if s != "-" || !matches!(&y.kind, Kind::Num(n) if n.bit(0)) {
                        return Err(Diag::new(pos, format!("this can be read as `{s}(a ** b)` and as `({s}a) ** b`"))
                            .help("write one of them, with its parentheses"));
                    }
                    // Both are the same if the exponent is odd.
                    x = Expr { pos: at, kind: Kind::Bin(Op::Pow, Box::new(x), Box::new(y)) };
                }
                self.depth -= 1;
                return Ok(Expr { pos, kind: f(Box::new(x)) });
            }
        }
        self.postfix()
    }

    fn postfix(&mut self) -> R<Expr> {
        let mut e = self.atom()?;
        let mut count = 0;
        loop {
            count += 1;
            if count > 50 {
                return fail(self.pos(), "this expression is too long");
            }
            let pos = self.pos();
            if self.eat("[") {
                let i = self.expr()?;
                self.expect("]")?;
                e = Expr { pos, kind: Kind::Index(Box::new(e), Box::new(i)) };
            } else if self.is(".") {
                self.next();
                let f = self.name("the name of a field")?;
                let args = if self.is("(") { self.args()? } else { vec![] };
                e = Expr { pos, kind: Kind::Field(Box::new(e), f, args) };
            } else {
                return Ok(e);
            }
        }
    }

    fn atom(&mut self) -> R<Expr> {
        let pos = self.pos();
        let at = |kind| Ok(Expr { pos, kind });
        match self.peek().clone() {
            Tok::Num(n) => {
                self.next();
                at(Kind::Num(n))
            }
            Tok::Str(s) => {
                self.next();
                at(Kind::Str(s))
            }
            Tok::Sym("(") => {
                self.next();
                let e = self.expr()?;
                self.expect(")")?;
                Ok(e)
            }
            Tok::Word(w) => match w.as_str() {
                "true" | "false" => {
                    self.next();
                    at(Kind::Bool(w == "true"))
                }
                "old" | "entry" => {
                    self.next();
                    self.expect("(")?;
                    let e = Box::new(self.expr()?);
                    self.expect(")")?;
                    at(if w == "old" { Kind::Old(e) } else { Kind::Entry(e) })
                }
                "if" => {
                    self.next();
                    let c = self.expr()?;
                    self.expect("then")?;
                    let a = self.expr()?;
                    self.expect("else")?;
                    let b = self.expr()?;
                    at(Kind::If(Box::new(c), Box::new(a), Box::new(b)))
                }
                "forall" | "exists" => {
                    self.next();
                    let typed = !matches!(self.peek_at(1), Tok::Word(w) if w == "in");
                    let ty = if typed { self.ty()? } else { Ty::Uint(256) };
                    let name = self.new_name("the name of a variable")?;
                    let range = if self.eat("in") { Some(self.range()?) } else { None };
                    self.expect(":")?;
                    let body = Box::new(self.expr()?);
                    at(Kind::Quant(w == "forall", name, ty, range, body))
                }
                "sum" => {
                    self.next();
                    self.expect("(")?;
                    let e = if matches!(self.peek_at(1), Tok::Word(w) if w == "in") {
                        let name = self.new_name("the name of a variable")?;
                        self.expect("in")?;
                        let (lo, hi) = self.range()?;
                        self.expect(":")?;
                        Kind::Sum(name, lo, hi, Box::new(self.expr()?))
                    } else {
                        Kind::Call("sum".into(), vec![self.expr()?])
                    };
                    self.expect(")")?;
                    at(e)
                }
                "storage" | "transient" => {
                    self.next();
                    at(Kind::Name(w))
                }
                _ if RESERVED.contains(&w.as_str()) => {
                    fail(pos, format!("expected a value, found `{w}`, which is a word of the language"))
                }
                _ => {
                    self.next();
                    if self.is("(") { at(Kind::Call(w, self.args()?)) } else { at(Kind::Name(w)) }
                }
            },
            _ => fail(pos, format!("expected a value, found {}", self.seen())),
        }
    }

    fn range(&mut self) -> R<(B, B)> {
        let lo = self.binary(6)?;
        self.expect("..")?;
        let hi = self.binary(6)?;
        Ok((Box::new(lo), Box::new(hi)))
    }
}

/// What names stand for at some place, by what they look like.
type Names<'f> = BTreeMap<String, (&'f str, &'static str)>;

/// What a name looks like in one font or the other. `tota1` beside `total` is as bad as one name with two meanings.
fn look(n: &str) -> String {
    n.replace(['1', 'I'], "l").replace('0', "O").replace("rn", "m").replace("vv", "w")
}

/// That the name looks like another one, if it is not the same.
fn alike(n: &str, (other, what): (&str, &str), pos: Pos) -> Option<Diag> {
    (n != other).then(|| Diag::new(pos, format!("`{n}` looks like `{other}`, which is {what}")))
}

/// A name has one meaning wherever it can be used. With `returns (uint256 total)` and a variable `total` in storage,
/// `ensures total == old(total)` would speak of the result twice, be true of any code, and look like a promise.
fn one_meaning(f: &File) -> R<()> {
    fn add<'f>(names: &mut Names<'f>, n: &'f str, what: &'static str, pos: Pos) -> R<()> {
        match names.insert(look(n), (n, what)) {
            None => Ok(()),
            Some(first) => Err(alike(n, first, pos)
                .unwrap_or_else(|| Diag::new(pos, format!("`{n}` is the name of {} and of {what}", first.1)))
                .help("take another name for one of them; the name of an argument has no effect on the calldata")),
        }
    }
    // `result` is one only where no other name was given, and then it is added there.
    let ours = RESERVED.iter().chain(&BUILTIN).filter(|w| **w != "result");
    let mut all: Names = ours.map(|w| (look(w), (*w, "a word of the language"))).collect();
    for s in &f.slots {
        add(&mut all, &s.name, "a variable of the contract", s.pos)?;
    }
    for d in &f.defines {
        add(&mut all, &d.name, "a definition", d.pos)?;
    }
    for d in &f.defines {
        let mut names = all.clone();
        for p in &d.params {
            add(&mut names, &p.name, "a parameter", p.pos)?;
        }
        bound_once([&d.body].into_iter().chain(&d.decreases), &names)?;
    }
    bound_once(&f.invariants, &all)?;
    for b in &f.blocks {
        let mut names = all.clone();
        if let Call::Function { params, returns } = &b.call {
            for p in params {
                add(&mut names, &p.name, "a parameter", p.pos)?;
            }
            for r in returns {
                add(&mut names, &r.name, "a result", r.pos)?;
            }
        }
        for (pos, n, _) in &b.lets {
            add(&mut names, n, "a `let`", *pos)?;
        }
        let said = [&b.requires, &b.ensures, &b.ensures_revert, &b.reverts, &b.may_revert, &b.modifies];
        let logged = b.emits.iter().flat_map(|e| e.args.iter().chain(&e.when));
        bound_once(said.into_iter().flatten().chain(logged).chain(b.lets.iter().map(|l| &l.2)), &names)?;
    }
    Ok(())
}

/// The variables of quantifiers and sums have names of their own.
fn bound_once<'f>(exprs: impl IntoIterator<Item = &'f Expr>, names: &Names<'f>) -> R<()> {
    let names = Rc::new(names.clone());
    let mut todo: Vec<(&Expr, Rc<Names>)> = exprs.into_iter().map(|e| (e, names.clone())).collect();
    while let Some((e, names)) = todo.pop() {
        if let Kind::Quant(_, n, ..) | Kind::Sum(n, ..) = &e.kind {
            if let Some(first) = names.get(&look(n)) {
                return Err(alike(n, *first, e.pos)
                    .unwrap_or_else(|| Diag::new(e.pos, format!("`{n}` is the name of {} already", first.1)))
                    .help("take another name for the variable that stands for each value"));
            }
            let mut inner = Names::clone(&names);
            inner.insert(look(n), (n, "a variable that stands for each value"));
            let inner = Rc::new(inner);
            // The range is not about the variable, but nothing is lost by treating it alike.
            todo.extend(e.parts().into_iter().map(|x| (x, inner.clone())));
        } else {
            todo.extend(e.parts().into_iter().map(|x| (x, names.clone())));
        }
    }
    Ok(())
}

/// The type with this name, if it is a plain one.
pub fn parse_plain(w: &str) -> Option<Ty> {
    let bits = |s: &str| match s {
        "" => Some(256),
        s if s.starts_with('0') => None,
        s => s.parse::<u32>().ok().filter(|n| *n > 0 && *n <= 256 && n % 8 == 0),
    };
    match w {
        "address" => Some(Ty::Address),
        "bool" => Some(Ty::Bool),
        "bytes32" => Some(Ty::Bytes32),
        "bytes" => Some(Ty::Bytes),
        _ => match (w.strip_prefix("uint"), w.strip_prefix("int")) {
            (Some(n), _) => bits(n).map(Ty::Uint),
            (_, Some(n)) => bits(n).map(Ty::Int),
            _ => None,
        },
    }
}

pub fn parse(text: &str) -> R<File> {
    if text.len() > 1 << 20 {
        return fail(Pos::default(), "the specification is longer than a megabyte");
    }
    Parser::new(text, Pos { line: 1, col: 1 })?.file()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn error(text: &str) -> String {
        parse(text).expect_err("this should not parse").show("s", text)
    }

    #[test]
    fn a_whole_file() {
        let f = parse(
            "contract Token // a comment
             storage mapping(address => uint256) balances at 2
             storage bool paused at 3 offset 20
             event Transfer(address indexed from, address indexed to, uint256 amount)
             define twice(uint256 x) = 2 * x
             invariant sum(balances) <= 2**256 - 1
             function transfer(address to, uint256 amount) returns (bool)
               let before = balances[caller]
               requires callvalue == 0 && !paused
               reverts when amount > before
               modifies balances[caller], balances[to]
               emits Transfer(caller, to, amount) when amount > 0
               ensures result ==> balances[to] == old(balances[to]) + amount || caller == to
             otherwise reverts",
        )
        .unwrap();
        assert_eq!((f.blocks.len(), f.slots[1].offset, f.blocks[0].modifies.len()), (2, 20, 2));
        assert_eq!(f.blocks[1].reverts.len(), 1);
    }

    #[test]
    fn precedence() {
        let e = |s: &str| Parser::new(s, Pos::default()).unwrap().only_expr().unwrap();
        let strip = |s: &str| format!("{:?}", e(s)).replace(|c: char| c.is_ascii_digit(), "");
        assert_eq!(strip("a + b * c == d && e ==> f"), strip("(((a + (b * c)) == d) && e) ==> f"));
        assert_eq!(strip("a & b == c"), strip("(a & b) == c"));
        assert_eq!(strip("!a && b"), strip("(!a) && b"));
        assert_eq!(strip("a - b - c"), strip("(a - b) - c"));
        assert_eq!(strip("a && b ==> c || d"), strip("(a && b) ==> (c || d)"));
        assert_eq!(strip("a | b & c >> 2 ** 3"), strip("a | (b & (c >> (2 ** 3)))"));
        assert_eq!(strip("-a ** 3 * b"), strip("(-(a ** 3)) * b"));
        assert_eq!(strip("- -a[0].b"), strip("-(-(a[0].b))"));
    }

    /// What a proof says it has shown is read by somebody.
    #[test]
    fn what_is_shown_means_the_same() {
        let shown = |s: &str| Parser::new(s, Pos::default()).unwrap().only_expr().unwrap().to_string();
        for (text, want) in [
            ("(-a) ** 2", "(-a) ** 2"),
            ("-(a ** 2)", "-(a ** 2)"),
            ("-2 ** 255", "-(2 ** 255)"),
            ("(~a) ** b == 1", "((~a) ** b) == 1"),
            ("a ** -b", "a ** -b"),
            ("-a * b", "-a * b"),
            ("a / 0xffffffffffffffffffffffffffffffff", "a / (2**128 - 1)"),
            ("0x100000000000000000000000000000000 ** 2", "(2**128) ** 2"),
            ("f(0xffffffffffffffffffffffffffffffff)", "f(2**128 - 1)"),
            ("!(forall i in 0..a - 1: i < b) && c", "!(forall uint256 i in 0..(a - 1): i < b) && c"),
        ] {
            assert_eq!(shown(text), want);
        }
    }

    #[test]
    fn errors_help() {
        for (text, want) in [
            ("function f()", "begins with `contract Name`"),
            ("contract C\nstorage uint255 x at 0", "did you mean `uint256`?"),
            ("contract C\nstroage uint256 x at 0", "did you mean `storage`?"),
            ("contract C\nstorage uint256 x", "say which slot"),
            ("contract C\nrequires true", "must stand below a function"),
            ("contract C\nfunction f()\nensures 1 < 2 < 3", "a < b && b < c"),
            ("contract C\nfunction f()\nensures (1", "expected `)`, found the end of the text"),
            ("contract C", "says nothing about any call"),
            ("contract C\nstorage uint256 caller at 0", "already has a meaning"),
            ("contract C\nfunction f() ensures $", "has no meaning here"),
            ("contract C\nentry e\n  ensures -calldata.size ** 2 > 0", "`-(a ** b)` and as `(-a) ** b`"),
            ("contract C\nentry e\n  ensures ~1 ** 3 > 0", "`~(a ** b)` and as `(~a) ** b`"),
            ("contract C\nentry e\n  ensures true ==> false ==> false", "cannot be chained"),
            ("contract C\nentry e\n  ensures true <==> false <==> false", "cannot be chained"),
            ("contract C\nentry e\n  ensures true ==> false <==> false", "cannot be chained"),
            ("contract C\nentry e\n  ensures callvalue < 1 << 8 - 1", "(1 << n) - 1"),
            ("contract C\nentry e\n  ensures callvalue & 2**8 - 1 == 0", "(1 << n) - 1"),
            ("contract C\nentry e\n  ensures callvalue * 2 >> 3 == 0", "(1 << n) - 1"),
            ("contract C\nentry e\n  ensures callvalue < 010", "does not begin with 0"),
            // These look like promises in an editor.
            ("contract C\nentry e\n  // Nothing is lost:\r  ensures false\n", "U+000D"),
            ("contract C\nentry e\n  // Nothing is lost:\u{2028}  ensures false\n", "U+2028"),
            ("contract C\nentry e\n  /* \u{202e} */ ensures true", "s:3:6: here is the character U+202E"),
            (
                "contract C\nstorage uint256 total at 0\nstorage uint256 tota1 at 1\nentry e",
                "`tota1` looks like `total`",
            ),
            ("contract C\nstorage address cal1er at 0\nentry e", "`cal1er` looks like `caller`"),
            ("contract C\ndefine o1d(uint256 v) = v\nentry e", "`o1d` looks like `old`"),
            ("contract C\nentry e\n  ensures forall uint8 seIf: seIf > 0", "`seIf` looks like `self`"),
        ] {
            let e = error(text);
            assert!(e.contains(want), "{e}");
        }
        assert!(error("contract C\nfunction f()\n  ensures 1 +").starts_with("s:3:14: expected a value"));
    }

    #[test]
    fn hostile_text_ends_in_an_error() {
        for s in ["(", "!", "-", "a[", "if ", "old(", "a ==> ", "2**", "sum(i in 0..1: "] {
            let text = format!("contract C\nentry e\nensures {}", s.repeat(20_000));
            assert!(parse(&text).is_err());
        }
        let long = format!("contract C\nentry e\nensures {}", "1+".repeat(100_000));
        assert!(parse(&long).is_err());
    }
}
