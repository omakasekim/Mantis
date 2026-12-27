//! Writes formulas as SMT-LIB 2 without quantifiers and asks z3, which runs as a process of its own with a
//! limit on time, memory and output.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::io::{Read as _, Write as _};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

use mantis_core::{Failure, Trusted, sha256};
use num_bigint::BigUint;

use crate::term::{Arena, Bin, Fun, Node, Sort, T, children};

/// How to write products and quotients of two unknown numbers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// As functions of which only the added facts are known.
    Open,
    /// As the solver's own operations.
    Exact,
}

pub struct Script {
    pub text: String,
    /// The terms asked for, in the order of the answer.
    pub wanted: Vec<T>,
    /// Whether products or quotients were left open.
    pub open: bool,
    /// Whether it multiplies or divides bit by bit, which takes much time and memory.
    pub hard: bool,
}

fn sort_name(s: Sort) -> String {
    match s {
        Sort::Bool => "Bool".into(),
        Sort::Bv(w) => format!("(_ BitVec {w})"),
        Sort::Bytes => "(Array (_ BitVec 256) (_ BitVec 8))".into(),
        Sort::Words => "(Array (_ BitVec 256) (_ BitVec 256))".into(),
    }
}

fn constant(v: &BigUint, w: u32) -> String {
    if w.is_multiple_of(4) {
        format!("#x{:0>1$}", v.to_str_radix(16), w as usize / 4)
    } else {
        format!("#b{:0>1$}", v.to_str_radix(2), w as usize)
    }
}

struct Writer<'a> {
    a: &'a Arena,
    mode: Mode,
    out: String,
    declared: BTreeSet<String>,
    /// Places where bytes of an array that is only read at fixed places are cut into variables.
    cuts: HashMap<T, Vec<u64>>,
    open: bool,
    hard: bool,
}

/// The formulas as a script that ends in `check-sat` and, if values are wanted, `get-value`.
pub fn script(a: &Arena, asserts: &[T], mode: Mode, wanted: bool) -> Script {
    let (out, declared, cuts) = (String::new(), BTreeSet::new(), HashMap::new());
    let mut w = Writer { a, mode, out, declared, cuts, open: false, hard: false };
    // Bodies of sums and statements about all values are not written, only their names.
    let mut seen = BTreeSet::new();
    let mut todo = asserts.to_vec();
    while let Some(t) = todo.pop() {
        if seen.insert(t) {
            match &*a.node(t) {
                Node::Forall(..) => {}
                Node::Sum(_, _, lo, hi) => todo.extend([*lo, *hi]),
                n => todo.extend(children(n)),
            }
        }
    }
    w.out.push_str("(set-option :produce-models true)\n(set-logic QF_AUFBV)\n");
    w.plan_reads(&seen);
    for t in &seen {
        w.define(*t);
    }
    for t in asserts {
        let _ = writeln!(w.out, "(assert t{})", t.0);
    }
    w.out.push_str("(check-sat)\n");
    let mut list = vec![];
    if wanted {
        for t in &seen {
            let node = a.node(*t);
            let keep = match &*node {
                Node::Var(_, Sort::Bytes | Sort::Words) => false,
                Node::Var(..) | Node::Read(..) | Node::Select(..) | Node::App(..) | Node::MapSum(..) => true,
                _ => false,
            };
            if keep {
                list.push(*t);
            }
        }
        if !list.is_empty() {
            let names: Vec<String> = list.iter().map(|t| format!("t{}", t.0)).collect();
            let _ = writeln!(w.out, "(get-value ({}))", names.join(" "));
        }
    }
    Script { text: w.out, wanted: list, open: w.open, hard: w.hard }
}

impl Writer<'_> {
    fn plan_reads(&mut self, terms: &BTreeSet<T>) {
        let mut at: BTreeMap<T, Option<BTreeSet<u64>>> = BTreeMap::new();
        for t in terms {
            if let Node::Read(arr, off, n) = &*self.a.node(*t) {
                let e = at.entry(*arr).or_insert_with(|| Some(BTreeSet::new()));
                match (self.a.as_offset(*off), &mut *e) {
                    (Some(o), Some(set)) => {
                        set.insert(o);
                        set.insert(o + u64::from(*n));
                    }
                    _ => *e = None,
                }
            }
        }
        for (arr, set) in at {
            if let Some(set) = set {
                self.cuts.insert(arr, set.into_iter().collect());
            }
        }
    }

    fn declare(&mut self, name: &str, args: &str, sort: &str) {
        if self.declared.insert(name.to_string()) {
            let _ = writeln!(self.out, "(declare-fun {name} ({args}) {sort})");
        }
    }

    fn call(&mut self, name: &str, args: &[T], sort: Sort) -> String {
        let sorts: Vec<String> = args.iter().map(|t| sort_name(self.a.sort(*t))).collect();
        self.declare(name, &sorts.join(" "), &sort_name(sort));
        if args.is_empty() {
            return name.to_string();
        }
        format!("({name} {})", self.list(args))
    }

    fn list(&self, ts: &[T]) -> String {
        ts.iter().map(|t| format!("t{}", t.0)).collect::<Vec<_>>().join(" ")
    }

    fn define(&mut self, t: T) {
        let a = self.a;
        let sort = a.sort(t);
        let node = a.node(t);
        let n = |t: &T| format!("t{}", t.0);
        let text = match &*node {
            Node::Bool(b) => b.to_string(),
            Node::Const(v, w) => constant(v, *w),
            Node::Var(id, s) => {
                let name: String =
                    a.var_name(*id).chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
                if self.cuts.contains_key(&t) {
                    return;
                }
                let name = format!("v{id}_{name}");
                self.declare(&name, "", &sort_name(*s));
                name
            }
            Node::Bound(..) | Node::Zeros | Node::Data(_) => return self.unknown(t, sort),
            Node::MemStore(..) | Node::MemCopy(..) | Node::MemMix(..) => return self.unknown(t, sort),
            Node::Forall(..) => return self.unknown(t, sort),
            Node::Not(x) => format!("(not {})", n(x)),
            Node::And(v) => format!("(and {})", self.list(v)),
            Node::Or(v) => format!("(or {})", self.list(v)),
            Node::Eq(x, y) => format!("(= {} {})", n(x), n(y)),
            Node::Ult(x, y) => format!("(bvult {} {})", n(x), n(y)),
            Node::Slt(x, y) => format!("(bvslt {} {})", n(x), n(y)),
            Node::Ite(c, x, y) => format!("(ite {} {} {})", n(c), n(x), n(y)),
            Node::Bin(op, x, y) => {
                let hard = matches!(op, Bin::UDiv | Bin::URem | Bin::SDiv | Bin::SRem) && a.as_const(*y).is_none();
                let name = match op {
                    Bin::UDiv => "bvudiv",
                    Bin::URem => "bvurem",
                    Bin::SDiv => "bvsdiv",
                    Bin::SRem => "bvsrem",
                    Bin::And => "bvand",
                    Bin::Or => "bvor",
                    Bin::Xor => "bvxor",
                    Bin::Shl => "bvshl",
                    Bin::Lshr => "bvlshr",
                    Bin::Ashr => "bvashr",
                };
                if hard && self.mode == Mode::Open {
                    self.open = true;
                    self.call(&format!("open_{name}_{}", a.width(*x)), &[*x, *y], sort)
                } else {
                    self.hard |= hard;
                    format!("({name} {} {})", n(x), n(y))
                }
            }
            Node::Lin(v, c, w) => {
                let half = BigUint::from(1u8) << (w - 1);
                let mut sum = constant(c, *w);
                for (x, k) in v {
                    let (op, k) =
                        if *k > half { ("bvsub", (BigUint::from(1u8) << *w) - k) } else { ("bvadd", k.clone()) };
                    let part = if k.bits() == 1 { n(x) } else { format!("(bvmul {} {})", constant(&k, *w), n(x)) };
                    sum = format!("({op} {sum} {part})");
                }
                sum
            }
            Node::Prod(x, y) => {
                let (p, q) = (a.width(*x), a.width(*y));
                if self.mode == Mode::Open {
                    self.open = true;
                    self.call(&format!("open_mul_{p}_{q}"), &[*x, *y], sort)
                } else {
                    self.hard = true;
                    format!("(bvmul ((_ zero_extend {q}) {}) ((_ zero_extend {p}) {}))", n(x), n(y))
                }
            }
            Node::Concat(v) => format!("(concat {})", self.list(v)),
            Node::Extract(h, l, x) => match &*a.node(*x) {
                // The low half of a product is cheaper to ask for than the whole.
                Node::Prod(p, q) if *l == 0 && self.mode == Mode::Exact && a.width(*p).max(a.width(*q)) <= h + 1 => {
                    let w = h + 1;
                    let wide = |t: &T| {
                        let k = w - a.width(*t);
                        if k == 0 { n(t) } else { format!("((_ zero_extend {k}) {})", n(t)) }
                    };
                    format!("(bvmul {} {})", wide(p), wide(q))
                }
                _ => format!("((_ extract {h} {l}) {})", n(x)),
            },
            Node::SExt(x, w) => format!("((_ sign_extend {}) {})", w - a.width(*x), n(x)),
            Node::Read(arr, off, len) => match (&*a.node(*arr), self.cuts.get(arr).cloned()) {
                (Node::Var(id, _), Some(cuts)) => {
                    let o = a.as_offset(*off).unwrap_or(0);
                    let end = o + u64::from(*len);
                    let i = cuts.partition_point(|c| *c < o);
                    let mut parts = vec![];
                    for r in cuts[i..].windows(2).take_while(|r| r[1] <= end) {
                        let name = format!("v{id}_at_{}_{}", r[0], r[1] - r[0]);
                        self.declare(&name, "", &sort_name(Sort::Bv(8 * (r[1] - r[0]) as u32)));
                        parts.push(name);
                    }
                    if parts.len() == 1 { parts.remove(0) } else { format!("(concat {})", parts.join(" ")) }
                }
                (Node::Var(..), None) => {
                    let parts: Vec<String> = (0..*len)
                        .map(|i| format!("(select {} (bvadd {} {}))", n(arr), n(off), constant(&i.into(), 256)))
                        .collect();
                    if parts.len() == 1 { parts[0].clone() } else { format!("(concat {})", parts.join(" ")) }
                }
                _ => return self.unknown(t, sort),
            },
            Node::Select(x, i) => format!("(select {} {})", n(x), n(i)),
            Node::Store(x, i, v) => format!("(store {} {} {})", n(x), n(i), n(v)),
            Node::Keccak(v) => {
                let widths: Vec<String> = v.iter().map(|t| a.width(*t).to_string()).collect();
                self.call(&format!("keccak_{}", widths.join("_")), v, sort)
            }
            Node::App(f, v, _) => {
                let name = match f {
                    Fun::Def(i) => format!("def_{i}"),
                    f => format!("{f:?}").to_lowercase(),
                };
                self.call(&name, v, sort)
            }
            Node::Member(s, b, k) => self.call(&format!("member_{k}"), &[*s, *b], sort),
            Node::MapSum(st, b, k, v, o) => self.call(&format!("sum_t{}_{k}_{v}_{o}", st.0), &[*b], sort),
            Node::Sum(_, body, lo, hi) => self.call(&format!("sum_of_t{}", body.0), &[*lo, *hi], sort),
        };
        let _ = writeln!(self.out, "(define-fun t{} () {} {text})", t.0, sort_name(sort));
    }

    /// A term that has no form in this logic gets any value, which proves less and nothing wrong.
    fn unknown(&mut self, t: T, sort: Sort) {
        self.open = true;
        let _ = writeln!(self.out, "(declare-fun t{} () {})", t.0, sort_name(sort));
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Unsat,
    Sat(HashMap<T, BigUint>),
    Unknown(String),
}

/// An answer and how many milliseconds it took.
pub type Timed = (Result<Answer, Failure>, u64);

#[derive(Clone, Debug)]
pub struct Solver {
    pub program: PathBuf,
    pub time: Duration,
    /// For everything that is asked at the same time together.
    pub memory_mb: u64,
}

const MAX_OUTPUT: u64 = 16 << 20;
/// What a question seldom takes more than, in megabytes, and what one takes that multiplies bit by bit.
const ROOM: u64 = 600;
const ROOM_IF_HARD: u64 = 1500;
/// What z3 says of it goes to its error output, if it says anything.
const NOTHING: &str = "the solver ended without an answer, most likely for lack of memory";

/// Finds z3: `MANTIS_Z3` if it is set, else the first on the search path.
pub fn find() -> Result<PathBuf, Failure> {
    if let Some(p) = mantis_core::named_in("MANTIS_Z3")? {
        return if p.is_file() {
            Ok(p)
        } else {
            Err(Failure(format!("MANTIS_Z3 names {}, which is not a file", p.display())))
        };
    }
    mantis_core::on_path(if cfg!(windows) { "z3.exe" } else { "z3" }).ok_or_else(|| {
        Failure(
            "z3 is not installed. Get it with `brew install z3`, `apt install z3`, or from \
             https://github.com/Z3Prover/z3/releases, or name it in MANTIS_Z3."
                .into(),
        )
    })
}

impl Solver {
    /// Which z3 this is, if it can be used.
    pub fn identify(&self) -> Result<Trusted, Failure> {
        let out = self.run(&["-version"], String::new(), Duration::from_secs(20)).map_err(Failure)?;
        let version = out.trim().to_string();
        let numbers: Vec<u32> = version
            .split_whitespace()
            .find(|w| w.contains('.'))
            .map(|v| v.split('.').filter_map(|n| n.parse().ok()).collect())
            .unwrap_or_default();
        if !version.starts_with("Z3") || numbers < vec![4, 8] {
            return Err(Failure(format!(
                "Mantis needs z3 4.8 or later, but {} says: {version}",
                self.program.display()
            )));
        }
        let bytes = std::fs::read(&self.program)
            .map_err(|e| Failure(format!("cannot read {}: {e}", self.program.display())))?;
        self.knows_the_known()?;
        Ok(Trusted { what: "z3".into(), version, sha256: Some(sha256(&bytes)) })
    }

    /// Asks two questions whose answers are known, in the form that all have: a number that three times is 1 modulo 2^256
    /// exists, one that twice is 1 does not. This finds a solver that is broken, not one that lies on purpose.
    fn knows_the_known(&self) -> Result<(), Failure> {
        let number = T(0);
        let ask = |times: u8| {
            let text = format!(
                "(set-option :produce-models true)\n(set-logic QF_AUFBV)\n(declare-fun t0 () (_ BitVec 256))\n\
                 (assert (= (bvmul t0 (_ bv{times} 256)) (_ bv1 256)))\n(check-sat)\n(get-value (t0))\n"
            );
            self.ask(&Script { text, wanted: vec![number], open: false, hard: false }, Duration::from_secs(20))
        };
        let third = ((BigUint::from(1u8) << 257u32) + 1u8) / 3u8;
        let (one, none) = (ask(3)?, ask(2)?);
        if one == Answer::Sat(HashMap::from([(number, third)])) && none == Answer::Unsat {
            return Ok(());
        }
        let say = |a: &Answer| match a {
            Answer::Unsat => "unsat".to_string(),
            Answer::Sat(m) => m.get(&number).map_or("sat".into(), |v| format!("sat with {v:#x}")),
            Answer::Unknown(why) => why.clone(),
        };
        Err(Failure(format!(
            "{} cannot be used: of two questions with known answers, a number that three times is 1 modulo 2^256 and one \
             that twice is 1, it says: {}; {}",
            self.program.display(),
            say(&one),
            say(&none)
        )))
    }

    fn run(&self, args: &[&str], input: String, time: Duration) -> Result<String, String> {
        let mut child = Command::new(&self.program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("cannot start {}: {e}", self.program.display()))?;
        let (mut stdin, stdout) = (child.stdin.take(), child.stdout.take());
        std::thread::spawn(move || {
            if let Some(mut s) = stdin.take() {
                // It may have ended before it read everything; its answer tells.
                let _ = s.write_all(input.as_bytes());
            }
        });
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let mut out = String::new();
            let r = stdout.map(|s| s.take(MAX_OUTPUT).read_to_string(&mut out));
            let _ = tx.send(match r {
                Some(Ok(_)) => Ok(out),
                _ => Err("its output cannot be read".to_string()),
            });
        });
        let out = rx.recv_timeout(time);
        // It has answered or is out of time; either way it is not needed any more.
        let _ = child.kill();
        let _ = child.wait();
        out.map_err(|_| "out of time".to_string())?
    }

    /// Asks one question. Whatever is not a clear answer is `Unknown`.
    pub fn ask(&self, script: &Script, time: Duration) -> Result<Answer, Failure> {
        let secs = time.as_secs().max(1);
        let memory = format!("-memory:{}", self.memory_mb.max(64));
        let limit = format!("-T:{secs}");
        let out = match self.run(&["-in", &limit, &memory], script.text.clone(), Duration::from_secs(secs + 2)) {
            Ok(out) => out,
            Err(e) if e.starts_with("cannot start") => return Err(Failure(e)),
            Err(e) => return Ok(Answer::Unknown(e)),
        };
        let (first, rest) = out.split_once('\n').unwrap_or((&out, ""));
        Ok(match first.trim() {
            "unsat" => Answer::Unsat,
            "sat" => match values(rest, script.wanted.len()) {
                Some(v) => Answer::Sat(script.wanted.iter().copied().zip(v).collect()),
                None => Answer::Sat(HashMap::new()),
            },
            "timeout" => Answer::Unknown("out of time".into()),
            "unknown" => Answer::Unknown("the solver gave up".into()),
            other if other.is_empty() || other.contains("memory") => Answer::Unknown(NOTHING.into()),
            other if other.contains("error") => {
                return Err(Failure(format!(
                    "z3 does not accept the question: {}",
                    other.chars().take(300).collect::<String>()
                )));
            }
            other => Answer::Unknown(format!("z3 answered: {}", other.chars().take(200).collect::<String>())),
        })
    }

    /// Asks several questions at once and gives the answers in order.
    pub fn ask_all(&self, scripts: &[Script], time: Duration) -> Vec<Timed> {
        // Half of the machine at most: people work on it.
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get() / 2).clamp(1, 4);
        let room = if scripts.iter().any(|s| s.hard) { ROOM_IF_HARD } else { ROOM };
        self.ask_shared(cores.min(scripts.len()).min((self.memory_mb / room) as usize).max(1), scripts, time)
    }

    /// Asks so many at the same time. Each gets its part of the memory, so that together they take no more than one
    /// alone may. What does not get by with that is asked again, alone and with all of it.
    fn ask_shared(&self, workers: usize, scripts: &[Script], time: Duration) -> Vec<Timed> {
        let part = Solver { memory_mb: self.memory_mb / workers as u64, ..self.clone() };
        let next = std::sync::atomic::AtomicUsize::new(0);
        let slots: Vec<std::sync::Mutex<Option<Timed>>> = scripts.iter().map(|_| std::sync::Mutex::new(None)).collect();
        std::thread::scope(|s| {
            for _ in 0..workers {
                s.spawn(|| {
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(script) = scripts.get(i) else { break };
                        let start = Instant::now();
                        let r = part.ask(script, time);
                        if let Ok(mut slot) = slots[i].lock() {
                            *slot = Some((r, start.elapsed().as_millis() as u64));
                        }
                    }
                });
            }
        });
        let answers = slots.into_iter().map(|m| {
            m.into_inner().ok().flatten().unwrap_or((Err(Failure("a question to the solver was lost".into())), 0))
        });
        let again = |((r, ms), script): (Timed, &Script)| {
            if workers == 1 || !matches!(&r, Ok(Answer::Unknown(why)) if why == NOTHING) {
                return (r, ms);
            }
            let start = Instant::now();
            (self.ask(script, time), ms + start.elapsed().as_millis() as u64)
        };
        answers.zip(scripts).map(again).collect()
    }
}

/// Reads `((t1 #x00) (t2 true) ...)`.
fn values(text: &str, n: usize) -> Option<Vec<BigUint>> {
    let mut out = vec![];
    let mut words = text.split(|c: char| c.is_whitespace() || c == '(' || c == ')').filter(|w| !w.is_empty());
    while out.len() < n {
        if !words.next()?.starts_with('t') {
            return None;
        }
        let v = words.next()?;
        out.push(if let Some(h) = v.strip_prefix("#x") {
            BigUint::parse_bytes(h.as_bytes(), 16)?
        } else if let Some(b) = v.strip_prefix("#b") {
            BigUint::parse_bytes(b.as_bytes(), 2)?
        } else {
            BigUint::from(u8::from(v == "true"))
        });
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::{Eval, Model, Val};
    use crate::facts::{Facts, settle};
    use crate::rng::Rng;
    use crate::term::{mask, pow2};

    fn solver() -> Solver {
        Solver { program: find().expect("z3"), time: Duration::from_secs(20), memory_mb: 2000 }
    }

    fn proves(a: &Arena, hyps: &[T], goal: T, mode: Mode) -> bool {
        let p = Facts { arena: a, defs: &[], bounded: &[] }.prepare(hyps, goal);
        let mut all = p.formulas;
        all.extend(p.facts);
        if mode == Mode::Open {
            all.extend(p.products);
        }
        let s = script(a, &settle(a, &all), mode, false);
        solver().ask(&s, Duration::from_secs(20)).unwrap() == Answer::Unsat
    }

    /// What we write means to z3 what it means to us.
    #[test]
    fn the_solver_reads_what_we_mean() {
        let mut r = Rng::new(3);
        let ops =
            [Bin::UDiv, Bin::URem, Bin::SDiv, Bin::SRem, Bin::And, Bin::Or, Bin::Xor, Bin::Shl, Bin::Lshr, Bin::Ashr];
        for _ in 0..12 {
            let a = Arena::new();
            let (x, y) = (a.var("x", Sort::Bv(256)), a.var("y", Sort::Bv(256)));
            let mut model = Model::default();
            let (vx, vy) = (r.word(), if r.below(2) == 0 { r.word() } else { BigUint::from(r.below(300)) });
            model.vars.insert(x, Val::Bv(vx.clone()));
            model.vars.insert(y, Val::Bv(vy.clone()));
            let mut terms: Vec<T> = ops.iter().map(|op| a.bin(*op, x, y)).collect();
            terms.extend([a.mul(x, y), a.prod(x, y), a.sub(x, a.scale(y, &BigUint::from(3u8)))]);
            terms.extend([a.flag(a.slt(x, y)), a.flag(a.ult(x, y)), a.sext(a.extract(17, 3, x), 256)]);
            terms.extend([a.concat(&[a.extract(9, 0, x), y]), a.ite(a.eq(x, y), x, a.add(x, y))]);
            // All of them must have our values, so saying that one has not is a contradiction.
            let mut wrong = vec![];
            for t in terms {
                let v = Eval::new(&a, &[], &model).bv(t).unwrap();
                wrong.push(a.ne(t, a.big(v, a.width(t))));
            }
            let all = [a.eq(x, a.big(vx, 256)), a.eq(y, a.big(vy, 256)), a.or(&wrong)];
            let s = script(&a, &all, Mode::Exact, false);
            assert_eq!(solver().ask(&s, Duration::from_secs(20)).unwrap(), Answer::Unsat);
        }
    }

    #[test]
    fn answers_come_with_values() {
        let a = Arena::new();
        let x = a.var("x", Sort::Bv(256));
        let s = script(&a, &[a.eq(a.add_n(x, 5), a.word(3))], Mode::Exact, true);
        let Answer::Sat(m) = solver().ask(&s, Duration::from_secs(10)).unwrap() else { panic!("no model") };
        assert_eq!(m[&x], mask(256) - 1u8);
    }

    /// Several questions have the memory of one between them. What needs more than its part still gets an answer.
    #[test]
    fn memory_is_shared_and_not_multiplied() {
        // To write this out bit by bit takes about 170 megabytes. Then it is plain: an even number has no odd multiple.
        let a = Arena::new();
        let (x, y) = (a.var("x", Sort::Bv(192)), a.var("y", Sort::Bv(192)));
        let odd = a.big(pow2(380) + 12345u32, 384);
        let asserts = [a.eq(a.prod(x, y), odd), a.eq(a.extract(0, 0, x), a.num(0, 1))];
        let scripts: Vec<Script> = (0..3).map(|_| script(&a, &asserts, Mode::Exact, false)).collect();
        assert!(scripts.iter().all(|s| s.hard));
        let (time, with) = (Duration::from_secs(20), |memory_mb| Solver { memory_mb, ..solver() });
        assert_eq!(with(64).ask(&scripts[0], time), Ok(Answer::Unknown(NOTHING.into())));
        assert!(with(640).ask_shared(10, &scripts, time).iter().all(|r| r.0 == Ok(Answer::Unsat)));
    }

    /// The facts about products are true: for five-bit words, for all of them, with the solver's own product.
    #[test]
    fn facts_about_products_are_true() {
        let a = Arena::new();
        let (x, y, z) = (a.var("x", Sort::Bv(5)), a.var("y", Sort::Bv(5)), a.var("z", Sort::Bv(5)));
        let low = a.mul(x, y);
        let terms = [
            a.bin(Bin::UDiv, low, x),
            a.bin(Bin::URem, z, y),
            a.bin(Bin::UDiv, z, y),
            a.extract(4, 0, a.prod(x, a.add_n(y, 3))),
            a.extract(4, 0, a.prod(x, z)),
            a.bin(Bin::UDiv, a.zext(a.prod(x, y), 12), a.zext(x, 12)),
        ];
        let roots: Vec<T> = terms.iter().map(|t| a.ne(*t, a.num(7, a.width(*t)))).collect();
        let p = Facts { arena: &a, defs: &[], bounded: &[] }.prepare(&roots, a.bool(false));
        assert!(p.products.len() > 20);
        for f in p.products {
            let s = script(&a, &[a.not(f)], Mode::Exact, false);
            assert_eq!(solver().ask(&s, Duration::from_secs(20)).unwrap(), Answer::Unsat, "{:?}", a.node(f));
        }
    }

    #[test]
    fn a_checked_product_is_understood() {
        let a = Arena::new();
        let (x, y) = (a.var("x", Sort::Bv(256)), a.var("y", Sort::Bv(256)));
        let check = a.or(&[a.eq(x, a.word(0)), a.eq(a.bin(Bin::UDiv, a.mul(x, y), x), y)]);
        let fits = a.fits(a.prod(x, y), 256);
        assert!(proves(&a, &[check], fits, Mode::Open));
        assert!(proves(&a, &[fits], check, Mode::Open));
        assert!(!proves(&a, &[], fits, Mode::Open));
    }

    /// The check before a product: `x` against the largest number divided by `y`, in both directions.
    #[test]
    fn a_bound_by_division_is_understood() {
        let a = Arena::new();
        let (x, y) = (a.var("x", Sort::Bv(256)), a.var("y", Sort::Bv(256)));
        let most = a.bin(Bin::UDiv, a.big(mask(256), 256), y);
        let (some, fits) = (a.ne(y, a.word(0)), a.fits(a.prod(x, y), 256));
        assert!(proves(&a, &[some, a.ule(x, most)], fits, Mode::Open));
        assert!(proves(&a, &[some, a.ult(most, x)], a.not(fits), Mode::Open));
        // One off, it says nothing.
        assert!(!proves(&a, &[some, a.ule(most, x)], a.not(fits), Mode::Open));
        assert!(!proves(&a, &[some, a.ule(x, a.add_n(most, 1))], fits, Mode::Open));
    }

    #[test]
    fn a_quotient_lies_between_two_products() {
        let a = Arena::new();
        let (x, y) = (a.var("x", Sort::Bv(256)), a.var("y", Sort::Bv(256)));
        let q = a.bin(Bin::UDiv, x, y);
        let next = a.add_n(a.zext(q, 257), 1);
        let (low, high) = (a.prod(q, y), a.prod(next, y));
        let some = a.ne(y, a.word(0));
        assert!(proves(&a, &[some], a.ule(low, a.zext(x, 512)), Mode::Open));
        assert!(proves(&a, &[some], a.ult(a.zext(x, 513), high), Mode::Open));
        assert!(!proves(&a, &[], a.ult(a.zext(x, 513), high), Mode::Open));
    }

    /// Hypotheses about hashes, sums and all values are never so strong that they contradict each other.
    #[test]
    fn the_facts_do_not_contradict_each_other() {
        let a = Arena::new();
        let st = a.var("st", Sort::Words);
        let (x, y) = (a.var("x", Sort::Bv(256)), a.var("y", Sort::Bv(256)));
        let slot = |k: T, p: u64| a.keccak(&[k, a.word(p)]);
        let known = slot(a.word(9), 1);
        let after = a.store(a.store(st, slot(x, 1), y), a.add_n(slot(y, 1), 2), x);
        let body = a.select(after, a.add_n(a.keccak(&[a.word(4)]), 0));
        let b = a.bound(0, 256);
        let of = a.select(after, slot(b, 1));
        let sum = a.sum(0, of, a.word(0), x);
        let odd = a.var("odd", Sort::Bv(256));
        let hyps = [
            a.ult(body, a.select(after, known)),
            a.ult(a.zext(y, 512), sum),
            a.forall(0, 256, a.ult(a.word(3), of)),
            a.ult(a.map_sum(st, a.word(1), 256, 256, 0), a.num(500, 512)),
            a.member(odd, a.word(1), 256),
            a.ult(a.select(after, odd), a.select(st, a.word(3))),
        ];
        assert!(!proves(&a, &hyps, a.bool(false), Mode::Exact));
        // And what follows is found: a sum over a mapping is no less than two of its values.
        let two = a.add(a.zext(a.select(st, slot(x, 1)), 512), a.zext(a.select(st, slot(y, 1)), 512));
        let all = a.map_sum(st, a.word(1), 256, 256, 0);
        assert!(proves(&a, &[a.ne(x, y)], a.ule(two, all), Mode::Exact));
        assert!(!proves(&a, &[], a.ule(two, all), Mode::Exact));
        assert!(proves(
            &a,
            &[a.forall(0, 256, a.ult(a.word(3), of))],
            a.ult(a.word(3), a.select(after, slot(x, 1))),
            Mode::Exact
        ));
        assert!(!proves(
            &a,
            &[a.ult(a.word(3), a.select(after, slot(x, 1)))],
            a.forall(0, 256, a.ult(a.word(3), of)),
            Mode::Exact
        ));
    }
}
