//! Assembly with labels and invariants: to bytecode, and back from bytecode.

use std::collections::BTreeMap;

use num_bigint::BigUint;

use crate::lang::{Diag, Expr, Fork, Kind, Parser, Pos, R, closest, fail};
use crate::op;
use crate::spec::selector;
use crate::term::{keccak, to_bytes};

/// Larger code cannot be put on chain (EIP-170).
pub const MAX_CODE: usize = 24_576;
const MAX_TEXT: usize = 2 << 20;

/// Something said about a place in the program, for all functions or for one of them.
#[derive(Clone, Debug, PartialEq)]
pub struct Note<X> {
    pub only: Option<String>,
    pub what: X,
    pub text: String,
    pub line: u32,
}

/// A place where runs are cut: what holds whenever it is reached.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Cut {
    pub line: u32,
    pub lets: Vec<Note<(String, Expr)>>,
    pub invariants: Vec<Note<Expr>>,
    pub decreases: Vec<Note<Vec<Expr>>>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Program {
    pub code: Vec<u8>,
    pub cuts: BTreeMap<usize, Cut>,
    pub labels: BTreeMap<usize, String>,
    /// The line of the text an instruction came from.
    pub lines: BTreeMap<usize, u32>,
}

impl Program {
    /// A place as a person finds it: the last label before it, and the line.
    pub fn place(&self, pc: usize) -> String {
        let mut s = format!("pc {pc:#x}");
        if let Some((at, l)) = self.labels.range(..=pc).next_back() {
            s += &if *at == pc { format!(" ({l})") } else { format!(" (after {l})") };
        }
        s
    }
}

/// What a candidate may not write, however it is meant.
#[derive(Clone, Debug, PartialEq)]
pub enum Bad {
    Error(Diag),
    Forbidden(String),
}

impl From<Diag> for Bad {
    fn from(d: Diag) -> Self {
        Bad::Error(d)
    }
}

const FORBIDDEN: [&str; 12] = [
    "assume",
    "axiom",
    "requires",
    "ensures",
    "trusted",
    "admit",
    "sorry",
    "reverts",
    "modifies",
    "emits",
    "skip",
    "unchecked",
];

/// Reads one `@...` line into the cut.
fn note(cut: &mut Cut, line: &str, pos: Pos) -> Result<(), Bad> {
    let body = line.trim_start().trim_start_matches('@');
    let col = pos.col + (line.len() - body.len()) as u32;
    let word: String = body.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
    let mut rest = &body[word.len()..];
    let mut only = None;
    if let Some(r) = rest.strip_prefix('[') {
        let Some((name, after)) = r.split_once(']') else {
            return Err(Diag::new(pos, "expected `]` after the name of a function").into());
        };
        only = Some(name.trim().to_string());
        rest = after;
    }
    let at = Pos { line: pos.line, col: col + (body.len() - rest.len()) as u32 };
    let text = rest.split("//").next().unwrap_or("").trim().to_string();
    if cut.line == 0 {
        cut.line = pos.line;
    }
    let count = cut.lets.len() + cut.invariants.len() + cut.decreases.len();
    if count > 200 {
        return Err(Diag::new(pos, "too many annotations at one place").into());
    }
    let line = pos.line;
    match word.as_str() {
        "invariant" => {
            let what = Parser::new(rest, at)?.only_expr()?;
            cut.invariants.push(Note { only, what, text, line });
        }
        "decreases" => {
            let what = Parser::new(rest, at)?.only_exprs()?;
            cut.decreases.push(Note { only, what, text, line });
        }
        "let" => {
            let what = Parser::new(rest, at)?.only_let()?;
            cut.lets.push(Note { only, what, text, line });
        }
        w if FORBIDDEN.contains(&w) => {
            return Err(Bad::Forbidden(format!(
                "line {}: `@{w}` asks for something to be taken for granted; a candidate can only claim what is then shown",
                pos.line
            )));
        }
        w => {
            let d = Diag::new(pos, format!("there is no annotation `@{w}`"));
            let known = ["invariant", "decreases", "let"];
            return Err(match closest(w, known) {
                Some(k) => d.help(format!("did you mean `@{k}`?")),
                None => d.help("there are @invariant, @decreases and @let"),
            }
            .into());
        }
    }
    Ok(())
}

enum Item {
    Op(u8),
    /// Bytes to push, as short as possible or in a given width.
    Push(Vec<u8>, Option<usize>),
    PushLabel(String, Option<usize>),
    Data(Vec<u8>),
}

fn name_ok(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 64
        && !s.starts_with(|c: char| c.is_ascii_digit())
        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
}

fn hex(s: &str, pos: Pos) -> R<Vec<u8>> {
    let s = s.trim().trim_start_matches("0x");
    if !s.len().is_multiple_of(2) || !s.chars().all(|c| c.is_ascii_hexdigit()) {
        return Err(Diag::new(pos, "expected bytes in hexadecimal, two digits each"));
    }
    Ok((0..s.len()).step_by(2).filter_map(|i| u8::from_str_radix(&s[i..i + 2], 16).ok()).collect())
}

/// The text without its comment. `;` and `//` begin one; none of our operands contains them.
fn uncomment(line: &str) -> &str {
    let end = [line.find("//"), line.find(';')].into_iter().flatten().min().unwrap_or(line.len());
    &line[..end]
}

/// Splits a line at blanks, but keeps `selector("f(address, uint256)")` together.
fn words(line: &str) -> Vec<(u32, String)> {
    let (mut out, mut cur, mut start) = (vec![], String::new(), 0);
    let (mut quote, mut depth) = (false, 0u32);
    for (i, c) in line.chars().enumerate() {
        if c.is_whitespace() && !quote && depth == 0 {
            if !cur.is_empty() {
                out.push((start, std::mem::take(&mut cur)));
            }
            continue;
        }
        match c {
            '"' => quote = !quote,
            '(' if !quote => depth += 1,
            ')' if !quote => depth = depth.saturating_sub(1),
            _ => {}
        }
        if cur.is_empty() {
            start = i as u32 + 1;
        }
        cur.push(c);
    }
    if !cur.is_empty() {
        out.push((start, cur));
    }
    out
}

/// Turns assembly into bytecode.
pub fn assemble(text: &str) -> Result<Program, Bad> {
    if text.len() > MAX_TEXT {
        return Err(Diag::new(Pos::default(), "the program is longer than two megabytes").into());
    }
    let mut items: Vec<(Pos, Item)> = vec![];
    let mut labels: BTreeMap<String, usize> = BTreeMap::new();
    // By number of the item they stand before.
    let mut cuts: BTreeMap<usize, Cut> = BTreeMap::new();
    let mut open: Option<Cut> = None;
    let mut last_label: Option<usize> = None;
    let define = |labels: &mut BTreeMap<String, usize>, name: &str, at: usize, pos: Pos| -> R<()> {
        if !name_ok(name) {
            return fail(pos, format!("`{name}` cannot be the name of a label"));
        }
        if op::by_name(name).is_some() {
            return fail(pos, format!("`{name}` is the name of an instruction"));
        }
        if labels.insert(name.to_string(), at).is_some() {
            return fail(pos, format!("the label `{name}` is defined twice"));
        }
        Ok(())
    };
    for (n, full) in text.lines().enumerate() {
        let line = n as u32 + 1;
        let first = Pos { line, col: 1 + (full.len() - full.trim_start().len()) as u32 };
        if full.trim_start().starts_with('@') {
            // Below a label it belongs to the label, otherwise to what comes next.
            let mut cut = match last_label {
                Some(at) if at + 1 == items.len() && open.is_none() => cuts.remove(&at).unwrap_or_default(),
                _ => open.take().unwrap_or_default(),
            };
            note(&mut cut, full, Pos { line, col: 1 })?;
            match last_label {
                Some(at) if at + 1 == items.len() && !cuts.contains_key(&at) => {
                    cuts.insert(at, cut);
                }
                _ => open = Some(cut),
            }
            continue;
        }
        let ws = words(uncomment(full));
        let mut i = 0;
        while i < ws.len() {
            let (col, w) = &ws[i];
            let pos = Pos { line, col: *col };
            i += 1;
            if let Some(name) = w.strip_suffix(':') {
                define(&mut labels, name, items.len(), pos)?;
                if let Some(c) = open.take() {
                    cuts.insert(items.len(), c);
                }
                last_label = Some(items.len());
                items.push((pos, Item::Op(0x5b)));
                continue;
            }
            let up = w.to_ascii_uppercase();
            let mut operand = |what: &str| -> R<(Pos, String)> {
                let Some((c, x)) = ws.get(i) else {
                    return fail(pos, format!("{up} needs {what} after it"));
                };
                i += 1;
                Ok((Pos { line, col: *c }, x.clone()))
            };
            let item = if up == "DATA" {
                let (p, name) = operand("a name and bytes")?;
                define(&mut labels, &name, items.len(), p)?;
                let (p, bytes) = operand("a name and bytes")?;
                Item::Data(hex(&bytes, p)?)
            } else if up == "PUSH" || (up.starts_with("PUSH") && up != "PUSH0" && op::by_name(&up).is_some()) {
                let width = op::by_name(&up).map(op::push_len);
                let (p, x) = operand("a number or a label")?;
                push(&x, width, p)?
            } else {
                match op::by_name(&up) {
                    Some(c) => Item::Op(c),
                    None => {
                        let all: Vec<&str> = op::TABLE.iter().map(|x| x.name).collect();
                        let d = Diag::new(pos, format!("`{w}` is not an instruction"));
                        return Err(match closest(w, all) {
                            Some(k) => d.help(format!("did you mean `{k}`?")),
                            None if w.starts_with("0x") || w.parse::<u64>().is_ok() => {
                                d.help("write `PUSH` before a number")
                            }
                            None => d.help("a label is written `name:`, a comment begins with `//`"),
                        }
                        .into());
                    }
                }
            };
            if let Some(c) = open.take() {
                cuts.insert(items.len(), c);
            }
            items.push((pos, item));
            if items.len() > 2 * MAX_CODE {
                return Err(Diag::new(pos, "the program is too long").into());
            }
        }
        let _ = first;
    }
    if let Some(c) = open {
        return Err(Diag::new(Pos { line: c.line, col: 1 }, "this annotation stands before nothing").into());
    }
    let size = |i: &Item| match i {
        Item::Op(_) => 1,
        Item::Push(b, w) => 1 + w.unwrap_or(b.len()),
        // Two bytes reach everything that can be on chain.
        Item::PushLabel(_, w) => 1 + w.unwrap_or(2),
        Item::Data(b) => b.len(),
    };
    let mut at = vec![0];
    for (_, i) in &items {
        at.push(at.last().copied().unwrap_or(0) + size(i));
    }
    let total = at.last().copied().unwrap_or(0);
    if total > MAX_CODE {
        return Err(Diag::new(
            Pos::default(),
            format!("the code has {total} bytes; {MAX_CODE} is the most a contract may have"),
        )
        .into());
    }
    let mut p = Program::default();
    for (n, (pos, item)) in items.iter().enumerate() {
        p.lines.insert(at[n], pos.line);
        match item {
            Item::Op(c) => p.code.push(*c),
            Item::Push(b, w) => {
                let w = w.unwrap_or(b.len());
                p.code.push(0x5f + w as u8);
                p.code.extend(vec![0; w - b.len()]);
                p.code.extend(b);
            }
            Item::PushLabel(l, w) => {
                let Some(target) = labels.get(l) else {
                    let d = Diag::new(*pos, format!("there is no label `{l}`"));
                    return Err(match closest(l, labels.keys().map(|k| k.as_str())) {
                        Some(k) => d.help(format!("did you mean `{k}`?")),
                        None => d,
                    }
                    .into());
                };
                let (w, t) = (w.unwrap_or(2), at[*target]);
                if w < 8 && t >> (8 * w) != 0 {
                    return Err(Diag::new(*pos, format!("the label `{l}` is at {t:#x}, which does not fit")).into());
                }
                p.code.push(0x5f + w as u8);
                p.code.extend(to_bytes(&BigUint::from(t), w));
            }
            Item::Data(b) => p.code.extend(b),
        }
    }
    for (l, n) in labels {
        p.labels.insert(at[n], l);
    }
    p.cuts = cuts.into_iter().map(|(n, c)| (at[n], c)).collect();
    Ok(p)
}

fn push(x: &str, width: Option<usize>, pos: Pos) -> R<Item> {
    let value = if let Some(h) = x.strip_prefix("0x") {
        BigUint::parse_bytes(h.replace('_', "").as_bytes(), 16)
    } else if x.starts_with(|c: char| c.is_ascii_digit()) {
        BigUint::parse_bytes(x.replace('_', "").as_bytes(), 10)
    } else if x.contains('(') {
        // `selector("...")` and `topic("...")`, read by the parser of the specification language.
        let e = Parser::new(x, pos)?.only_expr()?;
        match &e.kind {
            Kind::Call(f, args) if f == "selector" || f == "topic" => match &args[..] {
                [Expr { kind: Kind::Str(s), .. }] if f == "selector" => Some(BigUint::from(selector(s))),
                [Expr { kind: Kind::Str(s), .. }] => Some(keccak(s.as_bytes())),
                _ => return fail(pos, format!("`{f}` needs a signature in quotes")),
            },
            _ => return fail(pos, "only selector(\"...\") and topic(\"...\") can be pushed"),
        }
    } else if name_ok(x) {
        return Ok(Item::PushLabel(x.to_string(), width));
    } else {
        None
    };
    let Some(v) = value else { return fail(pos, format!("`{x}` is not a number or a label")) };
    let need = v.bits().div_ceil(8) as usize;
    if need > width.unwrap_or(32) {
        return fail(pos, format!("this number needs {need} bytes"));
    }
    Ok(Item::Push(to_bytes(&v, need), width))
}

/// Bytecode as text, with or without `0x`, over any number of lines.
pub fn parse_hex(text: &str) -> R<Vec<u8>> {
    let pos = Pos { line: 1, col: 1 };
    if text.len() > MAX_TEXT {
        return fail(pos, "the bytecode is too long");
    }
    let s: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    if s.contains("__") {
        return Err(Diag::new(pos, "the bytecode still has a place for the address of a library in it"));
    }
    let code = hex(&s, pos)?;
    if code.is_empty() {
        return fail(pos, "there is no bytecode");
    }
    if code.len() > MAX_CODE {
        return fail(pos, format!("the code has {} bytes; {MAX_CODE} is the most a contract may have", code.len()));
    }
    Ok(code)
}

/// Invariants for given bytecode: `at 0x5b` or `at name = 0x5b`, and below it what holds there.
pub fn attach(p: &mut Program, text: &str) -> Result<(), Bad> {
    if text.len() > MAX_TEXT {
        return Err(Diag::new(Pos::default(), "the annotations are longer than two megabytes").into());
    }
    let mut at: Option<usize> = None;
    let mut starts = vec![false; p.code.len()];
    let mut pc = 0;
    while pc < p.code.len() {
        starts[pc] = true;
        pc += 1 + op::push_len(p.code[pc]);
    }
    for (n, full) in text.lines().enumerate() {
        let pos = Pos { line: n as u32 + 1, col: 1 };
        let line = if full.trim_start().starts_with('@') { full } else { uncomment(full) };
        if line.trim().is_empty() {
            continue;
        }
        if line.trim_start().starts_with('@') {
            let Some(pc) = at else {
                return Err(Diag::new(pos, "say first where this holds").help("write `at 0x...` above it").into());
            };
            note(p.cuts.entry(pc).or_default(), full, pos)?;
            continue;
        }
        let Some(rest) = line.trim().strip_prefix("at ") else {
            return Err(Diag::new(pos, "expected `at` and a place in the code, or an annotation").into());
        };
        let (name, num) = match rest.split_once('=') {
            Some((n, v)) => (Some(n.trim()), v.trim()),
            None => (None, rest.trim()),
        };
        let v = match num.strip_prefix("0x") {
            Some(h) => usize::from_str_radix(h, 16).ok(),
            None => num.parse().ok(),
        };
        let Some(pc) = v.filter(|pc| starts.get(*pc) == Some(&true)) else {
            return Err(Diag::new(pos, format!("no instruction begins at `{num}`")).into());
        };
        if let Some(l) = name {
            if !name_ok(l) {
                return Err(Diag::new(pos, format!("`{l}` cannot be a name")).into());
            }
            p.labels.insert(pc, l.to_string());
        }
        at = Some(pc);
    }
    Ok(())
}

/// The bytecode, one instruction to a line, with its places. Reads back to the same bytes.
pub fn disassemble(code: &[u8], fork: Fork) -> String {
    let mut out = String::new();
    let targets = op::jump_targets(code);
    let mut pc = 0;
    while pc < code.len() {
        let c = code[pc];
        let n = op::push_len(c);
        let whole = pc + 1 + n <= code.len();
        let text = match op::info(c, fork) {
            _ if targets[pc] => format!("L{pc:x}:"),
            Some((name, ..)) if n > 0 && whole => {
                let arg: String = code[pc + 1..pc + 1 + n].iter().map(|b| format!("{b:02x}")).collect();
                format!("    {name} 0x{arg}")
            }
            Some((name, ..)) if n == 0 => format!("    {name}"),
            _ => {
                let end = (pc + 1 + n).min(code.len());
                let arg: String = code[pc..end].iter().map(|b| format!("{b:02x}")).collect();
                format!("    DATA d{pc:x} 0x{arg}")
            }
        };
        out += &format!("{text:<44} // {pc:#06x}\n");
        pc += 1 + n;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::Rng;

    fn error(text: &str) -> String {
        match assemble(text) {
            Err(Bad::Error(d)) => d.show("p", text),
            x => panic!("{x:?}"),
        }
    }

    #[test]
    fn assembles() {
        let p = assemble(
            "start: // here
               PUSH 0 PUSH 0x1234 PUSH4 5 PUSH start JUMP
               PUSH selector(\"transfer(address,uint256)\") ; a comment
             @invariant stack[0] <= 5
             @let i = stack[0]
             loop:
             @decreases 5 - i, 3
               DUP1 PUSH1 loop JUMPI
             DATA table 0xdeadbeef",
        )
        .unwrap();
        let want = "5b5f61123463000000056100005663a9059cbb5b80601357deadbeef";
        assert_eq!(p.code, hex(want, Pos::default()).unwrap());
        assert_eq!(p.cuts.keys().copied().collect::<Vec<_>>(), [0x13]);
        let c = &p.cuts[&0x13];
        assert_eq!((c.lets.len(), c.invariants.len(), c.decreases[0].what.len()), (1, 1, 2));
        assert_eq!(p.labels[&0x13], "loop");
        assert_eq!(p.place(0x14), "pc 0x14 (after loop)");
    }

    #[test]
    fn errors_help() {
        for (text, want) in [
            ("PUSH", "needs a number or a label"),
            ("ADDD", "did you mean `ADD`?"),
            ("PUSH1 256", "needs 2 bytes"),
            ("PUSH lop JUMP\nloop:", "did you mean `loop`?"),
            ("a: a:", "defined twice"),
            ("add:", "is the name of an instruction"),
            ("5", "write `PUSH` before a number"),
            ("@invariant x", "stands before nothing"),
            ("@invarant x\nSTOP", "did you mean `@invariant`?"),
            ("@invariant 1 +\nSTOP", "p:1:15: expected a value"),
        ] {
            let e = error(text);
            assert!(e.contains(want), "{e}");
        }
        for w in ["assume", "axiom", "requires"] {
            assert!(matches!(assemble(&format!("@{w} true\nSTOP")), Err(Bad::Forbidden(_))));
        }
    }

    #[test]
    fn disassembly_reads_back() {
        let mut r = Rng::new(5);
        for _ in 0..500 {
            let code: Vec<u8> = (0..r.below(80)).map(|_| r.below(256) as u8).collect();
            let text = disassemble(&code, Fork::Osaka);
            assert_eq!(assemble(&text).unwrap().code, code, "{text}");
        }
    }

    #[test]
    fn invariants_for_bytecode() {
        let mut p = Program { code: vec![0x60, 0x5b, 0x5b, 0x00], ..Program::default() };
        attach(&mut p, "// about the loop\nat loop = 0x2\n  @invariant stack[0] < 3\n").unwrap();
        assert_eq!(p.cuts[&2].invariants.len(), 1);
        for bad in ["at 0x1", "at 9", "@invariant true", "here 2", "at 0x2\n@assume false"] {
            assert!(attach(&mut p.clone(), bad).is_err(), "{bad}");
        }
    }
}
