//! Our reading of the instructions against revm's. A random program is followed with variables for everything
//! that comes from outside; then the variables get values, and what we say comes out must be what revm says.

use std::collections::BTreeMap;
use std::time::Duration;

use mantis_evm::asm::{Program, disassemble};
use mantis_evm::block::Part;
use mantis_evm::eval::{Eval, Val};
use mantis_evm::exec::{Exec, Kind};
use mantis_evm::lang::{Fork, parse};
use mantis_evm::op;
use mantis_evm::rng::Rng;
use mantis_evm::run::{Ending, Input, run};
use mantis_evm::smt::Solver;
use mantis_evm::spec::Spec;
use mantis_evm::term::{Arena, T, low64, to_bytes};
use mantis_evm::verify::with_stack;

/// Never asked: the test knows which way a run goes.
fn no_solver() -> Solver {
    Solver { program: "/nonexistent".into(), time: Duration::from_secs(1), memory_mb: 100 }
}

fn push(code: &mut Vec<u8>, v: &num_bigint::BigUint) {
    let b = v.to_bytes_be();
    code.push(0x5f + b.len() as u8);
    code.extend(b);
}

/// Mostly sensible code: enough on the stack, offsets that can be paid for, jumps that arrive.
fn program(r: &mut Rng) -> Vec<u8> {
    let mut code: Vec<u8> = vec![];
    let mut height = 0usize;
    // Places where the number of a later JUMPDEST has to be filled in.
    let mut jumps: Vec<usize> = vec![];
    let length = 5 + r.below(60);
    for _ in 0..length {
        let near = |code: &mut Vec<u8>, r: &mut Rng| {
            if r.below(6) == 0 {
                // From calldata, but small.
                push(code, &r.below(80).into());
                code.push(0x35);
                push(code, &0x7fu8.into());
                code.push(0x16);
            } else {
                push(code, &r.below(130).into());
            }
        };
        match r.below(100) {
            0..=24 => {
                push(&mut code, &r.word());
                height += 1;
            }
            25..=34 => {
                match r.below(3) {
                    0 => push(&mut code, &(4 + 32 * r.below(4)).into()),
                    1 => push(&mut code, &r.below(100).into()),
                    _ => push(&mut code, &r.word()),
                }
                code.push(0x35);
                height += 1;
            }
            35..=40 => {
                code.push(*r.pick(&[
                    0x30, 0x32, 0x33, 0x34, 0x36, 0x38, 0x3a, 0x3d, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48,
                    0x4a, 0x58, 0x59,
                ]));
                height += 1;
            }
            41..=60 => {
                let c = *r.pick(&[
                    1, 2, 3, 4, 5, 6, 7, 8, 9, 0x0a, 0x0b, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19,
                    0x1a, 0x1b, 0x1c, 0x1d, 0x1e,
                ]);
                let (_, takes, _) = op::info(c, Fork::Osaka).unwrap();
                while height < takes {
                    push(&mut code, &r.word());
                    height += 1;
                }
                if matches!(c, 0x0b | 0x1a | 0x1b | 0x1c | 0x1d) && r.below(3) > 0 {
                    push(&mut code, &r.below(260).into());
                    height += 1;
                }
                code.push(c);
                height = height + 1 - takes;
            }
            61..=66 if height > 0 => {
                near(&mut code, r);
                code.push(*r.pick(&[0x52, 0x53]));
                height -= 1;
            }
            67..=70 => {
                near(&mut code, r);
                code.push(0x51);
                height += 1;
            }
            71..=74 => {
                near(&mut code, r);
                match r.below(6) {
                    0 => push(&mut code, &r.word()),
                    // Any word at all, and not known when the code is read.
                    1 | 2 => {
                        push(&mut code, &(4 + 32 * r.below(4)).into());
                        code.push(0x35);
                    }
                    _ => near(&mut code, r),
                }
                near(&mut code, r);
                code.push(*r.pick(&[0x37, 0x39]));
            }
            75..=76 => {
                near(&mut code, r);
                near(&mut code, r);
                near(&mut code, r);
                code.push(0x5e);
            }
            77..=79 => {
                push(&mut code, &r.below(100).into());
                near(&mut code, r);
                code.push(0x20);
                height += 1;
            }
            80..=83 => {
                if height > 0 && r.below(2) == 0 {
                    code.push(0x80);
                } else {
                    push(&mut code, &r.below(4).into());
                }
                code.push(*r.pick(&[0x54, 0x5c]));
                height += 1;
            }
            84..=87 if height > 0 => {
                if height > 1 && r.below(3) == 0 {
                    height -= 1;
                } else {
                    push(&mut code, &r.below(4).into());
                }
                code.push(*r.pick(&[0x55, 0x5d]));
                height -= 1;
            }
            88..=89 => {
                let n = r.below(5).min(height as u64) as usize;
                push(&mut code, &r.below(70).into());
                near(&mut code, r);
                code.push(0xa0 + n as u8);
                height -= n;
            }
            90..=93 if height > 0 => {
                let n = 1 + r.below(height.min(16) as u64) as usize;
                code.push(0x7f + n as u8);
                height += 1;
            }
            94..=95 if height > 1 => {
                let n = 1 + r.below((height - 1).min(16) as u64) as usize;
                code.push(0x8f + n as u8);
            }
            96..=98 if height > 0 => {
                code.push(0x61);
                jumps.push(code.len());
                code.extend([0, 0, 0x57]);
                height -= 1;
            }
            _ => {
                if r.below(12) == 0 {
                    code.push(r.below(256) as u8);
                }
            }
        }
        if !jumps.is_empty() && r.below(6) == 0 {
            let at = code.len() as u16;
            for j in jumps.drain(..) {
                code[j..j + 2].copy_from_slice(&at.to_be_bytes());
            }
            code.push(0x5b);
        }
    }
    let at = code.len() as u16;
    for j in jumps {
        code[j..j + 2].copy_from_slice(&at.to_be_bytes());
    }
    code.push(0x5b);
    if r.below(4) > 0 {
        push(&mut code, &r.below(100).into());
        push(&mut code, &r.below(100).into());
        code.push(*r.pick(&[0xf3, 0xf3, 0xfd]));
    }
    code
}

fn input(r: &mut Rng) -> Input {
    let mut i = Input { gas: 10_000_000, ..Input::default() };
    for n in ["caller", "origin", "self", "coinbase"] {
        i.env.insert(n.into(), r.bits(160));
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
    let words = r.below(5);
    i.calldata = (0..4).map(|_| r.below(256) as u8).collect();
    for _ in 0..words {
        i.calldata.extend(to_bytes(&r.word(), 32));
    }
    let n = r.below(i.calldata.len() as u64 + 1) as usize;
    if r.below(3) == 0 {
        i.calldata.truncate(n);
    }
    for k in 0..4u8 {
        let (a, b) = (r.word(), r.word());
        if r.below(2) == 0 {
            i.storage.insert(k.into(), a);
            i.transient.insert(k.into(), b);
        }
    }
    i.storage.retain(|_, v| v.bits() > 0);
    i.transient.retain(|_, v| v.bits() > 0);
    let me = i.env["self"].clone();
    i.balances.insert(me, r.word());
    i
}

/// Follows the run that this input takes and compares its end. `None` if it cannot be compared.
fn compare(code: &[u8], input: &Input) -> Option<String> {
    let file = parse("contract C\nentry any\n  may revert\n  modifies everything\n  emits anything").unwrap();
    let a = Arena::new();
    let spec = Spec::new(&a, &file).unwrap();
    let part = Part::new(&spec, &file.blocks[0]).unwrap();
    let program = Program { code: code.to_vec(), ..Program::default() };
    let model = part.model(input);
    let real = run(code, input, Fork::Osaka);
    let unknown = std::cell::Cell::new(false);
    let decide = |t: T| match Eval::new(&a, &[], &model).truth(t) {
        Ok(b) => b,
        Err(_) => {
            unknown.set(true);
            false
        }
    };
    let solver = no_solver();
    let frame = |_| None;
    let scope = ["any".to_string(), "any".to_string()];
    let mut exec = Exec::new(&spec, &program, part.cx.clone(), scope, &solver, vec![], &frame, Fork::Osaka);
    exec.oracle = Some(&decide);
    if exec.run(vec![], part.pre).is_err() {
        return Some("the run broke off".into());
    }
    if unknown.get() || real.ending == Ending::OutOfGas || real.ending == Ending::Outside {
        return None;
    }
    if let Some(r) = exec.refused.first() {
        // Allowed only for what is announced as not modelled.
        return if r.why.contains("not modelled") || r.why.contains("not known where") {
            None
        } else {
            Some(r.why.clone())
        };
    }
    let [end] = &exec.ends[..] else { return Some(format!("{} ends", exec.ends.len())) };
    let mine = match end.kind {
        Kind::Success => Ending::Success,
        Kind::Revert => Ending::Revert,
        Kind::Halt(_) => Ending::Halt(String::new()),
    };
    let same = matches!((&mine, &real.ending), (Ending::Halt(_), Ending::Halt(_))) || mine == real.ending;
    if !same {
        return Some(format!("ends as {:?}, in revm as {:?}", end.kind, real.ending));
    }
    let mut e = Eval::new(&a, &[], &model);
    if end.kind == (Kind::Halt("")) || matches!(end.kind, Kind::Halt(_)) {
        return Some(String::new());
    }
    let mut bytes = |mem: T, off: T, len: T| -> Option<Vec<u8>> {
        let n = low64(&e.bv(len).ok()?)?;
        (0..n).map(|i| e.bv(a.read(mem, a.add_n(off, i), 1)).ok().map(|b| to_bytes(&b, 1)[0])).collect()
    };
    let out = bytes(end.ret.0, end.ret.1, end.ret.2)?;
    if out != real.output {
        return Some(format!("returns {out:02x?}, in revm {:02x?}", real.output));
    }
    if end.kind != Kind::Success {
        return Some(String::new());
    }
    let logs = end.path.logs.as_ref()?;
    if logs.len() != real.logs.len() {
        return Some("another number of logs".into());
    }
    for (l, (topics, data)) in logs.iter().zip(&real.logs) {
        if &bytes(l.memory, l.off, l.len)? != data {
            return Some("other data in a log".into());
        }
        let mut e = Eval::new(&a, &[], &model);
        for (t, x) in l.topics.iter().zip(topics) {
            if e.bv(*t).ok()? != *x {
                return Some("another topic in a log".into());
            }
        }
    }
    for (t, x) in [(end.path.state.storage, &real.storage), (end.path.state.transient, &real.transient)] {
        let Ok(Val::Words(w)) = Eval::new(&a, &[], &model).val(t) else { return None };
        if *w != *x {
            return Some(format!("leaves {w:?}, in revm {x:?}"));
        }
    }
    Some(String::new())
}

fn many(seed: u64, count: u64) {
    with_stack(|| {
        let mut r = Rng::new(seed);
        let mut endings: BTreeMap<String, u32> = BTreeMap::new();
        for n in 0..count {
            let code = program(&mut r);
            let input = input(&mut r);
            match compare(&code, &input) {
                Some(e) if e.is_empty() => {
                    let e = format!("{:?}", run(&code, &input, Fork::Osaka).ending);
                    *endings.entry(e.split('(').next().unwrap_or("").to_string()).or_default() += 1;
                }
                Some(e) => panic!("program {n}: {e}\n{}\n{input:?}", disassemble(&code, Fork::Osaka)),
                None => *endings.entry("not compared".into()).or_default() += 1,
            }
        }
        println!("{endings:?}");
        assert!(endings["Success"] as u64 > count / 3, "{endings:?}");
        assert!(endings["Revert"] as u64 > count / 20 && endings["Halt"] as u64 > count / 100, "{endings:?}");
    })
    .unwrap();
}

#[test]
fn random_programs() {
    many(1, 4000);
}

/// `MANTIS_EVM_PROGRAMS=1000000 cargo test --release -p mantis-evm --test against_revm -- --ignored`
#[test]
#[ignore = "takes as long as it is told"]
fn very_many_random_programs() {
    let n = std::env::var("MANTIS_EVM_PROGRAMS").ok().and_then(|n| n.parse().ok()).unwrap_or(100_000);
    many(std::process::id().into(), n);
}

/// Bytes beyond the end are zero, also where counting on from an offset goes past the largest word.
#[test]
fn copies_from_far_away() {
    let top = (num_bigint::BigUint::from(1u8) << 256u32) - 1u8;
    with_stack(|| {
        for back in [0u64, 1, 5, 31, 32, 40] {
            for n in [1u8, 2, 32, 33, 64] {
                for copy in [0x37u8, 0x39] {
                    // The offset from calldata; the length as a number, or from calldata as well.
                    let fixed = [&[0x60, n][..], &[0x5f, 0x35, 0x5f, copy, 0x60, 0x40, 0x5f, 0xf3]].concat();
                    let open = [&[0x60, 0x20, 0x35, 0x5f, 0x35, 0x5f, copy, 0x60, 0x40, 0x5f, 0xf3][..]].concat();
                    let mut calldata = to_bytes(&(&top - back), 32);
                    calldata.extend(to_bytes(&n.into(), 32));
                    let input = Input { calldata, gas: 1_000_000, ..Input::default() };
                    for code in [fixed, open] {
                        assert_eq!(compare(&code, &input), Some(String::new()), "{back} {n} {copy:#x}");
                    }
                }
            }
        }
        // The same for a word of calldata.
        for back in 0u64..40 {
            let code = [0x5f, 0x35, 0x35, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];
            let input = Input { calldata: to_bytes(&(&top - back), 32), gas: 1_000_000, ..Input::default() };
            assert_eq!(compare(&code, &input), Some(String::new()), "{back}");
        }
    })
    .unwrap();
}

/// Each instruction with numbers on all sides of its edges.
#[test]
fn corner_values() {
    let two = |n: u32| num_bigint::BigUint::from(1u8) << n;
    let one = num_bigint::BigUint::from(1u8);
    let zero = num_bigint::BigUint::default();
    let values = [
        zero.clone(),
        one.clone(),
        2u8.into(),
        31u8.into(),
        32u8.into(),
        255u8.into(),
        256u32.into(),
        two(128),
        two(255) - &one,
        two(255),
        two(255) + &one,
        two(256) - 2u8,
        two(256) - &one,
    ];
    with_stack(|| {
        for c in (0x01..=0x0b).chain(0x10..=0x1e) {
            let (_, takes, _) = op::info(c, Fork::Osaka).unwrap();
            for (i, x) in values.iter().enumerate() {
                for (j, y) in values.iter().enumerate() {
                    if takes == 1 && j > 0 {
                        continue;
                    }
                    let z = &values[(i * 5 + j * 3 + 1) % values.len()];
                    // Once from calldata, which we follow as variables, and once as numbers in the code.
                    let mut calldata = vec![];
                    let (mut open, mut fixed) = (vec![], vec![]);
                    for (k, v) in [x, y, z].iter().take(takes).enumerate().rev() {
                        push(&mut open, &(32 * k).into());
                        open.push(0x35);
                        push(&mut fixed, v);
                    }
                    for v in [x, y, z] {
                        calldata.extend(to_bytes(v, 32));
                    }
                    for mut code in [open, fixed] {
                        code.extend([c, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
                        let input = Input { calldata: calldata.clone(), gas: 1_000_000, ..Input::default() };
                        let r = compare(&code, &input);
                        assert_eq!(
                            r,
                            Some(String::new()),
                            "{c:#x} of {x} {y} {z}\n{}",
                            disassemble(&code, Fork::Osaka)
                        );
                    }
                }
            }
        }
    })
    .unwrap();
}
