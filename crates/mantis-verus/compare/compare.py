#!/usr/bin/env python3
"""Compares what Verus says about Rust's library with Rust.

Calls with chosen arguments are run by the compiled program. Then Verus is asked about each one:
- where Rust panics, Verus must not accept the call;
- where Rust returns something, Verus must not be able to prove that it is something else.
Verus has three ways to decide, and each is asked: z3, bit vectors, and an interpreter of its own.

Finds Verus the way Mantis does, see docs/verus.md. With --all there are more arguments.
"""

import argparse
import itertools
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
BITS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "u128": 128, "usize": 64}
UNSIGNED = list(BITS)
SIGNED = ["i" + t[1:] for t in UNSIGNED]


@dataclass
class Call:
    name: str
    given: list  # (name, type, value) of each argument
    body: str
    results: list  # names; with an @ behind it, a sequence
    returned: list = field(default_factory=list)
    panics: bool = False


def bits(t):
    return BITS["u" + t[1:]]


def ends(t):
    return (0, 2 ** bits(t) - 1) if t[0] == "u" else (-(2 ** (bits(t) - 1)), 2 ** (bits(t) - 1) - 1)


def literal(value, t):
    return f"({value}{t})"


def numbers(t):
    """Values around the ends, around zero and in between."""
    low, high = ends(t)
    some = {low, low + 1, high, high - 1, 0, 1, 2, 3, 7, 10, 100, high // 2, high // 3, 1 << bits(t) // 2}
    return sorted(some | ({-1, -2, -7, -10, low // 2} if t[0] == "i" else set()))


class Calls:
    def __init__(self, everything):
        self.all, self.many, self.random = [], everything, random.Random(7)

    def add(self, name, body, *results, given=()):
        self.all.append(Call(name, list(given), body, list(results)))

    def two(self, name, body, t, u, most, results=("r",)):
        """With pairs of numbers, those at the ends first."""
        pairs = list(itertools.product(numbers(t), numbers(u)))
        self.random.shuffle(pairs)
        pairs.sort(key=lambda p: not (p[0] in ends(t) and (p[1] in ends(u) or p[1] in (-1, 0, 1))))
        for a, b in pairs[: most if self.many else most // 2]:
            self.add(f"{t} {name}", body, *results, given=[("a", t, a), ("b", u, b)])

    def shifts(self, name, body, t):
        n = bits(t)
        for a in self.random.sample(numbers(t), 3 if self.many else 1):
            for b in (0, 1, 3, n - 1, n, n + 1, 2 * n, 2**32 - 1):
                self.add(f"{t} {name}", body, "r", given=[("a", t, a), ("b", "u32", b)])

    def one(self, name, body, t, *results):
        for a in numbers(t) if self.many else self.random.sample(numbers(t), 6) + list(ends(t)):
            self.add(f"{t} {name}", body, *results, given=[("a", t, a)])

    def integers(self):
        for t in UNSIGNED + SIGNED:
            unsigned = t[0] == "u"
            other = ("i" if unsigned else "u") + t[1:]
            same = "wrapping_add wrapping_sub wrapping_mul checked_add checked_sub checked_mul checked_div checked_rem"
            same += " checked_div_euclid checked_rem_euclid abs_diff"
            if unsigned:
                same += " checked_next_multiple_of saturating_add saturating_sub saturating_mul is_multiple_of"
            for f in same.split():
                self.two(f, f"let r = a.{f}(b);", t, t, 14)
            mixed = "wrapping_add_signed checked_add_signed"
            if not unsigned:
                mixed = "wrapping_add_unsigned checked_add_unsigned checked_sub_unsigned"
            for f in mixed.split():
                self.two(f, f"let r = a.{f}(b);", t, other, 14)
            for f in "wrapping_shl wrapping_shr rotate_left rotate_right checked_shl checked_shr".split():
                self.shifts(f, f"let r = a.{f}(b);", t)
            for sign in "+-*/%&|^":
                self.two(sign, f"let r = a {sign} b;", t, t, 16)
            for sign in ("<<", ">>"):
                self.shifts(sign, f"let r = a {sign} b;", t)
            n = bits(t)
            powers = [(2, 0), (2, n - 2), (2, n - 1), (2, n), (3, 5), (0, 0), (0, 3), (1, 7), (10, 3)]
            for a, b in powers + ([] if unsigned else [(-1, 3), (-2, n - 1), (-2, n)]):
                self.add(f"{t} checked_pow", "let r = a.checked_pow(b);", "r", given=[("a", t, a), ("b", "u32", b)])
            self.one("checked_neg", "let r = a.checked_neg();", t, "r")
            self.one("!", "let r = !a;", t, "r")
            if unsigned:
                counts = "trailing_zeros leading_zeros count_ones"
                counts += "" if t in ("u128", "usize") else " trailing_ones leading_ones reverse_bits"
                for f in counts.split():
                    self.one(f, f"let r = a.{f}();", t, "r")
            else:
                self.one("-", "let r = -a;", t, "r")
            for to in self.random.sample(UNSIGNED + SIGNED, 4):
                self.one(f"as {to}", f"let r = a as {to};", t, "r")
                into = f"let q: Result<{to}, _> = <{to} as TryFrom<{t}>>::try_from(a); let k = q.is_ok();"
                self.one(f"try {to}", into + " let r = match q { Ok(x) => x, Err(_) => 0 };", t, "k", "r")
            for f in ("min", "max"):
                self.two(f, f"let r = core::cmp::{f}(a, b);", t, t, 5)
            order = "let r = a.cmp(&b); let q = a.partial_cmp(&b); let l = a < b; let g = a >= b;"
            self.two("cmp", order, t, t, 6, ("r", "q", "l", "g"))
            self.two("range", "let mut i = a..b; let r = i.next(); let q = i.next();", t, t, 10, ("r", "q"))

    def collections(self):
        three = "let mut v: Vec<u8> = Vec::new(); v.push(1); v.push(2); v.push(3);"
        deque = "std::collections::VecDeque<u8>"
        both = f"let mut d: {deque} = std::collections::VecDeque::new(); d.push_back(1); d.push_back(2);"
        for i in (0, 1, 2, 3, 4, 2**64 - 1):
            n = f"{i}usize"
            self.add("Vec index", f"{three} let r = v[{n}];", "r")
            self.add("Vec remove", f"{three} let r = v.remove({n});", "r", "v@")
            self.add("Vec swap_remove", f"{three} let r = v.swap_remove({n});", "r", "v@")
            self.add("Vec insert", f"{three} v.insert({n}, 9);", "v@")
            self.add("Vec truncate", f"{three} v.truncate({n});", "v@")
            self.add("Vec split_off", f"{three} let w = v.split_off({n});", "v@", "w@")
            self.add("slice split_at", f"{three} let (a, b) = v.as_slice().split_at({n});", "a@", "b@")
            found = "let r = match g { Some(x) => Some(*x), None => None };"
            self.add("slice get", f"{three} let g = v.as_slice().get({n}); {found}", "r")
            self.add("slice swap", f"{three} v.as_mut_slice().swap({n}, 1);", "v@")
            self.add("slice rotate_left", f"{three} v.as_mut_slice().rotate_left({n});", "v@")
            self.add("slice rotate_right", f"{three} v.as_mut_slice().rotate_right({n});", "v@")
            self.add("slice split_at_checked", f"{three} let r = v.as_slice().split_at_checked({n}).is_some();", "r")
            self.add("slice chunks", f"{three} let c = v.as_slice().chunks({n}); let r = 1u8;", "r")
            self.add("VecDeque index", f"{both} let r = d[{n}];", "r")
            self.add("VecDeque remove", f"{both} let r = d.remove({n}); let n = d.len();", "r", "n")
            self.add("VecDeque insert", f"{both} d.insert({n}, 7); let r = d.pop_front(); let q = d.len();", "r", "q")
            split = f"let e = d.split_off({n}); let r = d.len(); let q = e.len();"
            self.add("VecDeque split_off", f"{both} {split}", "r", "q")
        for a, b in ((0, 0), (0, 3), (1, 2), (2, 1), (1, 4), (3, 3), (4, 4), (3, 2), (0, 2**64 - 1)):
            for r in (f"{a}usize..{b}usize", f"{a}usize..={b}usize", f"{a}usize..", f"..{b}usize", f"..={b}usize"):
                self.add("slice of a range", f"{three} let s = &v.as_slice()[{r}];", "s@")
            for r in (f"{a}usize..{b}usize", f"{a}usize..={b}usize"):
                self.add("slice get of a range", f"{three} let r = v.as_slice().get({r}).is_some();", "r")
                self.add("slice copy_within", f"{three} v.as_mut_slice().copy_within({r}, 1);", "v@")
                self.add("range contains", f"let g = {r}; let r = g.contains(&1usize);", "r")
        for n in (0, 1, 2, 3, 5):
            fours = f"let mut w: Vec<u8> = vec![4u8; {n}usize];"
            self.add("vec!", fours, "w@")
            self.add("Vec resize", f"{three} v.resize({n}usize, 9);", "v@")
            self.add("Vec append", f"{three} {fours} v.append(&mut w);", "v@", "w@")
            self.add("Vec extend_from_slice", f"{three} {fours} v.extend_from_slice(w.as_slice());", "v@")
            self.add("Vec clone_from", f"{three} {fours} w.clone_from(&v);", "w@")
            self.add("Vec ==", f"{three} {fours} let r = v == w;", "r")
            self.add("Vec pop", f"{fours} let r = w.pop(); let q = w.is_empty();", "r", "q", "w@")
            self.add("slice copy_from_slice", f"{three} {fours} v.as_mut_slice().copy_from_slice(w.as_slice());", "v@")
            ones = f"let w: Vec<u8> = vec![1u8; {n}usize]; let s = v.as_slice(); let t = w.as_slice();"
            self.add("slice starts_with", f"{three} {ones} let r = s.starts_with(t); let q = s.ends_with(t);", "r", "q")
        self.add("slice reverse", f"{three} v.as_mut_slice().reverse();", "v@")
        self.add("slice sort", f"{three} v.push(0); v.as_mut_slice().sort(); let r = v[0usize];", "r")
        for kind in ("HashMap", "BTreeMap"):
            m = f"let mut m: std::collections::{kind}<u8, u16> = std::collections::{kind}::new();"
            m += " let a = m.insert(1, 10); let b = m.insert(1, 11); let c = m.insert(2, 20); let n = m.len();"
            m += " let d = m.remove(&1); let e = m.remove(&1); let f = m.contains_key(&2);"
            self.add(kind, m, *"abcndef")

    def values(self):
        asks = "unwrap() expect(\"x\") unwrap_or(9) is_some() is_none() unwrap_or_default() ok_or(7u16)"
        for o in ("Some(3u8)", "None::<u8>"):
            for f in asks.split():
                self.add("Option", f"let o = {o}; let r = o.{f};", "r")
            self.add("Option take", f"let mut o = {o}; let r = o.take();", "r", "o")
            self.add("Option get_or_insert", f"let mut o = {o}; let r = *o.get_or_insert(4);", "r", "o")
            for other in ("Some(3u8)", "Some(4u8)", "None::<u8>"):
                self.add("Option cmp", f"let o = {o}; let z = {other}; let r = o.cmp(&z); let q = o == z;", "r", "q")
        asks = "unwrap() unwrap_err() expect(\"x\") expect_err(\"x\") unwrap_or(9) is_ok() is_err() ok() err()"
        asks += " unwrap_or_default() and(Ok::<u32,u16>(8)) or(Err::<u8,u8>(2))"
        for o in ("Ok::<u8, u16>(3)", "Err::<u8, u16>(4)"):
            for f in asks.split():
                self.add("Result", f"let o = {o}; let r = o.{f};", "r")
        kinds = "uppercase lowercase alphabetic digit alphanumeric hexdigit punctuation graphic whitespace control"
        ascii_ = " ".join(f"let r{i} = c.is_ascii_{k}();" for i, k in enumerate(kinds.split()))
        ascii_ += " let u = c.to_ascii_uppercase(); let l = c.to_ascii_lowercase(); let k = c.is_ascii();"
        results = [f"r{i}" for i in range(10)] + ["u", "l", "k"]
        edges = (1, 9, 12, 32, 48, 57, 65, 70, 90, 97, 102, 122, 127)
        around = {n + d for n in edges for d in (-1, 0, 1)}
        for n in sorted(around) + [255]:
            self.add("u8 is_ascii", f"let c = {n}u8; {ascii_}", *results)
        for n in sorted(around) + [0x85, 0xA0, 0x7FF, 0x800, 0x3000, 0xD55C, 0xFFFF, 0x10000, 0x1F600]:
            more = "let n = c.len_utf8(); let w = c.is_whitespace();"
            self.add("char", f"let c = '\\u{{{n:x}}}'; {ascii_} {more}", *results, "n", "w")


def run_rust(calls, rust, folder):
    text = "#![allow(warnings)]\n" + (HERE / "show.rs").read_text()
    text += "fn main() {\n    std::panic::set_hook(Box::new(|_| ()));\n"
    for c in calls:
        given = " ".join(f"let {n}: {t} = black_box({literal(v, t)});" for n, t, v in c.given)
        shown = ", ".join(f"(&{r[:-1]}[..]).show()" if r.endswith("@") else f"{r}.show()" for r in c.results)
        text += f"    call(|| {{ {given} {c.body} vec![{shown}] }});\n"
    (folder / "native.rs").write_text(text + "}\n")
    subprocess.run(
        [rust / "bin/rustc", "--edition=2024", "-Cdebug-assertions=on", "-o", folder / "native", folder / "native.rs"],
        check=True,
    )
    lines = subprocess.run([folder / "native"], check=True, capture_output=True, text=True).stdout.splitlines()
    assert len(lines) == len(calls), "a call printed something of its own"
    for c, line in zip(calls, lines):
        c.panics, c.returned = line == "PANIC", line.split("\t")


class Verus:
    HEAD = "#![allow(warnings)]\nuse vstd::prelude::*;\nuse std::cmp::Ordering;\nverus! {\nglobal size_of usize == 8;\n"

    def __init__(self, root, rust, folder):
        self.root, self.rust, self.folder = root, rust, folder
        libraries = dict.fromkeys(("DYLD_FALLBACK_LIBRARY_PATH", "LD_LIBRARY_PATH"), str(rust / "lib"))
        self.env = os.environ | {"VERUS_Z3_PATH": str(root / "z3")} | libraries

    def proves(self, name, functions, kinds):
        """The names of those that Verus proves. `functions` has a line for each name, `kinds` what it is about."""
        left, proved, refused = dict(functions), set(), Counter()
        while left:
            names = list(left)
            path = self.folder / f"{name}.rs"
            path.write_text(self.HEAD + "\n".join(left.values()) + "\n}\n")
            options = "--output-json --time-expanded --num-threads 2 --multiple-errors 0 --rlimit 5"
            done = subprocess.run(
                [self.root / "rust_verify", "--sysroot", self.rust, path, *options.split()]
                + ["--", "--crate-type=lib", "--error-format=json"],
                capture_output=True,
                text=True,
                cwd=self.folder,
                env=self.env,
            )
            wrong = set()
            for line in done.stderr.splitlines():
                message = json.loads(line) if line.startswith("{") else {}
                for span in message.get("spans", []) if message.get("level", "").startswith("error") else []:
                    at = span["line_start"] - self.HEAD.count("\n") - 1
                    if span["file_name"].endswith(path.name) and 0 <= at < len(names):
                        wrong.add(names[at])
            asked = re.findall(r'"function": "[^"]*::(\w+)",.*?"success": (true|false)', done.stdout, re.S)
            if asked or done.returncode == 0:
                failed = wrong | {n for n, success in asked if success == "false"}
                return proved | (set(names) - failed)
            if not wrong:
                sys.exit(f"Verus could not read {name}.rs:\n{done.stderr[-2000:]}")
            # Verus stops at what it cannot read, or what its interpreter does not decide, before it asks anything.
            # What was not decided three times is not asked about again.
            refused.update(kinds[n] for n in wrong)
            left = {n: f for n, f in left.items() if n not in wrong and refused[kinds[n]] < 3}
        return proved


def questions(calls):
    """For each way to decide: name -> the function for "it is this", and that for "it is something else"."""
    z3, vectors, interpreter = {}, {}, {}
    for i, c in enumerate(calls):
        given = ", ".join(f"{n}: {t}" for n, t, _ in c.given)
        needs = "requires " + ", ".join(f"{n} == {literal(v, t)}" for n, t, v in c.given) if c.given else ""
        use = "broadcast use {vstd::std_specs::hash::group_hash_axioms, vstd::seq_lib::group_seq_properties};"
        if c.panics:
            z3[i] = [f"fn q{i}({given}) {needs} {{ {use} {c.body} }}"]
            continue
        same = " && ".join(f"{r} =~= {v}" if r.endswith("@") else f"{r} == {v}" for r, v in zip(c.results, c.returned))
        z3[i] = [f"fn q{i}({given}) {needs} {{ {use} {c.body} assert({claim}); }}" for claim in (same, f"!({same})")]
        one = re.fullmatch(r"let r = ([^;]*);", c.body)
        kind = c.name.split(" ", 1)[1] if c.given else ""
        # In a claim, / and % of signed numbers are those of mathematics and not those of Rust.
        if not one or "core::" in c.body or (c.name[0] == "i" and kind in ("/", "%")):
            continue
        values = {n: literal(v, t) for n, t, v in c.given}
        what = re.sub(r"\b[ab]\b", lambda m: values[m.group()], one.group(1))
        claims = [f"({what}) {sign} {c.returned[0]}" for sign in ("==", "!=")]
        if re.fullmatch(r"[^a-z]*|as \w+", kind):
            vectors[i] = [f"proof fn q{i}() {{ assert({claim}) by (bit_vector); }}" for claim in claims]
        interpreter[i] = [f"proof fn q{i}() {{ assert({claim}) by (compute_only); }}" for claim in claims[:1]]
    return {"z3": z3, "bit vectors": vectors, "the interpreter": interpreter}


def tools():
    """The folders of Verus and of its Rust toolchain."""
    root = os.environ.get("MANTIS_VERUS") or shutil.which("verus")
    if not root:
        sys.exit("Verus is not here, see docs/verus.md")
    root = Path(root).resolve()
    root = root.parent if root.is_file() else root
    wanted = json.loads((root / "version.json").read_text())["verus"]["toolchain"].split()[0]
    home = Path(os.environ.get("RUSTUP_HOME") or Path.home() / ".rustup")
    rust = Path(os.environ.get("MANTIS_VERUS_RUST") or home / "toolchains" / wanted).resolve()
    if not (rust / "bin/rustc").is_file():
        sys.exit(f"the Rust toolchain {wanted} is not in {rust}, see docs/verus.md")
    return root, rust


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("--all", action="store_true", help="more arguments for each function; some ten minutes")
    ask = options.parse_args()
    root, rust = tools()
    make = Calls(ask.all)
    make.integers()
    make.collections()
    make.values()
    calls, bad, tally = make.all, [], Counter()
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(3) as pool:
        folder = Path(folder)
        run_rust(calls, rust, folder)
        verus = Verus(root, rust, folder)

        def ask_all(way, which, asked):
            parts = [asked[k : k + 400] for k in range(0, len(asked), 400)]
            kinds = {f"q{i}": calls[i].name for i, _ in asked}
            file = f"{way.replace(' ', '_')}_{which}"
            jobs = [
                pool.submit(verus.proves, f"{file}_{k}", {f"q{i}": f for i, f in part}, kinds)
                for k, part in enumerate(parts)
            ]
            return {int(n[1:]) for j in jobs for n in j.result()}

        for way, all_ in questions(calls).items():
            proved = ask_all(way, "is", [(i, q[0]) for i, q in all_.items()])
            panics = {i for i in all_ if calls[i].panics}
            bad += [(way, calls[i], "Rust panics, and Verus accepts the call") for i in sorted(proved & panics)]
            opposite = [(i, q[1]) for i, q in all_.items() if i not in proved and len(q) > 1]
            contrary = ask_all(way, "is_not", opposite)
            bad += [(way, calls[i], "Verus proves that it is something else") for i in sorted(contrary)]
            right, refused, rest = len(proved - panics), len(panics - proved), len(all_) - len(proved | panics)
            print(f"{way}: {right} results proved, {refused} panics refused, {rest} left open")
    for way, c, what in bad:
        given = ", ".join(f"{n} = {v}" for n, _, v in c.given)
        print(f"WRONG, {way}: {c.name}: {c.body} {given}: {c.returned}: {what}")
    print(f"{len({c.name for c in calls})} functions, {len(calls)} calls, {len(bad)} wrong")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
