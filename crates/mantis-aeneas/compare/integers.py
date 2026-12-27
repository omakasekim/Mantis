"""Functions about numbers, one family at a time, for every integer type.

Only what Aeneas has a model of is here. A family that is missing (`pow`, `abs_diff`, `count_ones`, ...) is one that
Aeneas does not know, and a program that uses it is refused with its name.
"""

import random

UNSIGNED = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "u128": 128, "usize": 64}
SIGNED = {"i8": 8, "i16": 16, "i32": 32, "i64": 64, "i128": 128, "isize": 64}
BITS = {**UNSIGNED, **SIGNED}

REMAINDER = "Aeneas forgets that MIN % -1 overflows"
BACKWARDS = "Aeneas stops a signed range at 0 when it goes backwards"


def low(t):
    return 0 if t in UNSIGNED else -(1 << (BITS[t] - 1))


def high(t):
    return (1 << BITS[t]) - 1 if t in UNSIGNED else (1 << (BITS[t] - 1)) - 1


def fits(t, x):
    return low(t) <= x <= high(t)


class Integers:
    """All of these functions, as (name, text, types of the arguments, calls, why the translation differs or None)."""

    def __init__(self):
        self.random = random.Random(7)
        self.all = []
        for t in BITS:
            self.operators(t)
            self.comparisons(t)
            self.conversions(t)
            self.methods(t)
            self.ranges(t)
            self.panics(t)

    def add(self, name, takes, gives, body, calls, differs=None):
        inside = ", ".join(f"{n}: {t}" for n, t in zip("ab", takes))
        self.all.append((name, f"pub fn {name}({inside}) -> {gives} {{ {body} }}", takes, calls, differs))

    def some(self, t, count=9, *more):
        """Values at the edges of a type and a few between them."""
        near = [0, 1, 2, 3, 7, 42, 100, high(t), high(t) - 1, high(t) // 2, high(t) // 2 + 1, high(t) // 3]
        near += [-1, -2, -3, -7, -100, low(t), low(t) + 1, low(t) // 2]
        near += [self.random.randint(low(t), high(t)) for _ in range(4)]
        near = [x for x in dict.fromkeys(near) if fits(t, x)]
        self.random.shuffle(near)
        return [(x,) for x in dict.fromkeys(near[:count] + [m for m in more if fits(t, m)])]

    def pairs(self, t, count=17):
        """Pairs in which something overflows, is divided by zero or changes its sign, and others."""
        m, n = low(t), high(t)
        out = [(n, 1), (m, 1), (n, n), (m, n), (1, 0), (n, 2), (7, 3), (3, 3), (m, -1), (-7, 2), (-7, 3), (7, -2), (0, m)]
        out = [p for p in out if fits(t, p[0]) and fits(t, p[1])]
        while len(out) < count:
            out += [(self.some(t, 1)[0][0], self.some(t, 1)[0][0])]
        return list(dict.fromkeys(out))

    def operators(self, t):
        names = {"add": "+", "sub": "-", "mul": "*", "div": "/", "rem": "%", "and": "&", "or": "|", "xor": "^"}
        for n, o in names.items():
            differs = REMAINDER if n == "rem" and t in SIGNED else None
            self.add(f"op_{n}_{t}", (t, t), t, f"a {o} b", self.pairs(t), differs)
        self.add(f"op_not_{t}", (t,), t, "!a", self.some(t))
        if t in SIGNED:
            self.add(f"op_neg_{t}", (t,), t, "-a", self.some(t, 9, low(t)))
        for u in dict.fromkeys(["u32", "i32", t, "u8"]):
            by = [k for k in (0, 1, BITS[t] // 2, BITS[t] - 1, BITS[t], BITS[t] + 1, -1) if fits(u, k)]
            calls = [(self.some(t, 1)[0][0], k) for k in by] + [(high(t), 1), (low(t), 1), (low(t), BITS[t] - 1)]
            for n, o in {"shl": "<<", "shr": ">>"}.items():
                self.add(f"op_{n}_{t}_{u}", (t, u), t, f"a {o} b", [c for c in calls if fits(u, c[1])])
        steps = "x ^= b; x |= 1; x &= 0x7f; x += 1; x -= 1; x <<= 0; x >>= 1; x *= 1; x /= 1; x %= 50;"
        self.add(f"op_assign_{t}", (t, t), t, f"let mut x = a; {steps} x", self.pairs(t, 8))
        if t in UNSIGNED:
            self.add(f"op_add_shared_{t}", (t, t), t, "let r = &a; r + b", self.pairs(t, 8))
        self.add(f"op_rem_literal_{t}", (t,), f"({t}, {t})", "(a % 10, a / 10)", self.some(t, 12, low(t), high(t)))

    def comparisons(self, t):
        calls = self.pairs(t, 12)
        for n, o in {"lt": "<", "le": "<=", "gt": ">", "ge": ">=", "eq": "==", "ne": "!="}.items():
            self.add(f"cmp_{n}_{t}", (t, t), "bool", f"a {o} b", calls)
        less, same, more = (f"core::cmp::Ordering::{x}" for x in ("Less", "Equal", "Greater"))
        self.add(f"cmp_{t}", (t, t), "u8", f"match a.cmp(&b) {{ {less} => 1, {same} => 2, {more} => 3 }}", calls)
        partial = f"match a.partial_cmp(&b) {{ Some({less}) => 1, Some({same}) => 2, Some({more}) => 3, None => 4 }}"
        self.add(f"cmp_partial_{t}", (t, t), "u8", partial, calls)
        for f in ("min", "max"):
            self.add(f"cmp_{f}_{t}", (t, t), t, f"a.{f}(b)", calls)
            self.add(f"cmp_{f}_of_{t}", (t, t), t, f"core::cmp::{f}(a, b)", calls)
        self.add(f"cmp_clamp_{t}", (t,), t, "a.clamp(3, 50)", self.some(t))
        generic = "fn same<T: PartialEq>(a: &T, b: &T) -> (bool, bool) { (a == b, a != b) } same(&a, &b)"
        self.add(f"cmp_generic_{t}", (t, t), "(bool, bool)", generic, calls)
        generic = "fn less<T: PartialOrd>(a: T, b: T) -> (bool, bool, bool, bool) { (a < b, a <= b, a > b, a >= b) } less(a, b)"
        self.add(f"cmp_generic_order_{t}", (t, t), "(bool, bool, bool, bool)", generic, calls)

    def conversions(self, t):
        for u in BITS:
            self.add(f"cast_{t}_{u}", (t,), u, f"a as {u}", self.some(t, 8, low(t), high(t)))
            wider = BITS[u] > BITS[t] and "size" not in t + u
            if wider and (t in UNSIGNED) == (u in UNSIGNED):
                self.add(f"from_{t}_{u}", (t,), u, f"{u}::from(a)", self.some(t, 5, low(t), high(t)))
                self.add(f"into_{t}_{u}", (t,), u, "a.into()", self.some(t, 5, low(t), high(t)))
        self.add(f"cast_bool_{t}", ("bool",), t, f"a as {t}", [(True,), (False,)])
        if "size" not in t:
            size = BITS[t] // 8
            for f in ("to_le_bytes", "to_be_bytes"):
                self.add(f"{f}_{t}", (t,), f"[u8; {size}]", f"a.{f}()", self.some(t, 6))
            for f in ("from_le_bytes", "from_be_bytes"):
                self.add(f"{f}_{t}", (t,), t, f"{t}::{f}(a.to_be_bytes())", self.some(t, 6))
        if t in SIGNED:
            self.add(f"cast_unsigned_{t}", (t,), "u" + t[1:], "a.cast_unsigned()", self.some(t, 8, low(t), -1))
        else:
            self.add(f"cast_signed_{t}", (t,), "i" + t[1:], "a.cast_signed()", self.some(t, 8, high(t)))

    def methods(self, t):
        gives = {"wrapping": t, "overflowing": f"({t}, bool)", "checked": f"Option<{t}>", "saturating": t}
        known = {
            "wrapping": ["add", "sub", "mul"],
            "overflowing": ["add", "sub", "mul"],
            "checked": ["add", "sub", "mul", "div", "rem"],
            "saturating": ["add", "sub"],
        }
        for kind, operations in known.items():
            for f in operations:
                differs = REMAINDER if f == "rem" and t in SIGNED else None
                self.add(f"{kind}_{f}_{t}", (t, t), gives[kind], f"a.{kind}_{f}(b)", self.pairs(t), differs)
        by = [0, 1, 3, BITS[t] - 1, BITS[t], BITS[t] + 3, 2 * BITS[t], high("u32")]
        for f in ("wrapping_shl", "wrapping_shr", "rotate_left", "rotate_right"):
            calls = [(self.some(t, 1)[0][0], k) for k in by] + [(low(t), 1), (high(t), 1), (high(t) // 3, 5)]
            self.add(f"{f}_{t}", (t, "u32"), t, f"a.{f}(b)", calls)
        self.add(f"leading_zeros_{t}", (t,), "u32", "a.leading_zeros()", self.some(t, 10, 0, 1, low(t), high(t)))
        self.add(f"consts_{t}", (t,), f"({t}, {t}, u32)", f"let _ = a; ({t}::MIN, {t}::MAX, {t}::BITS)", [(1,)])
        body = "let mut v = [a, b, a]; v[1..].copy_from_slice(&[b, a]); let w = v.to_vec(); (w[1], w.clone()[2])"
        self.add(f"copy_{t}", (t, t), f"({t}, {t})", body, [(3, 4)])
        self.add(f"default_{t}", (t,), t, f"let d: {t} = Default::default(); a | d", [(5,)])
        if t in UNSIGNED:
            self.add(f"is_power_of_two_{t}", (t,), "bool", "a.is_power_of_two()", self.some(t, 8, 0, 1, 64))
            self.add(f"div_ceil_{t}", (t, t), t, "a.div_ceil(b)", self.pairs(t))
            self.add(f"is_multiple_of_{t}", (t, t), "bool", "a.is_multiple_of(b)", self.pairs(t) + [(0, 0), (6, 3)])

    def ranges(self, t):
        """Each way through a range, with the values and their order in what comes out."""
        m, n = low(t), high(t)
        ends = [(0, 0), (0, 5), (5, 0), (n - 3, n), (n, n), (m, m + 3), (-3, 3), (-1, -4), (3, 3), (n, m)]
        ends = [e for e in ends if fits(t, e[0]) and fits(t, e[1])]
        ways = {
            "": "a..b",
            "to": "a..=b",
            "rev": "(a..b).rev()",
            "to_rev": "(a..=b).rev()",
            "step": "(a..b).step_by(2)",
            "to_step": "(a..=b).step_by(2)",
            "step_1": "(a..b).step_by(1)",
            "take": "(a..b).take(2)",
            "rev_take": "(a..b).rev().take(2)",
            "take_while": "(a..b).take_while(|x| *x != 2)",
        }
        mix = "s = s.wrapping_mul(31).wrapping_add(i as u32 & 0xff).wrapping_add(1);"
        for name, way in ways.items():
            differs = BACKWARDS if "rev" in name and t in SIGNED else None
            body = f"let mut s = 1u32; for i in {way} {{ {mix} }} s"
            self.add(f"range_{name}_{t}".replace("__", "_"), (t, t), "u32", body, ends, differs)
        body = f"let mut s = 1u32; for (k, i) in (a..b).enumerate() {{ {mix} s += k as u32; }} s"
        self.add(f"range_enumerate_{t}", (t, t), "u32", body, ends)
        body = f"let mut s = 1u32; for (i, k) in (a..b).zip(3u32..5) {{ {mix} s = s.wrapping_add(k); }} s"
        self.add(f"range_zip_{t}", (t, t), "u32", body, ends)

    def panics(self, t):
        """What a panic says is no part of a claim, but the program has to know how to print it."""
        self.add(f"assert_eq_{t}", (t, t), t, "assert_eq!(a, b); a", [(3, 3), (3, 4)])
        self.add(f"assert_ne_{t}", (t, t), t, "assert_ne!(a, b); a", [(3, 3), (3, 4)])
        # Aeneas does not know "{}" for 128 bits.
        text = "{:?}" if "128" in t else "{} is too large: {0:?}"
        self.add(f"panic_text_{t}", (t,), t, f'if a > 5 {{ panic!("{text}", a) }} a', [(3,), (9,)])
        body = f"let r: Result<{t}, {t}> = if a > 5 {{ Ok(a) }} else {{ Err(a) }};"
        self.add(f"unwrap_{t}", (t,), t, f"{body} r.unwrap()", [(3,), (9,)])
        self.add(f"expect_{t}", (t,), t, f'{body} r.expect("small")', [(3,), (9,)])
