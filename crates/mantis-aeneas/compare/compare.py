#!/usr/bin/env python3
"""Compares Rust with what Aeneas makes of it.

Aeneas does not translate Rust's library. It has a model of it, written by hand in Lean, and a proof about a program
is worth as much as the models that the program uses. So this makes the same calls twice, with the compiled program and
with its translation, and compares what comes out: a value or a panic.

    compare.py            compares, and says whether compared.txt is still right
    compare.py --write    writes compared.txt
    compare.py --only X   compares the functions with X in their names

The functions are in integers.py (for each integer type), in programs.rs and in few.rs. A function that is marked with
"differs" has to differ: this is what Mantis refuses. The variables MANTIS_AENEAS, MANTIS_AENEAS_RUST, MANTIS_AENEAS_LEAN
and MANTIS_AENEAS_MATHLIB say where everything is, as for Mantis itself.
"""

import argparse
import collections
import os
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

import integers

HERE = pathlib.Path(__file__).resolve().parent
LIST = HERE / "compared.txt"
# Parts are independent of each other, and one Lean takes about 2 GB.
PARTS, AT_ONCE = 8, 3
HEAD = re.compile(r"((?://[^\n]*\n)*)pub fn (\w+)\(([^)]*)\)")


def value(t, text):
    """An argument in a file with functions: a number, MAX-1, MIN+3, true or 'x'."""
    if t == "bool":
        return {"true": True, "false": False}[text]
    if t == "char":
        return text[1:-1].encode().decode("unicode_escape")
    m = re.fullmatch(r"(MIN|MAX)?([+-]?\d+)?", text)
    return {"MIN": integers.low(t), "MAX": integers.high(t), None: 0}[m[1]] + int(m[2] or 0)


def in_rust(t, x):
    if t == "bool":
        return str(x).lower()
    if t == "char":
        return f"'\\u{{{ord(x):x}}}'"
    return f"{t}::MIN" if x == integers.low(t) else f"({x}{t})"


def in_lean(t, x):
    if t == "bool":
        return str(x).lower()
    if t == "char":
        return f"(Char.ofNat {ord(x)})"
    return f"({t}Of ({x}))" if "size" in t else f"({x})#{t}"


def programs(file):
    """A file with functions: its text, and its functions as integers.py has them."""
    text = (HERE / file).read_text()
    found = []
    for notes, name, inside in HEAD.findall(text):
        note = dict(re.findall(r"// (calls|differs): (.*)", notes))
        if "calls" in note:
            takes = [p.split(":")[1].strip() for p in inside.split(",") if ":" in p]
            calls = [c.strip() for c in note["calls"].split("|")]
            calls = [tuple(value(t, x.strip()) for t, x in zip(takes, c.split(",") if takes else [])) for c in calls]
            found.append((name, None, takes, calls, note.get("differs")))
    return text, found


class Tools:
    def __init__(self):
        names = ["MANTIS_AENEAS", "MANTIS_AENEAS_RUST", "MANTIS_AENEAS_LEAN", "MANTIS_AENEAS_MATHLIB"]
        missing = [n for n in names if not os.environ.get(n)]
        if missing:
            sys.exit(f"{', '.join(missing)} not set: docs/aeneas.md says what they are")
        self.root, self.rust, self.lean, mathlib = (pathlib.Path(os.environ[n]).resolve() for n in names)
        built = ".lake/build/lib/lean"
        folders = [self.root / "backends/lean" / built, mathlib / built]
        folders += sorted(p / built for p in (mathlib / ".lake/packages").iterdir())
        self.path = os.pathsep.join(map(str, folders))
        self.version = self.run([self.root / "aeneas", "-version"], HERE).splitlines()[0].strip()

    def run(self, command, folder, may_fail=False, **more):
        lib = str(self.rust / "lib")
        env = {"PATH": f"{self.rust / 'bin'}:/usr/bin:/bin", "HOME": str(folder), "CHARON_TOOLCHAIN_IS_IN_PATH": "1"}
        env |= {"DYLD_FALLBACK_LIBRARY_PATH": lib, "LD_LIBRARY_PATH": lib, **more}
        done = subprocess.run(list(map(str, command)), cwd=folder, env=env, capture_output=True, text=True)
        if done.returncode and not may_fail:
            sys.exit(f"{pathlib.Path(command[0]).name} failed in {folder}:\n{(done.stdout + done.stderr)[-4000:]}")
        return done.stdout


def results(text):
    return dict(line.split(" = ", 1) for line in text.splitlines() if re.match(r"\w+ \d+ = ", line))


def part(tools, folder, text, functions):
    """Both results of each call, and what each function rests on."""
    folder.mkdir()
    main = ["#![allow(warnings)]", '#[path = "program.rs"]', "mod program;", (HERE / "show.rs").read_text()]
    main += ["fn main() {", "    std::panic::set_hook(Box::new(|_| {}));"]
    lean = [(HERE / "show.lean").read_text()]
    for name, _, takes, calls, _ in functions:
        said = [", ".join(map(in_rust, takes, c)) for c in calls]
        main += [f'    call("{name} {i}", || program::{name}({c}));' for i, c in enumerate(said)]
        said = [" ".join([f"program.{name}", *map(in_lean, takes, c)]) for c in calls]
        lean += [f'#eval calls "{name}" [{", ".join(f"(fun _ => outcome ({c}))" for c in said)}]']
    lean += [(HERE / "uses.lean").read_text()]
    (folder / "program.rs").write_text(text)
    (folder / "main.rs").write_text("\n".join([*main, "}"]))

    # The options are those of Mantis, in src/translate.rs.
    edition = ["--edition=2024", "-Coverflow-checks=on", f"--sysroot={tools.rust}"]
    tools.run([tools.rust / "bin/rustc", *edition, "-Cdebuginfo=0", "main.rs"], folder)
    rust = results(tools.run([folder / "main"], folder))
    charon = ["rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", "--no-doc-comments"]
    charon += ["--dest-file", "program.llbc", "--", "program.rs", "--crate-type=lib", "--crate-name=program", *edition]
    tools.run([tools.root / "charon", *charon], folder)
    aeneas = ["-backend", "lean", "-use-lean-modules", "false", "-no-progress-bar", "-dest", ".", "program.llbc"]
    tools.run([tools.root / "aeneas", *aeneas], folder)

    # Aeneas marks all it writes as something that is not run. Most of it can be.
    program = (folder / "Program.lean").read_text().replace("\nnoncomputable section\n", "\n")
    options = "set_option compiler.extract_closed false\nset_option linter.all false\nset_option maxErrors 100000\n"
    program = program.replace("\nnamespace program\n", f"\n{options}\nnamespace program\n")
    (folder / "Run.lean").write_text(program + "\n" + "\n".join(lean))
    done = tools.run([tools.lean / "bin/lean", "Run.lean"], folder, may_fail=True, LEAN_PATH=tools.path)
    (folder / "lean.txt").write_text(done)
    uses, unknown = (dict(re.findall(rf"^(\w+) {w} (.*)$", done, re.M)) for w in ("rests on", "needs"))
    return rust, results(done), uses, unknown


def main():
    ask = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ask.add_argument("--write", action="store_true", help="write compared.txt")
    ask.add_argument("--only", metavar="X", default="", help="compare the functions with X in their names")
    ask.add_argument("--keep", metavar="FOLDER", type=pathlib.Path, help="leave all files in this new folder")
    ask = ask.parse_args()
    tools = Tools()
    numbers = [f for f in integers.Integers().all if ask.only in f[0]]
    files = [(text, [f for f in fs if ask.only in f[0]]) for text, fs in map(programs, ("programs.rs", "few.rs"))]
    own = [f for _, fs in files for f in fs]
    size = -(-len(numbers) // PARTS) or 1
    parts = [("\n".join(f[1] for f in p), p) for p in (numbers[i : i + size] for i in range(0, len(numbers), size))]
    parts += [(text, fs) for text, fs in files if fs]
    rust, lean, uses, unknown = {}, {}, {}, {}
    with tempfile.TemporaryDirectory() as temporary, ThreadPoolExecutor(AT_ONCE) as pool:
        folder = ask.keep or pathlib.Path(temporary)
        folder.mkdir(exist_ok=True)
        folder = folder.resolve()
        for r, l, u, n in pool.map(lambda p: part(tools, folder / f"part{p[0]}", *p[1]), enumerate(parts)):
            rust |= r
            lean |= l
            uses |= u
            unknown |= n

    wrong, good, expected, calls = [], set(), collections.Counter(), 0
    for name, _, takes, given, differs in numbers + own:
        calls += len(given)
        keys = [f"{name} {i}" for i in range(len(given))]
        if name in unknown:
            wrong.append(f"{name}: Aeneas knows nothing about {unknown[name]}")
            continue
        if any(k not in lean for k in keys) or name not in uses:
            wrong.append(f"{name}: Lean cannot run the translation")
            continue
        bad = [i for i, k in enumerate(keys) if rust[k] != lean[k]]
        shown = [f"{name}({', '.join(map(in_rust, takes, given[i]))})" for i in bad[:3]]
        shown = [f"{s} is {rust[keys[i]]} in Rust and {lean[keys[i]]} in Lean" for s, i in zip(shown, bad)]
        if differs:
            expected[differs] += len(bad)
            if not bad:
                wrong.append(f"{name}: is marked with a difference and has none")
        elif bad:
            wrong += shown
        else:
            good |= set(uses[name].split())
    print(f"{len(numbers) + len(own)} functions, {calls} calls, {len(good)} parts of Aeneas's library")
    for why, n in expected.items():
        print(f"known, and refused by Mantis: {why} ({n} calls)")
    for w in wrong:
        print(f"WRONG: {w}")
    if not wrong and not ask.only:
        now = f"# What compare.py has compared with Rust. {tools.version}\n" + "".join(f"{n}\n" for n in sorted(good))
        if ask.write:
            LIST.write_text(now)
        elif not LIST.is_file() or LIST.read_text() != now:
            wrong.append("compared.txt")
            print("WRONG: compared.txt is not what comes out now; compare.py --write writes it")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
