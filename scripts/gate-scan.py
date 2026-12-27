#!/usr/bin/env python3
"""Checks of scripts/gate.sh. None changes anything.

  scripts/gate-scan.py stubs           unfinished code and forbidden placeholders in the sources
  scripts/gate-scan.py names [PATH...] this computer's names in the sources, or in PATH: files and folders,
                                       archives (.tar.gz, .zip, .gz) included. Among the sources also files
                                       that git ignores: they would be missing from the release
  scripts/gate-scan.py links [DIR]     links in the documents to a file or a heading that is not there; with DIR
                                       in the documents of that folder, and nothing outside of it counts as there
  scripts/gate-scan.py tests LOG CODE  the output of `cargo test -- --show-output` and its exit code: what
                                       failed, ended without a report, or was not tested; the last line sums up

Exit 0: nothing found. 1: found, one line each. 2: the check could not be made.

Names are the home folder, the user, the computer, and the temporary folder. A name is printed as
<home>, <user> or <computer>, so a log of this check does not spread it.
"""

import gzip
import io
import os
import re
import socket
import subprocess
import sys
import tarfile
import zipfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SELF = "scripts/gate-scan.py"

ALLOWED = {"REPLACE_UUID", "REPLACE_SERVER_IP", "REPLACE_PUBLIC_KEY", "REPLACE_SHORT_ID"}
STUBS = [
    (re.compile(r"\b(TODO|FIXME|XXX|TBD)\b"), "unfinished"),
    (re.compile(r"\b(todo|unimplemented)!"), "unfinished"),
    (re.compile(r"\.\.\.\s*(existing|rest of|remaining|other|same as|unchanged)\b.*(\.\.\.|\*/|$)", re.I), "cut short"),
    (re.compile(r"(//|#|/\*|<!--)\s*(\.\.\.|…)\s*(\*/|-->)?\s*$"), "cut short"),
    (re.compile(r"\b(rest of (the )?(code|file|function)|code (stays|remains) the same|implement (this )?later|not implemented yet)\b", re.I), "cut short"),
    (re.compile(r"\b(CHANGE_?ME|YOUR[_-](API|TOKEN|KEY|SERVER|HOST|DOMAIN|UUID|IP)\w*|INSERT_\w+_HERE)\b"), "a placeholder"),
    (re.compile(r"\blorem ipsum\b", re.I), "a placeholder"),
]
REPLACE = re.compile(r"\bREPLACE_[A-Z][A-Z0-9_]*\b")
# A line of its own.
PYTHON_STUBS = re.compile(r"^\s*(pass|\.\.\.|raise NotImplementedError.*)\s*(#.*)?$")
# With a reason it is one that somebody starts by hand, and the summary counts it.
IGNORE = re.compile(r"\s*#\[ignore\]")
# These quote the rules, or are other people's texts.
NOT_OURS = re.compile(rf"^({re.escape(SELF)}$|LICENSE$|THIRD-PARTY-NOTICES\.txt$|Cargo\.lock$)")


def stop(why):
    print(why)
    sys.exit(2)


def git(*args):
    r = subprocess.run(
        ["git", *args], cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"},
    )
    if r.returncode != 0:
        stop(f"git {' '.join(args)}: {r.stderr.decode(errors='replace').strip()}")
    return r.stdout


def untracked():
    names = git("ls-files", "-z", "--others", "--exclude-standard").split(b"\0")
    return [os.fsdecode(n) for n in names if n]


def sources():
    tracked = [os.fsdecode(n) for n in git("ls-files", "-z").split(b"\0") if n]
    return tracked, tracked + untracked()


def stubs():
    found = lines = files = 0
    for name in sources()[1]:
        path = REPO / name
        if NOT_OURS.match(name) or path.is_symlink() or not path.is_file():
            continue
        data = path.read_bytes()
        if b"\0" in data[:8000]:
            continue
        files += 1
        for at, l in enumerate(data.decode(errors="replace").split("\n"), 1):
            lines += 1
            why = next((why for pattern, why in STUBS if pattern.search(l)), None)
            if why is None and name.endswith(".py") and PYTHON_STUBS.match(l):
                why = "an empty body"
            if why is None and name.endswith(".rs") and IGNORE.match(l):
                why = "a test that does not run, without a reason"
            if why is None and any(p not in ALLOWED for p in REPLACE.findall(l)):
                why = "a placeholder that is not one of the four"
            if why:
                found += 1
                print(f"{name}:{at}: {why}: {l.strip()[:160]}")
    if not found:
        print(f"{lines} lines in {files} files, no stubs, no forbidden placeholders, no test switched off without a reason")
    return 1 if found else 0


def names():
    """[(what to say, pattern)] for this computer."""
    found = {}

    def add(kind, name, whole):
        # A short or everyday name would be found in ordinary words. GitHub's computers have the user "runner".
        if name and len(name) >= 4 and name.lower() not in {"user", "root", "admin", "localhost", "demo", "runner"}:
            pattern = re.escape(name.encode())
            if whole:
                pattern = rb"(?<![A-Za-z0-9])" + pattern + rb"(?![A-Za-z0-9])"
            found[pattern] = kind

    home = os.path.expanduser("~")
    add("<home>", home, False)
    add("<home>", os.path.realpath(home), False)
    add("<user>", os.path.basename(home), True)
    host = socket.gethostname()
    add("<computer>", host, True)
    add("<computer>", host.split(".")[0], True)
    if sys.platform == "darwin":
        for key in ("ComputerName", "LocalHostName"):
            r = subprocess.run(["/usr/sbin/scutil", "--get", key], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            add("<computer>", r.stdout.decode(errors="replace").strip(), True)
        found[rb"/var/folders/[a-z0-9_+]{2}/[a-z0-9_+]{20,}"] = "<temporary folder>"
    return [(kind, re.compile(p, re.I)) for p, kind in found.items()]


def parts(name, data, depth=0):
    """The file itself and what is packed in it."""
    yield name, data
    if depth > 3:
        return
    if data[:2] == b"\x1f\x8b":
        inner = gzip.decompress(data)
        if name.endswith((".tar.gz", ".tgz")):
            with tarfile.open(fileobj=io.BytesIO(inner)) as t:
                for m in t:
                    # Who packed it is in every header.
                    yield f"{name}!{m.name} (owner)", f"{m.uname} {m.gname} {m.linkname}".encode()
                    if m.isfile():
                        yield from parts(f"{name}!{m.name}", t.extractfile(m).read(), depth + 1)
        else:
            yield from parts(f"{name}!", inner, depth + 1)
    elif data[:4] == b"PK\x03\x04":
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            for i in z.infolist():
                yield from parts(f"{name}!{i.filename}", z.read(i), depth + 1)


LEFTOVER = re.compile(r"(^|/)(\.DS_Store$|(__pycache__|\.lake|target)/)")


def ignored(tracked):
    """All other files that git ignores, in the folders with sources. What needs one works here only."""
    folders = sorted({n.split("/")[0] for n in tracked if "/" in n})
    listed = git("ls-files", "-z", "--others", "--ignored", "--exclude-standard", "--", *folders).split(b"\0")
    return [n for n in map(os.fsdecode, listed) if n and not LEFTOVER.search(n)]


def scan_names(paths):
    patterns = names()
    if not any(kind == "<home>" for kind, _ in patterns):
        stop("the home folder is not known")
    if paths:
        files = []
        for p in map(Path, paths):
            if not p.exists():
                stop(f"{p}: not there")
            files += [p] if p.is_file() else sorted(f for f in p.rglob("*") if f.is_file() or f.is_symlink())
        if not files:
            stop(f"no files in {' '.join(paths)}")
    else:
        tracked, everything = sources()
        files = [REPO / n for n in everything]
    found = seen = 0
    for name in [] if paths else ignored(tracked):
        found += 1
        print(f"{name}: git ignores it, so it would be missing from the release")
    for f in files:
        name = str(f.relative_to(REPO)) if f.is_relative_to(REPO) else str(f)
        if f.is_symlink():
            data = os.fsencode(os.readlink(f))
        elif f.is_file():
            data = f.read_bytes()
        else:
            continue  # deleted, not committed yet
        seen += 1
        for part, body in parts(name, data):
            for kind, pattern in patterns:
                if m := pattern.search(body):
                    found += 1
                    line = "" if b"\0" in body[:8000] else f":{body.count(b'\n', 0, m.start()) + 1}"
                    print(f"{part}{line}: {kind}")
    if not found:
        print(f"{seen} files, no home path, user or computer name")
    return 1 if found else 0


# What cargo and the test programs print.
PROGRAM = re.compile(r"     Running (?:unittests )?(\S+) \((\S+)\)$|   Doc-tests (\S+)$")
RESULT = re.compile(r"test result: (?:ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; ")
FAILED = re.compile(r"\btest (.+) \.\.\. FAILED")
CRASHED = re.compile(r"  process didn't exit successfully: .*(\(.*\))$")
# What a test prints when a program that it needs is not here.
SKIPPED = re.compile(r"^\s*(not tested: .*)", re.I)


def headings(path):
    """The names by which GitHub makes the headings of a document reachable."""
    text = re.sub(r"^```.*?^```", "", path.read_text(encoding="utf-8"), flags=re.M | re.S)
    names, seen = set(), {}
    for h in re.findall(r"^#{1,6} +(.*?) *$", text, re.M):
        h = re.sub(r"[^\w\- ]", "", re.sub(r"\[([^]]*)\]\([^)]*\)", r"\1", h)).lower().replace(" ", "-")
        n = seen[h] = seen.get(h, -1) + 1
        names.add(f"{h}-{n}" if n else h)
    return names


def links(args):
    root = Path(args[0]).resolve() if args else REPO
    files = sorted(root.rglob("*.md")) if args else [REPO / n for n in sources()[1] if n.endswith(".md")]
    found = looked = 0
    for f in files:
        for at, l in enumerate(f.read_text(encoding="utf-8").split("\n"), 1):
            for link in re.findall(r"\]\(([^()\s]+)\)", l):
                if re.match(r"[a-zA-Z][a-zA-Z0-9+.-]*:", link):
                    continue
                looked += 1
                name, _, heading = link.partition("#")
                to = (f.parent / name).resolve() if name else f
                if not (to.exists() and to.is_relative_to(root)):
                    why = "there is no such file"
                elif heading and heading not in headings(to):
                    why = "there is no such heading"
                else:
                    continue
                found += 1
                print(f"{f.relative_to(root)}:{at}: {why}: {link}")
    if not found:
        print(f"{looked} links in {len(files)} documents lead to a file or a heading that is there")
    return 1 if found else 0


def program(m):
    """`mantis tests/examples.rs`, from the line in which cargo says what it starts."""
    if m[3]:
        return f"{m[3]} doc-tests"
    path = m[2].split("/")
    package = path[path.index("build") + 1] if "build" in path[:-1] else path[-1].rsplit("-", 1)[0]
    return f"{package} {m[1]}"


def tests(log, code):
    text = Path(log).read_text(errors="replace").split("\n")
    programs, head = [], []
    for l in text:
        if m := PROGRAM.search(l):
            programs.append((program(m), []))
        else:
            (programs[-1][1] if programs else head).append(l)
    passed = ignored = 0
    wrong, skipped = [], []
    for name, lines in programs:
        named, result = 0, None
        for l in lines:
            if m := RESULT.search(l):
                result = m
            elif m := FAILED.search(l):
                wrong.append(f"{m[1]} FAILED in {name}")
                named += 1
            elif m := SKIPPED.match(l):
                skipped.append(m[1][:200])
        if result is None:
            why = next((" " + m[1] for l in lines if (m := CRASHED.search(l))), "")
            wrong.append(f"{name} ended without a report{why}")
            continue
        passed += int(result[1])
        ignored += int(result[3])
        if int(result[2]) > named:
            wrong.append(f"{result[2]} tests FAILED in {name}, {named} of them with a name")
    if not wrong and code != "0":
        why = next((l for l in head + text if re.match(r"^error(\[|:)", l)), None)
        wrong.append(why or f"cargo test ended with {code}, for no reason that its output names")
    if not wrong and not passed:
        wrong.append(f"no test ran, in {len(programs)} programs")
    for l in wrong or dict.fromkeys(skipped):
        print(l)
    if wrong:
        more = f" (and {len(wrong) - 1} more)" if wrong[1:] else ""
        print(f"{wrong[0]}{more}; {passed} tests passed")
        return 1
    left_out = f"; {len(set(skipped))} things NOT TESTED, see the log" if skipped else ""
    print(f"{passed} passed, 0 failed, {ignored} ignored, in {len(programs)} programs{left_out}")
    return 0


def main(args):
    sys.stdout.reconfigure(errors="backslashreplace")
    if args == ["stubs"]:
        return stubs()
    if args[:1] == ["names"]:
        return scan_names(args[1:])
    if args[:1] == ["links"] and len(args) <= 2:
        return links(args[1:])
    if args[:1] == ["tests"] and len(args) == 3:
        return tests(args[1], args[2])
    print(__doc__.strip())
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
