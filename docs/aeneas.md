# Aeneas: Lean proofs about Rust

The backend `aeneas` takes a program in plain Rust, without annotations, and proofs about it in Lean.
[Charon](https://github.com/AeneasVerif/charon) reads the program with the front end of the Rust compiler,
[Aeneas](https://github.com/AeneasVerif/aeneas) makes Lean functions of it, and from there on everything goes the way of
[Lean](lean.md).

## A specification and a candidate

The specification is `Spec.lean`. The functions that `Spec.Required` asks for are those of the program, with the types that Aeneas
gives them:

```lean
import Aeneas
open Aeneas Aeneas.Std

structure Spec.Required where
  add : U64 → U64 → U64 → Result U64
  add_ok : ∀ a b m : U64, a.val < m.val → b.val < m.val →
    add a b m ⦃ r => r.val = (a.val + b.val) % m.val ⦄
```

`f x ⦃ r => P r ⦄` says that `f x` ends without a panic and without an overflow, and that `P` holds of its result. The specification is
compiled before there is a program, so a program cannot change what it means.

The candidate is `program.rs`, with `pub fn add(a: u64, b: u64, m: u64) -> u64`, and `Solution.lean`, with `Solution.add_ok`.
`mantis spec guide aeneas` says which types belong together.

## What happens to a candidate

1. **A look at the program.** Refused is what Aeneas passes over or what could make the program one thing for Aeneas and another for
   the compiler: attributes for Charon and Aeneas, `cfg`, `debug_assert!`, macros of its own, `unsafe`, `static`, `impl Drop`.
2. **Charon and Aeneas** run in a sandbox. Mantis does this for every check; a candidate cannot bring a translation of its own. A
   part of Rust's library that Aeneas does not know becomes an axiom in the translation, and is refused with its name.
3. **Texts.** Aeneas writes a text of the program into the Lean file as it is, without a `\` before a quote, so what follows a quote
   would be Lean: a second definition of a function, for example. Mantis looks at what Charon says about the program, where each text
   stands as the compiler has it, and refuses one with a quote, a backslash, a line end or a character outside ASCII. Then it looks
   at the file that Aeneas wrote. There may be definitions in it, written as Aeneas writes them, and for each field of a recursive
   type the one theorem that `rfl` proves. Nothing else may be there: no axiom, no notation, no other command or attribute.
4. **Names.** Lean takes a name for the one that is nearest. A method `ok` would stand for the `ok` of the translation in every other
   method of its type, a method `f` for a function `f`, and a variable for the module of its name. So the names of definitions are
   written out in full, and Mantis has the program translated a second time, with a mark at each name that the program chose, which
   nothing else can have. The judge then goes through what Lean made of both files. It has to be the same, definition by definition;
   if not, the candidate hears which name was taken for which.
5. **`Solution.f`** is defined as the translated `program.f`, for each function that is asked for.
6. **The way of Lean**, with the specification first, then the translation, then the proofs. A candidate that defines `Solution.f`
   itself meets a kernel that has this name already. The proofs may rest on the three axioms of Lean's own library and on no other.

## What is trusted, beside what [Lean](lean.md) lists

- **The translation.** Neither Lean nor Mantis checks that the Lean text means the same as the program. This is the largest part, and
  the reason to keep it in mind: Charon, Aeneas and the front end of the Rust compiler.
- **The library of Aeneas**, which describes that of Rust. Where it only claims something by an axiom, a proof that uses it is
  refused. The compiled files of Aeneas and Mathlib are taken as they are by the first kernel; the second one, con-ron, checks what the
  proof uses.
- The steps 1, 3 and 4 above, which are there because the translation would not always say so when it means something else than the
  program. They are in `text.rs`, `llbc.rs` and `written.rs` of `mantis-aeneas`, and in `Gate.lean` of `mantis-lean`.

`program/Program.lean` and `program/how.txt` in a bundle have the translation and the commands that make it again. `recheck.sh`
checks the proofs about it, not the translation; `mantis recheck` makes the translation again.

## Limits

- `mantis fuzz` does not work here and says so: what Aeneas makes of a program is for proofs and is not run.
- One file, safe Rust, no crates. Types that the program defines itself cannot be named in a specification.
- An overflow is a failure in the translation, as in a build with overflow checks. In a build without them the claims hold as well,
  because they say that there is none.
- `bv_decide` and `bv_tac` trust compiled code and are refused.
- A check takes 10 to 20 seconds and up to 4 GB of memory, most of it for loading the library.

## Versions that belong together

Aeneas is made for one Lean, one Mathlib and one Rust, so take all four from here, or from the files of another release that are
named in the last column.

| Part | Tested version | Where a release says it |
|---|---|---|
| Aeneas, with Charon 0.1.343 | `nightly-2026.12.27-fc4a884` | |
| Rust, with the component `rustc-dev` | `nightly-2026-11-25` | `rust-toolchain` |
| Lean | 4.38.0-rc2 | `backends/lean/lean-toolchain` |
| Mathlib | `v4.38.0-rc2`, revision `3b556f81` | `backends/lean/lake-manifest.json` |

This was tested on macOS with Apple silicon. It is about 1.3 GB to download and 7 GB on disk. For another system, take the archives
with its name.

```sh
A=https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.27-fc4a884
mkdir -p aeneas && cd aeneas
curl -LO $A/aeneas-macos-aarch64.tar.gz
curl -LO $A/lean-build-aeneas-arm64-apple-darwin24.6.0.tar.gz
shasum -a 256 *.tar.gz
# d02bef172db2f30a842760096e28897d77dd0fdbae59e924bb50f331f86039c0  aeneas-macos-aarch64.tar.gz
# bfbcd1f4ce951f63d041fcb7faeb3421d5c343c9662122e6c8a2bf2c0cc5756e  lean-build-aeneas-arm64-apple-darwin24.6.0.tar.gz
mkdir release && tar xzf aeneas-macos-aarch64.tar.gz -C release
mkdir -p release/backends/lean/.lake/build
tar xzf lean-build-aeneas-*.tar.gz -C release/backends/lean/.lake/build

rustup toolchain install nightly-2026-11-25 --profile minimal --component rustc-dev,llvm-tools
elan toolchain install leanprover/lean4:v4.38.0-rc2

git clone --depth 1 --branch v4.38.0-rc2 https://github.com/leanprover-community/mathlib4 mathlib
cd mathlib
# Only the part of Mathlib that Aeneas uses.
lake exe cache get $(grep -rhoE 'import (all )?(Mathlib|Batteries)[A-Za-z0-9_.]*' ../release/backends/lean \
  --include='*.lean' | sed 's/.* //' | sort -u)
```

| Variable | Meaning |
|---|---|
| `MANTIS_AENEAS` | The folder `release` |
| `MANTIS_AENEAS_RUST` | Folder of the Rust toolchain: `rustc +nightly-2026-11-25 --print sysroot` |
| `MANTIS_AENEAS_LEAN` | Folder of the Lean toolchain, under `~/.elan/toolchains` |
| `MANTIS_AENEAS_MATHLIB` | The folder `mathlib` |

All four are needed. If one is missing or does not fit, `mantis doctor` says which.
