# Lean

The backend `lean` checks proofs in Lean 4. It needs Lean 4.33.1 or later, and nothing else: no Mathlib, no Lake project.

## A specification and a candidate

The specification is `Spec.lean` (and files `Spec/Name.lean` that it imports). It defines `structure Spec.Required`, with a
field for each function that is asked for and for each claim about them:

```lean
namespace Spec

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

structure Required where
  total : List Nat → Nat
  total_ok : ∀ l, total l = sum l

end Spec
```

The candidate is `Solution.lean` (and `Solution/Name.lean`), with `Solution.total` and `Solution.total_ok`. Claims are checked
one by one, so an answer that is half right says which half. `mantis spec guide lean` has more about writing specifications.

`lean.json` beside `Spec.lean` is optional and part of what a person approves:

```json
{"axioms": [], "noncomputable": false, "imports": []}
```

`axioms` are allowed beside the three of Lean (`propext`, `Classical.choice`, `Quot.sound`). `noncomputable` allows definitions
that cannot be run. `imports` names compiled libraries that a candidate may use, such as `Mathlib`; they have to be compiled
for the same Lean and stand in a folder of `MANTIS_LEAN_PATH`.

## What happens to a candidate

1. **A look at the text.** `axiom`, `unsafe`, `partial`, `extern`, `implemented_by`, `native_decide`, `macro`, `elab`, `#eval`,
   invisible characters and the like are refused, with the line. This is for clear answers. Nothing below relies on it, and
   the tests also run every trick with this step switched off.
2. **Compiling.** Lean elaborates the files in a sandbox: no network, no environment, no other programs, write access to one
   temporary folder. This runs code of the candidate, so from here on nothing that comes out of it is believed.
3. **Writing it down.** The compiled declarations are written out as text, in the format of lean4export.
4. **The judge**, a new process that never opens a compiled file the candidate had a part in, reads this text and that of the
   specification, which was made before the candidate was there. It loads the library and gives the kernel of Lean every
   declaration, one by one. Then it puts the claim together itself: for each field `x` it takes the type *from the
   specification* and lets the kernel check that `Solution.x` has it, and at last builds `Mantis.solution : Spec.Required`. It
   collects the axioms by itself, from the declarations the kernel has accepted.
5. **A second kernel** by other people, nanoda or con-ron, checks the same claim down to the axioms, the library included, if
   one is found. Lean 4.35 and later bring one with them.

Why a false claim does not pass: the type of `Mantis.solution` is made from the specification alone. A term of this type gets
into the environment only through the kernel. All that it rests on went through the kernel too, or is in the library. New axioms
are refused by name and by kind, `sorry` is an axiom, and so is trust in compiled code. A candidate that defines something under a
name of the specification or the library meets a kernel that has this name already.

Definitions that are asked for must be ones that compute: no axiom of choice in them, and no recursion that Lean only knows to
have some fixed point.

## Counterexamples

`mantis fuzz` runs the functions of the candidate on many inputs, small ones first, and evaluates the claims. What it finds is
marked as confirmed, because the claim was evaluated with these very values. Claims with an unbounded `∃`, or about types without a
way to make values, cannot be run; if that is so for all claims, it says that nothing was tried.

`mantis spec check` warns when preconditions contradict each other, when a claim holds for every implementation, when the claims
cannot hold together, and when no claim speaks of a function. It tries this with automatic tactics, so silence is no proof.

## What is trusted

- The kernel of Lean and its bignum library, unless a second kernel agreed; then both would have to be wrong in the same way.
  Kernels before 4.33.1 have accepted false proofs (lean4 #14806, #14807, #14838), so they are not used.
- `Init` and `Std` as they came with Lean: the first kernel loads them without checking them again. The second kernel checks
  the part that a proof uses. The same goes for the libraries under `imports`.
- `Shim.lean` and `Gate.lean` of Mantis, about 770 lines, which are the judge, and the program around them. They are in every
  bundle.
- That the specification says what is meant.
- That the sandbox held while the candidate was compiled: `sandbox-exec` on macOS, bubblewrap with a filter for system calls on
  Linux. The tests try to get out of both. Without a sandbox the result says so.

Each result lists these parts with version and SHA-256.

`recheck.sh` in a bundle does steps 2 to 4 with Lean alone, without Mantis. Compiling the candidate runs its code, and the script
has no sandbox, so run it where that does no harm; `mantis recheck` has one.

## Limits

- Nothing is said about running time, memory or side channels, unless the specification makes a model of them, as
  `examples/lean/select-leak` does.
- The claim is about Lean definitions. Compiled programs are as right as the compiler of Lean. For Rust as it is written, see
  [aeneas.md](aeneas.md).
- The judge loads the library that a candidate imports, which takes up to 3.4 GB with `import Lean`.

## Variables

| Variable | Meaning |
|---|---|
| `MANTIS_LEAN_TOOLCHAIN` | Folder of the toolchain. Otherwise the newest release under `~/.elan/toolchains`. Mantis never downloads one. |
| `MANTIS_LEAN_PATH` | Folders with compiled modules for `imports`, separated by `:` |
| `MANTIS_NANODA` | The program nanoda. Empty: no second kernel. Otherwise the one of a toolchain. |
