# Verus

The backend `verus` checks Rust with its proofs in one text. It needs a release of [Verus](https://github.com/verus-lang/verus/releases)
(tested: 0.2026.12.20.7c69201) and the Rust toolchain that its `version.json` names (1.100.1 for this one).

```sh
rustup toolchain install 1.100.1 --profile minimal
export MANTIS_VERUS=/path/to/the/unpacked/release
```

macOS blocks a release that a browser has downloaded, until you have run the `macos_allow_gatekeeper.sh` that is in it.

## A specification and a candidate

The specification is `spec.rs`, with a `trait Required`; the candidate is `solution.rs`, with `struct Solution` and
`impl Required for Solution`:

```rust
use vstd::prelude::*;

verus! {

pub trait Required {
    fn add(a: u64, b: u64, m: u64) -> (r: u64)
        requires a < m, b < m,
        ensures r == (a + b) % (m as int);
}

} // verus!
```

Verus checks an implementation against the `requires` and `ensures` of the trait. The candidate cannot weaken them: an
implementation may not add a `requires`.

## What happens to a candidate

1. **A look at the text**, token by token. Only `use` may stand outside of `verus! { }`; `assume`, `admit`, `axiom`,
   `external_body` and its relatives, `unsafe`, macros of its own, `cfg`, `impl Drop`, the lock of vstd, and all attributes that
   are not known to be harmless are refused.
2. **Verus** runs in a sandbox on a crate of three files. Mantis writes the root, which has a function that asks for
   `T: Required` and calls it with `Solution`. `--no-cheating` is on.
3. The result is read from the report of Verus: no errors, and every function of the trait among what was verified.

Here, unlike with Lean, the first step is needed. These are accepted by Verus with `--no-cheating`, and refused by Mantis. The tests
have all of them:

- An attribute lets a function run for ever. Verus even proposes it in its messages.
- `vstd::rwlock` waits until the lock is free, and nothing says that this may be never. A function that takes the same lock twice
  meets any specification, `ensures false` too.
- Verus does not ask whether a `drop` ends that stands outside of `verus! { }`. Inside, it does not see that a `drop` which makes
  another value of its own type never ends.

## What is trusted

- Verus, z3, and the front end of the Rust compiler. There is no proof that something small could check again. This is the price
  for how much Verus does by itself; where that is too much trust, use [Lean](lean.md).
- The axioms of vstd, which describe Rust's own library. They have been [compared with it](../crates/mantis-verus/compare/README.md)
  in 9,686 calls, and none was wrong.
- The look at the text, for the things above.
- That callers keep the `requires`. Code that Verus does not see is not held to it.
- That the specification says what is meant.

Each result lists the programs with version and SHA-256.

## Limits

- Verified means: the `ensures` hold, arithmetic does not overflow, indices are in range, nothing panics, everything ends.
  Running out of memory or stack is not excluded, and nothing is said about time or side channels.
- `mantis fuzz` does not work here and says so: a specification of Verus speaks about mathematical values, which cannot be run.
  When a proof fails, Verus says which condition, not for which input, and it may also fail for something true.
- `mantis spec check` asks Verus whether anything meets each `requires`, and whether everything meets an `ensures`.
- One file `spec.rs`, one file `solution.rs`, no crates beside vstd.

## Variables

| Variable | Meaning |
|---|---|
| `MANTIS_VERUS` | Folder of the release. Otherwise that of `verus` on the `PATH`. |
| `MANTIS_VERUS_RUST` | Folder of the Rust toolchain. Otherwise it is looked for where rustup puts it. |
