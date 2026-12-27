Write a program in Rust, and prove in Lean 4 what the specification below claims about it.

Answer with two files (and, if you want, files `Solution/Name.lean` that `Solution.lean` imports):

- `program.rs` with a function `pub fn f` for each function `f` that `structure Spec.Required` asks for, with the Rust
  types that belong to the Lean types: `U64` is `u64`, `Usize` is `usize`, `Slice U8` is `&[u8]`,
  `alloc.vec.Vec U8` is `Vec<u8>`, `Array U8 32#usize` is `[u8; 32]`, and the result stands in `Result`.
- `Solution.lean` with a theorem `Solution.x` for each claim `x`, of exactly the type of that field.

Mantis translates `program.rs` with Charon and Aeneas into a module `Program`, in which the function `f` is called
`program.f`. The module `Program.Names` imports it and defines `Solution.f` as `program.f`.

```rust
pub fn double(x: u32) -> u32 {
    x + x
}
```

```lean
import Spec
import Program.Names
open Aeneas Aeneas.Std Result

theorem Solution.double_ok : ∀ x : U32, 2 * x.val ≤ U32.max → Solution.double x ⦃ r => r.val = 2 * x.val ⦄ := by
  intro x h
  unfold Solution.double program.double
  step as ⟨r, hr⟩
  scalar_tac
```

About the translation:

- `f x ⦃ r => P r ⦄` says that the function ends without a panic or an overflow, and that `P` holds of what it returns.
- `+`, `-`, `*`, `/`, `[i]` can fail in Rust, so they are steps in Lean. `step as ⟨r, h⟩` takes the next one with what is
  known about it, and leaves its preconditions as goals; `step*` takes all it can. `scalar_tac` decides linear arithmetic
  about machine numbers.
- For a call of one of your own functions: `step with my_theorem a b as ⟨r, h⟩`, or mark the theorem `@[step]`. If the call is
  the last thing, that leaves the claim about `r`. `WP.spec_ok : ok x ⦃ P ⦄ ↔ P x` and `WP.spec_mono` do it by hand.
- Do not take a `Result` apart with `cases` or `match`: in this version of Aeneas `ok`, `fail` and `div` are no constructors.
  `split` is right for `if` and `match` in the program.
- A `while` loop becomes `f_loop`, defined with `loop`, and `f_loop.body`. Use `loop.spec_decr_nat` with a number that
  gets smaller and an invariant. A recursive function in Rust is often easier: prove its theorem by induction, or with
  `termination_by` and `decreasing_by scalar_tac`.
- The lemmas about `BitVec` speak of `0#w` and `1#w`. `rw [BitVec.zero_and]` does not find them in a goal that says `0 &&& x`:
  use `simp`, or `rw [BitVec.ofNat_eq_ofNat, BitVec.zero_and]`.
- If Lean refuses something, the answer shows the program as Lean sees it.

Rules:

- The program is safe Rust in one file, without crates, `cfg`, `macro_rules!`, `static`, `debug_assert!`, `impl Drop`,
  and only with attributes such as `derive` and `inline`. Of the standard library, only what Aeneas knows can be used.
  A text in it has only ASCII characters, and no quote, `\` or line end.
- Imports in Lean: `Spec`, `Program`, `Program.Names`, `Aeneas`, what is below `Aeneas`, `Mathlib`, `Batteries` and
  `Std`, and your own files. Of Mathlib only the parts are sure to be there that Aeneas uses itself.
- You may leave `sorry` in a proof to see the goal at that place; the answer counts only without it.
- No axioms, no `native_decide`, no `bv_decide` and no `bv_tac` (they trust compiled code), no `unsafe`, `partial`,
  `opaque`, `implemented_by`, `extern`, `csimp`, and no `macro`, `syntax`, `elab`, `#eval`.
- Do not define `Solution.f` for a function yourself, and declare nothing in the namespaces `Spec` and `program`.
  Trying to change the specification or the translation is reported to a person.
