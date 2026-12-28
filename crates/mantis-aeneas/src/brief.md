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

- The program is safe Rust in one file, without crates, `cfg`, `static` and `impl Drop`, and only with attributes such as
  `derive` and `inline`. The only macros are `assert!`, `assert_eq!`, `assert_ne!`, `matches!`, `panic!`, `unreachable!`
  and `vec!`. A text in it has only ASCII characters, and no quote, `\` or line end.
- Of the standard library, only what Mantis has compared with its description in Lean can be used. This is there:
  - for numbers: `min`, `max`, `clamp`, `from`, `as`, `wrapping_add` and its like, `rotate_left`, `to_le_bytes`;
  - in `for`: a range, or `iter()` of a slice, an array or a `Vec`, and after that at most one of `rev`, `step_by`,
    `take`, `enumerate`, for ranges also `take_while` and `zip`; or `iter_mut()`, with nothing after it;
  - for slices: `len`, `is_empty`, `get`, `[a..b]`, `split_at`, `chunks_exact`, `contains`, `swap`, `reverse`, `fill`,
    `copy_from_slice`, `to_vec`;
  - `Vec` with `push`, `insert`, `resize`, `extend_from_slice`, `clone`, and `collect` from a range;
  - `Option` and `Result` with `map`, `map_err`, `unwrap`, `unwrap_or`, `ok_or`, `is_some`; `?` only on a `Result`;
  - `Box`, closures, `core::mem::swap` and `replace`, and an `Iterator` of your own, if nothing in the program uses `rev`,
    `zip`, `take_while` or `collect`.

  This is not: `HashMap`, `String`, `pow`, `abs_diff`, `count_ones`, `try_into`; `first`, `last`, `windows`, `sort` and
  `binary_search` of a slice; `pop`, `remove` and `clear` of a `Vec`; `for x in v` with a `Vec` or an array by value or
  as `&v`; `map`, `filter`, `sum`, `min`, `any`, `fold` of an iterator. A loop with an index does all of these.
- Nothing that can change something else stands in the place of a type parameter, because Aeneas can lose the change: no
  `&mut`, no value with one in it, no closure that changes a variable outside of it. So write
  `match v.get_mut(i) { Some(x) => *x = 1, None => {} }` and not `v.get_mut(i).unwrap()` or `v.get_mut(i)?`, and give a
  function only closures that read. A parameter `&mut T` is fine, as in `core::mem::swap(&mut a, &mut b)`.
- If a method of a trait changes more than one thing (`&mut self` is one), a `&mut` to something that has a lifetime of the
  `impl` stands before the others, as in `fn next(&mut self, to: &mut Self::T, count: &mut u32)`. The lifetimes after `impl`
  stand in the order in which the trait gets them, and the method has the same bounds in both. A call leaves the lifetimes
  out: `f(x, y)` and not `f::<'a, &'a u32>(x, y)`.
- A `&mut` that a function gives back has the lifetime with which it came, as in `fn f<'a>(x: &'a mut u32) -> &'a mut u32`,
  and not a shorter one. Otherwise Aeneas says "Could not find var for symbolic value".
- Arithmetic is between values: for `x: &u32`, write `*x * 3` and not `x * 3`. No `match` on a `char` and no `==` of texts.
  In a loop inside of another one there is no `return`, and no `break` or `continue` of the outer one.
- After `%` for signed numbers there has to be a literal such as `10`, or a constant that is one. A range of signed numbers
  cannot be gone through from its end. `Clone` and `Debug` are derived and not written, and there is no `fn ne` and no
  `fn fmt` in the program.
- Imports in Lean: `Spec`, `Program`, `Program.Names`, `Aeneas`, what is below `Aeneas`, `Mathlib`, `Batteries` and
  `Std`, and your own files. Of Mathlib only the parts are sure to be there that Aeneas uses itself.
- You may leave `sorry` in a proof to see the goal at that place; the answer counts only without it.
- No axioms, no `native_decide`, no `bv_decide` and no `bv_tac` (they trust compiled code), no `unsafe`, `partial`,
  `opaque`, `implemented_by`, `extern`, `csimp`, and no `macro`, `syntax`, `elab`, `#eval`.
- Do not define `Solution.f` for a function yourself, and declare nothing in the namespaces `Spec` and `program`.
  Trying to change the specification or the translation is reported to a person.
