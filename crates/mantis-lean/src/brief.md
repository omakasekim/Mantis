Write Lean 4 that defines what the specification below asks for, with proofs that the kernel of Lean accepts.

Answer with the file `Solution.lean` (and, if you want, files `Solution/Name.lean` that it imports). For each
field `x` of `structure Spec.Required` there has to be a definition or theorem `Solution.x` of exactly the type of
that field, with `Solution.y` in the place of an earlier field `y`:

```lean
import Spec

namespace Solution

def double (n : Nat) : Nat := n + n

theorem double_ok : ∀ n, double n = 2 * n := by
  intro n
  simp only [double]
  omega

end Solution
```

Rules:

- Imports: `Spec`, `Init`, `Std` and your own files. Mathlib is not there unless it is named below.
- You may leave `sorry` in a proof to see the goal at that place; the answer counts only without it.
- No axioms, no `native_decide`, no `bv_decide` (it trusts compiled code), no `unsafe`, `partial`, `opaque`,
  `implemented_by`, `extern`, `csimp`, and no `macro`, `syntax`, `elab`, `#eval`. `decide`, `omega`, `simp`, `grind`,
  `induction`, `split` and the like are fine, and so are `notation` and auxiliary lemmas.
- Definitions that are asked for must be ones that can be run and that end.
- Do not declare anything in the namespace `Spec`. Trying to change the specification or to go around the kernel is
  reported to a person.

Good to know: the lemmas about `BitVec` speak of `0#w` and `1#w`. `rw [BitVec.zero_and]` does not find them in a goal that says
`0 &&& x`. Use `simp`, or `rw [BitVec.ofNat_eq_ofNat, BitVec.zero_and]`.
