import Spec

namespace Solution
open Spec

/-- `x * h = 1 - out` and `x * out = 0`. -/
def isZero : List Equation :=
  [⟨[(1, 1)], [(1, 3)], [(1, 0), (-1, 2)]⟩, ⟨[(1, 1)], [(1, 2)], []⟩]

/-- The inverse of `x`, which is `x` to the power 95. -/
def helper (x : F) : F := x ^ 95

theorem complete : ∀ x : F, Meets [x, if x = 0 then 1 else 0, helper x] isZero := by decide +kernel

/-- `x` has an inverse, so the second equation makes the answer zero. -/
theorem inverse : ∀ x out : F, x ≠ 0 → x * out = 0 → out = 0 := by decide +kernel

theorem sound : ∀ x out h : F, Meets [x, out, h] isZero → out = if x = 0 then 1 else 0 := by
  intro x out h m
  have m1 := m _ (List.mem_cons_self ..)
  have m2 := m _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp [value] at m1 m2
  split
  · rename_i hx
    subst hx
    simp at m1
    grind
  · rename_i hx
    exact inverse x out hx (by grind)

end Solution
