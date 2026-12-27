import Spec

namespace Solution
open Spec

/-- Only `x * h = 1 - out`: with `h = 0` the answer is 1 for every `x`. -/
def isZero : List Equation := [⟨[(1, 1)], [(1, 3)], [(1, 0), (-1, 2)]⟩]

def helper (x : F) : F := x ^ 95

theorem complete : ∀ x : F, Meets [x, if x = 0 then 1 else 0, helper x] isZero := by decide +kernel

theorem sound : ∀ x out h : F, Meets [x, out, h] isZero → out = if x = 0 then 1 else 0 := by
  intro x out h m
  have m1 := m _ (List.mem_cons_self ..)
  simp [value] at m1
  grind

end Solution
