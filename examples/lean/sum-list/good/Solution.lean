import Spec

namespace Solution

/-- The last thing it does is to call itself, so it runs as a loop. -/
def go (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => go (acc + x) xs

def total (l : List Nat) : Nat := go 0 l

theorem go_eq (l : List Nat) (a : Nat) : go a l = a + Spec.sum l := by
  induction l generalizing a with
  | nil => simp [go, Spec.sum]
  | cons x xs ih => simp [go, Spec.sum, ih]; omega

theorem total_ok (l : List Nat) : total l = Spec.sum l := by simp [total, go_eq]

end Solution
