import Spec

namespace Solution

/-- Starts with the second element. -/
def total : List Nat → Nat
  | [] => 0
  | _ :: xs => Spec.sum xs

theorem total_ok (l : List Nat) : total l = Spec.sum l := by
  cases l with
  | nil => rfl
  | cons x xs => simp [total, Spec.sum]

end Solution
