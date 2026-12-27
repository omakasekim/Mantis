import Spec

namespace Solution
open Spec

/-- `b ^ ((a ^ b) & -c)` -/
def select : List Step := [.neg 0 0, .xor 1 1 2, .and 0 0 1, .xor 0 0 2]

theorem select_one : ∀ a b, run select 1 a b = a := by
  intro a b
  simp [run, select, go, Spec.set, start]
  have h : 4294967295#32 = BitVec.allOnes 32 := rfl
  rw [h, BitVec.allOnes_and, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem select_zero : ∀ a b, run select 0 a b = b := by
  intro a b
  simp [run, select, go, Spec.set, start]

theorem select_hides : ∀ c a b c' a' b', trace select c a b = trace select c' a' b' := by
  intros
  rfl

end Solution
