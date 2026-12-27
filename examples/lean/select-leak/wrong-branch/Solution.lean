import Spec

namespace Solution
open Spec

/-- Right, but the branch shows the choice. -/
def select : List Step := [.skipIfZero 0 2, .copy 0 1, .skipIfZero 3 1, .copy 0 2]

theorem select_one : ∀ a b, run select 1 a b = a := by
  intro a b
  simp [run, select, go, Spec.set, start]

theorem select_zero : ∀ a b, run select 0 a b = b := by
  intro a b
  simp [run, select, go, Spec.set, start]

theorem select_hides : ∀ c a b c' a' b', trace select c a b = trace select c' a' b' := by
  intros
  simp [trace, select, go, start]

end Solution
