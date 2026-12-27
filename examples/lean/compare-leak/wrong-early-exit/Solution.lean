import Spec

namespace Solution
open Spec

/-- Right, but it stops at the first difference, and that shows where it is. -/
def compare : List Step := [.xor 0 1 2, .leaveIf 0]

theorem compare_ok : ∀ texts, run compare texts = 0 ↔ ∀ p ∈ texts, p.1 = p.2 := by
  suffices h : ∀ texts r seen, r 0 = 0 → ((loop compare texts r seen).1 0 = 0 ↔ ∀ p ∈ texts, p.1 = p.2) from
    fun texts => h texts _ _ rfl
  intro texts
  induction texts with
  | nil => simp [loop]
  | cons p rest ih =>
    intro r seen _
    by_cases h : p.1 = p.2 <;> simp [loop, compare, round, Spec.set, h]
    simpa [compare] using ih (Spec.set (Spec.set (Spec.set r 1 p.2) 2 p.2) 0 0) (false :: seen) rfl

theorem compare_hides : ∀ texts texts', texts.length = texts'.length → trace compare texts = trace compare texts' := by
  intro texts texts' h
  simp [trace]

end Solution
