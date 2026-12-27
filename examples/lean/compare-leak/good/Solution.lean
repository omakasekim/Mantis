import Spec

namespace Solution
open Spec

/-- Collects the bits in which the texts differ: `r0 |= x ^ y`. -/
def compare : List Step := [.xor 1 1 2, .or 0 0 1]

theorem collects (texts : List (Byte × Byte)) : ∀ r seen,
    (loop compare texts r seen).1 0 = 0 ↔ r 0 = 0 ∧ ∀ p ∈ texts, p.1 = p.2 := by
  induction texts with
  | nil => simp [loop]
  | cons p rest ih =>
    intro r seen
    simp only [loop, compare, round]
    rw [← compare, ih]
    simp [Spec.set, and_assoc]

theorem compare_ok : ∀ texts, run compare texts = 0 ↔ ∀ p ∈ texts, p.1 = p.2 := by
  intro texts
  exact (collects texts _ _).trans (by simp)

theorem sees_nothing (texts : List (Byte × Byte)) : ∀ r seen, (loop compare texts r seen).2 = seen := by
  induction texts with
  | nil => simp [loop]
  | cons p rest ih =>
    intro r seen
    simp only [loop, compare, round]
    rw [← compare, ih]

theorem compare_hides : ∀ texts texts', texts.length = texts'.length → trace compare texts = trace compare texts' := by
  intro texts texts' _
  exact (sees_nothing texts _ _).trans (sees_nothing texts' _ _).symm

end Solution
