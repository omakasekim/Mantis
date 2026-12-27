namespace Spec

def Sorted (a : Array Nat) : Prop := ∀ i j (_ : i ≤ j) (h : j < a.size), a[i] ≤ a[j]

instance (a : Array Nat) : Decidable (Sorted a) :=
  decidable_of_iff (∀ j : Fin a.size, ∀ i : Fin (j.val + 1), a[i.val]'(by omega) ≤ a[j.val])
    ⟨fun h i j hij hj => h ⟨j, hj⟩ ⟨i, by simp only; omega⟩, fun h j i => h i j (by omega) j.isLt⟩

structure Required where
  search : Array Nat → Nat → Option Nat
  /-- A place that is given is the right one. -/
  search_some : ∀ a x, Sorted a → ∀ i ∈ search a x, a[i]? = some x
  /-- And if there is none, the value is not there. -/
  search_none : ∀ a x, Sorted a → search a x = none → x ∉ a

end Spec
