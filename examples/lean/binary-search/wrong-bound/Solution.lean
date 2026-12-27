import Spec

namespace Solution
open Spec

/-- Looks between `lo` and `hi`, but steps over one place on the way down. -/
def go (a : Array Nat) (x lo hi : Nat) (h : hi ≤ a.size) : Option Nat :=
  if _ : lo < hi then
    let mid := lo + (hi - lo) / 2
    if a[mid] = x then some mid
    else if a[mid] < x then go a x (mid + 1) hi h
    else go a x lo (mid - 1) (by omega)
  else none
termination_by hi - lo

def search (a : Array Nat) (x : Nat) : Option Nat := go a x 0 a.size (Nat.le_refl _)

theorem go_some (a : Array Nat) (x lo hi : Nat) (h : hi ≤ a.size) (i : Nat) (hi' : go a x lo hi h = some i) :
    a[i]? = some x := by
  fun_induction go a x lo hi h with
  | case1 lo hi h hlt mid heq =>
    have : mid = i := by simpa using hi'
    subst this
    rw [Array.getElem?_eq_getElem (by omega), heq]
  | case2 _ _ _ _ _ _ _ ih => exact ih hi'
  | case3 _ _ _ _ _ _ _ ih => exact ih hi'
  | case4 => simp at hi'

/-- Where nothing is found, the value is not between the two places. -/
theorem go_none (a : Array Nat) (x lo hi : Nat) (h : hi ≤ a.size) (s : Sorted a) (hn : go a x lo hi h = none) :
    ∀ i (hi' : i < a.size), lo ≤ i → i < hi → a[i] ≠ x := by
  fun_induction go a x lo hi h with
  | case1 => simp at hn
  | case2 lo hi h hlt mid hne hlt' ih =>
    intro i hi' h1 h2
    by_cases hm : i ≤ mid
    · have := s i mid hm (by omega)
      omega
    · exact ih hn i hi' (by omega) h2
  | case3 lo hi h hlt mid hne hnlt ih =>
    intro i hi' h1 h2
    by_cases hm : mid ≤ i
    · have := s mid i hm hi'
      omega
    · exact ih hn i hi' h1 (by omega)
  | case4 lo hi h hge => intro i hi' h1 h2; omega

theorem search_some : ∀ a x, Sorted a → ∀ i ∈ search a x, a[i]? = some x := by
  intro a x _ i hi
  exact go_some a x 0 a.size _ i hi

theorem search_none : ∀ a x, Sorted a → search a x = none → x ∉ a := by
  intro a x s hn hx
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
  exact go_none a _ 0 a.size _ s hn i hi (by omega) hi rfl

end Solution
