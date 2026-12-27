import Spec
import Program.Names
open Aeneas Aeneas.Std Result

theorem Solution.add_ok : ∀ a b m : U64, a.val < m.val → b.val < m.val →
    Solution.add a b m ⦃ r => r.val = (a.val + b.val) % m.val ⦄ := by
  intro a b m ha hb
  unfold Solution.add program.add
  step as ⟨room, h⟩
  split
  · step as ⟨r, hr⟩
    have : a.val + b.val = m.val + r.val := by scalar_tac
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt]
    scalar_tac
  · step as ⟨r, hr⟩
    rw [hr, Nat.mod_eq_of_lt]
    scalar_tac
