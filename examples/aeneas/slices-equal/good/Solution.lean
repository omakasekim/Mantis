import Spec
import Program.Names
open Aeneas Aeneas.Std Result

/-- No bit is set in the end only if none was before and the two bytes are the same. -/
theorem no_bit (s x y r : U8) (h : r.bv = s.bv ||| (x.bv ^^^ y.bv)) : r.val = 0 ↔ s.val = 0 ∧ x = y := by
  have zero : ∀ z : U8, z.val = 0 ↔ z.bv = 0#8 := fun z => (BitVec.toNat_eq (y := 0#8)).symm
  rw [zero, zero, UScalar.eq_equiv_bv_eq, h, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]

theorem differences_ok (a b : Slice U8) (i : Usize) (s : U8) (hl : a.length = b.length) (hi : i.val ≤ a.length) :
    program.differences a b i s ⦃ r => r.val = 0 ↔ s.val = 0 ∧ a.val.drop i.val = b.val.drop i.val ⦄ := by
  unfold program.differences
  simp only []
  split
  · have hlt : i.val < a.length := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨d, _, hd⟩
    step as ⟨t, _, ht⟩
    step with differences_ok a b j t hl (by scalar_tac) as ⟨r, hr⟩
    have ha : i.val < a.val.length := hlt
    have hb : i.val < b.val.length := by scalar_tac
    rw [hr, hj, no_bit s x y t (ht.trans (congrArg (s.bv ||| ·) hd)), hx, hy, List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
    simp only [List.cons.injEq, and_assoc]
  · have ha : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    have hb : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [ha, hb]
termination_by a.length - i.val
decreasing_by scalar_tac

theorem Solution.equal_ok : ∀ a b : Slice U8, Solution.equal a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  intro a b
  unfold Solution.equal program.equal
  simp only []
  split
  · rename_i h
    have : a.length ≠ b.length := by
      intro e
      have : a.len = b.len := by scalar_tac
      simp [this] at h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro e
    exact this (congrArg List.length e)
  · rename_i h
    have hl : a.length = b.length := by simpa using h
    step with differences_ok a b 0#usize 0#u8 hl (by scalar_tac) as ⟨r, hr⟩
    have : r = 0#u8 ↔ r.val = 0 := by
      constructor
      · rintro rfl; rfl
      · intro h; scalar_tac
    simpa [this] using hr
