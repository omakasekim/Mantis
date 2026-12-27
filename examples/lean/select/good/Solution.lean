import Spec

namespace Solution

def select (c a b : BitVec 32) : BitVec 32 :=
  let m := ((c ||| (0 - c)) >>> 31)
  let m := 0 - m
  (m &&& a) ||| (~~~m &&& b)

theorem select_ok (c a b : BitVec 32) : select c a b = if c = 0 then b else a := by
  have h : (c ||| (0 - c)) >>> 31 = if c = 0 then 0 else 1 := by
    split
    · next h => subst h; rfl
    · next h =>
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hm : (c ||| (0 - c)).msb = true := by
        have hz : (0 : BitVec 32) - c = -c := by simp
        rw [hz, BitVec.msb_or, BitVec.msb_neg]
        by_cases hc : c = BitVec.intMin 32
        · subst hc; decide
        · cases hm : c.msb <;> simp_all
      simp only [BitVec.getLsbD_ushiftRight]
      rcases i with _ | i
      · simpa [BitVec.msb_eq_getLsbD_last] using hm
      · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp
  simp only [select, h]
  have ones : (0 : BitVec 32) - 1 = BitVec.allOnes 32 := by decide
  have none : (0 : BitVec 32) - 0 = 0 := by decide
  split
  · rw [none]; show 0#32 &&& a ||| ~~~0#32 &&& b = b; rw [BitVec.not_zero]; simp only [BitVec.allOnes_and, BitVec.zero_and, BitVec.zero_or]
  · rw [ones, BitVec.not_allOnes]; simp only [BitVec.allOnes_and, BitVec.zero_and, BitVec.or_zero]

end Solution
