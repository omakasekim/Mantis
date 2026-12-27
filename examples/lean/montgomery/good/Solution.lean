import Spec

namespace Solution
open Spec

/-- `-1 / q` modulo `2^32`. -/
def qInv : UInt32 := 4236238847

def reduce (x : UInt64) : UInt32 :=
  let m : UInt32 := x.toUInt32 * qInv
  let t : UInt64 := (x + m.toUInt64 * 8380417) >>> 32
  let t : UInt32 := t.toUInt32
  if t ≥ 8380417 then t - 8380417 else t

/-- What `reduce` computes, in numbers without a bound: some `m` makes `x + m * q` a multiple `t` of `2^32`. -/
theorem reduce_nat (x : UInt64) (h : x.toNat < 8380417 * 2 ^ 32) :
    ∃ t m, t * 2 ^ 32 = x.toNat + m * 8380417 ∧ m < 2 ^ 32 ∧
      (t < 8380417 ∧ (reduce x).toNat = t ∨ 8380417 ≤ t ∧ (reduce x).toNat = t - 8380417) := by
  have e : ((x + (x.toUInt32 * qInv).toUInt64 * 8380417) >>> 32).toUInt32.toNat =
      (x.toNat + x.toNat % 2 ^ 32 * 4236238847 % 2 ^ 32 * 8380417) / 2 ^ 32 := by
    simp only [qInv, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_mul,
      UInt32.toNat_toUInt64, UInt32.toNat_mul, UInt64.toNat_ofNat, UInt32.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.reducePow, Nat.reduceMod]
    omega
  refine ⟨(x.toNat + x.toNat % 2 ^ 32 * 4236238847 % 2 ^ 32 * 8380417) / 2 ^ 32,
    x.toNat % 2 ^ 32 * 4236238847 % 2 ^ 32, by omega, by omega, ?_⟩
  by_cases hc : (8380417 : UInt32) ≤ ((x + (x.toUInt32 * qInv).toUInt64 * 8380417) >>> 32).toUInt32
  · refine .inr ⟨?_, ?_⟩
    · rw [← e]; exact UInt32.le_iff_toNat_le.mp hc
    · simp only [reduce, ge_iff_le, if_pos hc]
      rw [UInt32.toNat_sub_of_le _ _ hc, e]
      rfl
  · refine .inl ⟨?_, ?_⟩
    · rw [← e]
      have := mt UInt32.le_iff_toNat_le.mpr hc
      simpa using this
    · simp only [reduce, ge_iff_le, if_neg hc, e]

theorem reduce_ok : ∀ x : UInt64, x.toNat < q * 2 ^ 32 → (reduce x).toNat * 2 ^ 32 % q = x.toNat % q := by
  intro x h
  simp only [q] at *
  obtain ⟨t, m, ht, hm, h1⟩ := reduce_nat x h
  omega

theorem reduce_small : ∀ x : UInt64, x.toNat < q * 2 ^ 32 → (reduce x).toNat < q := by
  intro x h
  simp only [q] at *
  obtain ⟨t, m, ht, hm, h1⟩ := reduce_nat x h
  omega

end Solution
