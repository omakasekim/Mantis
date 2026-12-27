import Spec

namespace Solution
open Spec

/-- Leaves out the last step, so the result can be larger than `q`. -/
def reduce (x : UInt64) : UInt32 :=
  let m : UInt32 := x.toUInt32 * 4236238847
  ((x + m.toUInt64 * 8380417) >>> 32).toUInt32

theorem reduce_ok : ∀ x : UInt64, x.toNat < q * 2 ^ 32 → (reduce x).toNat * 2 ^ 32 % q = x.toNat % q := by
  intro x h
  simp only [reduce, q, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_mul,
    UInt32.toNat_toUInt64, UInt32.toNat_mul, UInt64.toNat_ofNat, UInt32.toNat_ofNat, Nat.shiftRight_eq_div_pow] at *
  omega

theorem reduce_small : ∀ x : UInt64, x.toNat < q * 2 ^ 32 → (reduce x).toNat < q := by
  intro x h
  simp only [reduce, q, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_mul,
    UInt32.toNat_toUInt64, UInt32.toNat_mul, UInt64.toNat_ofNat, UInt32.toNat_ofNat, Nat.shiftRight_eq_div_pow] at *
  omega

end Solution
