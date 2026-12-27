namespace Spec

/-- The modulus of ML-DSA. -/
def q : Nat := 8380417

structure Required where
  reduce : UInt64 → UInt32
  /-- `r * 2^32` and `x` are the same modulo `q`, for every `x` below `q * 2^32`. -/
  reduce_ok : ∀ x : UInt64, x.toNat < q * 2 ^ 32 → (reduce x).toNat * 2 ^ 32 % q = x.toNat % q
  /-- The result is the smallest one. -/
  reduce_small : ∀ x : UInt64, x.toNat < q * 2 ^ 32 → (reduce x).toNat < q

end Spec
