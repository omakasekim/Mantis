import Spec

namespace Solution

/-- The lowest seven bits first; the highest bit of a byte says that there are more. -/
def enc (x : Nat) : List UInt8 :=
  if x < 128 then [UInt8.ofNat x] else UInt8.ofNat (x % 128 + 128) :: enc (x / 128)
termination_by x

/-- Takes no zero at the end, which would be a second text for the same number. -/
def dec : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else match dec rest with
      | some (n, rest') => if n = 0 then none else some (b.toNat - 128 + 128 * n, rest')
      | none => none

def encode (x : UInt64) : List UInt8 := enc x.toNat

def decode (l : List UInt8) : Option (UInt64 × List UInt8) :=
  match dec l with
  | some (n, rest) => if n < 2 ^ 64 then some (UInt64.ofNat n, rest) else none
  | none => none

theorem byte (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp only [UInt8.toNat_ofNat']; omega

theorem dec_enc (x : Nat) (rest : List UInt8) : dec (enc x ++ rest) = some (x, rest) := by
  fun_induction enc x with
  | case1 x h => simp only [List.cons_append, List.nil_append, dec, byte x (by omega), if_pos h]
  | case2 x h ih =>
    have hb : (UInt8.ofNat (x % 128 + 128)).toNat = x % 128 + 128 := byte _ (by omega)
    simp only [List.cons_append, dec, hb, ih]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 2
    omega

theorem enc_dec (l : List UInt8) (n : Nat) (rest : List UInt8) (h : dec l = some (n, rest)) : l = enc n ++ rest := by
  induction l generalizing n rest with
  | nil => simp [dec] at h
  | cons b tail ih =>
    have hb := b.toNat_lt
    have back : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
    simp only [dec] at h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [enc, if_pos hlt, back]
      rfl
    · split at h
      · rename_i hge m rest' hd
        split at h
        · simp at h
        · rename_i hm
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have e1 : (b.toNat - 128 + 128 * m) % 128 + 128 = b.toNat := by omega
          have e2 : (b.toNat - 128 + 128 * m) / 128 = m := by omega
          rw [enc, if_neg (by omega), e1, e2, back, List.cons_append, ← ih m rest' hd]
      · simp at h

theorem round_trip : ∀ x rest, decode (encode x ++ rest) = some (x, rest) := by
  intro x rest
  have hx := x.toNat_lt
  simp only [decode, encode, dec_enc]
  rw [if_pos (by omega), UInt64.ofNat_toNat]

theorem only_one : ∀ l x rest, decode l = some (x, rest) → l = encode x ++ rest := by
  intro l x rest h
  simp only [decode] at h
  split at h
  · rename_i n rest' hd
    split at h
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : (UInt64.ofNat n).toNat = n := by simp only [UInt64.toNat_ofNat']; omega
      rw [encode, this]
      exact enc_dec l n rest' hd
    · simp at h
  · simp at h

/-- Each byte takes seven bits. -/
theorem enc_length (k x : Nat) (h : x < 128 ^ (k + 1)) : (enc x).length ≤ k + 1 := by
  induction k generalizing x with
  | zero => rw [enc, if_pos (by omega)]; simp
  | succ k ih =>
    rw [enc]
    split
    · simp
    · have : x / 128 < 128 ^ (k + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rwa [Nat.pow_succ] at h
      have := ih _ this
      simp only [List.length_cons]
      omega

theorem short : ∀ x, (encode x).length ≤ 10 := by
  intro x
  have := x.toNat_lt
  exact enc_length 9 _ (by omega)

end Solution
