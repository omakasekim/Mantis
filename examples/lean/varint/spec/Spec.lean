namespace Spec

structure Required where
  encode : UInt64 → List UInt8
  /-- A number and what stands after it, or nothing if the text does not begin with a number. -/
  decode : List UInt8 → Option (UInt64 × List UInt8)
  round_trip : ∀ x rest, decode (encode x ++ rest) = some (x, rest)
  /-- No two texts for one number: what is read is what `encode` writes. -/
  only_one : ∀ l x rest, decode l = some (x, rest) → l = encode x ++ rest
  short : ∀ x, (encode x).length ≤ 10

end Spec
