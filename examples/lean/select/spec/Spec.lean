namespace Spec

structure Required where
  /-- `a` if the condition is not zero, `b` if it is. -/
  select : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32
  select_ok : ∀ c a b, select c a b = if c = 0 then b else a

end Spec
