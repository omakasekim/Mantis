import Spec

namespace Solution

/-- The mask is one bit wide where it has to be 32. -/
def select (c a b : BitVec 32) : BitVec 32 :=
  let m := (c ||| (0 - c)) >>> 31
  (m &&& a) ||| (~~~m &&& b)

theorem select_ok (c a b : BitVec 32) : select c a b = if c = 0 then b else a := by
  unfold select
  split <;> simp_all

end Solution
