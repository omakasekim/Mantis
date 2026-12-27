namespace Spec

/-- The sum of a list, in the plainest way there is. -/
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

structure Required where
  /-- Adds up a list. -/
  total : List Nat → Nat
  total_ok : ∀ l, total l = sum l

end Spec
