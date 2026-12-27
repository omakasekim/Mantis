import Aeneas
open Aeneas Aeneas.Std

namespace Spec

structure Required where
  /-- The sum modulo `m`, also where `a + b` has 65 bits. -/
  add : U64 → U64 → U64 → Result U64
  add_ok : ∀ a b m : U64, a.val < m.val → b.val < m.val →
    add a b m ⦃ r => r.val = (a.val + b.val) % m.val ⦄

end Spec
