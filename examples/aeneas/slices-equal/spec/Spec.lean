import Aeneas
open Aeneas Aeneas.Std

namespace Spec

structure Required where
  equal : Slice U8 → Slice U8 → Result Bool
  equal_ok : ∀ a b : Slice U8, equal a b ⦃ r => r = true ↔ a.val = b.val ⦄

end Spec
