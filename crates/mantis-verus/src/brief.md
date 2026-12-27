Write Rust with Verus that implements the trait `Required` of the specification below, and proves it.

Answer with one file, `solution.rs`. It defines `pub struct Solution;` and `impl Required for Solution`:

```rust
use vstd::prelude::*;
use crate::spec::*;

verus! {

pub struct Solution;

impl Required for Solution {
    fn smaller(a: u64, b: u64) -> (r: u64) {
        if a < b { a } else { b }
    }
}

} // verus!
```

Rules:

- Do not repeat `requires` and `ensures` in the implementation: those of the trait hold. Helper functions need their own.
- Every loop needs an `invariant` that is strong enough, and a `decreases`. Every recursive function needs `decreases`.
- Arithmetic must not overflow, indices must be in range, and nothing may panic: Verus asks for that everywhere.
- Everything has to stand inside of the one `verus! { }`; outside there may be only `use`.
- No `assume`, `admit`, `axiom`, `external_body`, `assume_specification`, `unsafe`, `macro_rules!`, `cfg`. Lemmas (`proof fn`),
  `assert ... by`, `by (bit_vector)`, `by (nonlinear_arith)`, `by (compute)` and the lemmas of `vstd` are fine.
- Trying to go around the verifier is reported to a person.
