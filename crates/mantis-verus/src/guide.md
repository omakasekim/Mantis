A specification for the backend `verus` is one file, `spec.rs`. It defines `pub trait Required`, with one function for each
thing that somebody has to deliver, and says with `requires` and `ensures` what it does. What the claims mean is defined in
front of the trait.

```rust
use vstd::prelude::*;

verus! {

pub open spec fn sum(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

pub trait Required {
    /// The sum, or nothing if it does not fit.
    fn total(l: &[u32]) -> (r: Option<u64>)
        ensures
            match r {
                Some(t) => t == sum(l@),
                None => sum(l@) > u64::MAX,
            };
}

} // verus!
```

What makes a good specification:

- Integers in a specification have no bounds (`int`, `nat`), so say what happens when the result does not fit.
- `requires` is a burden on every caller, and code that is not verified will not carry it. Prefer a result that says what
  went wrong.
- Claim both directions: "what is found is right" is also true of a search that never finds anything.
- Definitions belong in front of the trait. A `spec fn` with a body inside of the trait could be replaced by a candidate, so it
  is refused; one without a body lets the candidate choose what it means, and `mantis spec check` says so.
- `mantis spec check` also warns when nothing meets a `requires` or when every result meets an `ensures`.
