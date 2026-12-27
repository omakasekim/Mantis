use vstd::prelude::*;

verus! {

pub trait Required {
    /// `(a + b) mod m`, also where `a + b` has 65 bits.
    fn add(a: u64, b: u64, m: u64) -> (r: u64)
        requires
            a < m,
            b < m,
        ensures
            r == (a + b) % (m as int),
    ;
}

} // verus!
