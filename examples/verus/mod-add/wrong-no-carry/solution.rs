use vstd::prelude::*;
use crate::spec::*;

verus! {

pub struct Solution;

impl Required for Solution {
    /// Forgets that the sum can have 65 bits.
    fn add(a: u64, b: u64, m: u64) -> (r: u64) {
        let s = a.wrapping_add(b);
        if s >= m {
            s - m
        } else {
            s
        }
    }
}

} // verus!
