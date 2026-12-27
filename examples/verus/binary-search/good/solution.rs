use vstd::prelude::*;
use crate::spec::*;

verus! {

pub struct Solution;

impl Required for Solution {
    fn search(l: &[u64], x: u64) -> (r: Option<usize>) {
        let mut lo: usize = 0;
        let mut hi: usize = l.len();
        while lo < hi
            invariant
                lo <= hi <= l@.len(),
                sorted(l@),
                forall|i: int| 0 <= i < lo ==> l@[i] < x,
                forall|i: int| hi <= i < l@.len() ==> l@[i] > x,
            decreases hi - lo,
        {
            // `(lo + hi) / 2` could overflow.
            let mid = lo + (hi - lo) / 2;
            let v = l[mid];
            if v == x {
                return Some(mid);
            }
            if v < x {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        None
    }
}

} // verus!
