use vstd::prelude::*;
use crate::spec::*;

verus! {

pub struct Solution;

impl Required for Solution {
    fn add(a: u64, b: u64, m: u64) -> (r: u64) {
        let room = m - b;
        if a >= room {
            proof {
                let r = a + b - m;
                assert(a + b == 1 * m + r);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(a + b, m as int, 1, r);
            }
            a - room
        } else {
            proof {
                vstd::arithmetic::div_mod::lemma_small_mod((a + b) as nat, m as nat);
            }
            a + b
        }
    }
}

} // verus!
