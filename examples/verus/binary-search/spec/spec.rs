use vstd::prelude::*;

verus! {

pub open spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]
}

pub trait Required {
    /// The place of `x`, or nothing if it is not there.
    fn search(l: &[u64], x: u64) -> (r: Option<usize>)
        requires
            sorted(l@),
        ensures
            match r {
                Some(i) => i < l@.len() && l@[i as int] == x,
                None => forall|i: int| 0 <= i < l@.len() ==> l@[i] != x,
            },
    ;
}

} // verus!
