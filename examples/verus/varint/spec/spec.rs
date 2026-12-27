use vstd::prelude::*;

verus! {

/// The bytes of a number, the lowest seven bits first. All but the last have the highest bit set.
pub open spec fn bytes(x: nat) -> Seq<u8>
    decreases x,
{
    if x < 128 {
        seq![x as u8]
    } else {
        seq![(x % 128 + 128) as u8] + bytes(x / 128)
    }
}

pub trait Required {
    fn encode(x: u64) -> (r: Vec<u8>)
        ensures
            r@ == bytes(x as nat),
    ;

    /// Reads what `encode` writes, and nothing else: the number, and how many bytes it took.
    fn decode(l: &[u8]) -> (r: Option<(u64, usize)>)
        ensures
            match r {
                Some((x, n)) => n <= l@.len() && l@.take(n as int) == bytes(x as nat),
                None => forall|x: u64, n: int| 0 <= n <= l@.len() ==> #[trigger] l@.take(n) != #[trigger] bytes(x as nat),
            },
    ;
}

} // verus!
