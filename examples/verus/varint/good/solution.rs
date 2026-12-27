use vstd::prelude::*;
use crate::spec::*;

verus! {

pub struct Solution;

impl Required for Solution {
    fn encode(x: u64) -> (r: Vec<u8>) {
        let mut out: Vec<u8> = Vec::new();
        let mut rest = x;
        while rest >= 128
            invariant
                out@ + bytes(rest as nat) == bytes(x as nat),
            decreases rest,
        {
            let ghost before = out@;
            let ghost old_rest = rest as nat;
            let low = (rest % 128) as u8 + 128;
            out.push(low);
            rest = rest / 128;
            assert(out@ + bytes(rest as nat) =~= before + bytes(old_rest));
        }
        out.push(rest as u8);
        assert(out@ =~= bytes(x as nat));
        out
    }

    fn decode(l: &[u8]) -> (r: Option<(u64, usize)>) {
        match read(l, 0) {
            Some((x, n)) => {
                assert(l@.skip(0) =~= l@);
                Some((x, n))
            },
            None => {
                assert(l@.skip(0) =~= l@);
                None
            },
        }
    }
}

/// The first byte says whether there are more.
proof fn first(x: nat)
    ensures
        bytes(x).len() >= 1,
        x < 128 ==> bytes(x).len() == 1 && bytes(x)[0] == x,
        x >= 128 ==> bytes(x)[0] == x % 128 + 128 && bytes(x).skip(1) == bytes(x / 128) && bytes(x).len() >= 2,
    decreases x,
{
    if x >= 128 {
        first(x / 128);
        assert(bytes(x).skip(1) =~= bytes(x / 128));
    }
}

/// Reads from a place on.
fn read(l: &[u8], at: usize) -> (r: Option<(u64, usize)>)
    requires
        at <= l@.len(),
    ensures
        match r {
            Some((x, n)) => n <= l@.len() - at && l@.skip(at as int).take(n as int) == bytes(x as nat),
            None => forall|x: u64, n: int|
                0 <= n <= l@.len() - at ==> #[trigger] l@.skip(at as int).take(n) != #[trigger] bytes(x as nat),
        },
    decreases l@.len() - at,
{
    let ghost s = l@.skip(at as int);
    if at == l.len() {
        proof {
            assert forall|x: u64, n: int| 0 <= n <= s.len() implies #[trigger] s.take(n) != #[trigger] bytes(x as nat) by {
                first(x as nat);
            }
        }
        return None;
    }
    let b = l[at];
    if b < 128 {
        assert(s.take(1) =~= seq![b]);
        return Some((b as u64, 1));
    }
    let more = read(l, at + 1);
    let ghost t = l@.skip(at as int + 1);
    match more {
        Some((x, n)) if x > 0 && x <= u64::MAX / 128 => {
            let low = (b - 128) as u64;
            let whole = x * 128 + low;
            proof {
                assert(whole as nat / 128 == x as nat);
                assert(whole as nat % 128 == low as nat);
                assert(s.take(n as int + 1) =~= seq![b] + t.take(n as int));
            }
            Some((whole, n + 1))
        },
        _ => {
            proof {
                assert forall|x: u64, n: int| 0 <= n <= s.len() implies #[trigger] s.take(n) != #[trigger] bytes(x as nat) by {
                    first(x as nat);
                    if s.take(n) == bytes(x as nat) {
                        assert(s.take(n)[0] == b);
                        assert(x >= 128);
                        assert(s.take(n).skip(1) =~= t.take(n - 1));
                        let y = (x / 128) as u64;
                        assert(t.take(n - 1) == bytes(y as nat));
                        if let Some((z, k)) = more {
                            one_reading(t, y as nat, n - 1, z as nat, k as int);
                        }
                    }
                }
            }
            None
        },
    }
}

/// What starts a text of bytes as a number is one number only.
proof fn one_reading(t: Seq<u8>, a: nat, n: int, b: nat, k: int)
    requires
        0 <= n <= t.len(),
        0 <= k <= t.len(),
        t.take(n) == bytes(a),
        t.take(k) == bytes(b),
    ensures
        a == b,
    decreases a,
{
    first(a);
    first(b);
    assert(t.take(n)[0] == t[0]);
    assert(t.take(k)[0] == t[0]);
    if a >= 128 {
        assert(t.take(n).skip(1) =~= t.skip(1).take(n - 1));
        assert(t.take(k).skip(1) =~= t.skip(1).take(k - 1));
        one_reading(t.skip(1), a / 128, n - 1, b / 128, k - 1);
    }
}

} // verus!
