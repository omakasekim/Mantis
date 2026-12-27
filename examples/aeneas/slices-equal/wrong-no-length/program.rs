/// Whether the two are the same. Forgets that they can have different lengths.
pub fn equal(a: &[u8], b: &[u8]) -> bool {
    differences(a, b, 0, 0) == 0
}

/// Collects the bits in which the rest of the two differs.
fn differences(a: &[u8], b: &[u8], i: usize, seen: u8) -> u8 {
    if i < a.len() {
        differences(a, b, i + 1, seen | (a[i] ^ b[i]))
    } else {
        seen
    }
}
