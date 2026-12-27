/// Whether the two are the same. It reads both to the end, wherever they differ.
pub fn equal(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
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
