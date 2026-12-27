/// `(a + b) mod m`, for `a` and `b` below `m`.
pub fn add(a: u64, b: u64, m: u64) -> u64 {
    let room = m - b;
    if a >= room { a - room } else { a + b }
}
