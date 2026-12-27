//! Aeneas writes into an `impl` only the functions of the trait that the program uses, and its library fills in the
//! others. In programs.rs nearly all are used. Here they are not, so that what the library fills in is compared too.

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Point {
    pub x: i32,
    pub y: i32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    Low,
    High,
}

fn point(y: i32) -> Point {
    Point { y, ..Point::default() }
}

fn level(n: i32) -> Level {
    if n < 2 { Level::Low } else { Level::High }
}

// Two slices are compared with `ne` of what is in them.
// calls: 1, 2 | 2, 1 | 1, 1
pub fn few_slices(a: i32, b: i32) -> (bool, bool) {
    ([point(a)][..] == [point(b)][..], [level(a)][..] == [level(b)][..])
}

// calls: 1, 2 | 2, 1 | 1, 1
pub fn few_contains(a: i32, b: i32) -> (bool, bool) {
    ([point(a)].contains(&point(b)), [level(a)].contains(&level(b)))
}

// calls: 1, 2 | 2, 1 | 1, 1 | -1, 1
pub fn few_max(a: i32, b: i32) -> (i32, u8) {
    (core::cmp::max(point(a), point(b)).y, core::cmp::max(level(a), level(b)) as u8)
}

// calls: 1, 2 | 2, 1 | 1, 1 | -1, 1
pub fn few_min(a: i32, b: i32) -> (i32, u8) {
    (core::cmp::min(point(a), point(b)).y, core::cmp::min(level(a), level(b)) as u8)
}

// calls: 1, 2 | 1, 1
pub fn few_assert_eq(a: i32, b: i32) -> i32 {
    assert_eq!(point(a), point(b));
    assert_eq!(level(a), level(b));
    a
}

// calls: 1 | 3
pub fn few_print(a: i32) -> i32 {
    if a > 2 {
        panic!("{:?} and {:?}", point(a), level(a));
    }
    a
}
