//! What brief.md says can be used, in one program.

const TEN: i32 = 10;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub enum Shape {
    Dot,
    Circle(u32),
    Rectangle { width: u32, height: u32 },
}

pub enum Tree {
    Leaf,
    Node(Box<Tree>, u32, Box<Tree>),
}

fn insert(tree: Tree, x: u32) -> Tree {
    match tree {
        Tree::Leaf => Tree::Node(Box::new(Tree::Leaf), x, Box::new(Tree::Leaf)),
        Tree::Node(left, y, right) => {
            if x < y {
                Tree::Node(Box::new(insert(*left, x)), y, right)
            } else {
                Tree::Node(left, y, Box::new(insert(*right, x)))
            }
        }
    }
}

fn total(tree: &Tree) -> u32 {
    match tree {
        Tree::Leaf => 0,
        Tree::Node(left, x, right) => total(left).wrapping_add(*x).wrapping_add(total(right)),
    }
}

fn mix(sum: u32, x: u32) -> u32 {
    sum.rotate_left(5).wrapping_add(x) ^ (x >> 3)
}

fn ranges(n: u32) -> u32 {
    let mut sum = 0;
    for i in 0..n {
        sum = mix(sum, i);
    }
    for i in (0..=n).rev() {
        sum = mix(sum, i);
    }
    for i in (0..n).step_by(2) {
        sum = mix(sum, i);
    }
    for i in (0..n).take(3) {
        sum = mix(sum, i);
    }
    for i in (0..n).take_while(|i| *i != 4) {
        sum = mix(sum, i);
    }
    for (k, i) in (3..n).enumerate() {
        sum = mix(sum, i + k as u32);
    }
    for (i, k) in (0..n).zip(5u64..9) {
        sum = mix(sum, i ^ k as u32);
    }
    for i in -3..3i32 {
        sum = mix(sum, (i % TEN + i / 2) as u32);
    }
    sum
}

fn slices(v: &mut [u8]) -> u32 {
    let mut sum = 0;
    for b in v.iter_mut() {
        *b = b.wrapping_add(1);
    }
    for b in v.iter().step_by(3) {
        sum = mix(sum, *b as u32);
    }
    for b in v.iter().take(3) {
        sum = mix(sum, *b as u32);
    }
    for b in &v[1..] {
        sum = mix(sum, *b as u32);
    }
    for b in v.iter().rev() {
        sum = mix(sum, *b as u32);
    }
    for (i, b) in v.iter().enumerate() {
        sum = mix(sum, i as u32 & *b as u32);
    }
    for pair in v.chunks_exact(2) {
        sum = mix(sum, pair[0] as u32 * pair[1] as u32);
    }
    v.swap(0, 1);
    v.reverse();
    v[..2].copy_from_slice(&[7, 8]);
    v[1..].fill(9);
    let (left, right) = v.split_at(v.len() / 2);
    if left == right || v.contains(&3) || v.is_empty() || v.get(9).is_some() {
        sum
    } else {
        mix(sum, right.len() as u32)
    }
}

fn vectors(n: u32) -> Vec<u32> {
    let w = vec![n, 3];
    let mut v: Vec<u32> = (0..n).collect();
    v.push(7);
    v.insert(0, 8);
    v.resize(5, 0);
    v.extend_from_slice(&w.clone()[1..]);
    for x in v.iter_mut() {
        *x = x.wrapping_mul(3);
    }
    v[1] = v[1].max(1).clamp(0, 50);
    if v == w { v[..1].to_vec() } else { v }
}

fn half(x: u32) -> Result<u32, u8> {
    if x % 2 == 0 { Ok(x / 2) } else { Err(1) }
}

fn quarter(x: u32) -> Result<u32, u32> {
    let y = half(x).map_err(|e| e as u32)?;
    let z = y.checked_add(4).ok_or(7u32)?;
    half(z).map_err(|e| u32::from(e) + 1)
}

fn check(x: u32) {
    assert!(x > 0);
}

fn area(shape: &Shape) -> Option<u32> {
    match shape {
        Shape::Dot => None,
        Shape::Circle(r) if *r > 1000 => None,
        Shape::Circle(r) => Some(3 * *r * *r),
        Shape::Rectangle { width, height } => width.checked_mul(*height),
    }
}

fn twice<F: Fn(u32) -> u32>(f: F, x: u32) -> u32 {
    f(f(x))
}

/// A closure that is copied, and a function that is kept in a variable or given by its name.
fn functions(n: u32) -> u32 {
    let change = |y: u32| y ^ n;
    let part = area_of_square;
    twice(change, 5) ^ twice(change, n) ^ part(n) ^ twice(area_of_square, 3)
}

fn area_of_square(side: u32) -> u32 {
    side.wrapping_mul(side)
}

pub fn one(x: u32) -> u32 {
    let n = x % 20;
    assert!(n < 20, "{} is too large", n);
    assert_eq!(TEN, 10);
    check(n + 1);
    let mut sum = mix(ranges(n), total(&insert(insert(Tree::Leaf, n), x)));
    sum = mix(sum, quarter(n).unwrap_or(3));
    sum = mix(sum, functions(n));
    let (mut a, mut b) = (n, 5);
    core::mem::swap(&mut a, &mut b);
    sum = mix(sum, core::mem::replace(&mut b, a));
    sum = mix(sum, Some(b).map(|y| y / 2).unwrap());
    let mut bytes = x.to_le_bytes();
    sum = mix(sum, slices(&mut bytes));
    let v = vectors(n);
    let mut i = 0;
    while i < v.len() {
        sum = mix(sum, v[i]);
        i += 1;
    }
    let shapes = [Shape::Dot, Shape::Circle(n), Shape::Rectangle { width: n, height: x }];
    if let Some(a) = area(&shapes[(x % 3) as usize]) {
        sum = mix(sum, a);
    }
    let p = Point { x: 1, ..Point::default() };
    if p.clone() != p || p > (Point { x: 1, y: 1 }) || !matches!(area(&shapes[0]), None) {
        panic!("a point is {} or {:?}", p.x, p.y);
    }
    match n {
        0..=9 => twice(|y| mix(y, n), sum),
        10..=19 => vec![sum; 3][1],
        _ => unreachable!(),
    }
}
