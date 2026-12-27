//! Changes through a `&mut` that are translated as they are: the type of the borrow is written in the function that gets
//! it, or nothing generic is called.

fn list(n: u32) -> u32 {
    let mut v = vec![n, 3];
    match v.get_mut(0) {
        Some(x) => *x = 1,
        None => {}
    }
    if let Some(x) = v.get_mut(1) {
        *x += 1;
    }
    v.push(n);
    v[0] ^ v[1]
}

fn numbers(n: u32) -> u32 {
    let (mut a, mut b) = (n, 5);
    core::mem::swap(&mut a, &mut b);
    let old = core::mem::replace(&mut a, 7);
    a ^ b ^ old
}

/// A generic function with a parameter `&mut T`, and `T` is a number.
fn put<T>(to: &mut T, x: T) {
    *to = x;
}

fn exchange<T: Copy>(a: &mut T, b: &mut T) -> (T, T) {
    let old = (*a, *b);
    *a = old.1;
    *b = old.0;
    old
}

fn twice<F: Fn(u32) -> u32>(f: F, x: u32) -> u32 {
    f(f(x))
}

fn all(v: &[u32]) -> u32 {
    let mut sum = 0;
    for x in v.iter() {
        sum ^= *x;
    }
    sum
}

fn every(v: &mut [u32]) {
    for x in v.iter_mut() {
        *x ^= 1;
    }
}

struct Out<'a> {
    to: &'a mut [u32; 2],
    at: usize,
}

impl Out<'_> {
    fn put(&mut self, x: u32) {
        self.to[self.at % 2] = x;
        self.at = 1;
    }
}

fn first(v: &mut [u32]) -> Option<&mut u32> {
    if v.len() == 0 { None } else { Some(&mut v[0]) }
}

fn fill(out: Out<'_>, x: u32) -> (u32, u32) {
    out.to[0] = x;
    (1, 2)
}

pub fn one(x: u32) -> u32 {
    let k = x ^ 3;
    let mut s = x;
    put(&mut s, 7);
    let old = exchange(&mut s, &mut 9);
    let read = twice(|y| y ^ k, x);
    let mut v = [x, s];
    every(&mut v);
    let mut out = Out { to: &mut v, at: 0 };
    out.put(old.0);
    out.put(4);
    if let Some(r) = first(&mut v) {
        *r = read;
    }
    let (a, b) = fill(Out { to: &mut v, at: 0 }, 5);
    // A closure that changes something, called where it stands.
    let mut add = |y: u32| s ^= y;
    add(a);
    add(b);
    s ^ all(&v) ^ list(x) ^ numbers(x)
}
