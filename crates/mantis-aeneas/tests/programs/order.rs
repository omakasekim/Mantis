//! Functions that change several things of one type. Aeneas gives the changed values back in an order that comes from the
//! lifetimes, and here it is the same in each place where it is worked out. `one` is 7 if no value was taken for another.

/// What belongs to the `impl` stands before the others.
trait Read {
    type Out;
    fn read(&mut self, to: &mut Self::Out, count: &mut u32) -> bool;
    fn skip(&mut self, count: &mut u32, last: &mut u32) {
        *count = 4;
        *last = 5;
    }
}

struct Pair<'a> {
    first: &'a u32,
    second: &'a u32,
    at: u32,
}

impl<'a> Read for Pair<'a> {
    type Out = &'a u32;
    fn read(&mut self, to: &mut &'a u32, count: &mut u32) -> bool {
        *to = if self.at == 0 { self.first } else { self.second };
        self.at = 1;
        *count = 3;
        true
    }
}

fn read<R: Read>(r: &mut R, count: &mut u32, to: &mut R::Out) -> bool {
    r.read(to, count)
}

fn skip<R: Read>(mut r: R, last: &mut u32, count: &mut u32) {
    r.skip(count, last)
}

fn reads() -> bool {
    let (x, y) = (1, 2);
    let mut r = Pair { first: &x, second: &y, at: 0 };
    let (mut count, mut last, mut to) = (0, 0, &y);
    let good = read(&mut r, &mut count, &mut to);
    let (three, one, at) = (count, *to, r.at);
    skip(r, &mut last, &mut count);
    good && three == 3 && one == 1 && at == 1 && count == 4 && last == 5
}

/// The `impl` lists its lifetimes as the trait gets them, whatever they are called and wherever they stand.
trait Two<'u, 'v> {
    fn two<'a: 'b, 'b>(&self, w: &'b mut u32, x: &'v mut u32, y: &'u mut u32, z: &'a mut u32);
    fn back(&self, x: &'v mut (u32, u32), y: &'u mut (u32, u32)) -> (&'u mut u32, &'v mut u32);
}

struct S;

impl<'q, 'p> Two<'q, 'p> for S {
    fn two<'x: 'y, 'y>(&self, w: &'y mut u32, x: &'p mut u32, y: &'q mut u32, z: &'x mut u32) {
        *w = 1;
        *x = 2;
        *y = 3;
        *z = 4;
    }
    fn back(&self, x: &'p mut (u32, u32), y: &'q mut (u32, u32)) -> (&'q mut u32, &'p mut u32) {
        (&mut y.1, &mut x.0)
    }
}

fn two<'u, 'v, T: Two<'u, 'v>>(t: &T, w: &mut u32, x: &'v mut u32, y: &'u mut u32, z: &mut u32) {
    t.two(w, x, y, z)
}

fn back<'u, 'v, T: Two<'u, 'v>>(t: &T, x: &'v mut (u32, u32), y: &'u mut (u32, u32)) {
    let (p, q) = t.back(x, y);
    *p = 5;
    *q = 6;
}

fn twos() -> bool {
    let (mut w, mut x, mut y, mut z) = (0, 0, 0, 0);
    two(&S, &mut w, &mut x, &mut y, &mut z);
    let (mut a, mut b) = ((8, 9), (8, 9));
    back(&S, &mut a, &mut b);
    w == 1 && x == 2 && y == 3 && z == 4 && a.0 == 6 && a.1 == 9 && b.0 == 8 && b.1 == 5
}

/// Calls that leave the lifetimes out, also with a type that has one in it.
fn put<'s, T: Copy>(from: &'s u32, x: &mut u32, y: &mut T, z: &mut u32, v: T)
where
    's: 's,
{
    *x = *from;
    *y = v;
    *z = 3;
}

fn put_for<'z>(from: &'z u32, x: &mut u32, y: &mut &'z u32, z: &mut u32, v: &'z u32) {
    put(from, x, y, z, v)
}

/// Two of them come back, and what is written there is a change too.
fn larger<'b, 'a>(x: &'a mut u32, count: &'b mut u32, y: &'a mut u32) -> (&'a mut u32, &'b mut u32) {
    *count = 1;
    (if *x > *y { x } else { y }, count)
}

fn puts() -> bool {
    let (i, j) = (1, 2);
    let (mut x, mut y, mut z) = (0, &i, 0);
    put_for(&i, &mut x, &mut y, &mut z, &j);
    let (mut a, mut b, mut count) = (4, 5, 0);
    let (l, c) = larger(&mut a, &mut count, &mut b);
    *l = 6;
    *c = 9;
    x == 1 && *y == 2 && z == 3 && a == 4 && b == 6 && count == 9
}

pub fn one(_x: u32) -> u32 {
    if reads() && twos() && puts() { 7 } else { 1 }
}
