//! Programs whose results are compared with those of their translation (see compare.py). `calls` has the arguments of
//! each call, and `differs` says why the translation is known to do something else.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    A = 5,
    B,
    C = 200,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Neg {
    X = -3,
    Y,
    Z = 7,
}
#[derive(Clone, PartialEq)]
pub enum Shape {
    Dot,
    Line(u32),
    Box { w: u32, h: u32 },
    Many(Vec<u32>),
}
#[derive(Clone, Copy, PartialEq, PartialOrd, Eq, Ord, Default)]
pub struct Pt {
    pub y: i32,
    pub x: i32,
}
#[derive(Clone, Copy, PartialEq, PartialOrd)]
pub enum Rank {
    Low,
    Mid(u8),
    High,
}
pub struct Wrap(pub u32, pub u32);
pub struct Stack {
    items: Vec<u32>,
    top: u32,
}
impl Stack {
    pub fn new() -> Stack {
        Stack { items: Vec::new(), top: 0 }
    }
    pub fn push(&mut self, x: u32) {
        self.items.push(self.top);
        self.top = x;
    }
    pub fn pop(&mut self) -> u32 {
        let t = self.top;
        let k = self.items.len();
        self.top = if k > 0 { self.items[k - 1] } else { 0 };
        t
    }
}
pub enum List {
    Nil,
    Cons(u32, Box<List>),
}
impl List {
    pub fn sum(&self) -> u32 {
        match self {
            List::Nil => 0,
            List::Cons(x, t) => x.wrapping_add(t.sum()),
        }
    }
    pub fn last_mut(&mut self) -> Option<&mut u32> {
        match self {
            List::Nil => None,
            List::Cons(x, t) => match &**t {
                List::Nil => Some(x),
                _ => t.last_mut(),
            },
        }
    }
}
pub trait Animal {
    const LEGS: u32;
    fn noise(&self) -> u32;
    fn twice(&self) -> u32 {
        self.noise() * 2
    }
    fn all(&self) -> u32 {
        self.twice() + Self::LEGS
    }
}
pub struct Cat;
pub struct Bird(u32);
impl Animal for Cat {
    const LEGS: u32 = 4;
    fn noise(&self) -> u32 {
        10
    }
}
impl Animal for Bird {
    const LEGS: u32 = 2;
    fn noise(&self) -> u32 {
        self.0
    }
    fn twice(&self) -> u32 {
        1
    }
}
pub fn both<A: Animal, B: Animal>(a: &A, b: &B) -> u32 {
    a.all() * 100 + b.all()
}
impl core::ops::Add for Pt {
    type Output = Pt;
    fn add(self, o: Pt) -> Pt {
        Pt { x: self.x + o.x, y: self.y - o.y }
    }
}
impl core::ops::Neg for Pt {
    type Output = Pt;
    fn neg(self) -> Pt {
        Pt { x: -self.x, y: self.y }
    }
}
impl core::ops::Index<u8> for Wrap {
    type Output = u32;
    fn index(&self, i: u8) -> &u32 {
        if i == 0 { &self.1 } else { &self.0 }
    }
}
impl From<Pt> for i32 {
    fn from(p: Pt) -> i32 {
        p.x * 10 + p.y
    }
}
pub const TABLE: [u32; 4] = [10, 20, 30, 40];
pub const DEEP: u32 = {
    let mut i = 0;
    let mut s = 0;
    while i < 5 {
        s += i * i;
        i += 1;
    }
    s
};
pub mod inner {
    pub const K: u32 = 9;
    pub fn f(x: u32) -> u32 {
        super::helper(x) + K
    }
}
pub fn helper(x: u32) -> u32 {
    x / 2
}
pub fn choose<'a>(c: bool, a: &'a mut u32, b: &'a mut u32) -> &'a mut u32 {
    if c { a } else { b }
}
pub fn first_big<'a>(v: &'a mut [u32], n: u32) -> Option<&'a mut u32> {
    let mut i = 0;
    while i < v.len() {
        if v[i] > n {
            return Some(&mut v[i]);
        }
        i += 1;
    }
    None
}
pub fn apply<F: Fn(u32) -> u32>(f: F, x: u32) -> u32 {
    f(f(x))
}
pub fn apply_mut<F: FnMut(u32)>(mut f: F) {
    f(1);
    f(2);
    f(3)
}
pub fn gcd(a: u32, b: u32) -> u32 {
    if b == 0 { a } else { gcd(b, a % b) }
}
pub fn even(n: u32) -> bool {
    if n == 0 { true } else { odd(n - 1) }
}
pub fn odd(n: u32) -> bool {
    if n == 0 { false } else { even(n - 1) }
}
/// Shows how often it was cloned; `clone_from` adds 100.
pub struct CloneAddsOne(pub u32);
impl Clone for CloneAddsOne {
    fn clone(&self) -> CloneAddsOne {
        CloneAddsOne(self.0 + 1)
    }
    fn clone_from(&mut self, o: &CloneAddsOne) {
        self.0 = o.0 + 100;
    }
}
/// Can be copied, and shows whether it was cloned instead.
pub struct CopyButCloneAddsOne(pub u32);
impl Copy for CopyButCloneAddsOne {}
impl Clone for CopyButCloneAddsOne {
    fn clone(&self) -> CopyButCloneAddsOne {
        CopyButCloneAddsOne(self.0 + 1)
    }
}
/// Two of these can be equal and yet differ in the second number.
pub struct EqByFirst(pub u32, pub u32);
impl PartialEq for EqByFirst {
    fn eq(&self, o: &EqByFirst) -> bool {
        self.0 == o.0
    }
}
impl Eq for EqByFirst {}
impl PartialOrd for EqByFirst {
    fn partial_cmp(&self, o: &EqByFirst) -> Option<core::cmp::Ordering> {
        Some(self.0.cmp(&o.0))
    }
}
impl Ord for EqByFirst {
    fn cmp(&self, o: &EqByFirst) -> core::cmp::Ordering {
        self.0.cmp(&o.0)
    }
}
/// Its operators do not fit together, so it shows which one was called.
pub struct Contrary(pub u32, pub u32);
impl PartialEq for Contrary {
    fn eq(&self, o: &Contrary) -> bool {
        self.0 == o.0
    }
    fn ne(&self, o: &Contrary) -> bool {
        self.0 == o.0
    }
}
impl Eq for Contrary {}
impl PartialOrd for Contrary {
    fn partial_cmp(&self, o: &Contrary) -> Option<core::cmp::Ordering> {
        Some(self.0.cmp(&o.0))
    }
    fn lt(&self, o: &Contrary) -> bool {
        self.0 > o.0
    }
    fn gt(&self, _o: &Contrary) -> bool {
        true
    }
    fn le(&self, _o: &Contrary) -> bool {
        false
    }
}
impl Ord for Contrary {
    fn cmp(&self, o: &Contrary) -> core::cmp::Ordering {
        self.0.cmp(&o.0)
    }
}
pub struct DefaultIs42(pub u32);
impl Default for DefaultIs42 {
    fn default() -> DefaultIs42 {
        DefaultIs42(42)
    }
}
pub struct CountsToNine(pub u32);
impl Iterator for CountsToNine {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.0 < 9 {
            self.0 += 1;
            Some(self.0)
        } else {
            None
        }
    }
}

/// It is not the same from both sides, so it shows which one was asked.
pub struct Smaller(pub u32);
impl PartialEq for Smaller {
    fn eq(&self, o: &Smaller) -> bool {
        self.0 < o.0
    }
}
/// `==` and `!=` give the same, so it shows which of them was asked.
pub struct SameTwice(pub u32);
impl PartialEq for SameTwice {
    fn eq(&self, o: &SameTwice) -> bool {
        self.0 == o.0
    }
    fn ne(&self, o: &SameTwice) -> bool {
        self.0 == o.0
    }
}
/// It stops with a panic when it is asked too often.
pub struct ThreeAtMost(pub u32);
impl Iterator for ThreeAtMost {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        assert!(self.0 < 3);
        self.0 += 1;
        Some(self.0)
    }
}

// Loops.

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_while(n: u32) -> u32 {
    let mut i = 0;
    let mut s = 0;
    while i < n {
        s += i;
        i += 1;
    }
    s
}

// calls: 0 | 1 | 10 | 17
pub fn loop_loop(n: u32) -> u32 {
    let mut i = 0;
    loop {
        if i * i >= n {
            break i;
        }
        i += 1;
    }
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_for(n: u32) -> u32 {
    let mut s = 1;
    for i in 0..n {
        s = s * 3 + i;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_for_incl(n: u32) -> u32 {
    let mut s = 0;
    for i in 1..=n {
        s = s * 10 + i;
    }
    s
}

// calls: 250 | MAX
pub fn loop_for_incl_max(n: u8) -> u32 {
    let mut s = 0;
    for _ in n..=255 {
        s += 1;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_for_rev(n: u32) -> u32 {
    let mut s = 0;
    for i in (0..n).rev() {
        s = s * 10 + i;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_step(n: u32) -> u32 {
    let mut s = 0;
    for i in (0..n).step_by(3) {
        s = s * 10 + i;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_take(n: u32) -> u32 {
    let mut s = 0;
    for i in (5..20).take(n as usize) {
        s = s * 10 + i % 10;
    }
    s
}

// calls: 0 | 5 | 6
pub fn loop_empty(n: u32) -> u32 {
    let mut s = 7;
    for i in 5..n {
        s += i;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_break_value(n: u32) -> u32 {
    let r = 'a: {
        if n == 3 {
            break 'a 100;
        }
        if n > 4 {
            break 'a 200;
        }
        n
    };
    r + 1
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_continue(n: u32) -> u32 {
    let mut s = 0;
    let mut i = 0;
    while i < n {
        i += 1;
        if i % 2 == 0 {
            continue;
        }
        s += i;
    }
    s
}

// calls: 0 | 1 | 20 | 699 | 5000
pub fn loop_return(n: u32) -> u32 {
    let mut i = 0;
    while i < 100 {
        if i * 7 > n {
            return i;
        }
        i += 1;
    }
    555
}

// calls: 0 | 1 | 2 | 3 | 5 | 9 | 6
pub fn loop_over(n: u32) -> u8 {
    let mut x: u8 = 250;
    let mut i = 0;
    while i < n {
        x += 1;
        i += 1;
    }
    x
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_vec_iter(n: u32) -> u32 {
    let v = [n, 2, 3];
    let mut s = 0;
    for x in v.iter() {
        s = s * 10 + *x;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_enumerate(n: u32) -> u32 {
    let v = [n, 2, 3];
    let mut s = 0;
    for (i, x) in v.iter().enumerate() {
        s = s * 10 + *x * (i as u32);
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_iter_mut(n: u32) -> [u32; 3] {
    let mut v = [n, 2, 3];
    for x in v.iter_mut() {
        *x += 1;
    }
    v
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_chunks(n: u32) -> u32 {
    let v = [n, 2, 3, 4, 5];
    let mut s = 0;
    for c in v.chunks_exact(2) {
        s = s * 100 + c[0] * 10 + c[1];
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_iter_rev(n: u32) -> u32 {
    let v = [n, 2, 3];
    let mut s = 0;
    for x in v.iter().rev() {
        s = s * 10 + *x;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn loop_take_while(n: u32) -> u32 {
    let mut s = 0;
    for i in (0..n).take_while(|x| *x < 4) {
        s = s * 10 + i;
    }
    s
}

// Borrows: what is written through a reference, and what is left of it afterwards.

// calls: 1, 2 | 2, 1
pub fn borrow_choose(a: u32, b: u32) -> (u32, u32) {
    let (mut x, mut y) = (a, b);
    {
        let r = choose(a > b, &mut x, &mut y);
        *r += 100;
    }
    (x, y)
}

// calls: 1, 2 | 2, 1
pub fn borrow_choose2(a: u32, b: u32) -> (u32, u32) {
    let (mut x, mut y) = (a, b);
    {
        let r = choose(a > b, &mut x, &mut y);
        *r += 100;
        let q = &mut *r;
        *q *= 2;
    }
    x += 1;
    (x, y)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn borrow_first_big(n: u32) -> [u32; 4] {
    let mut v = [1, 5, 9, 5];
    if let Some(x) = first_big(&mut v, n) {
        *x = 0;
    }
    v
}

// calls: 0 | 1 | 3 | 4 | 5 | 6
pub fn borrow_split(n: usize) -> [u32; 5] {
    let mut v = [1, 2, 3, 4, 5];
    {
        let (a, b) = v.split_at_mut(n);
        a[0] = 100;
        b[0] = 200;
    }
    v
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn borrow_swap(n: u32) -> (u32, u32) {
    let mut a = n;
    let mut b = 9;
    core::mem::swap(&mut a, &mut b);
    (a, b)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn borrow_replace(n: u32) -> (u32, u32) {
    let mut a = n;
    let old = core::mem::replace(&mut a, 77);
    (a, old)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn borrow_opt_take(n: u32) -> (Option<u32>, Option<u32>) {
    let mut a = Some(n);
    let old = a.take();
    (a, old)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn borrow_opt_mut(n: u32) -> Option<u32> {
    let mut a = if n > 2 { Some(n) } else { None };
    if let Some(x) = &mut a {
        *x += 1;
    }
    a
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn borrow_two_phase(n: u32) -> Vec<u32> {
    let mut v = vec![1, 2];
    v.push(v.len() as u32 + n);
    v
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn borrow_nested(n: u32) -> (u32, u32) {
    let mut p = (n, 2);
    {
        let r = &mut p;
        let s = &mut r.1;
        *s += 5;
        r.0 += 1;
    }
    p
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn borrow_copy_after(n: u32) -> (u32, u32) {
    let mut a = n;
    let b = a;
    a += 1;
    (a, b)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn borrow_order(n: u32) -> u32 {
    let mut a = n;
    let r = {
        a += 1;
        a
    } * 10
        + {
            a += 1;
            a
        };
    r + a
}

// calls: 0 | 2 | 3
pub fn borrow_ref_array(n: usize) -> [u32; 3] {
    let mut v = [1, 2, 3];
    let r = &mut v[n];
    *r = *r * 10;
    v
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn borrow_array_copy(n: u32) -> (u32, u32) {
    let mut v = [n, 1];
    let w = v;
    v[0] = 99;
    (v[0], w[0])
}

// calls: 1 | -4
pub fn borrow_struct_update(n: i32) -> (i32, i32) {
    let p = Pt { x: n, y: 2 };
    let q = Pt { x: 5, ..p };
    (q.x, q.y + p.x)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn borrow_wrap_fields(n: u32) -> (u32, u32) {
    let mut w = Wrap(n, 2);
    w.1 = w.0 + 1;
    w.0 = w.1 * 2;
    (w.0, w.1)
}

// Enums and patterns.

// calls: ()
pub fn enum_Kind_A_u8() -> u8 {
    Kind::A as u8
}

// calls: ()
pub fn enum_Kind_A_i32() -> i32 {
    Kind::A as i32
}

// calls: ()
pub fn enum_Kind_A_u64() -> u64 {
    Kind::A as u64
}

// calls: ()
pub fn enum_Kind_A_i8() -> i8 {
    Kind::A as i8
}

// calls: ()
pub fn enum_Kind_A_u16() -> u16 {
    Kind::A as u16
}

// calls: ()
pub fn enum_Kind_B_u8() -> u8 {
    Kind::B as u8
}

// calls: ()
pub fn enum_Kind_B_i32() -> i32 {
    Kind::B as i32
}

// calls: ()
pub fn enum_Kind_B_u64() -> u64 {
    Kind::B as u64
}

// calls: ()
pub fn enum_Kind_B_i8() -> i8 {
    Kind::B as i8
}

// calls: ()
pub fn enum_Kind_B_u16() -> u16 {
    Kind::B as u16
}

// calls: ()
pub fn enum_Kind_C_u8() -> u8 {
    Kind::C as u8
}

// calls: ()
pub fn enum_Kind_C_i32() -> i32 {
    Kind::C as i32
}

// calls: ()
pub fn enum_Kind_C_u64() -> u64 {
    Kind::C as u64
}

// calls: ()
pub fn enum_Kind_C_i8() -> i8 {
    Kind::C as i8
}

// calls: ()
pub fn enum_Kind_C_u16() -> u16 {
    Kind::C as u16
}

// calls: ()
pub fn enum_Neg_X_u8() -> u8 {
    Neg::X as u8
}

// calls: ()
pub fn enum_Neg_X_i32() -> i32 {
    Neg::X as i32
}

// calls: ()
pub fn enum_Neg_X_u64() -> u64 {
    Neg::X as u64
}

// calls: ()
pub fn enum_Neg_X_i8() -> i8 {
    Neg::X as i8
}

// calls: ()
pub fn enum_Neg_X_u16() -> u16 {
    Neg::X as u16
}

// calls: ()
pub fn enum_Neg_Y_u8() -> u8 {
    Neg::Y as u8
}

// calls: ()
pub fn enum_Neg_Y_i32() -> i32 {
    Neg::Y as i32
}

// calls: ()
pub fn enum_Neg_Y_u64() -> u64 {
    Neg::Y as u64
}

// calls: ()
pub fn enum_Neg_Y_i8() -> i8 {
    Neg::Y as i8
}

// calls: ()
pub fn enum_Neg_Y_u16() -> u16 {
    Neg::Y as u16
}

// calls: ()
pub fn enum_Neg_Z_u8() -> u8 {
    Neg::Z as u8
}

// calls: ()
pub fn enum_Neg_Z_i32() -> i32 {
    Neg::Z as i32
}

// calls: ()
pub fn enum_Neg_Z_u64() -> u64 {
    Neg::Z as u64
}

// calls: ()
pub fn enum_Neg_Z_i8() -> i8 {
    Neg::Z as i8
}

// calls: ()
pub fn enum_Neg_Z_u16() -> u16 {
    Neg::Z as u16
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn enum_match(n: u32) -> u32 {
    let s = if n == 0 {
        Shape::Dot
    } else if n < 3 {
        Shape::Line(n)
    } else {
        Shape::Box { w: n, h: 2 }
    };
    match s {
        Shape::Dot => 1,
        Shape::Line(1) => 2,
        Shape::Line(k) if k > 1 => 30 + k,
        Shape::Line(_) => 4,
        Shape::Box { w, .. } if w == 5 => 5,
        Shape::Box { h, w } => w * 10 + h,
        Shape::Many(_) => 9,
    }
}

// calls: 0 | 1 | 2 | 3 | 5 | 9 | 4 | 100
pub fn enum_ranges(n: u32) -> u32 {
    match n {
        0 => 1,
        1..=3 => 2,
        4 | 9 => 3,
        5.. => 4,
    }
}

// calls: MIN | -5 | -4 | -1 | 0 | 1 | MAX
pub fn enum_ranges_i(n: i32) -> u32 {
    match n {
        i32::MIN..=-5 => 1,
        -4..0 => 2,
        0 => 3,
        1.. => 4,
    }
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn enum_bind(n: u32) -> u32 {
    match n {
        k @ 1..=3 => k * 10,
        k => k + 1,
    }
}

// calls: 0, 0 | 3, 0 | 4, 4 | 1, 7 | 8, 9
pub fn enum_tuple(a: u32, b: u32) -> u32 {
    match (a, b) {
        (0, _) => 1,
        (_, 0) => 2,
        (x, y) if x == y => 3,
        (1, y) => y + 100,
        _ => 5,
    }
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn enum_let_else(n: u32) -> u32 {
    let o = if n > 2 { Some(n) } else { None };
    let Some(x) = o else { return 77 };
    x + 1
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn enum_if_let_chain(n: u32) -> u32 {
    let o = if n > 2 { Some(n) } else { None };
    if let Some(x) = o
        && x > 4
    {
        x
    } else {
        0
    }
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn enum_matches(n: u32) -> bool {
    matches!(n, 1 | 5)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn enum_eq(n: u32) -> bool {
    Shape::Line(n) == Shape::Line(3)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn enum_eq2(n: u32) -> bool {
    let a = if n == 0 { Shape::Dot } else { Shape::Line(n) };
    a != Shape::Dot
}

// calls: 0, 0 | 1, 1 | 0, 1 | 2, 0 | 0, 2
pub fn enum_ord_struct(a: i32, b: i32) -> (bool, bool) {
    let p = Pt { x: a, y: b };
    let q = Pt { x: 1, y: 1 };
    (p < q, p >= q)
}

// calls: 3 | 4 | 5
pub fn enum_ord_enum(n: u8) -> (bool, bool) {
    (Rank::Mid(n) < Rank::High, Rank::Mid(n) > Rank::Mid(4))
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn enum_result(n: u32) -> u32 {
    fn half(x: u32) -> Result<u32, u8> {
        if x % 2 == 0 { Ok(x / 2) } else { Err(x as u8) }
    }
    match half(n) {
        Ok(v) => v * 100,
        Err(e) => e as u32,
    }
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn enum_question_res(n: u32) -> u32 {
    fn g(n: u32) -> Result<u32, u8> {
        let r: Result<u32, u8> = if n > 3 { Err(4) } else { Ok(n) };
        let x = r?;
        Ok(x + 1)
    }
    match g(n) {
        Ok(x) => x,
        Err(e) => e as u32 * 100,
    }
}

// Options.

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn option_all(n: u32) -> (bool, bool, u32) {
    let o = if n > 2 { Some(n) } else { None };
    (o.is_some(), o.is_none(), o.unwrap_or(9))
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn option_unwrap(n: u32) -> u32 {
    let o = if n > 2 { Some(n) } else { None };
    o.unwrap()
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn option_expect(n: u32) -> u32 {
    let o = if n > 2 { Some(n) } else { None };
    o.expect("no")
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn option_map(n: u32) -> Option<u32> {
    let o = if n > 2 { Some(n) } else { None };
    o.map(|x| x * 2)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn option_ok_or(n: u32) -> bool {
    let o = if n > 2 { Some(n) } else { None };
    let r: Result<u32, u8> = o.ok_or(3);
    r.is_ok()
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn option_is_some_and(n: u32) -> bool {
    let o = if n > 2 { Some(n) } else { None };
    o.is_some_and(|x| x == 5)
}

// Results.

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn result_map(n: u32) -> u32 {
    let r: Result<u32, u32> = if n > 2 { Ok(n) } else { Err(n) };
    match r.map(|x| x + 1).map_err(|e| e + 50) {
        Ok(a) => a,
        Err(b) => b,
    }
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn result_unwrap_or(n: u32) -> u32 {
    let r: Result<u32, u32> = if n > 2 { Ok(n) } else { Err(n) };
    r.unwrap_or(8)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn result_unwrap(n: u32) -> u32 {
    let r: Result<u32, u32> = if n > 2 { Ok(n) } else { Err(n) };
    r.unwrap()
}

// Vectors.

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn vec_basic(n: u32) -> (Vec<u32>, usize) {
    let mut v = Vec::new();
    v.push(n);
    v.push(2);
    v.push(3);
    v.insert(1, 9);
    let k = v.len();
    (v, k)
}

// calls: 0 | 1 | 2 | 3
pub fn vec_insert_end(n: usize) -> Vec<u32> {
    let mut v = vec![1, 2];
    v.insert(n, 9);
    v
}

// calls: 0 | 2 | 3 | 5
pub fn vec_resize(n: usize) -> Vec<u32> {
    let mut v = vec![1, 2, 3];
    v.resize(n, 8);
    v
}

// calls: 0 | 2
pub fn vec_from_elem(n: usize) -> Vec<u32> {
    vec![4; n]
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn vec_extend(n: u32) -> Vec<u32> {
    let mut v = vec![1];
    v.extend_from_slice(&[n, 7]);
    v
}

// calls: 0 | 2 | 3
pub fn vec_index(n: usize) -> u32 {
    let v = vec![1, 2, 3];
    v[n]
}

// calls: 0 | 2 | 3
pub fn vec_index_set(n: usize) -> Vec<u32> {
    let mut v = vec![1, 2, 3];
    v[n] = 50;
    v
}

// calls: 0 | 2 | 3
pub fn vec_get2(n: usize) -> u32 {
    let v = [1, 2, 3];
    match v.get(n) {
        Some(x) => *x,
        None => 99,
    }
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn vec_clone(n: u32) -> (Vec<u32>, Vec<u32>) {
    let mut v = vec![n, 1];
    let w = v.clone();
    v[0] = 5;
    (v, w)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn vec_eq(n: u32) -> bool {
    vec![1, n] == vec![1, 3]
}

// Slices.

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 5, 4 | 2, 3
pub fn slice_index_range(a: usize, b: usize) -> Vec<u32> {
    let v = [1, 2, 3, 4];
    let _ = (a, b);
    v[a..b].to_vec()
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 5, 4 | 2, 3
pub fn slice_get_range(a: usize, b: usize) -> bool {
    let v = [1u32, 2, 3, 4];
    let _ = (a, b);
    v[..].get(a..b).is_some()
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 5, 4 | 2, 3
pub fn slice_index_from_(a: usize, b: usize) -> Vec<u32> {
    let v = [1, 2, 3, 4];
    let _ = (a, b);
    v[a..].to_vec()
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 5, 4 | 2, 3
pub fn slice_get_from_(a: usize, b: usize) -> bool {
    let v = [1u32, 2, 3, 4];
    let _ = (a, b);
    v[..].get(a..).is_some()
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 5, 4 | 2, 3
pub fn slice_index_to(a: usize, b: usize) -> Vec<u32> {
    let v = [1, 2, 3, 4];
    let _ = (a, b);
    v[..b].to_vec()
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 5, 4 | 2, 3
pub fn slice_get_to(a: usize, b: usize) -> bool {
    let v = [1u32, 2, 3, 4];
    let _ = (a, b);
    v[..].get(..b).is_some()
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 5, 4 | 2, 3
pub fn slice_index_full(a: usize, b: usize) -> Vec<u32> {
    let v = [1, 2, 3, 4];
    let _ = (a, b);
    v[..].to_vec()
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 5, 4 | 2, 3
pub fn slice_get_full(a: usize, b: usize) -> bool {
    let v = [1u32, 2, 3, 4];
    let _ = (a, b);
    v[..].get(..).is_some()
}

// calls: 0, 4 | 1, 3 | 2, 2 | 3, 1 | 2, 3
pub fn slice_index_mut(a: usize, b: usize) -> [u32; 4] {
    let mut v = [1, 2, 3, 4];
    {
        let s = &mut v[a..b];
        s[0] = 70;
        let k = s.len();
        s[k - 1] += 5;
    }
    v
}

// calls: 0, 2 | 2, 4 | 1, 2 | 1, 4
pub fn slice_copy(a: usize, b: usize) -> [u32; 4] {
    let mut v = [1, 2, 3, 4];
    let w = [7, 8];
    v[a..b].copy_from_slice(&w);
    v
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn slice_fill(n: u32) -> [u32; 4] {
    let mut v = [1, 2, 3, 4];
    v[1..3].fill(n);
    v
}

// calls: 0, 3 | 1, 1 | 2, 4
pub fn slice_swap(a: usize, b: usize) -> [u32; 4] {
    let mut v = [1, 2, 3, 4];
    v.swap(a, b);
    v
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn slice_reverse(n: u32) -> [u32; 4] {
    let mut v = [n, 2, 3, 4];
    v.reverse();
    v
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn slice_contains(n: u32) -> bool {
    [1, 2, 3].contains(&n)
}

// calls: 0 | 1 | 3 | 4
pub fn slice_split_at(n: usize) -> (Vec<u32>, Vec<u32>) {
    let v = [1, 2, 3];
    let (a, b) = v.split_at(n);
    (a.to_vec(), b.to_vec())
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn slice_eq(n: u32) -> bool {
    let v = [1, n];
    v[..] == [1, 3][..]
}

// Arrays.

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn array_repeat(n: u32) -> [u32; 5] {
    [n; 5]
}

// calls: 0, 0 | 1, 2 | 0, 2 | 2, 0 | 1, 3
pub fn array_2d(a: usize, b: usize) -> u32 {
    let v = [[1, 2, 3], [4, 5, 6]];
    v[a][b]
}

// calls: 0, 0 | 1, 0 | 0, 1 | 2, 0
pub fn array_2d_set(a: usize, b: usize) -> [[u32; 2]; 2] {
    let mut v = [[1, 2], [4, 5]];
    v[a][b] = 9;
    v
}

// calls: 1 | 2 | 3
pub fn array_try_into(n: usize) -> u32 {
    let v = [1u32, 2, 3, 4];
    let r: Result<[u32; 2], _> = v[..n].try_into();
    match r {
        Ok(a) => a[0] * 10 + a[1],
        Err(_) => 0,
    }
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn array_len(n: u32) -> usize {
    let v = [n; 7];
    v.len()
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn array_from_fn(n: u32) -> [u32; 3] {
    core::array::from_fn(|i| i as u32 * n)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn array_eq(n: u32) -> (bool, bool) {
    ([n, 1] == [3, 1], [n, 1] != [3, 1])
}

// Traits.

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn trait_both(n: u32) -> u32 {
    both(&Cat, &Bird(n)) + both(&Bird(n), &Cat)
}

// calls: 1, 2 | -7, 9
pub fn trait_ops(a: i32, b: i32) -> (i32, i32) {
    let p = -(Pt { x: a, y: b } + Pt { x: 1, y: 5 });
    (p.x, p.y)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn trait_index(n: u32) -> (u32, u32) {
    let w = Wrap(n, 100);
    (w[0], w[1])
}

// calls: 1, 2 | -7, 9
pub fn trait_from(a: i32, b: i32) -> i32 {
    let r: i32 = Pt { x: a, y: b }.into();
    r
}

// calls: 4
pub fn trait_default(n: i32) -> i32 {
    let p: Pt = Default::default();
    p.x + p.y + n
}

// Functions as values.

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn closure_apply(n: u32) -> u32 {
    let k = 3;
    apply(|x| x * 2 + k, n)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn closure_apply_fn(n: u32) -> u32 {
    apply(helper, n * 8)
}

// calls: 12, 18 | 0, 5 | 7, 0 | 35, 14
pub fn closure_gcd(a: u32, b: u32) -> u32 {
    gcd(a, b)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn closure_even(n: u32) -> bool {
    even(n)
}

// Modules and constants.

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn module_inner(n: u32) -> u32 {
    inner::f(n) * inner::K
}

// calls: 0 | 3 | 4
pub fn const_table(n: usize) -> u32 {
    TABLE[n] + DEEP
}

// Whatever else a program does.

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_list(n: u32) -> u32 {
    let mut l = List::Cons(1, Box::new(List::Cons(n, Box::new(List::Nil))));
    if let Some(x) = l.last_mut() {
        *x += 10;
    }
    l.sum()
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_box(n: u32) -> u32 {
    let mut b = Box::new(n);
    *b += 1;
    let c = b.clone();
    *b += 1;
    *b * 100 + *c
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_shadow(n: u32) -> u32 {
    let x = n;
    let x = x + 1;
    {
        let x = x * 100;
        let _ = x;
    }
    x
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_generic(n: u32) -> (u32, bool) {
    fn id<T: Copy>(x: T) -> T {
        x
    }
    (id(n), id(n > 3))
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_assert(n: u32) -> u32 {
    assert!(n < 5, "too large");
    assert_eq!(n % 1, 0);
    assert_ne!(n, 3);
    n
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_unreachable(n: u32) -> u32 {
    if n > 4 {
        unreachable!()
    }
    if n == 3 {
        panic!("x")
    }
    if n == 2 {
        unreachable!("two")
    }
    n
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_overflow_arg(n: u32) -> u32 {
    let a = [1u32, 2];
    let _ = a[(n - 1) as usize];
    n
}

// calls: 0 | 2 | 3
pub fn misc_bstr(n: usize) -> u8 {
    b"abc"[n]
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_unit(n: u32) -> () {
    let _ = 10 / n;
}

// calls: 9, 0 | 1, 0 | 1, 5
pub fn misc_div_order(a: u32, b: u32) -> u32 {
    let v = [1u32];
    if a > 5 { v[a as usize] } else { 10 / b }
}

// calls: MAX, MAX | 9223372036854775808, 4 | 3, 5
pub fn misc_wide(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) >> 64) as u64
}

// calls: 0 | 127 | 128 | MAX
pub fn misc_sext(a: u8) -> i64 {
    (a as i8) as i64
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_const_generic(n: u32) -> usize {
    fn len<const N: usize>(a: [u32; N]) -> usize {
        let _ = a;
        N
    }
    len([n; 3]) * 10 + len([n; 0])
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_late_init(n: u32) -> u32 {
    let x;
    if n > 2 {
        x = 1;
    } else {
        x = 2;
    }
    x * 10
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_block_value(n: u32) -> u32 {
    let v = {
        let mut t = n;
        t += 1;
        t
    };
    v * v
}

// calls: 0 | 1 | 2
pub fn misc_vec_vec(n: usize) -> Vec<Vec<u32>> {
    let mut v = vec![vec![1], vec![2, 3]];
    v[n].push(9);
    v
}

// calls: 0 | 3 | 4
pub fn misc_usize_sub(n: usize) -> usize {
    let v = [0u8; 3];
    v.len() - n
}

// calls: 0 | 2 | -1
pub fn misc_isize_idx(n: isize) -> u8 {
    let v = [1u8, 2, 3];
    v[n as usize]
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_mut_param(mut n: u32) -> u32 {
    n += 1;
    n * 2
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_ref_eq(n: u32) -> bool {
    let a = &n;
    let b = &3u32;
    a == b
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn misc_ref_cmp(n: u32) -> bool {
    let a = &n;
    let b = &3u32;
    a < b
}

// calls: 0 | 1 | 2 | 3 | 5 | 9 | 101
pub fn misc_never(n: u32) -> u32 {
    let x: u32 = if n > 100 { return 5 } else { n };
    x
}

// Iterators.

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn iter_step0(n: u32) -> u32 {
    let mut s = 0;
    for i in (0..5u32).step_by(n as usize) {
        s = s * 10 + i;
        if s > 50000 {
            break;
        }
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 6
pub fn iter_chunks(n: usize) -> u32 {
    let v = [1, 2, 3, 4, 5];
    let mut s = 0;
    for c in v.chunks_exact(n) {
        s = s * 10 + c[0] + c.len() as u32;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn iter_range_field(n: u32) -> (u32, u32) {
    let r = n..9;
    (r.start, r.end)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn iter_resume(n: u32) -> u32 {
    let mut r = 0..n;
    let mut s = 0;
    while let Some(x) = r.next() {
        s = s * 10 + x;
        if x == 1 {
            break;
        }
    }
    for y in r {
        s = s * 10 + y;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn iter_slice_next(n: u32) -> u32 {
    let v = [n, 7];
    let mut it = v.iter();
    let mut s = 0;
    while let Some(x) = it.next() {
        s = s * 10 + *x;
    }
    if it.next().is_none() { s + 1 } else { s }
}

// calls: 0 | 2 | 4 | 5
pub fn iter_enum_slice(n: usize) -> u32 {
    let v = [5u32, 6, 7, 8];
    let mut s = 0;
    for (i, x) in v[n..].iter().enumerate() {
        s = s * 100 + *x * 10 + i as u32;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn iter_vec_into(n: u32) -> u32 {
    let v = vec![n, 2, 3];
    let mut s = 0;
    for x in v {
        s = s * 10 + x;
    }
    s
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 2, 3 | MAX, 0 | 0, MAX
pub fn slice_mut_range(a: usize, b: usize) -> [u32; 4] {
    let mut v = [1, 2, 3, 4];
    for x in v[a..b].iter_mut() {
        *x = 0;
    }
    v
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 2, 3 | MAX, 0 | 0, MAX
pub fn slice_mut_from(a: usize, b: usize) -> [u32; 4] {
    let mut v = [1, 2, 3, 4];
    let _ = b;
    v[a..].fill(9);
    v
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 2, 3 | MAX, 0 | 0, MAX
pub fn slice_mut_to(a: usize, b: usize) -> [u32; 4] {
    let mut v = [1, 2, 3, 4];
    let _ = a;
    v[..b].reverse();
    v
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 2, 3 | MAX, 0 | 0, MAX
pub fn slice_vec_range(a: usize, b: usize) -> Vec<u32> {
    let v = vec![1, 2, 3, 4];
    v[a..b].to_vec()
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 2, 3 | MAX, 0 | 0, MAX
pub fn slice_vec_mut(a: usize, b: usize) -> Vec<u32> {
    let mut v = vec![1, 2, 3, 4];
    {
        let s = &mut v[a..b];
        s.reverse();
    }
    v.push(5);
    v
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 2, 3 | MAX, 0 | 0, MAX
pub fn slice_get_mut(a: usize, b: usize) -> [u32; 4] {
    let mut v = [1, 2, 3, 4];
    if let Some(s) = v[..].get_mut(a..b) {
        s.fill(6);
    }
    v
}

// calls: 0 | 3 | 4 | MAX
pub fn slice_get_mut1(a: usize) -> [u32; 4] {
    let mut v = [1, 2, 3, 4];
    if let Some(s) = v[..].get_mut(a) {
        *s = 6;
    }
    v
}

// calls: 0, 0 | 0, 4 | 1, 3 | 3, 1 | 4, 4 | 4, 5 | 5, 5 | 2, 3 | MAX, 0 | 0, MAX
pub fn slice_nested(a: usize, b: usize) -> Vec<u32> {
    let v = [1, 2, 3, 4, 5, 6];
    let s = &v[1..5];
    s[a..b].to_vec()
}

// calls: 0 | 1 | 2 | 4 | 5
pub fn slice_split_mut2(n: usize) -> [u32; 4] {
    let mut v = [1, 2, 3, 4];
    {
        let (a, b) = v.split_at_mut(n);
        if a.len() > 0 && b.len() > 0 {
            core::mem::swap(&mut a[0], &mut b[0]);
        }
    }
    v
}

// calls: 0, 4 | 2, 2 | 1, 2 | 4, 0 | 3, 1
pub fn slice_copy_again(a: usize, b: usize) -> [u32; 4] {
    let mut v = [1, 2, 3, 4];
    let w = [7, 8, 9, 10];
    v[a..].copy_from_slice(&w[..b]);
    v
}

// calls: 0, 0 | 1, 2 | 3, 3 | 2, 0
pub fn slice_eq_len(a: usize, b: usize) -> (bool, bool) {
    let v = [1, 1, 1, 1];
    (v[..a] == v[..b], v[..a] != v[..b])
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn slice_array_eq(a: u32, b: u32) -> (bool, bool) {
    let v = [a, 2, b];
    let w = [b, 2, a];
    (v == w, v != w)
}

// calls: 1 | 2 | 3
pub fn slice_try_ref(n: usize) -> u32 {
    let v = [1u32, 2, 3, 4];
    let r: Result<&[u32; 2], _> = (&v[..n]).try_into();
    match r {
        Ok(a) => a[0] * 10 + a[1],
        Err(_) => 0,
    }
}

// calls: 0 | 5
pub fn vec_cap(n: usize) -> (usize, bool) {
    let v: Vec<u32> = Vec::with_capacity(n);
    (v.len(), v.is_empty())
}

// calls: 0 | 1 | 3
pub fn vec_resize_nested(n: usize) -> Vec<Vec<u32>> {
    let mut v = vec![vec![1]];
    v.resize(n, vec![7, 8]);
    v
}

// calls: 0 | 1 | 3
pub fn vec_from_nested(n: usize) -> Vec<Vec<u32>> {
    let mut v = vec![vec![1u32]; n];
    if n > 1 {
        v[1].push(2);
    }
    v
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn vec_boxed(n: u32) -> Vec<u32> {
    let b: Box<[u32]> = Box::new([n, 2]);
    b.into_vec()
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn vec_clone_from(n: u32) -> [u32; 2] {
    let mut a = [1, 2];
    let b = [n, 5];
    a.clone_from(&b);
    a
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn vec_repeat(n: u32) -> [[u32; 2]; 2] {
    let mut v = [[n, 1]; 2];
    v[0][1] = 8;
    v
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn vec_default(n: u32) -> [u32; 3] {
    let mut v: [u32; 3] = Default::default();
    v[1] = n;
    v
}

// Numbers of several types in one function.

// calls: 17, 9 | -17, 9 | -17, -10 | MAX, 1
pub fn number_mixed(a: i32, b: i32) -> i32 {
    a % 7 + b / 3 - (a >> 2) * (b & 5)
}

// calls: 17, 5 | -17, 5 | 17, -5 | -17, -5 | 0, -5
pub fn number_rem_small(a: i32, b: i32) -> (i32, i32) {
    (a % b, a / b)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn number_lits(n: u32) -> (u32, i64) {
    (n + 0xff + 0b101 + 0o17 + 1_000, -0x10 + -1_0i64)
}

// calls: MAX, MAX | 16, 16 | 3, 5
pub fn number_u8_arith(a: u8, b: u8) -> u32 {
    a as u32 * b as u32 + (a.wrapping_mul(b)) as u32
}

// calls: -1 | -129 | 65536 | 40000 | MIN
pub fn number_cast_chain(a: i64) -> u8 {
    (((a as i32) as u16) as i8) as u8
}

// calls: 0 | 1 | MAX
pub fn number_not_mask(a: u8) -> u32 {
    (!a as u32) << 8 | (!(a as u32) & 0xff)
}

// calls: -8, 1 | -1, 31 | 5, 0 | 5, 32 | 1073741824, 1
pub fn number_neg_shift(a: i32, b: i32) -> i32 {
    (a >> b) + (a << 1)
}

// calls: 3, 4 | 10, 1 | 0, 0
pub fn number_prec(a: u32, b: u32) -> u32 {
    a + b * 2 - a / (b + 1) % 3 ^ 5 | 8 & a << 1
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn number_const_expr(n: u32) -> u32 {
    const A: u32 = 3 * 4 + (1 << 5);
    const B: i32 = -7 / 2;
    const C: i32 = -7 % 3;
    n + A + (B + 10) as u32 + (C + 10) as u32
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn number_max_plus(n: u32) -> (bool, bool) {
    (u32::MAX - n > 5, i32::MIN + n as i32 == i32::MIN)
}

// What the library does with functions of the program's own: which ones it calls, how often and in which order.

// differs: how often the library calls a clone of the program's own
// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_vec_repeat(n: u32) -> (u32, u32, u32) {
    let v = vec![CloneAddsOne(n); 3];
    (v[0].0, v[1].0, v[2].0)
}

// differs: how often the library calls a clone of the program's own
// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_vec_repeat1(n: u32) -> u32 {
    let v = vec![CloneAddsOne(n); 1];
    v[0].0
}

// differs: how often the library calls a clone of the program's own
// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_vec_repeat_copy(n: u32) -> (u32, u32) {
    let v = vec![CopyButCloneAddsOne(n); 2];
    (v[0].0, v[1].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_vec_clone(n: u32) -> (u32, u32) {
    let v = vec![CloneAddsOne(n), CloneAddsOne(5)];
    let w = v.clone();
    (w[0].0, w[1].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_vec_clone_copy(n: u32) -> (u32, u32) {
    let v = vec![CopyButCloneAddsOne(n), CopyButCloneAddsOne(5)];
    let w = v.clone();
    (w[0].0, w[1].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_to_vec(n: u32) -> (u32, u32) {
    let v = [CloneAddsOne(n), CloneAddsOne(5)];
    let w = v.to_vec();
    (w[0].0, w[1].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_to_vec_copy(n: u32) -> (u32, u32) {
    let v = [CopyButCloneAddsOne(n), CopyButCloneAddsOne(5)];
    let w = v.to_vec();
    (w[0].0, w[1].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_arr_clone(n: u32) -> (u32, u32) {
    let v = [CloneAddsOne(n), CloneAddsOne(5)];
    let w = v.clone();
    (w[0].0, w[1].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_arr_clone_copy(n: u32) -> (u32, u32) {
    let v = [CopyButCloneAddsOne(n), CopyButCloneAddsOne(5)];
    let w = v.clone();
    (w[0].0, w[1].0)
}

// differs: how often the library calls a clone of the program's own
// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_arr_clone_from(n: u32) -> (u32, u32) {
    let mut a = [CloneAddsOne(1), CloneAddsOne(2)];
    let b = [CloneAddsOne(n), CloneAddsOne(5)];
    a.clone_from(&b);
    (a[0].0, a[1].0)
}

// differs: how often the library calls a clone of the program's own
// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_resize(n: u32) -> (u32, u32, u32) {
    let mut v = vec![CloneAddsOne(1)];
    v.resize(3, CloneAddsOne(n));
    (v[0].0, v[1].0, v[2].0)
}

// differs: how often the library calls a clone of the program's own
// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_resize_copy(n: u32) -> (u32, u32, u32) {
    let mut v = vec![CopyButCloneAddsOne(1)];
    v.resize(3, CopyButCloneAddsOne(n));
    (v[0].0, v[1].0, v[2].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_extend(n: u32) -> (u32, u32) {
    let mut v = vec![CloneAddsOne(1)];
    v.extend_from_slice(&[CloneAddsOne(n)]);
    (v[0].0, v[1].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_extend_copy(n: u32) -> (u32, u32) {
    let mut v = vec![CopyButCloneAddsOne(1)];
    v.extend_from_slice(&[CopyButCloneAddsOne(n)]);
    (v[0].0, v[1].0)
}

// differs: how often the library calls a clone of the program's own
// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_fill(n: u32) -> (u32, u32, u32) {
    let mut v = [CloneAddsOne(1), CloneAddsOne(2), CloneAddsOne(3)];
    v.fill(CloneAddsOne(n));
    (v[0].0, v[1].0, v[2].0)
}

// differs: how often the library calls a clone of the program's own
// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_fill_copy(n: u32) -> (u32, u32, u32) {
    let mut v = [CopyButCloneAddsOne(1), CopyButCloneAddsOne(2), CopyButCloneAddsOne(3)];
    v.fill(CopyButCloneAddsOne(n));
    (v[0].0, v[1].0, v[2].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_copy_slice(n: u32) -> (u32, u32) {
    let mut v = [CopyButCloneAddsOne(1), CopyButCloneAddsOne(2)];
    v.copy_from_slice(&[CopyButCloneAddsOne(n), CopyButCloneAddsOne(7)]);
    (v[0].0, v[1].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_repeat_expr(n: u32) -> (u32, u32) {
    let v = [CopyButCloneAddsOne(n); 2];
    (v[0].0, v[1].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_box_clone(n: u32) -> u32 {
    let b = Box::new(CloneAddsOne(n));
    b.clone().0
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_tuple_clone(n: u32) -> (u32, u32) {
    let b = (CloneAddsOne(n), CopyButCloneAddsOne(3));
    let c = b.clone();
    (c.0.0, c.1.0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_ref_clone(n: u32) -> u32 {
    let a = CloneAddsOne(n);
    let r = &a;
    let q = &r;
    let c: CloneAddsOne = (*q).clone();
    c.0
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_copy_plain(n: u32) -> (u32, u32) {
    let a = CopyButCloneAddsOne(n);
    let b = a;
    (a.0, b.0)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_max_by_first(a: u32, b: u32) -> u32 {
    EqByFirst(a, 10).max(EqByFirst(b, 20)).1
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_cmpmax_by_first(a: u32, b: u32) -> u32 {
    core::cmp::max(EqByFirst(a, 10), EqByFirst(b, 20)).1
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_min_by_first(a: u32, b: u32) -> u32 {
    EqByFirst(a, 10).min(EqByFirst(b, 20)).1
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_cmpmin_by_first(a: u32, b: u32) -> u32 {
    core::cmp::min(EqByFirst(a, 10), EqByFirst(b, 20)).1
}

// calls: 1 | 2 | 3 | 5 | 9
pub fn own_clamp_by_first(a: u32) -> u32 {
    EqByFirst(a, 10).clamp(EqByFirst(2, 20), EqByFirst(5, 50)).1
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_lt_by_first(a: u32, b: u32) -> bool {
    EqByFirst(a, 1) < EqByFirst(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_lt_by_first(a: u32, b: u32) -> bool {
    let x = EqByFirst(a, 1);
    let y = EqByFirst(b, 2);
    &x < &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_le_by_first(a: u32, b: u32) -> bool {
    EqByFirst(a, 1) <= EqByFirst(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_le_by_first(a: u32, b: u32) -> bool {
    let x = EqByFirst(a, 1);
    let y = EqByFirst(b, 2);
    &x <= &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_gt_by_first(a: u32, b: u32) -> bool {
    EqByFirst(a, 1) > EqByFirst(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_gt_by_first(a: u32, b: u32) -> bool {
    let x = EqByFirst(a, 1);
    let y = EqByFirst(b, 2);
    &x > &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ge_by_first(a: u32, b: u32) -> bool {
    EqByFirst(a, 1) >= EqByFirst(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_ge_by_first(a: u32, b: u32) -> bool {
    let x = EqByFirst(a, 1);
    let y = EqByFirst(b, 2);
    &x >= &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_eq_by_first(a: u32, b: u32) -> bool {
    EqByFirst(a, 1) == EqByFirst(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_eq_by_first(a: u32, b: u32) -> bool {
    let x = EqByFirst(a, 1);
    let y = EqByFirst(b, 2);
    &x == &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ne_by_first(a: u32, b: u32) -> bool {
    EqByFirst(a, 1) != EqByFirst(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_ne_by_first(a: u32, b: u32) -> bool {
    let x = EqByFirst(a, 1);
    let y = EqByFirst(b, 2);
    &x != &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_box_eq_by_first(a: u32, b: u32) -> bool {
    Box::new(EqByFirst(a, 1)) == Box::new(EqByFirst(b, 2))
}

// calls: 1, 1 | 1, 2 | 2, 7
pub fn own_contains_by_first(a: u32, b: u32) -> bool {
    [EqByFirst(a, 1), EqByFirst(7, 1)].contains(&EqByFirst(b, 2))
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_max_contrary(a: u32, b: u32) -> u32 {
    Contrary(a, 10).max(Contrary(b, 20)).1
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_cmpmax_contrary(a: u32, b: u32) -> u32 {
    core::cmp::max(Contrary(a, 10), Contrary(b, 20)).1
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_min_contrary(a: u32, b: u32) -> u32 {
    Contrary(a, 10).min(Contrary(b, 20)).1
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_cmpmin_contrary(a: u32, b: u32) -> u32 {
    core::cmp::min(Contrary(a, 10), Contrary(b, 20)).1
}

// calls: 1 | 2 | 3 | 5 | 9
pub fn own_clamp_contrary(a: u32) -> u32 {
    Contrary(a, 10).clamp(Contrary(2, 20), Contrary(5, 50)).1
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_lt_contrary(a: u32, b: u32) -> bool {
    Contrary(a, 1) < Contrary(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_lt_contrary(a: u32, b: u32) -> bool {
    let x = Contrary(a, 1);
    let y = Contrary(b, 2);
    &x < &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_le_contrary(a: u32, b: u32) -> bool {
    Contrary(a, 1) <= Contrary(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_le_contrary(a: u32, b: u32) -> bool {
    let x = Contrary(a, 1);
    let y = Contrary(b, 2);
    &x <= &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_gt_contrary(a: u32, b: u32) -> bool {
    Contrary(a, 1) > Contrary(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_gt_contrary(a: u32, b: u32) -> bool {
    let x = Contrary(a, 1);
    let y = Contrary(b, 2);
    &x > &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ge_contrary(a: u32, b: u32) -> bool {
    Contrary(a, 1) >= Contrary(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_ge_contrary(a: u32, b: u32) -> bool {
    let x = Contrary(a, 1);
    let y = Contrary(b, 2);
    &x >= &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_eq_contrary(a: u32, b: u32) -> bool {
    Contrary(a, 1) == Contrary(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_eq_contrary(a: u32, b: u32) -> bool {
    let x = Contrary(a, 1);
    let y = Contrary(b, 2);
    &x == &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ne_contrary(a: u32, b: u32) -> bool {
    Contrary(a, 1) != Contrary(b, 2)
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_ref_ne_contrary(a: u32, b: u32) -> bool {
    let x = Contrary(a, 1);
    let y = Contrary(b, 2);
    &x != &y
}

// calls: 1, 1 | 1, 2 | 2, 1
pub fn own_box_eq_contrary(a: u32, b: u32) -> bool {
    Box::new(Contrary(a, 1)) == Box::new(Contrary(b, 2))
}

// calls: 1, 1 | 1, 2 | 2, 7
pub fn own_contains_contrary(a: u32, b: u32) -> bool {
    [Contrary(a, 1), Contrary(7, 1)].contains(&Contrary(b, 2))
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_default_arr(n: u32) -> (u32, u32) {
    let a: [DefaultIs42; 2] = Default::default();
    (a[0].0 + n, a[1].0)
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_count(n: u32) -> u32 {
    let mut s = 0;
    for x in CountsToNine(n) {
        s = (s * 10 + x) % 100000;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_count_step(n: u32) -> u32 {
    let mut s = 0;
    for x in CountsToNine(n).step_by(3) {
        s = s * 10 + x;
    }
    s
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn own_count_enum(n: u32) -> u32 {
    let mut s = 0;
    for (i, x) in CountsToNine(n).enumerate() {
        s = (s * 10 + x * i as u32) % 100000;
    }
    s
}

// calls: 0 | 1 | 2
pub fn enum_code(n: u32) -> (u8, i32) {
    let k = if n == 0 {
        Kind::A
    } else if n == 1 {
        Kind::B
    } else {
        Kind::C
    };
    (k as u8, k as i32)
}

// calls: 0 | 1 | 2 | 3 | 4
pub fn slice_part_changed(n: usize) -> Vec<u32> {
    fn change(s: &mut [u32], n: usize) {
        s[n..].fill(9);
        s[..1].copy_from_slice(&[7]);
    }
    let mut v = [1, 2, 3];
    change(&mut v, n);
    v.to_vec()
}

// calls: 0 | 5
pub fn unit_or_panic(n: u32) {
    assert!(n < 3);
}

// differs: which side of == the program's own eq gets
// calls: 1, 2 | 2, 1 | 1, 1
pub fn own_contains_smaller(a: u32, b: u32) -> bool {
    [Smaller(a)].contains(&Smaller(b))
}

// calls: 1, 2 | 2, 1 | 1, 1
pub fn own_slice_eq_smaller(a: u32, b: u32) -> (bool, bool) {
    let (x, y) = ([Smaller(a)], [Smaller(b)]);
    (x[..] == y[..], x != y)
}

// calls: 1, 2 | 2, 1 | 1, 1
pub fn own_vec_eq_smaller(a: u32, b: u32) -> (bool, bool) {
    let (x, y) = (vec![Smaller(a)], vec![Smaller(b)]);
    (x == y, x != y)
}

// calls: 1, 1 | 1, 2
pub fn own_slice_eq_same_twice(a: u32, b: u32) -> bool {
    [SameTwice(a)][..] == [SameTwice(b)][..]
}

// calls: 1, 1 | 1, 2
pub fn own_arr_eq_same_twice(a: u32, b: u32) -> (bool, bool) {
    let (x, y) = ([SameTwice(a)], [SameTwice(b)]);
    (x == y, x != y)
}

// differs: which of eq and ne of the program it calls
// calls: 1, 1 | 1, 2
pub fn own_vec_eq_same_twice(a: u32, b: u32) -> bool {
    vec![SameTwice(a)] == vec![SameTwice(b)]
}

// calls: 1, 1 | 1, 2
pub fn own_vec_ne_same_twice(a: u32, b: u32) -> bool {
    vec![SameTwice(a)] != vec![SameTwice(b)]
}

// differs: how far step_by goes ahead with an iterator of the program
// calls: 0 | 1 | 2 | 3
pub fn own_step_by_three(n: u32) -> u32 {
    ThreeAtMost(n).step_by(4).next().unwrap()
}

// calls: 0 | 1 | 2 | 3
pub fn own_take_three(n: u32) -> u32 {
    let mut s = 0;
    for x in ThreeAtMost(n).take(2) {
        s = s * 10 + x;
    }
    s
}

// What a generic function gets, and could change.

fn give<T>(_x: T) -> (u32, u32) {
    (0, 1)
}

// differs: what is changed through a type parameter
// calls: 0 | 1 | 9 | MAX
pub fn borrow_for_a_type(n: u32) -> u32 {
    let mut s = n;
    let _ = give(&mut s);
    s
}

// The order in which several changed things come back.

trait Change {
    type To;
    fn change(&self, a: &mut u32, b: &mut Self::To);
}
struct Word<'k>(&'k u32);
impl<'k> Change for Word<'k> {
    type To = &'k u32;
    fn change(&self, a: &mut u32, b: &mut &'k u32) {
        *a = 1000;
        *b = self.0;
    }
}
fn change<T: Change>(t: T, a: &mut u32, b: &mut T::To) {
    t.change(a, b)
}

// differs: which changed thing is which, for a trait and its impl
// calls: 0 | 1 | 9 | MAX
pub fn order_of_an_impl(n: u32) -> u32 {
    let (mut a, mut b) = (0, &0);
    change(Word(&n), &mut a, &mut b);
    a
}

fn put<'k, T: Copy>(from: &'k u32, a: &mut u32, b: &mut T, to: T)
where
    'k: 'k,
{
    *a = *from;
    *b = to;
}
fn put_with_lifetimes<'k>(from: &'k u32, a: &mut u32, b: &mut &'k u32, to: &'k u32) {
    put::<'k, &'k u32>(from, a, b, to)
}
fn put_without<'k>(from: &'k u32, a: &mut u32, b: &mut &'k u32, to: &'k u32) {
    put(from, a, b, to)
}

// differs: which changed thing is which, in a call with its lifetimes
// calls: 0 | 1 | 9 | MAX
pub fn order_of_a_call(n: u32) -> u32 {
    let (mut a, mut b) = (0, &0);
    put_with_lifetimes(&n, &mut a, &mut b, &1000);
    a
}

// calls: 0 | 1 | 9 | MAX
pub fn order_of_a_plain_call(n: u32) -> u32 {
    let (mut a, mut b) = (0, &0);
    put_without(&n, &mut a, &mut b, &1000);
    a ^ *b
}

// What depends on the computer or on the way a program is built.

// differs: Aeneas forgets that a Vec has a largest size
// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn build_capacity(n: u32) -> usize {
    let v: Vec<u64> = Vec::with_capacity(usize::MAX);
    v.len() + n as usize
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn build_line(n: u32) -> u32 {
    n + line!()
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn build_usize_bits(n: u32) -> u32 {
    n + usize::BITS
}

// calls: 0 | 1 | 2 | 3 | 5 | 9
pub fn build_arr_bits(n: u32) -> usize {
    [0u8; usize::BITS as usize].len() + n as usize
}

// More of the library, a function each.

// calls: 0 | 1 | 2 | 3
pub fn slice_is_empty(n: usize) -> bool {
    let v = [1u32, 2];
    v[n..].is_empty()
}
// calls: 0 | 5
pub fn clone_shared(n: u32) -> u32 {
    fn twice<T: Clone>(x: &T) -> (T, T) {
        (x.clone(), x.clone())
    }
    let (a, b) = twice(&&n);
    *a * 10 + *b
}
// calls: 1 | 2
pub fn clone_tuples(n: u32) -> (u32, u32) {
    let v = vec![n, 2];
    let a = (v.clone(),).clone();
    let b = (v.clone(), 1u32, v.clone()).clone();
    let c = (v.clone(), 1u32, 2u32, v.clone()).clone();
    let d = (v.clone(), 1u32, 2u32, 3u32, v.clone()).clone();
    let e = (v.clone(), 1u32, 2u32, 3u32, 4u32, v).clone();
    (a.0[0] + b.2[0] + c.3[0], d.4[1] + e.5[1] + e.4)
}
// calls: true, false | true, true | false, false
pub fn same_bool(a: bool, b: bool) -> (bool, bool) {
    fn same<T: PartialEq>(a: &T, b: &T) -> (bool, bool) {
        (a == b, a != b)
    }
    same(&a, &b)
}
// calls: true, false | true, true | false, false
pub fn assert_eq_bool(a: bool, b: bool) -> bool {
    assert_eq!(a, b);
    a
}
// calls: 0 | 3
pub fn same_unit(n: u32) -> (u32, bool) {
    fn same<T: PartialEq>(a: &T, b: &T) -> bool {
        a == b
    }
    (n, same(&(), &()))
}
// calls: 1, 2 | 2, 1 | 1, 1
pub fn compare_shared(a: u32, b: u32) -> (bool, bool, bool, bool) {
    fn less<T: PartialOrd>(a: T, b: T) -> (bool, bool, bool, bool) {
        (a < b, a <= b, a > b, a >= b)
    }
    less(&a, &b)
}
// calls: 1, 2 | 2, 1 | 1, 1
pub fn same_shared(a: u32, b: u32) -> (bool, bool) {
    fn same<T: PartialEq>(a: T, b: T) -> (bool, bool) {
        (a == b, a != b)
    }
    same(&a, &b)
}
// calls: 0 | 7
pub fn from_same(n: u32) -> u32 {
    u32::from(n)
}
// calls: 0 | 7
pub fn into_same(n: u32) -> u32 {
    let x: u32 = n.into();
    x
}
// calls: 0 | 7 | 4294967295 | 4294967296 | MAX
pub fn try_from_usize(n: usize) -> u32 {
    match u32::try_from(n) {
        Ok(x) => x,
        Err(_) => 77,
    }
}
// calls: 0 | 7 | 4294967295 | 4294967296 | MAX
pub fn try_into_u32(n: usize) -> u32 {
    let r: Result<u32, _> = n.try_into();
    match r {
        Ok(x) => x,
        Err(_) => 77,
    }
}
// calls: 3
pub fn default_bool(n: u32) -> (bool, u32) {
    let b: bool = Default::default();
    (b, n)
}
// calls: 3
pub fn default_struct(n: i32) -> (i32, i32) {
    let p: Pt = Default::default();
    (p.x + n, p.y)
}
// calls: 1 | 3
pub fn vec_from_array(n: u32) -> Vec<u32> {
    Vec::from([n, 1, 2])
}
// calls: 1 | 3
pub fn vec_into_box(n: u32) -> u32 {
    let b: Box<[u32]> = vec![n, 4].into();
    b[0] * 10 + b[1]
}
// calls: 1 | 3
pub fn vec_ne(n: u32) -> bool {
    vec![1, n] != vec![1, 3]
}
// calls: 1 | 3
pub fn slice_ne(n: u32) -> bool {
    let v = [1, n];
    v[..] != [1, 3][..]
}
// calls: 1, 2 | 2, 2 | 3, 1 | 4, 4
pub fn slice_eq_lengths(a: usize, b: usize) -> bool {
    let v = [5u32, 5, 5, 5];
    v[..a] == v[..b]
}
// calls: 0 | 1 | 4
pub fn iter_collect(n: u32) -> Vec<u32> {
    (0..n).collect()
}
// calls: 0 | 1 | 4
pub fn iter_into_iter(n: u32) -> u32 {
    let mut s = 0;
    for i in (0..n).into_iter() {
        s = s * 10 + i;
    }
    s
}
// calls: 1 | 4
pub fn iter_shared_array(n: u32) -> u32 {
    let v = [n, 2, 3];
    let mut s = 0;
    for x in &v {
        s = s * 10 + *x;
    }
    s
}
// calls: 1 | 4
pub fn iter_mut_array(n: u32) -> [u32; 3] {
    let mut v = [n, 2, 3];
    for x in &mut v {
        *x += 1;
    }
    v
}
// calls: 0 | 1 | 3 | 4
pub fn iter_shared_slice(n: usize) -> u32 {
    fn sum(v: &[u32]) -> u32 {
        let mut s = 0;
        for x in v {
            s = s * 10 + *x;
        }
        s
    }
    sum(&[4, 5, 6][..n])
}
// calls: 1 | 2 | 3 | 5 | 6
pub fn iter_chunks_remainder(n: usize) -> usize {
    let v = [1u32, 2, 3, 4, 5];
    let c = v.chunks_exact(n);
    c.remainder().len()
}
// calls: 1 | 4
pub fn array_as_ref(n: u32) -> usize {
    let v = [n, 2, 3];
    let s: &[u32] = v.as_ref();
    s.len()
}
// calls: 1 | 4
pub fn array_as_mut(n: u32) -> [u32; 3] {
    let mut v = [n, 2, 3];
    {
        let s: &mut [u32] = v.as_mut();
        s[0] += 1;
    }
    v
}
// calls: 1 | 4
pub fn array_as_slice(n: u32) -> usize {
    let v = [n, 2, 3];
    v.as_slice().len()
}
// calls: 1 | 4
pub fn array_as_mut_slice(n: u32) -> [u32; 3] {
    let mut v = [n, 2, 3];
    v.as_mut_slice()[1] = n;
    v
}
// calls: 2 | 3
pub fn array_try_from_shared(n: usize) -> u32 {
    let v = [1u32, 2, 3];
    let r: Result<&[u32; 2], _> = <&[u32; 2]>::try_from(&v[..n]);
    match r {
        Ok(a) => a[1],
        Err(_) => 50,
    }
}
// calls: 2 | 3
pub fn array_try_from_mut(n: usize) -> [u32; 3] {
    let mut v = [1u32, 2, 3];
    {
        let r: Result<&mut [u32; 2], _> = <&mut [u32; 2]>::try_from(&mut v[..n]);
        if let Ok(a) = r {
            a[1] = 9;
        }
    }
    v
}
// calls: 1
pub fn array_empty(n: u32) -> (usize, u32) {
    let v: [u32; 0] = Default::default();
    (v.len(), n)
}
// calls: 1 | 4
pub fn vec_as_argument(n: u32) -> (u32, Vec<u32>) {
    fn first(v: &[u32]) -> u32 {
        v[0]
    }
    fn double(v: &mut [u32]) {
        v[0] *= 2;
    }
    let mut v = vec![n, 1];
    let a = first(&v);
    double(&mut v);
    (a, v)
}
// calls: 1 | 4
pub fn box_mut(n: u32) -> u32 {
    fn up(x: &mut u32) {
        *x += 1;
    }
    let mut b = Box::new(n);
    up(&mut b);
    *b
}
// calls: 1 | 4
pub fn panic_plain(n: u32) -> u32 {
    if n > 2 {
        panic!()
    }
    n
}
// calls: 1 | 4
pub fn panic_text(n: u32) -> u32 {
    if n > 2 {
        panic!("too large")
    }
    n
}
// calls: 1 | 4
pub fn panic_number(n: u32) -> u32 {
    if n > 2 {
        panic!("too large: {}", n)
    }
    n
}
// calls: 1 | 4
pub fn panic_unreachable(n: u32) -> u32 {
    if n > 2 {
        unreachable!()
    }
    n
}
// calls: 1 | 4
pub fn panic_unreachable_text(n: u32) -> u32 {
    if n > 2 {
        unreachable!("no {}", n)
    }
    n
}
// calls: 1 | 4
pub fn assert_plain(n: u32) -> u32 {
    assert!(n < 3);
    n
}
// calls: 1 | 4
pub fn assert_text(n: u32) -> u32 {
    assert!(n < 3, "{} is too large", n);
    n
}
// calls: 1 | 4
pub fn assert_eq_text(n: u32) -> u32 {
    assert_eq!(n, 1, "not one");
    n
}
// calls: 1 | 4
pub fn assert_eq_array(n: u32) -> u32 {
    assert_eq!([n, 2], [1, 2]);
    n
}
// calls: 1 | 4
pub fn assert_eq_vec(n: u32) -> u32 {
    assert_eq!(vec![n, 2], vec![1, 2]);
    n
}
// calls: 1 | 4
pub fn assert_eq_own(n: u32) -> u32 {
    #[derive(PartialEq, Debug)]
    struct P {
        a: u32,
        b: bool,
    }
    assert_eq!(P { a: n, b: true }, P { a: 1, b: true });
    n
}
// calls: 1 | 4
pub fn assert_eq_shared(n: u32) -> u32 {
    let (a, b) = (&n, &1);
    assert_eq!(a, b);
    n
}
