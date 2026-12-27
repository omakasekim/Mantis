//! A program with most of what a program can name. +/- everything.
#![allow(dead_code, non_camel_case_types, non_upper_case_globals)]

pub mod shapes {
    /// Something with an area. "Quotes" and \ are fine here.
    pub trait Shape {
        const SIDES: u32;
        type Unit;
        fn area(&self) -> u32;
        fn unit(&self) -> Self::Unit;
        fn sides(&self) -> u32 {
            Self::SIDES
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Square {
        pub side: u32,
    }

    impl Shape for Square {
        const SIDES: u32 = 4;
        type Unit = u8;
        fn area(&self) -> u32 {
            self.side * self.side
        }
        fn unit(&self) -> u8 {
            b'\n'
        }
    }

    pub fn total<S: Shape, const N: usize>(all: &[S; N]) -> u32 {
        let mut sum = 0;
        let mut i = 0;
        while i < N {
            sum += all[i].area();
            i += 1;
        }
        sum
    }
}

pub enum Error {
    TooLarge(u32),
    Empty,
    end,
}

pub struct List<T> {
    pub head: Option<Box<(T, List<T>)>>,
}

impl<T: Copy> List<T> {
    pub fn len(&self) -> u32 {
        match &self.head {
            None => 0,
            Some(b) => 1 + b.1.len(),
        }
    }
    pub fn first(&self) -> Result<T, Error> {
        match &self.head {
            None => Err(Error::Empty),
            Some(b) => Ok(b.0),
        }
    }
}

pub fn max(id: u32, y: u32) -> u32 {
    if id > y { id } else { y }
}

pub fn id<T>(x: T) -> T {
    x
}

pub mod Nat {
    pub const succ: u32 = 1;
    pub fn add(x: u32) -> u32 {
        x.wrapping_add(succ)
    }
}

pub fn apply<F: Fn(u32) -> u32>(f: F, x: u32) -> u32 {
    f(x)
}

pub fn text() -> &'static str {
    "plain text, (with) brackets [and] {more} -- /- -/"
}

pub fn from(end: u32, section: &'static [u8]) -> bool {
    let has = end;
    let instance = section.len();
    has == 3 || instance == 4
}

pub fn letter() -> char {
    '"'
}

pub fn one(x: u32) -> u32 {
    let k = 1;
    let s = shapes::Square { side: 2 };
    let _t = shapes::total(&[s, s]);
    let _u = shapes::Shape::unit(&s);
    let _l = List { head: None::<Box<(u8, List<u8>)>> }.len();
    let _m = max(x, 7);
    let _n = Nat::add(id(x));
    assert!(k == 1, "this cannot be");
    apply(|a| a & 0, x) + k
}
