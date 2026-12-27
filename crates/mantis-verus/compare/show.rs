// The beginning of the program that compare.py writes and runs. It prints each result the way Verus reads it.

use std::cmp::Ordering;
use std::hint::black_box;

trait Show {
    fn show(&self) -> String;
}

macro_rules! numbers {
    ($($t:ident)*) => { $(impl Show for $t {
        fn show(&self) -> String {
            format!("({self}{})", stringify!($t))
        }
    })* };
}

numbers!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);

impl Show for bool {
    fn show(&self) -> String {
        self.to_string()
    }
}

impl Show for char {
    fn show(&self) -> String {
        format!("'\\u{{{:x}}}'", *self as u32)
    }
}

impl Show for Ordering {
    fn show(&self) -> String {
        format!("core::cmp::Ordering::{self:?}")
    }
}

impl<T: Show> Show for Option<T> {
    fn show(&self) -> String {
        self.as_ref().map_or("None".into(), |x| format!("Some({})", x.show()))
    }
}

impl<T: Show, E: Show> Show for Result<T, E> {
    fn show(&self) -> String {
        match self {
            Ok(x) => format!("Ok({})", x.show()),
            Err(x) => format!("Err({})", x.show()),
        }
    }
}

impl<T: Show> Show for [T] {
    fn show(&self) -> String {
        format!("seq![{}]", self.iter().map(Show::show).collect::<Vec<_>>().join(", "))
    }
}

impl<T: Show + ?Sized> Show for &T {
    fn show(&self) -> String {
        (**self).show()
    }
}

fn call(what: impl FnOnce() -> Vec<String> + std::panic::UnwindSafe) {
    println!("{}", std::panic::catch_unwind(what).map_or("PANIC".into(), |all| all.join("\t")))
}
