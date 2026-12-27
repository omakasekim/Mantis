// Writes a value the way show.lean writes the same value in Lean.

trait Show {
    fn show(&self) -> String;
}

macro_rules! plain {
    ($($t:ty)*) => { $(impl Show for $t { fn show(&self) -> String { self.to_string() } })* };
}
plain!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize bool);

impl Show for char {
    fn show(&self) -> String {
        format!("U+{}", *self as u32)
    }
}

impl Show for () {
    fn show(&self) -> String {
        "()".into()
    }
}

impl<T: Show> Show for Option<T> {
    fn show(&self) -> String {
        self.as_ref().map_or("none".into(), |x| format!("some {}", x.show()))
    }
}

// Lean reads (a, b, c) as (a, (b, c)).
impl<A: Show, B: Show> Show for (A, B) {
    fn show(&self) -> String {
        format!("({},{})", self.0.show(), self.1.show())
    }
}

impl<A: Show, B: Show, C: Show> Show for (A, B, C) {
    fn show(&self) -> String {
        format!("({},({},{}))", self.0.show(), self.1.show(), self.2.show())
    }
}

impl<A: Show, B: Show, C: Show, D: Show> Show for (A, B, C, D) {
    fn show(&self) -> String {
        format!("({},({},({},{})))", self.0.show(), self.1.show(), self.2.show(), self.3.show())
    }
}

impl<T: Show> Show for [T] {
    fn show(&self) -> String {
        format!("[{}]", self.iter().map(Show::show).collect::<Vec<_>>().join(","))
    }
}

impl<T: Show, const N: usize> Show for [T; N] {
    fn show(&self) -> String {
        self[..].show()
    }
}

impl<T: Show> Show for Vec<T> {
    fn show(&self) -> String {
        self[..].show()
    }
}

fn call<T: Show>(name: &str, f: impl FnOnce() -> T + std::panic::UnwindSafe) {
    println!("{name} = {}", std::panic::catch_unwind(f).map_or("panic".into(), |x| x.show()));
}
