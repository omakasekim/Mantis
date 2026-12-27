A specification for the backend `aeneas` is a file `Spec.lean`, as for the backend `lean`. `structure Spec.Required`
first has a field for each function that `program.rs` has to define, with its type after the translation by Aeneas, and
then the claims about them.

```lean
import Aeneas
open Aeneas Aeneas.Std

namespace Spec

structure Required where
  /-- The sum modulo `m`, also where it does not fit into 64 bits. -/
  add : U64 → U64 → U64 → Result U64
  add_ok : ∀ a b m : U64, a.val < m.val → b.val < m.val →
    add a b m ⦃ r => r.val = (a.val + b.val) % m.val ⦄

end Spec
```

- The types: `U8` to `U128`, `I8` to `I128`, `Usize`, `Isize`, `Bool`, `Slice T` for `&[T]`, `Array T 32#usize` for
  `[T; 32]`, `alloc.vec.Vec T` for `Vec<T>`, `Option T`, and tuples with `×`. The result stands in `Result`, always.
- A `&mut T` argument becomes an argument and one more value in the result. So `fn f(x: &mut u64)` and
  `fn f(x: u64) -> u64` have the same type in Lean. If only one of them is right, say so in the notes; the result shows
  how each function begins in Rust.
- A program can use only a part of Rust's library: numbers, slices, arrays, `Vec`, `Option` and `Result`, but no `String`
  and no `HashMap`.
- `f x ⦃ r => P r ⦄` claims that `f x` ends without panic and overflow and that `P` holds of its result. Without that
  form, `f x = .ok r → P r` says nothing about a function that always panics.
- `x.val` is the number that a machine number stands for, a `Nat` or an `Int`. Write what is right about these numbers.
- Types that the program defines itself cannot be named in the specification. Keep them inside, and let the functions
  that are asked for take and return the types above.
- A function can have any name but those that the translation itself uses, such as `ok`, `fail`, `massert` and `lift`.
