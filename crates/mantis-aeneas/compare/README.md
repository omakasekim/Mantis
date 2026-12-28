# Rust's library, and what Aeneas says about it

Aeneas translates a program to Lean, but not the library of Rust that the program uses. For that it has models, written by hand in
Lean. A proof about a program is worth as much as the models that the program uses, and Lean cannot say whether they are right.

`compare.py` finds out. It makes the same calls twice, with the compiled program and with its translation, and compares what comes
out: a value or a panic.

    python3 compare.py            # about a minute; also `cargo test -p mantis-aeneas --test compare`
    python3 compare.py --only rem # the functions with "rem" in their names
    python3 compare.py --write    # writes compared.txt

[compared.txt](compared.txt) has everything of Aeneas's library that agreed with Rust in every call. **Mantis lets a program use
this and nothing else.** The list belongs to one release of Aeneas, named in its first line.

## What it found

1,463 functions with 13,505 calls, with numbers at the edges of all twelve integer types. In the tested release these differ:

| Rust | Aeneas | Mantis |
|---|---|---|
| `i32::MIN % -1` panics, `checked_rem` gives `None` | 0 | refuses the remainder of signed numbers, but not by a literal or a constant: `x % 10` |
| `(-3..3).rev()` begins with 2 | stops with a panic, as if a signed number could not go below 0 | refuses signed ranges that go backwards |
| `vec![x; 3]`, `resize`, `fill` move the last `x` and clone the others | clones all | refuses a `Clone` that is not derived |
| `Vec::with_capacity(usize::MAX)` panics | succeeds | says in each result that nothing is claimed about memory |
| `s.contains(&x)` asks `y == x` for each `y` in `s` | asks `x == y` | refuses it with an `impl PartialEq` of the program, and in a generic function |
| `==` of two `Vec` asks `!=` of what is in them | asks `==` | refuses a function `ne` of the program |
| `step_by(3)` passes over two values when it is asked for the next one | does that one call earlier | refuses it with an `impl Iterator` of the program, and in a generic function |
| after `give(&mut s)`, `s` is what it was, with `fn give<T>(_x: T) -> (u32, u32)` | `s` is the second number of the pair | refuses everything in the place of a type parameter through which something else can be changed |
| a method of a trait changes two things, and each of them gets its value | can give one the value of the other | refuses an `impl` from which the changed things come in another order than from the trait |
| so does a function that is called as `f::<'a, &'a u32>(..)` | can give one the value of the other | refuses such a lifetime if the function changes more than one thing |

All are marked with `differs` and tested to differ, so that a release that corrects one is noticed. The last three are about the
translation of calls and not about the library.

## A new function

For numbers, add a line to `integers.py`: the function is then made for each integer type. `few.rs` is for types whose traits are
used little, so that Aeneas's library fills in the rest of an `impl`. Everything else goes into `programs.rs`, with the arguments of
its calls in a comment above it (`MIN`, `MAX-1` and the like stand for the edges of the type):

```rust
// calls: 0 | 1 | MAX
pub fn half(n: u32) -> u32 {
    n / 2
}
```

If Aeneas has no model of what the function uses, `compare.py` says so with its name.

A comparison is no proof. It has the calls that somebody thought of, and a model can be wrong in one that nobody did.
