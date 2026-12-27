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

1,417 functions with 13,400 calls, with numbers at the edges of all twelve integer types. In the tested release four things differ:

| Rust | Aeneas | Mantis |
|---|---|---|
| `i32::MIN % -1` panics, `checked_rem` gives `None` | 0 | refuses the remainder of signed numbers, but not by a literal: `x % 10` |
| `(-3..3).rev()` begins with 2 | stops with a panic, as if a signed number could not go below 0 | refuses signed ranges that go backwards |
| `vec![x; 3]`, `resize`, `fill` move the last `x` and clone the others | clones all | refuses a `Clone` that is not derived |
| `Vec::with_capacity(usize::MAX)` panics | succeeds | says in each result that nothing is claimed about memory |

They are marked with `differs` and tested to differ, so that a release that corrects one is noticed.

## A new function

For numbers, add a line to `integers.py`: the function is then made for each integer type. Everything else goes into `programs.rs`,
with the arguments of its calls in a comment above it (`MIN`, `MAX-1` and the like stand for the edges of the type):

```rust
// calls: 0 | 1 | MAX
pub fn half(n: u32) -> u32 {
    n / 2
}
```

If Aeneas has no model of what the function uses, `compare.py` says so with its name.

A comparison is no proof. It has the calls that somebody thought of, and a model can be wrong in one that nobody did.
