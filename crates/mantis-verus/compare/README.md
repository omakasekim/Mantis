# Rust's library, and what Verus says about it

Verus checks a program, but not the library of Rust that the program uses. What that library does is written down in vstd, by hand,
and believed. `compare.py` compares it with Rust:

    python3 compare.py        # some three minutes; also `cargo test -p mantis-verus --test compare`
    python3 compare.py --all  # more arguments, some four minutes

It runs calls with the compiled program: numbers at the edges of all twelve integer types, vectors, slices, maps, options, results,
characters. Then it asks Verus about each one. Where Rust panics, Verus must not accept the call. Where Rust returns something, Verus
must not be able to prove that it is something else. Verus decides in three ways, with z3, with bit vectors and with an interpreter
of its own, and each is asked.

**In the tested release nothing is wrong**, in 9,686 calls. So a candidate may use all of vstd, except for its lock: see
[docs/verus.md](../../../docs/verus.md).

"Left open" are calls about which Verus proves neither what Rust returns nor the contrary. That loses proofs and allows no wrong one.

A comparison is no proof. It has the calls that somebody thought of.
