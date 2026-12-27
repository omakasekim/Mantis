# Changing Mantis

Fixes and improvements are welcome. Before you work on something big,
[open an issue](https://github.com/omakasekim/Mantis/issues/new/choose) and say what you have in mind.

**The license concerns you too.** What you send becomes part of Mantis under its license, [MITNC-1.0](LICENSE). Its second
condition says that the source code must not be given to Claude. So please do not work on Mantis with Claude Code, or with
another product that uses Claude.

## Build and test

You need [Rust](https://rustup.rs) (1.90 or newer) and a C compiler for SQLite. The checkers are only needed to test their
backends: `cargo run -- doctor` says which ones are there and how to get the others.

```sh
cargo build
cargo test -p mantis-testkit            # the program around the checkers, in a minute, without any checker
cargo test -p mantis --test examples    # every example with the real checkers
scripts/gate.sh                         # everything that has to be right; --help explains the parts
```

[docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) says which part does what.

## What belongs to a change

- A test that fails without it. For a check, one that tries to cheat it.
- The document that describes what you changed, and an entry under "Unreleased" in [CHANGELOG.md](CHANGELOG.md).
- After a change of the dependencies: run `scripts/gen-notices.py`.

What a proof leaves out has to be said in the result. A change that lets Mantis say "proved" more often needs an argument
why that is right, in the document of the backend.
