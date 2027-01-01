# Changelog

All notable changes to Mantis. 0.X.0 brings features, 0.0.X fixes.

## 0.1.1 (2027-01-02)

- `evm`: a function may change several variables that share a slot if `modifies` names them all. Right code that did so was
  refused, and the counterexample said that something else had changed.
- MCP: proposals for the specification that come at the same moment are all kept. Each was called recorded, and the last one
  replaced the others. A reason may have 20,000 characters in every script, as the schema says, and not 20,000 bytes.
- `lean`: `#guard` directly behind a number is refused as well, as `#eval` is. It runs code while the file is checked.

## 0.1.0 (2026-12-28)

The first release.

- Specifications that a person approves and nothing else can change, checked candidates, counterexamples.
- Backends: EVM bytecode with z3 (`evm`), Rust with Verus (`verus`), Lean 4 (`lean`), and Rust through Aeneas
  into Lean (`aeneas`).
- What Aeneas and Verus say about Rust's library is compared with Rust, in 13,505 and in 9,686 calls. With Aeneas a program may
  use only what agreed.
- `mantis init --code`: a proof about EVM bytecode that is there already and stays as it is.
- `mantis prove`: agents that work side by side, with limits, a complete transcript, and runs that go on after a crash.
- `mantis bundle` and `mantis recheck`: proofs that somebody else can check without trusting whoever made them.
- An MCP server for agents, a store for lemmas, reports in Markdown, JSON and HTML.
