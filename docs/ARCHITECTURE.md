# How Mantis is built

| Crate | What it does |
| --- | --- |
| `mantis-core` | The contract: task, candidate, verdict, and the trait `Backend` |
| `mantis-run` | Starts checkers with limits, in a sandbox |
| `mantis-lean`, `mantis-evm`, `mantis-verus`, `mantis-aeneas` | One backend each |
| `mantis-lemmas` | The store for lemmas from earlier proofs (SQLite with full-text search) |
| `mantis` | Commands, search, transcript, reports, bundles, MCP server |
| `mantis-testkit` | A very small backend and agents that misbehave, for the tests. Not shipped |

## From a question to a proof

`project.rs` reads `mantis.toml` and the specification into a `Pinned`, the task as it is approved. `prove.rs` runs the
branches. For each attempt it writes a prompt (`prompt.rs`), starts the agent (`proc.rs`, `guard.rs`), reads its answer
(`answer.rs`) and lets the backend decide (`verify.rs`). `judge.rs` says who is probably at fault.

`verify.rs` is the narrow place: every candidate goes through it, and it looks at the verdict of the backend again. A proof
without obligations, with an open one, or with an axiom nobody allowed does not come out as one.

## A run is its log

Everything that happens is an event in `.mantis/runs/ID/events.jsonl`; texts are files in `blobs/`, named by their hash. The
state of a run is what the events add up to, and the same function builds it while the run goes on and when it is resumed. So
there is nothing that a crash could leave half done: an event is written or it is not. A line that was cut off at the end is
dropped, and the step is done again. What costs money, an answer that has arrived, is on disk before it is looked at.

One program has a run at a time (a file lock). Agents and checkers end with Mantis, however it ends: they are in a process
group with a guard (`Guard` in `mantis-run`) that kills the group when the pipe to Mantis closes. An agent that got away all
the same is ended at resume, if process id and start time are still those in the log.

## Adding a backend

Implement `mantis_core::Backend` and add it in `crates/mantis/src/backends.rs`. The rules are in the documentation of the
trait; the most important ones:

- `Proved` only if a kernel or solver has said so, about exactly this specification and this candidate.
- What cannot be decided is `Unknown` with a reason, and the whole is `Rejected`.
- An error of the checker, not of the candidate, is a `Failure`. It must not look like "not proved".
- The specification comes from the task alone. A candidate must not be able to change what its words mean.
- Everything that is trusted is listed, with version and hash.
- If the backend can take code that is there already, `given_code` names its file in the specification. The candidate must
  then not be able to put other code in its place. An empty candidate is tried first, so a rejection of it has to say what is
  missing.

Add examples to `examples/NAME/`: a folder with `ABOUT.txt`, `spec`, `good`, and at least one `wrong-*`. Other files in it, such
as the source of a bytecode, are for the reader. All are built into the program for `mantis init`, and `crates/mantis/tests/examples.rs` runs all of them with the real checker.

## Tests

`mantis-testkit` tests everything around the checkers without having one installed: a backend that tries all inputs of a
small range, and agents that are right, wrong, chatty, silent, stuck, flooding, crashing, that change files, add axioms and
weaken the specification. The tests of a crash stop the program at every single event and look whether the resumed run ends
the same way.
