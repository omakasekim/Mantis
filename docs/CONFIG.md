# Files, settings and variables

## A project

```
mantis.toml            the task, the agents, the limits
spec/                  the specification
mantis.approval.json   what was approved: the hash, when, and by whom if you say so
candidate/             your own attempts, for `mantis check`
.mantis/               runs, drafts and proposals; not for git
```

Put the first three into git. `mantis` finds the project from any folder in it, or in the one that `-C FOLDER` names. If it
belongs to another user, `prove` and `spec draft` want it named.

## mantis.toml

`mantis init` writes one with comments. An unknown key is an error, not a silent mistake.

| Key | Meaning |
| --- | --- |
| `[task] name`, `backend` | The name, and who checks. **Approved** |
| `[task] spec` | The folder of the specification (default `spec`). Its files are **approved** |
| `[task] notes` | More for the agent. **Approved**, because words can change what is asked for |
| `[task] axioms` | Axioms that a proof may use beside [those of the backend](#axioms). **Approved** |
| `[[agent]]` | See [AGENTS.md](AGENTS.md) |
| `[limits] check_time` | For one question to a solver, or one run of a checker (120s) |
| `[limits] check_memory_mb` | For all programs of a check together (4096, for `aeneas` 8192) |
| `[limits] checks` | Checks at the same time (1) |
| `[limits] retries`, `attempts`, `tokens`, `prompt`, `answer`, `pause` | See [AGENTS.md](AGENTS.md#when-a-run-stops) |
| `[notify] command` | Started by `mantis prove` when a person is needed; `{message}` is the reason |
| `[lemmas] off`, `store` | No store, or another place for it |

Whatever is approved has one hash. Any change to it, even of a space, needs a new approval.

## Axioms

An axiom is something a proof believes without a reason. Every result lists the ones it uses. Some need no approval, because
nearly nothing can be said in the backend without them:

| Backend | Axiom | Says |
| --- | --- | --- |
| `lean`, `aeneas` | `propext`, `Quot.sound`, `Classical.choice` | What the library of Lean is built on |
| `evm` | `keccak256.collision_free` | Two different inputs that occur have different hashes |
| `evm` | `keccak256.far_apart` | Hashes that occur are so far apart that the slots of two mappings never meet |

Every other one has to be in `[task] axioms`, and is part of what you approve. `sorry` is never allowed.

## Lemmas

When a run ends with a proof, its lemmas go into a store that all your projects share, and later prompts bring the ones that
fit an open goal. They help an agent and prove nothing: a candidate that uses one contains it, and it is checked there again.
`mantis lemmas search`, `list`, `show`, `add`, `remove`, `export` and `import` work with the store.

## Variables

| Variable | Meaning |
| --- | --- |
| `MANTIS_HOME` | Where the store is (default: `~/.local/share/mantis`, or `$XDG_DATA_HOME/mantis`) |
| `MANTIS_LEAN_TOOLCHAIN` | The folder of a Lean toolchain (default: the newest suitable one of elan) |
| `MANTIS_LEAN_PATH` | Folders with compiled libraries, such as Mathlib |
| `MANTIS_NANODA` | The second kernel, `nanoda_bin`; empty switches it off |
| `MANTIS_Z3` | The program z3 (default: the first in `PATH`) |
| `MANTIS_VERUS` | The folder of an unpacked release of Verus (default: that of `verus` in `PATH`) |
| `MANTIS_VERUS_RUST` | The folder of the Rust toolchain that Verus needs (default: from rustup) |
| `MANTIS_AENEAS`, `_RUST`, `_LEAN`, `_MATHLIB` | Four folders, see [aeneas.md](aeneas.md) |
| `NO_COLOR` | No colours |

A variable that names a checker or its folder has to be an absolute path, and of `PATH` only absolute entries count when Mantis
looks for one. Anything else, such as an empty entry, would lead to the folder you are in, and a project could bring its own
checker.

## Exit status

0 proved or done, 1 not proved, 2 it could not be done, 3 a person has to decide, 130 interrupted.
