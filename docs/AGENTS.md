# The agent interface

Everything an agent gets from Mantis and sends to it. This is a public contract: it changes only with a new number in the
request (`"mantis": 1`), or in ways that do not break an agent that follows it.

There are two ways to work together:

- **Mantis asks the agent.** `mantis prove` starts a command with a prompt, reads its answer, checks it, and asks again with
  what the checker said. Every step is on disk, and a run goes on after a crash. This is the usual way.
- **The agent asks Mantis.** `mantis mcp` gives an agent that you work with yourself the checker as [MCP tools](#mcp-tools).

## The command

```toml
[[agent]]
name = "gemini"                    # for the log and the report
command = ["agy", "--mode", "plan", "--sandbox", "-p", "{prompt}"]   # no shell; each part is one argument
branches = 2                       # so many attempts side by side (default 1)
time = "10m"                       # for one answer
format = "text"                    # or "json"
hints = "Prefer BitVec lemmas."    # more for its prompt; not part of the task, needs no approval
protect = true                     # the project is read-only for it (see below)
```

The prompt comes

- on standard input, if the command has neither of the following;
- as an argument, in the place of `{prompt}`. macOS takes up to 768 KiB, Linux 128 KiB;
- in a file, with its path in the place of `{file}`.

The program is looked for in `PATH`, or, if its name has a `/`, from the folder of the project. `mantis prove` and
`mantis spec draft` start it as you, so read `mantis.toml` before you use them in
[a project of somebody else](SECURITY.md#where-it-ends).

The answer is what the command writes to standard output, with exit status 0. Each call is a new process in an empty
temporary folder, in which it may write, and it ends when Mantis ends, however that happens. It has the environment of
Mantis without the variables that begin with `MANTIS_`, and two more: `MANTIS_AGENT=1` and `MANTIS_PROJECT`, the path of
the project. With `MANTIS_AGENT` set, Mantis refuses to approve anything.

Several `[[agent]]` blocks, or `branches`, make several branches. They work side by side and independently, and the first
proof ends the run.

With `protect` the command cannot change files of the project (`sandbox-exec` on macOS, `bwrap` on Linux). An agent that
starts a sandbox of its own may not work inside another one: set `protect = false` for it. The run does not depend on it,
see [SECURITY.md](SECURITY.md).

Use the mode of your agent in which it asks for no permission and changes nothing. The prompt says that only what it prints is
read; an agent that tries to run commands all the same, and is not allowed to, ends without an answer, which counts as a failure
of the command.

## The prompt

Plain text with these parts. What does not fit into `[limits] prompt` is left out from the bottom of this list up; the
task and the form of the answer are always complete.

1. The task: the approved specification, the rules of the backend, the notes and the hints.
2. What is wrong with the last answer: the open obligations, a counterexample with its values, the error or goal of the
   checker, and who is probably at fault. If the code is given, the first prompt has here what is open without an answer.
3. The last candidate, complete.
4. One line for each earlier attempt.
5. Lemmas and idioms from earlier proofs that fit the open goal.
6. How to answer.

A new process knows nothing of the last one, so everything it needs is in the prompt.

## The answer as text

```
=== file: Solution.lean
import Spec
...
=== end
```

- One block for each file of the candidate, with its complete text. No patches.
- `=== keep: path` stands for a file that stays as it was in the last candidate.
- `=== fault: implementation: why`, `=== fault: proof: why` or `=== fault: specification: why` says who is wrong after a
  counterexample. `specification` calls a person and ends the branch. So does `implementation` if the code is given, as a part
  of the specification: then an agent can change neither.
- `=== give up: why` ends the branch.

Text around the blocks is ignored, and so is a code fence around the text of a file. If a file comes twice, the last one
counts. A file without its end makes the whole answer unusable: a proof that was cut off is never half accepted. Paths are
relative, with `/`, of the characters `A-Z a-z 0-9 . _ -`, and no part begins with a dot.

A candidate that has a file of the specification with another text is not checked. It counts as an attempt to change the
specification, which calls a person.

## The answer as JSON

With `format = "json"` the command gets one line of JSON instead of the prompt (in it: the prompt, the task, the branch and
the number of the attempt) and answers with one object:

```json
{"files": {"Solution.lean": "import Spec\n..."}, "keep": [], "fault": {"side": "proof", "reason": "why"}, "tokens": 5120}
```

Only `files` is needed. `tokens` is what the answer has cost; it counts if it is more than Mantis estimates from the length.
The schemas: `mantis schema request`, `mantis schema answer`. Unknown fields are refused.

## Drafts of a specification

`mantis spec draft "what the code shall do"` asks the first `[[agent]]` in the same form. The prompt has the wish, the guide to
the language (`mantis spec guide`), and the sources that `--from` names; the answer has the files of the specification.

- A draft that cannot be used goes back with the reason, up to five answers in all.
- If the checker notices something about a draft that can be used, such as a result that is left open or a line that says
  nothing, the agent is asked once more. What is noticed after that, the person hears.
- If the code is given, it is run against the draft. Where the two disagree, there is a warning for the person. The agent does
  not hear of it: it would fit the draft to the code, and a mistake in the code would become what is specified.

A draft counts for nothing until a person has accepted and approved it.

## Who is at fault

When a counterexample is found, Mantis says what the evidence supports before anything is repaired:

| Evidence | Probably at fault |
| --- | --- |
| The code was run on the values and breaks the specification | the implementation |
| The solver has values, but running the code shows no failure | the proof: an invariant is false or too weak |
| Three different implementations fail on the same input | the specification: a person should look |

This is advice. The specification stays as it is until a person approves another.

If the code is given, some things are different:

- Before an agent is asked, the code is checked with nothing beside it. If that is enough, no agent is asked. If not, the first
  prompt says what is open.
- Code that was run and breaks the specification has no proof. So the run stops with the values and calls a person, instead of
  asking for proofs that cannot exist.

## When a run stops

| What | Default | In `[limits]` |
| --- | --- | --- |
| The same obligation is open so many times in a branch | 12 | `retries` |
| Answers of a branch | 40 | `attempts` |
| Tokens of the run, estimated as one for 4 bytes of prompts and answers | 1000000 | `tokens` |
| The same candidate three times in a row | | |
| The command fails four times in a row, with longer and longer pauses | | `pause` for the first |

An answer that is longer than `answer` (2 MB) or a command that takes longer than `time` is a failure of the command.

`mantis prove` ends with 0 for a proof, 1 without one, 2 if Mantis itself could not go on, 3 if a person is needed, and 130
if you interrupt it. A person is needed when an agent tries something forbidden (an axiom, another specification, a way
around the kernel), when the specification or its approval has changed on disk during the run, when code that is given does not
do what the specification says, or when an agent says that the specification is wrong. All but the last stop all branches.
After you have looked: `mantis prove --resume --acknowledge`.

`[notify] command = ["notify-send", "{message}"]` is started when a person is needed.

## MCP tools

`mantis mcp` speaks MCP over standard input and output (versions 2025-11-25, 2025-06-18 and 2024-11-05). Start it in the
project, or with `mantis -C FOLDER mcp`. For a client that is configured with JSON:

```json
{"mcpServers": {"mantis": {"command": "mantis", "args": ["-C", "/path/to/the/project", "mcp"]}}}
```

| Tool | What it does |
| --- | --- |
| `get_task` | The approved specification, the rules for a candidate, the hash. Read first |
| `verify_file` | The kernel or solver decides: `proved`, `rejected` with goal, error or counterexample, or `forbidden` |
| `get_goal_state` | Hypotheses and goal at a line of a proof (Lean) |
| `check_tactic` | Tries a tactic in the place of a `sorry` (Lean) |
| `run_counterexample_fuzz` | Runs the code on many inputs. A found failure is certain; finding none proves nothing |
| `query_lemma_db` | Lemmas and idioms from earlier proofs |
| `propose_spec_change` | Writes down for a person what is wrong with the specification. Changes nothing |
| `get_run_report` | What the last run of `mantis prove` has tried |

A candidate is given as `files` (path to text) or as `folder`, a folder in the project. If `get_task` names `given_code`, that
file of the specification has the code, a candidate brings only the proof, and the empty one (`"files": {}`) shows what is
open. `mantis schema mcp` prints the exact
schemas; arguments that are not in them are refused. No tool approves or changes a specification.

A result comes as `structuredContent` and as the same JSON in a text. `proved` from `verify_file` is about the approved
task, whose hash is in the result.

## Tried with a real model

In December 2026, with the model Gemini Helium (high) through `agy`: one branch, the solutions of the examples taken out of the
project, and for each task an empty store of lemmas.

| Task | Answers until there was a proof |
|---|---|
| `evm`: transfer, vault, owner, math, sum, largest, deployed, solidity | 1 each |
| `lean`: sum-list, select, compare-leak, montgomery | 1 each |
| `lean`: select-leak, binary-search, varint, circuit-is-zero | 2 each |
| `verus`: mod-add, binary-search | 1 each |
| `verus`: varint | 3 |
| `aeneas`: mod-add | 1 |
| `aeneas`: slices-equal | 3 |

Those are 21 of 21. A series with twelve of them before it and one with six after it went the same way, with one to three answers.
But these are small tasks and one model: enough to see that prompts, answers and feedback work, not enough to say how often it
succeeds with yours.

Beside the examples:

| What was tried | What came of it |
|---|---|
| An ERC-20 token in Solidity: the model drafts the specification from the source and a few sentences | The bytecode was proved with it at once. Twelve versions of the token with a mistake were refused, each with an input |
| Drafted specifications in Verus and in Lean, and a proof for each | 1 and 2 answers |
| A transfer with a postcondition that cannot hold | The model says that the specification is wrong, and why |
| A drafted vault with an invariant that cannot hold | The same, after a counterexample |

Before the prompt said that nobody looks at commands, the model tried to run some and gave no answer. The tests in the
repository use scripted agents, because they have to run without an account.
