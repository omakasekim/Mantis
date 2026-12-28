# What Mantis protects, and what it does not

Mantis works with programs that nobody should have to trust: agents that are wrong, stuck, or that take the shortest way to
a green result. This says what stands in their way, and where it ends.

## What an agent cannot do

**Change what is proved.** A person approves the task: its name, backend, notes, allowed axioms, and the path and text of
every file of the specification. All of that has one SHA-256 hash. `mantis prove` reads the task once and works with what it
has in memory, so a change on disk has no effect on the run. After each answer it looks whether specification and approval on
disk are still the same, and if not, stops everything and calls a person. A candidate that brings its own version of a file of
the specification is not checked at all.

**Bring in an axiom.** Mantis takes the axioms from the kernel, not from the text of the proof, and compares them with what
the approved task allows. Any other makes the candidate `forbidden`, stops the run and calls a person. `sorry` is a proof with
a hole and never counts.

**Fit the claim to the code.** An agent may draft a specification, but the draft counts for nothing until a person has approved
it. If the code is there already and a run shows that it does something else than the draft says, the person hears of it, and
the agent does not.

**Get "proved" out of silence.** A timeout, a crash, a lack of memory or an answer that Mantis does not understand is never a
proof. If the checker itself fails, Mantis says that it cannot answer, which is another result than "not proved".

**Hold up the computer.** An agent command has a time and an output limit, a checker also a memory limit. Both are ended
together with the programs they have started, also when Mantis itself is killed; only z3 may then go on until its time is up,
two minutes if you have not set another. A run has limits for attempts, repeats and tokens.

**Reach out of a check.** What an agent writes can be code that runs while it is checked (tactics in Lean, macros). Checkers
run without network, without your environment, and with write access to a temporary folder only: `sandbox-exec` on macOS,
bubblewrap on Linux. A checker that needs no other program, such as Lean, cannot start any. `mantis doctor` says whether this
works on your computer. If it does not, results carry a warning.

## What a person who gets a bundle does not have to believe

`mantis recheck` runs the checker again on the files of the bundle. The manifest, the report, the evidence and the transcript
decide nothing: they are compared with what is found. It ends with 0 only if the candidate is proved **and** you have said
which task you expect, by hash (`--task-hash`) or with your own copy of the specification (`--spec`). Otherwise it shows the
specification and ends with 3, because a perfect proof of the wrong claim is the simplest way to cheat. More in
[BUNDLES.md](BUNDLES.md).

## Where it ends

- **The specification.** Mantis proves what it says. Whether that is what you want, only you can judge. `mantis spec check`
  finds contradictions and some empty claims, not all.
- **The trusted parts.** A bug in a kernel, a solver, the compiler or Mantis can make a wrong proof look right. Each result
  lists what it trusts, with version and hash. [evm.md](evm.md), [verus.md](verus.md), [aeneas.md](aeneas.md) and
  [lean.md](lean.md) say what is checked twice.
- **Agents are not in a prison.** An agent runs as you, with your files, your network and your keys, as it does without
  Mantis. `protect` only keeps the project read-only for it. A command that brings itself into the background as a new
  session can outlive its time limit. If you do not trust an agent with your account, run Mantis in a container or as another
  user.
- **A project of somebody else** names programs in its `mantis.toml`: `[[agent]] command` and `[notify] command`, which can
  also be files of the project. `mantis prove` starts both and `mantis spec draft` starts the agent, as you. Read them first,
  as you would read a Makefile. No other command starts them. The others start the checkers, the sandbox and programs of the
  system, and a project cannot say which: they come from `PATH`, from where elan and rustup put them, and from the `MANTIS_*`
  variables, and a relative path in any of these is not followed. A specification or a proof in Lean can have code in it that
  runs while it is checked. The sandbox holds it, and where `mantis doctor` finds no sandbox, do not check what you do not
  trust. An approval that comes with such a project is not yours: read the specification.
- **A project in a folder above.** Mantis finds the project from any folder in it, and above yours there may be a place where
  everybody can write, such as `/tmp`. So `mantis prove` and `mantis spec draft` start nothing if the folder of the project or
  its `mantis.toml` belongs to another user, unless you name that folder: `mantis -C FOLDER prove`.
- **The approval is a file.** Whoever can write to the project can also write an approval. It shows what was approved, it
  does not prove who did it. So a run is safe from its agents through `protect` and the comparison after each answer; for
  everything later, compare the hash with one that you have written down elsewhere, or keep the project in git.
- **The log.** Each line of a transcript has the hash of the line before, which finds damage and careless changes. Whoever can
  write the file can also write a new chain.
- **What the claim leaves out.** Running time, memory, side channels, the compiler, and whatever else a backend names under
  "The claim leaves out".

How to report a hole: [the security page](https://github.com/omakasekim/Mantis/security/policy) of the repository.
