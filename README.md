# Mantis

Agents write code quickly, and nobody can read all of it. Mantis has them write a proof with the code, and lets a proof kernel
or a solver decide. You read and approve the specification, a page or less. What is proved against it, by whichever agent,
you do not have to read.

- **The specification is fixed.** You approve it once, and its hash is part of every result. An agent that sends another one,
  brings in an axiom or looks for a way around the checker does not get a green light. The run stops and calls you.
- **The checker decides, not a model.** "Proved" means that Lean's kernel or z3 has said so. A timeout or a crash is never a yes. A
  wrong attempt goes back to the agent with the open goal, or with an input on which its code fails.
- **Nobody has to believe you.** A proof is packed with everything that is needed to check it again. Each result names its
  axioms, what it trusts with version and hash, and what the claim leaves out.

It works with every agent that takes a prompt and prints an answer, and as an MCP server with the agent you already use. For
macOS and Linux. No account, no telemetry; nothing goes over the network but what your own agent sends.

[What it can check](#what-it-can-check) · [Install](#install) · [The first proof](#the-first-proof) ·
[Let agents do it](#let-agents-do-it) · [Give it to somebody else](#give-it-to-somebody-else) · [Documents](#documents) ·
[License](#license)

## What it can check

| Backend | The specification | What is proved | Who decides |
| --- | --- | --- | --- |
| `evm` | Functions of a contract with pre- and postconditions, events, reverts, invariants, sums over mappings | EVM bytecode: written as assembly with loop invariants, or bytecode that is already deployed | z3; a counterexample is run in revm before you see it |
| `lean` | Types and theorems in Lean 4 | Lean definitions with their proofs | Lean's kernel in a fresh process, and nanoda as a second one if it is there |

`mantis spec guide evm` and `mantis spec guide lean` explain how a specification is written.

## Install

From a [release](https://github.com/omakasekim/Mantis/releases/latest), into `~/.local`, without sudo
(`./install.sh --uninstall` removes it):

```sh
tar xzf mantis-*.tar.gz && cd mantis-*/
./install.sh
```

From source, with [Rust](https://rustup.rs) 1.90 or newer and a C compiler:

```sh
git clone https://github.com/omakasekim/Mantis && cd Mantis
scripts/install.sh
```

A checker you need as well: **z3** 4.8 or newer for `evm` (`brew install z3`), or **Lean** 4.33.1 or newer for `lean`
(from [elan](https://github.com/leanprover/elan)). `mantis doctor` says what is there and how to get the rest:

```
$ mantis doctor
@DOCTOR@
```

## The first proof

```sh
mantis init demo
cd demo
mantis spec show
```

With z3 this is a token. Its specification is the part you read:

```
@SPEC@
```

Approve it, and have the code in `candidate` checked. It takes a few seconds.

```
$ mantis spec approve
$ mantis check
@CHECK@
```

The example brings candidates that are wrong. One pays people who send tokens to themselves, an error that real tokens have
had:

```
$ mantis check wrong-self-transfer
@WRONG@
```

## Let agents do it

Name an agent in `mantis.toml`:

```toml
[[agent]]
name = "codex"
command = ["codex", "exec", "--skip-git-repo-check", "-"]
protect = false     # it brings a sandbox of its own
```

`mantis prove` asks it, checks its answer, and asks again with what was wrong, until there is a proof or a limit is reached. In
this run the agent was a script that sends the wrong token first and the right one after the counterexample:

```
$ mantis prove
@PROVE@
```

Several agents, or several attempts of one, can work side by side. Everything is written down as it happens: you can kill a
run at any moment, and `mantis prove --resume` goes on without paying for an answer twice. `mantis report --format html -o
report.html` shows what was tried.

`mantis spec draft "what the code shall do"` has an agent draft the specification too. It counts only after you have
approved it.

To work from inside an agent instead, add `mantis mcp` to its MCP servers. It can then check files, look at goals and try
tactics by itself: [docs/AGENTS.md](docs/AGENTS.md).

## Give it to somebody else

```
$ mantis bundle
@BUNDLE@
```

`recheck` believes nothing in the bundle and has the checker decide anew. Without the hash it shows which specification was
proved and asks for a judgement, because a perfect proof of the wrong claim is the simplest way to cheat. The bundle can also
be checked without Mantis; its README says how.

## What "proved" does not mean

It means that this code meets this specification, under the assumptions the result lists. It does not mean that the
specification says what you want: read it as you would read a contract. For the token above, among others, the gas is assumed to
be enough, and that the invariant holds after deployment is not checked. [docs/SECURITY.md](docs/SECURITY.md) says what Mantis protects
against, and where that ends.

## Documents

| | |
|---|---|
| [Agents](docs/AGENTS.md) | Connecting an agent; the prompt, the answer, the MCP tools |
| [Bundles](docs/BUNDLES.md) | What is in one, how it is checked, the manifest |
| [Configuration](docs/CONFIG.md) | Files, settings, axioms, variables, exit status |
| [Security](docs/SECURITY.md) | What is protected, how, and what is not |
| [Architecture](docs/ARCHITECTURE.md) | The parts, and how to add a backend |
| [Changelog](CHANGELOG.md) | What is new |

`mantis help` and `mantis help COMMAND` explain the commands.

## Help and changes

Something does not work, or could be better: [open an issue](https://github.com/omakasekim/Mantis/issues/new/choose). A wrong
"proved" or another security problem: [in private, please](https://github.com/omakasekim/Mantis/security). To change something
yourself: [CONTRIBUTING.md](CONTRIBUTING.md).

## License

[MITNC-1.0](LICENSE), "MIT + No Claude". You may use, copy, change and sell Mantis, as with the MIT license, on one more
condition: its source code must not be given to Claude, Anthropic's AI, and must not be used to train it. Claude may use
Mantis on your own work, through the commands and the MCP tools. Because of that condition it is not "open source" as the
Open Source Initiative defines it.

Mantis contains software of others under their own licenses: [THIRD-PARTY-NOTICES.txt](THIRD-PARTY-NOTICES.txt).
