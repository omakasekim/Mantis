# Mantis

Agents write code quickly, and nobody can read all of it. Mantis has them write a proof with the code, and lets a proof
kernel or a solver decide. You read and approve the specification, a page or less. What is proved against it, by whichever
agent, you do not have to read.

- **The specification is fixed.** You approve it once, and its hash is part of every result. An agent that sends another one,
  brings in an axiom or looks for a way around the checker does not get a green light. The run stops and calls you.
- **The checker decides, not a model.** "Proved" means that Lean's kernel, Verus or z3 has said so. A timeout or a crash is
  never a yes. A wrong attempt goes back to the agent with the open goal, or with an input on which its code fails.
- **Nobody has to believe you.** A proof is packed with everything that is needed to check it again. Each result names its
  axioms, what it trusts with version and hash, and what the claim leaves out.

New code is written together with its proof. EVM bytecode that is there already can be proved as it is: [an ERC-20
token](#code-that-you-already-have), as the Solidity compiler has made it, takes half a minute, and no agent has to write a proof.

It works with every agent that takes a prompt and prints an answer, and as an MCP server with the agent you already use. For
macOS and Linux. No account, no telemetry; nothing goes over the network but what your own agent sends.

[How it works](#how-it-works) · [What it can check](#what-it-can-check) · [Install](#install) ·
[The first proof](#the-first-proof) · [Let agents do it](#let-agents-do-it) ·
[Code that you already have](#code-that-you-already-have) · [Give it to somebody else](#give-it-to-somebody-else) ·
[Documents](#documents) · [License](#license)

## How it works

A test tries some inputs, a proof covers all of them. To write one often took an expert weeks, so few programs have one.
Models can now do much of that work, and what they get wrong does no harm: the checker says no, and they try again.

1. **You say what must hold.** The specification says what the code has to do, not how: "the sender loses `amount`, the
   receiver gains it, the sum of all balances stays". You write it, or an agent drafts it from your words.
2. **You approve it.** That fixes its hash. Whatever is changed after that needs your approval again.
3. **Agents write the code and the proof.** Mantis sends them the specification, the rules of the checker, and lemmas from
   earlier proofs that fit.
4. **The checker decides.** If something is missing, the agent hears what: the goal that is still open, or an input on which
   the code does the wrong thing. Then it goes back to step 3. If it finds that no code can meet the specification, it can say
   so, and you decide.
5. **You get the code and a bundle** with which anybody can check the proof again.

## What it can check

| Backend | The specification | What is proved | Who decides |
| --- | --- | --- | --- |
| `evm` | Functions of a contract with pre- and postconditions, events, reverts, invariants, sums over mappings | EVM bytecode: from the Solidity compiler, already deployed, or written as assembly | z3; a counterexample is run in revm before you see it |
| `verus` | A Rust trait with `requires` and `ensures` | Rust code that implements it: no overflow, no panic, every loop ends | Verus and z3 |
| `aeneas` | Lean theorems about Rust functions | Plain Rust without annotations, translated to Lean, with the proofs beside it | Lean's kernel, and con-ron as a second one |
| `lean` | Types and theorems in Lean 4 | Lean definitions with their proofs | Lean's kernel in a fresh process, and nanoda as a second one if it is there |

`mantis init --list` names the examples that come with it: a token, a vault, the output of the Solidity compiler, binary
search, numbers in LEB128, Montgomery reduction, a comparison whose steps do not depend on the secrets, a zero-knowledge
circuit and more. Each has a right candidate and wrong ones, so that you can see what is noticed.

`mantis spec guide evm` (or another backend) explains how a specification is written. More about each: [EVM](docs/evm.md),
[Verus](docs/verus.md), [Aeneas](docs/aeneas.md), [Lean](docs/lean.md).

## Install

From a [release](https://github.com/omakasekim/Mantis/releases/latest), for macOS on Apple silicon and for Linux on x86-64 and
arm64. It goes into `~/.local`, without sudo, and `./install.sh --uninstall` removes it:

```sh
tar xzf mantis-*.tar.gz && cd mantis-*/
xattr -dr com.apple.quarantine .   # macOS only, after a download by a browser: Apple has not signed Mantis
./install.sh
```

From source, on others too, with [Rust](https://rustup.rs) 1.90 or newer and a C compiler:

```sh
git clone https://github.com/omakasekim/Mantis && cd Mantis
scripts/install.sh
```

You need a checker as well. One is enough, and the smallest is **z3** 4.8 or newer for `evm` (`brew install z3` or
`apt install z3`). The others are a release of [**Verus**](https://github.com/verus-lang/verus/releases) for `verus`, **Lean**
4.33.1 or newer for `lean` (from [elan](https://github.com/leanprover/elan)), and [several things](docs/aeneas.md) for `aeneas`,
which has only been tried on macOS so far.
On Linux, `bubblewrap` keeps agents and candidates from changing your files. `mantis doctor` says what is there and how to get
the rest. With all of them:

```
$ mantis doctor
mantis 0.1.0
ok        backend evm        z3 [Z3 version 5.5.0 - 64 bit]
                             mantis-evm: its reading of the specification, of EVM bytecode, and what it asks z3 [0.1.0]
ok        backend verus      Verus, which turns Rust with its annotations into questions for a solver and 3 of its files [0.202…
                             the Rust compiler, whose front end Verus uses [1.100.1-aarch64-apple-darwin]
ok        backend lean       Lean, its kernel and elaborator and 5 of its files [Lean (version 4.33.1, arm64-apple-darwin24.6.0…
                             Mantis, the programs Shim.lean and Gate.lean that give the kernel what it checks [0.1.0]
                             nanoda, a second kernel in Rust, asked beside the first [nanoda_bin 0.4.17]
ok        backend aeneas     Aeneas, which translates the program to Lean [aeneas nightly-2026.12.27-fc4a884]
                             Charon, which reads Rust for Aeneas and 1 of its files [0.1.343 (bea3fcc27f625ee05ffe2a1acd1d761e8…
                             the Rust compiler, whose front end Charon uses [nightly-2026-11-25]
                             Lean, its kernel and elaborator and 6 of its files [Lean (version 4.38.0-rc2, arm64-apple-darwin24…
                             the compiled library Aeneas, AeneasMeta (816 files, hash of their hashes) and 8 of its files [as f…
                             Mantis, the programs Shim.lean and Gate.lean that give the kernel what it checks [0.1.0]
                             con-ron, a second kernel, asked beside the first [as it came with Lean 4.38.0]
ok        protection         agents cannot write to the project (sandbox-exec)
ok        specification      approved, 2c965f1b8f6a74c7
ok        lemmas             none yet; the first proof adds its lemmas
```

## The first proof

```sh
mantis init demo
cd demo
mantis spec show
```

With z3 this is a token. Its specification is the part you read:

```
contract Token

storage mapping(address => uint256) balances at 0
storage uint256 totalSupply at 1

event Transfer(address indexed from, address indexed to, uint256 amount)

// Taken to hold before every call, and shown to hold after it.
invariant sum(balances) == totalSupply

function transfer(address to, uint256 amount) returns (bool ok)
  reverts when callvalue != 0
  reverts when amount > balances[caller]
  modifies balances[caller], balances[to]
  ensures ok
  ensures to != caller ==> balances[caller] == old(balances[caller]) - amount
  ensures to != caller ==> balances[to] == old(balances[to]) + amount
  ensures to == caller ==> balances[to] == old(balances[to])
  emits Transfer(caller, to, amount)

function balanceOf(address who) returns (uint256 value)
  reverts when callvalue != 0
  ensures value == balances[who]

otherwise reverts
```

Approve it: Mantis shows it once more and asks for the first characters of its hash. Then have the code in `candidate` checked,
which takes a few seconds. (Here and below, `…` stands for what was cut.)

```
$ mantis spec approve
$ mantis check
proved   transfer(address,uint256): ensures 1: ok, on return at pc 0xbe (after transfer)
proved   transfer(address,uint256): ensures 2: (to != caller) ==> (balances[caller] == (old(balances[caller]) - amount)), on re…
proved   transfer(address,uint256): ensures 3: (to != caller) ==> (balances[to] == (old(balances[to]) + amount)), on return at…
proved   transfer(address,uint256): ensures 4: (to == caller) ==> (balances[to] == old(balances[to])), on return at pc 0xbe (af…
proved   transfer(address,uint256): invariant of the contract: sum(balances) == totalSupply, on return at pc 0xbe (after transf…
…

Proved: the candidate meets the specification.
Task 2c965f1b8f6a74c7d61c9f47a2bffd63f2804f70f9a82e59e54a995b65c90ae6

The claim leaves out:
- The claim is about this bytecode, SHA-256 b64ce761edfacb810aedb5e42c1ff3f8b188243f331b14ed773327a4b6398d01, run under the rul…
- The call is given enough gas. A run that ends for lack of gas, or at an SSTORE with 2300 gas or less left, changes nothing an…
…
Axioms: keccak256.collision_free, keccak256.far_apart
```

The example brings candidates that are wrong. One pays people who send tokens to themselves, an error that real tokens have
had:

```
$ mantis check wrong-self-transfer
not shown: transfer(address,uint256): ensures 4: (to == caller) ==> (balances[to] == old(balances[to])), on return at pc 0xbe (…
  the way there: transfer
  counterexample, confirmed by a run:
    to = 0x0000000000000000000000000000000000000000
    amount = 1
    caller = 0x0000000000000000000000000000000000000000
    balances[caller] = 1
    balances[to] = 1
    totalSupply = 1
  run in revm with these values, it succeeded and returned 0x0000000000000000000000000000000000000000000000000000000000000001,…
…
Probably wrong is the implementation: the code was run on this input and does what the specification forbids. The specification…
…
Not proved.
```

## Let agents do it

Name an agent in `mantis.toml`:

```toml
[[agent]]
name = "gemini"
command = ["agy", "--mode", "plan", "--sandbox", "-p", "{prompt}"]
```

`mantis prove` asks it, checks its answer, and asks again with what was wrong, until there is a proof or a limit is reached. This
is a run with a Gemini model on the example `verus/varint`, numbers in LEB128 with a proof that decoding gives back what was
encoded. The first answer lacked a step in the proof of one lemma:

```
$ mantis prove
run 20261227-234457153-c119 for the task b9a5e4eed7dd2904
1 branch; protection: the project was read-only for the agents (sandbox-exec)
[gemini] 1: asked, about 857 tokens
[gemini] 1: 13 of 14 proved; open: root::solution::lemma_bytes_prefix_decompose. error: postcondition not satisfied --> solutio…
[gemini] 2: asked, about 4554 tokens
[gemini] 2: proved

Proved: gemini found it in attempt 2, after 2 attempts and about 12683 tokens.
7 lemmas kept for later proofs.
The candidate is in /…/verus-varint/candidate. `mantis bundle` packs it with its proof.
```

Several agents, or several attempts of one, can work side by side. Everything is written down as it happens: you can kill a
run at any moment, and `mantis prove --resume` goes on without paying for an answer twice. `mantis report --format html -o
report.html` shows what was tried.

`mantis spec draft "what the code shall do"` has an agent draft the specification too, and `--revise "what shall be
different"` has it changed. It counts only after you have approved it. [What a real model has made of
it](docs/AGENTS.md#tried-with-a-real-model).

To work from inside an agent instead, add `mantis mcp` to its MCP servers. It can then check files, look at goals and try
tactics by itself: [docs/AGENTS.md](docs/AGENTS.md).

## Code that you already have

EVM bytecode does not have to be written anew. Name the file, and it becomes a part of the specification: it stays as it is, and
only the proof is asked for. Here is an ERC-20 token, as the Solidity compiler has made it:

```sh
solc --optimize --bin-runtime -o . Coin.sol
mantis init coin --code Coin.bin-runtime
cd coin                      # name your agent in its mantis.toml, as above
mantis spec draft --from ../Coin.sol "An ERC-20 token. The owner can mint, and everybody can burn what is theirs."
```

The agent drafts the specification, some 80 lines for a whole token. You read it, change what is not what you want, and approve it.
Then the bytecode is checked:

```
$ mantis spec accept
$ mantis spec approve
$ mantis check
…
proved   transferFrom(address,address,uint256): ensures 1: ok, on return at pc 0xbb
proved   transferFrom(address,address,uint256): ensures 2: (to != from) ==> (balanceOf[from] == (old(balanceOf[from]) - value))…
proved   transferFrom(address,address,uint256): ensures 3: (to != from) ==> (balanceOf[to] == (old(balanceOf[to]) + value)), on…
proved   transferFrom(address,address,uint256): ensures 4: (to == from) ==> (balanceOf[to] == old(balanceOf[to])), on return at…
proved   transferFrom(address,address,uint256): ensures 5: (allowed == ((2 ** 256) - 1)) ==> (allowance[from][caller] == allowe…
proved   transferFrom(address,address,uint256): ensures 6: (allowed != ((2 ** 256) - 1)) ==> (allowance[from][caller] == (allow…
proved   transferFrom(address,address,uint256): invariant of the contract: sum(balanceOf) == totalSupply, on return at pc 0xbb
…

Proved: code.hex, the code that is given, does what the specification says.
Task bc43177a27a761826a2735b33ce00d651159d4936768c8189f55791310c55305

The claim leaves out:
- The claim is about this bytecode, SHA-256 c6b6cf59f3f0ee31823604dc54f3f9d5a8362eb1fbd8d4d992fa598be6e6d791, run under the rul…
- The call is given enough gas. A run that ends for lack of gas, or at an SSTORE with 2300 gas or less left, changes nothing an…
…
```

No agent wrote a proof here, because code without loops mostly needs nothing beside it. Loops need invariants, and
`mantis prove` asks an agent for them. If the code is wrong, no agent can prove it, and you usually get an input on which it was
seen to fail.

`mantis init coin --example evm/erc20` has this token with its specification, and three versions that are refused. In one of them
the owner has a function that nobody is told of, to take what others hold. The specification ends with `otherwise reverts`, so the
check finds a call that gets there.

Rust cannot be taken as it is: with `verus` and `aeneas` the agent writes the program together with its proof.

## Give it to somebody else

```
$ mantis bundle --candidate candidate
transfer.mantis: 31 files, 19 obligations proved.
Whoever gets it checks it with
  mantis recheck --task-hash 2c965f1b8f6a74c7d61c9f47a2bffd63f2804f70f9a82e59e54a995b65c90ae6 transfer.mantis
$ mantis recheck --task-hash 2c965f1b8f6a74c7d61c9f47a2bffd63f2804f70f9a82e59e54a995b65c90ae6 transfer.mantis
…
Confirmed: the candidate in the bundle meets the specification you expect.
```

Without `--candidate` it packs what `mantis prove` found last.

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
