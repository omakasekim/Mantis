# EVM bytecode

The `evm` backend shows that a piece of EVM bytecode does what a specification says, for every calldata, caller,
storage and block. It follows all runs of the bytecode with terms in place of values, and asks z3 whether any run could
break any statement. What it cannot decide it refuses.

This page says what is claimed, why it should be believed, and where it ends.

## Files

| | |
|---|---|
| `NAME.evmspec` | the specification, written or approved by a person |
| `code.hex` beside it | optional: bytecode that is given, for example deployed, and cannot be changed |
| `code.easm` | the candidate as assembly, with invariants at its loops |
| `code.hex` and `code.inv` | or as bytecode, with the invariants by position |

With given bytecode a candidate consists of `code.inv` only, and code without loops needs none. z3 is taken from `MANTIS_Z3` or else from `PATH`. Up to
four questions are asked at the same time; together they stay within the memory limit.
`mantis spec guide` prints how to write a specification; an agent gets a text on how to write code and proofs.
Examples, right ones and wrong ones, are in `examples/evm`.

```
at loop = 0x24
  @let left = stack[0]
  @invariant left <= n
  @decreases left
```

`examples/evm/solidity` does this with the output of the Solidity compiler. Positions are found in a disassembly; the
loops are the places jumped back to. `mantis` says which loop still needs an invariant.

## What is claimed

For each part of the specification, and each call it speaks of that has enough gas:

- the run ends, and it reaches nothing that is not modelled;
- it fails if `reverts when` says so, and only if `reverts when` or `may revert` allow it;
- after success every `ensures` and every `invariant` of the contract holds, nothing in storage or transient storage
  has changed that `modifies` does not name, and exactly the events of `emits` were logged, in this order;
- after a failure every `ensures on revert` holds.

To fail means REVERT or any way the machine stops a run, except for lack of gas.

The statement is about bytecode. An assembly text is only the way to it: it is assembled, and what is followed is the
bytes. The proof names their SHA-256, and `bytecode.hex` is in the evidence. Compare it with what is deployed.

## How it is shown, and why that is sound

**Following runs.** Each instruction maps a state to a state. At a JUMPI both ways are followed, unless z3 answers that
one is impossible; that question is kept as evidence too. An answer other than `unsat` never removes a way. A jump goes
to a place that is known, and only a 0x5b outside the data of a PUSH is one; a jump to anywhere else is a failure, and
one to a place that is not known is refused. The number of ways, steps and terms is limited, and reaching a limit is a
refusal.

**Loops.** An invariant has to hold on arrival. From there one round is followed in which everything the loop changes
is a new unknown, about which only the invariant is known; at the end of the round the invariant has to hold again.
What a loop changes is not taken from the candidate: at first nothing is taken to change, and whenever a way back shows
a difference, the loop is followed again with that part unknown, until there is no difference any more. That nothing
outside of `modifies` has changed is an invariant everywhere, added by the checker. A wrong or contradictory invariant
fails on arrival, so it helps nobody.

**Ending.** `@decreases` gives whole numbers. In each round one of them must get smaller while those before it stay the
same, and it must not be negative before the round. A loop without it is refused, unless its number of rounds is known
and it can be unrolled. A `define` that calls itself must have a number that gets smaller as well; without it the
definition could contradict itself.

**Numbers.** In the specification they are whole numbers. Every sum and product is computed in as many bits as it
needs, so nothing is lost; to put a number into a word, `wrap` has to be written, or the number has to fit by its type.

**Two ways to read it.** A statement that is true of any code and looks like a promise is worse than none. With a result
called like a variable of the contract, `ensures total == old(total)` would be one, and so would `old(balances)[to]` if
it meant the element afterwards, or `grew(total)` with `define grew(uint256 v) = v >= old(v)`, as a definition gets one
value. What two people could take for two things is an error, with a line on what to write instead. So a name has one
meaning, and `old` is of one value that lies in storage. The same goes for `uint256(x)` of a number that could be
negative, `-a ** 2`, `1 << 8 - 1`, `a ==> b ==> c`, the balance before a call, which has the value of the call in it or
not, a range that goes beyond the type of its variable, a signature in `selector("...")` that is not written as it is
hashed, names that look alike, such as `total` and `tota1`, and characters that cannot be seen and make a comment look
like a line of its own.

**Products.** z3 is slow at multiplying unknown words. It is asked first with products and quotients as unknowns, of
which some true facts are known, and exactly after that. The facts are checked for all five-bit words in the tests.

**Several questions for one statement.** z3 is asked first with part of what is known, which is often enough and
quicker. `unsat` from less is worth as much; any other answer to such a question is ignored. A statement can also be
split into cases that together are all there are: its parts, two slots that are equal or not, the last element and
the others. It counts as shown only if every case is. Within one question, what is asserted on its own is put in as true
wherever else it stands. For small words the tests try all values to see that this changes nothing.

**Memory.** It is an array of bytes, zero at first. To touch a byte beyond 2^42 costs more gas than a 64-bit counter
can hold, so it counts as a failure. For anything closer, enough gas is assumed. An invariant can name any offset; from
2^64 on `memory.word` is zero, as nothing can be there.

**Calldata.** Bytes beyond its end read as zero. A `function` is a call with the right selector, with enough bytes for
all arguments, and with nothing in the bits an argument does not use. All other calldata belongs to `otherwise`. For
lists and `bytes`, offset and length must be below 2^32 and all of the data must be there. Without `otherwise` nothing
is said about other calls, and the proof says so.

**Storage.** It is one array of words. An element of a mapping lies at a hash, as in Solidity. That two elements are
different places, and not the place of a simple variable, is not known by itself but follows from the assumptions about
hashes below.

**Lists.** An element of a list is zero from the end of the list on, in calldata as well as in storage. What really lies
there belongs to something else: element `i` of a list in storage is `i` slots behind a hash, and if `i` is large enough
that is any slot, the owner's for example. So `modifies list[i]` names nothing from element 2^64 on, and code that lets
every `i` through is refused, whether or not somebody thought of saying so. A write between the end of the list and
there hits no other variable, and `modifies list[i]` alone allows it: `reverts when i >= list.length` rules it out.
Where the length itself could be that large, the specification needs an invariant that bounds it.

**`sum(m)` over a mapping** is an unknown that changes with each write by the difference between the new and the old
value. That it is at least as large as each value in it is used too.

**`forall` and `exists`** are replaced by single cases that seem useful. Leaving cases out can lose a proof, but can
make none.

**Nothing out of nothing.** If no call meets the `requires` of a part, there would be no run and every statement would
hold. The checker looks for one run that is possible, and refuses if there is none. If z3 cannot tell, the proof has a
sentence about it.

## How the checker itself is checked

- After each proof the bytecode is run in [revm](https://github.com/bluealloy/revm) with some calls, and the result is
  compared with the specification by code that knows nothing of z3. If they disagree, there is no proof but an error. If
  no call can be made up that surely meets everything a part requires, the proof says that it was not compared.
  `mantis fuzz` does the same as often as wanted, until its time is over.
- Before each check z3 gets two questions with known answers, one that has a solution and one that has none. If it is
  broken so badly that it does not know them, nothing is checked with it.
- Values z3 finds for a failure are run in revm. Only if the run breaks a statement, the counterexample is called
  confirmed.
- The tests compare the reading of each instruction with revm on thousands of random programs and on corner values,
  and change bytes of right code, or words of its specification, to see that it is refused, or that revm agrees that
  it is still right.
- An expression has to mean the same wherever it stands: before the call and after it, at each arrival at a loop, for
  z3, and for a run in revm. It is translated in one place for all of them, and four read the result: what simplifies
  terms, what finds their values, what writes them down for z3, and what adds facts about them. The tests give every
  operator and every name a value once more, straight from the text and in the plainest way, and compare all four with
  it, where a number could go over an end and in expressions made at random.
- A false fact among those that are added to a question would make it easy to prove anything. For the examples and calls
  that are made up, the tests look whether every such fact is true of the values of the run that really happens.
- The evidence has every question z3 was asked. `check.sh` asks them again, with z3 alone. This repeats the solver's
  part. That the questions are the right ones is this program's part, and is done again only by `mantis recheck`.

## Assumptions

Each proof lists those that apply to it.

1. **Hashes.** Two axioms, named in the proof if it rests on them. `keccak256.collision_free`: no two different inputs
   that a run or the specification hashes have the same hash. `keccak256.far_apart`: these hashes are at least 2^64
   away from each other and from both ends of the 2^256 slots, so that a list or struct at one does not reach another.
   Neither is a theorem; without the first no contract with a mapping could be trusted. Hashes of known input are
   computed.
2. **Gas.** The call gets enough. A run without enough gas changes nothing, and so does one that comes to an SSTORE
   with 2300 gas or less. How much is enough is not shown: a loop over a long list may need more than a block has.
3. **STATICCALL.** The contract is not called by it. If it is, every write and event fails.
4. **Other contracts.** The code reaches no CALL, STATICCALL, DELEGATECALL, CALLCODE, CREATE, CREATE2, EXTCODECOPY or
   SELFDESTRUCT; that is shown, and code that can reach one is refused with its name. So there is no reentrancy and the
   depth of calls does not matter. It also means that a contract that sends ether or calls a token cannot be proved.
5. **Storage** is that of the account in whose name the code runs. Behind a proxy that is the proxy's.
6. **Invariants of the contract** are taken to hold before each call. That they hold after deployment has to be looked
   at separately. They may speak only of storage, `self`, `selfbalance`, `timestamp` and `blocknumber`, and it is shown
   that they stay true when the last three grow; `caller == owner` as an invariant would hide every other caller. The
   balance grows without a call when somebody forces ether on the contract. That it does not shrink is assumed: the
   account has no key, and is no proxy for other code. Before a call, `selfbalance` in an invariant is the balance
   without the value of the call. A part with `requires`, or a missing `otherwise`, leaves calls that could break them.
7. **Calldata** has at most 2^32 bytes. Code has at most 24576.
8. **The fork** is the one the specification names; `osaka` if it names none.

Trusted are z3, this program, and the compiler that made it. z3 writes no proof here that a smaller program could
check: an error in z3 that answers `unsat` wrongly is noticed only if one of the runs in revm meets it.

## Where it ends

- Products of several unknown numbers, exponents and signed division are often too hard. The answer is then
  "not shown", not "wrong".
- What a loop logs is not followed; only `emits anything` allows events in a loop.
- A loop that writes to memory at a varying offset makes all of memory unknown.
- The specification is trusted to say what is meant. `mantis spec check` makes up calls and looks whether some line
  contradicts another one, says nothing, or is missing, so that a value is left open. It does not find everything.
