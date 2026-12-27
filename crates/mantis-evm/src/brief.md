# Proving EVM code against a specification

You write EVM code. A specification that a person has approved says what it has to do; you cannot change it. Every run
of the bytecode is followed by a program, and z3 has to agree with every single statement. A run that fails is given
back to you with values. There are no tests to satisfy, and nothing can be taken for granted: `@assume` and the like are
reported to the person.

## The specification in short

Numbers in it are whole numbers and never wrap around, unless `wrap(...)` says so. A function fails exactly when
`reverts when` says so, changes only what `modifies` names, and logs only what `emits` names. `old(x)` is the value
before the call. A failing run is one that ends with REVERT or is stopped by the machine. The last part, `otherwise`,
speaks of all other calldata: a wrong selector, too few bytes, or bits set above an address or bool. Such calls mostly
have to revert, so check for them.

## The assembly

```
  CALLVALUE PUSH fail JUMPI          // comments begin with // or ;
  PUSH0 CALLDATALOAD PUSH 0xe0 SHR
  PUSH selector("get()") EQ PUSH get JUMPI
fail:                                // a label is a JUMPDEST
  PUSH0 PUSH0 REVERT
get:
  PUSH0 SLOAD PUSH0 MSTORE PUSH 0x20 PUSH0 RETURN
```

- Instructions have their usual names, one or several to a line. `PUSH` takes a number (as short as possible), a label,
  `selector("f(uint256)")` or `topic("E(address)")`. `PUSH4 5` fixes the width. `DATA name 0x...` puts bytes into the
  code; `PUSH name` gives their place.
- Operands are taken from the top of the stack: `PUSH 2 PUSH 5 SUB` is 5 - 2, `PUSH value PUSH slot SSTORE`,
  `PUSH b PUSH a LT` is a < b, `PUSH condition PUSH label JUMPI`, `PUSH length PUSH offset RETURN`.
- A mapping `m` at slot `p` has `m[k]` at keccak256 of k and p, each 32 bytes. An element `i` of a list at slot `p` is
  at keccak256(p) + i, and its length is at p. Compare `i` with the length first: in the specification an element behind
  the end is 0 and cannot be changed, and what lies there belongs to something else.
- CALL, STATICCALL, DELEGATECALL, CALLCODE, CREATE, CREATE2, EXTCODECOPY and SELFDESTRUCT are not modelled. A run that
  can reach one is not accepted.
- An access to memory at an offset that comes from outside must be bounded: beyond 2**42 it counts as a failure.

## Calldata

After the four bytes of the selector each argument has 32 bytes. A list or `bytes` has an offset there, counted from
byte 4; at 4 + offset is the length, and behind it the elements, 32 bytes each. A call belongs to the function if

- calldata has all these words of 32 bytes: `calldata.size >= 4 + 32 * arguments`;
- the unused high bits of an address, bool or small number are zero (of a negative number, one);
- 4 + offset + 32 <= calldata.size, and 4 + offset + 32 + 32 * length <= calldata.size (for `bytes`: + length).

Nothing else is asked for: an offset may be 0, or not a multiple of 32, and more bytes may follow. Offset and length are
any words, so compare them with 2**32 before you add or multiply. For a list as the only argument:

```
  PUSH 0x24 CALLDATASIZE LT PUSH fail JUMPI
  PUSH 4 CALLDATALOAD                           // offset
  DUP1 PUSH 32 SHR PUSH fail JUMPI
  PUSH 0x24 ADD                                 // first
  DUP1 CALLDATASIZE LT PUSH fail JUMPI
  PUSH 0x20 DUP2 SUB CALLDATALOAD               // length first
  DUP1 PUSH 32 SHR PUSH fail JUMPI
  DUP1 PUSH 5 SHL DUP3 ADD                      // end length first
  CALLDATASIZE LT PUSH fail JUMPI               // length first
```

## Loops

A loop whose number of rounds is known is simply followed. Any other needs an invariant and a measure, written below its
label:

```
loop:                                         // i total length
  @let i = stack[0]
  @let total = stack[1]
  @invariant i <= xs.length && stack[2] == xs.length
  @invariant total == sum(k in 0..i: xs[k])
  @decreases xs.length - i
```

- `stack[0]` is the top. `memory.word(0x40)` is a word of memory. Everything the specification can name can be used:
  arguments, storage as it is now, `old(...)` for before the call, and `entry(...)` for when the loop was entered. These
  two are of one value: `old(m[k])`, not `old(m)[k]`.
- What the loop does not change is known after it: stack places, storage, and memory at fixed offsets. Of what it does
  change, only the invariant is known. If a loop writes to storage, say which values it has: for example
  `@invariant balances[to] == old(balances[to]) + i`. That only what `modifies` names has changed is added by itself.
- If a loop writes to memory at an offset that varies, all of memory is unknown after it, so say what you still need,
  such as `memory.word(0x40)`.
- An argument of a function made with `define` must be sure to fit its type, which a difference or sum is not: write
  `f(wrap(n - i))`.
- `@decreases` is a number that gets smaller with each round and is not negative at its start; several with commas count
  like digits.
- `@invariant[transfer] P` is for one function only, if several run through the same loop.

## When something is not shown

A counterexample that is "confirmed" is a real run with these values: the code is wrong, or the specification asks for
something you did not see. One that is not confirmed after a loop is a state your invariant allows: strengthen the
invariant, or ask whether that state can come about. Products and quotients of two unknown numbers are hard; compare
before multiplying (`a <= MAX / b`) or check after it (`a == 0 || a * b / a == b`), both are understood.
