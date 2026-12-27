# Writing a specification for EVM bytecode

One file with the ending `.evmspec`. It says for every kind of call when it must fail, what it may change, and what
is true afterwards. The words are few, and the plain way to say something is the strict one:

- Numbers are whole numbers, not machine words. `balances[to] == old(balances[to]) + amount` is false if the sum
  does not fit into 256 bits. Whoever wants the machine's arithmetic writes `wrap(a + b)`.
- What is not allowed is forbidden: without `reverts when` a function must never fail, without `modifies` it must
  change nothing, without `emits` it must log nothing.
- A name has one meaning. An argument, a result, a `let` or the variable of a `forall` cannot be called like a variable
  of the contract or like each other. What could be taken for something else is an error, with a line on what to write.

```
contract Token

storage mapping(address => uint256) balances at 0
storage uint256 totalSupply at 1
event Transfer(address indexed from, address indexed to, uint256 amount)

invariant sum(balances) == totalSupply

function transfer(address to, uint256 amount) returns (bool ok)
  reverts when callvalue != 0
  reverts when amount > balances[caller]
  modifies balances[caller], balances[to]
  ensures ok
  ensures to != caller ==> balances[to] == old(balances[to]) + amount
  emits Transfer(caller, to, amount)

otherwise reverts
```

## Declarations

| | |
|---|---|
| `contract Name` | comes first |
| `fork osaka` | the rules of the machine: `shanghai`, `cancun`, `prague` or `osaka` (the default) |
| `storage T name at 3` | a variable in slot 3; `at 3 offset 20` for one that begins at byte 20, counted from the low end |
| `transient T name at 0` | the same in transient storage |
| `event Name(T indexed a, T b)` | an event, for `emits` |
| `define name(T x) = ...` | an abbreviation; `x` is one value, and there is no `old(x)` in it |
| `define f(uint256 n) returns uint256 decreases n = ...` | a function that calls itself, with a number that gets smaller |
| `invariant ...` | taken to hold before every call, shown to hold after it |

Types are `uint8` to `uint256`, `int8` to `int256`, `address`, `bool`, `bytes32`, `mapping(K => V)` and `T[]`.
Arguments can also be `bytes`, `uint256[]`, `int256[]` and `bytes32[]`.

## Calls

- `function name(T a, T b) returns (T r)` is about calldata with the right selector, of sufficient length, and with
  nothing in the unused bits of an argument. A single result without a name is called `result`, several are `result0`,
  `result1` and so on. Two parts for the same function are allowed, with different `requires`.
- `entry name` is about any calldata at all. Look at it with `calldata.size`, `calldata.word(i)`, `calldata.byte(i)`.
- `otherwise` is about every calldata that is no call of a function above. Mostly it is `otherwise reverts`.

Below it, in any order and number:

| | |
|---|---|
| `requires P` | only calls with P are covered. A caller who does not keep to it gets no promise: prefer `reverts when` |
| `reverts when P` | it fails if P, and if not P it does not |
| `may revert when P` | it may fail if P, but need not. `may revert` alone allows it always |
| `modifies a, b[c]` | nothing else in storage changes, not even in the same slot. A whole mapping can be named, or `everything` |
| `ensures P` | true after success |
| `ensures on revert P` | true after a failure, about `returndata` |
| `emits E(x, y) when P` | on success exactly the events named, in this order. `emits anything` says nothing |
| `let x = ...` | a value before the call |

`P` in `requires`, `reverts when`, `may revert when` and places in `modifies` speak of the state before the call. In
`ensures`, `emits` and `invariant` a variable has its value afterwards, and `old(...)` gives the one before. It is about
one value in storage: `old(balances[to])`, not `old(balances)[to]`. Failing means REVERT as well as any way the machine
stops a program, except for lack of gas.

## Balance and invariants

`selfbalance` is what the contract has during the call. The value sent is in it from the start, and as no code that
sends ether can be proved, it is the same at the end. So there is no `old(selfbalance)`; what the contract had before
the call is `selfbalance - callvalue`. An `invariant` is about the time between calls: before a call it means the
balance without the value of this call, and after it the whole balance. So a contract that holds ether for others says

```
invariant sum(credit) <= selfbalance
```

and `deposit` keeps it if it adds `callvalue`, or less, to somebody's credit. With `==` it would be refused: anybody can
send ether without calling the contract. For the same reason an invariant can say `lastPaid <= timestamp`, which stays
true as time goes on, but cannot speak of `caller`, `callvalue`, calldata, transient storage, `old`, or the balance of
others: these are different in the next call.

## Expressions

- `+ - * ** / %` on whole numbers of any size; dividing by zero gives zero. `& | ^ << >>` on numbers that are not
  negative, and `~` on words of 256 bits. `wrap(x)` is x modulo 2**256, `wrap(x, 128)` modulo 2**128, `signed(x)` reads
  a word as a signed number. Before a power a sign needs parentheses: `(-a) ** 2` or `-(a ** 2)`.
- `== != < <= > >=`, `&& || !`, `==>` and `<==>`, `if c then a else b`, `min(a, b)`, `max(a, b)`.
- What people group in different ways needs parentheses: a sum or product beside `<< >> & | ^`, as in `(1 << n) - 1`,
  and one arrow after another. Say `a && b ==> c`, or `(a ==> b) && (b ==> c)`.
- `caller`, `callvalue`, `origin`, `self`, `timestamp`, `blocknumber`, `chainid`, `basefee`, `coinbase`, `gasprice`,
  `gaslimit`, `prevrandao`, `blobbasefee`, `balance(a)`, `selfbalance`.
- `m[k]`, `list[i]`, `list.length`, `data.byte(i)`; `storage[i]` and `transient[i]` for a slot by number, and
  `slot(m[k])` for the number of a slot. The next field of a struct in a mapping is `storage[slot(m[k]) + 1]`.
- An element of a list from its length on is 0, and what really lies there belongs to something else. So say what
  happens with such a number: `reverts when i >= list.length`. `modifies list[i]` names nothing from element 2**64 on;
  if nothing else bounds the length, add an invariant such as `list.length <= 2**32`.
- `returndata.size`, `returndata.word(i)`, `returndata.byte(i)`.
- `sum(m)` over all keys of a mapping, `sum(xs)` over a list, `sum(i in 0..n: xs[i])`. Sums never wrap around.
- `forall address a: P`, `exists address a: P`, `forall i in 0..n: P`. Without a type it is a uint256. All of the range
  must be numbers of the type; if that is not sure, write a condition: `forall uint8 i: i < n ==> P`.
- `hash(a, b)` is keccak256 of 32-byte words, `selector("f(uint256)")`, `topic("E(address)")`.
- `uint256(x)` and `bytes32(x)` convert what surely fits, and `address(x)` takes the low 160 bits.

## Before approving one

Read it as somebody who wants to cheat. Is there code that meets every line and is still wrong? Look at each argument
that equals another one (`to == caller`), at zero, at the largest number, and at who may call.

`mantis spec check` makes up calls and looks for what is overlooked most often:

- **A call for which no code can be right** is an error, with the lines that contradict each other. Mostly it is the case
  `to == caller`, or a sum that does not fit into its type. Say what holds then, or that it fails.
- **A value that is left open** is a warning, with an example: a result, or something `modifies` names, that could be
  this or that afterwards.
- **Words that say nothing** are a warning: an `ensures` that is true whatever the code does, a `reverts when` that never
  happens, a part that code would meet that always fails.

It finds what it finds with a few dozen calls. That it finds nothing does not show that nothing is missing.
