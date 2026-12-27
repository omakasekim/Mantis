A specification for the backend `lean` is a file `Spec.lean`. It defines `structure Spec.Required`, with one field
for each thing that somebody has to deliver: first the functions, by their types, then the claims about them. A later
field may use the earlier ones. Everything else in the file is there to say what the claims mean.

```lean
namespace Spec

/-- The sum of a list, in the plainest way there is. -/
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

structure Required where
  /-- Adds up a list without using the stack. -/
  total : List Nat → Nat
  total_ok : ∀ l, total l = sum l

end Spec
```

What makes a good specification:

- Define what is right in the plainest way, not in the fastest. The candidate writes the fast one.
- Say what happens at the borders: empty input, the largest number, overflow. `BitVec 32` and `UInt32` wrap around;
  write `(a.toNat + b.toNat < 2 ^ 32)` where that must not happen, and claim what is returned if it does.
- Claim both directions. "What it returns is in the list" is also true of a search that never finds anything, so add
  "if it returns nothing, the element is not there".
- Preconditions that nothing meets make a claim empty. `mantis spec check` warns about those it recognises, and about
  claims that hold for every implementation.
- Use only what Lean has without Mathlib, or allow it in `lean.json`.
- Larger specifications can be divided: `Spec.lean` imports `Spec.Name` from `Spec/Name.lean`.

`lean.json` is optional: `{"axioms": [], "noncomputable": false, "imports": []}`. `axioms` are allowed beside the three
of Lean itself; `noncomputable` lets definitions be ones that cannot be run; `imports` names compiled libraries that a
candidate may use, such as `Mathlib`, which must stand in a folder of the variable `MANTIS_LEAN_PATH`.
