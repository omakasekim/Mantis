/-!
Constant time, in the usual model: somebody who watches sees each branch, but not the values. The program is the body of a
loop that goes over two texts of the same length. `run` says what it computes, `trace` what is seen.
-/
namespace Spec

abbrev Byte := BitVec 8

inductive Step where
  | and (to a b : Nat)
  | or (to a b : Nat)
  | xor (to a b : Nat)
  /-- Leaves the loop if the register is not zero. Whether it does is seen. -/
  | leaveIf (a : Nat)

abbrev Registers := Nat → Byte

def set (r : Registers) (i : Nat) (v : Byte) : Registers := fun j => if j = i then v else r j

/-- One round: the registers, what is seen (the last thing first), and whether the loop goes on. -/
def round : List Step → Registers → List Bool → Registers × List Bool × Bool
  | [], r, seen => (r, seen, true)
  | .and t a b :: rest, r, seen => round rest (set r t (r a &&& r b)) seen
  | .or t a b :: rest, r, seen => round rest (set r t (r a ||| r b)) seen
  | .xor t a b :: rest, r, seen => round rest (set r t (r a ^^^ r b)) seen
  | .leaveIf a :: rest, r, seen => if r a = 0 then round rest r (false :: seen) else (r, true :: seen, false)

/-- In each round, registers 1 and 2 have the next byte of the one and the other text. -/
def loop (body : List Step) : List (Byte × Byte) → Registers → List Bool → Registers × List Bool
  | [], r, seen => (r, seen)
  | (x, y) :: rest, r, seen =>
    match round body (set (set r 1 x) 2 y) seen with
    | (r, seen, true) => loop body rest r seen
    | (r, seen, false) => (r, seen)

def run (body : List Step) (texts : List (Byte × Byte)) : Byte := (loop body texts (fun _ => 0) []).1 0
def trace (body : List Step) (texts : List (Byte × Byte)) : List Bool := (loop body texts (fun _ => 0) []).2

structure Required where
  /-- Leaves zero in register 0 if the two texts are the same, and something else if not. -/
  compare : List Step
  compare_ok : ∀ texts, run compare texts = 0 ↔ ∀ p ∈ texts, p.1 = p.2
  /-- What is seen depends on the length alone. -/
  compare_hides : ∀ texts texts', texts.length = texts'.length → trace compare texts = trace compare texts'

end Spec
