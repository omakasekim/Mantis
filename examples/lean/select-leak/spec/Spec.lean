/-!
Constant time, in the usual model: somebody who watches sees each branch and each address, but not the values.
A program is a list of steps over registers. `run` says what it computes, `trace` what is seen.
-/
namespace Spec

inductive Step where
  | and (to a b : Nat)
  | or (to a b : Nat)
  | xor (to a b : Nat)
  | not (to a : Nat)
  /-- 0 minus a register: all bits set for 1, none for 0. -/
  | neg (to a : Nat)
  | copy (to a : Nat)
  /-- Skips the next steps if the register is zero. This is seen. -/
  | skipIfZero (a steps : Nat)
  /-- Reads the table at the place that stands in a register. The place is seen. -/
  | load (to at_ : Nat)

abbrev Registers := Nat → BitVec 32

def set (r : Registers) (i : Nat) (v : BitVec 32) : Registers := fun j => if j = i then v else r j

/-- What is computed, and what is seen of it, the last thing first. `skip` steps are passed over. -/
def go (table : Nat → BitVec 32) : List Step → Nat → Registers → List Nat → Registers × List Nat
  | [], _, r, seen => (r, seen)
  | _ :: rest, skip + 1, r, seen => go table rest skip r seen
  | s :: rest, 0, r, seen =>
    match s with
    | .and t a b => go table rest 0 (set r t (r a &&& r b)) seen
    | .or t a b => go table rest 0 (set r t (r a ||| r b)) seen
    | .xor t a b => go table rest 0 (set r t (r a ^^^ r b)) seen
    | .not t a => go table rest 0 (set r t (~~~ r a)) seen
    | .neg t a => go table rest 0 (set r t (0 - r a)) seen
    | .copy t a => go table rest 0 (set r t (r a)) seen
    | .skipIfZero a n => go table rest (if r a = 0 then n else 0) r ((if r a = 0 then 1 else 0) :: seen)
    | .load t a => go table rest 0 (set r t (table (r a).toNat)) ((r a).toNat :: seen)

/-- Register 0 has the secret choice, 1 and 2 the values. The others are zero. -/
def start (c a b : BitVec 32) : Registers := fun i => if i = 0 then c else if i = 1 then a else if i = 2 then b else 0

def run (p : List Step) (c a b : BitVec 32) : BitVec 32 := (go (fun _ => 0) p 0 (start c a b) []).1 0
def trace (p : List Step) (c a b : BitVec 32) : List Nat := (go (fun _ => 0) p 0 (start c a b) []).2

structure Required where
  /-- Leaves in register 0 the first value if the choice is 1, and the second if it is 0. -/
  select : List Step
  select_one : ∀ a b, run select 1 a b = a
  select_zero : ∀ a b, run select 0 a b = b
  /-- What is seen does not depend on the choice, nor on the values. -/
  select_hides : ∀ c a b c' a' b', trace select c a b = trace select c' a' b'

end Spec
