/-!
A circuit is a list of equations `a * b = c` between sums of wires, modulo a prime. Whoever makes a proof chooses all
wires but the input. If more than one answer meets the equations, a wrong one can be proved: the circuit is
under-constrained, though every honest run looks right.
-/
namespace Spec

/-- The numbers modulo a prime. It is small, so that the search for a counterexample can try many values. -/
abbrev F := Fin 97

/-- A sum of wires with factors. Wire 0 is always one. -/
abbrev Sum := List (F × Nat)

structure Equation where
  a : Sum
  b : Sum
  c : Sum

abbrev Wires := List F

def value (w : Wires) (s : Sum) : F := s.foldl (fun n (k, i) => n + k * (if i = 0 then 1 else w.getD (i - 1) 0)) 0

def Meets (w : Wires) (l : List Equation) : Prop := ∀ e ∈ l, value w e.a * value w e.b = value w e.c

instance (w : Wires) (l : List Equation) : Decidable (Meets w l) := by unfold Meets; infer_instance

structure Required where
  /-- Wire 1 is the input `x`, wire 2 the answer, wire 3 is free for the circuit to use. -/
  isZero : List Equation
  /-- What an honest prover puts into wire 3. -/
  helper : F → F
  /-- Honest runs pass. -/
  complete : ∀ x : F, Meets [x, if x = 0 then 1 else 0, helper x] isZero
  /-- And nothing else does, whatever stands in the wires. -/
  sound : ∀ x out h : F, Meets [x, out, h] isZero → out = if x = 0 then 1 else 0

end Spec
