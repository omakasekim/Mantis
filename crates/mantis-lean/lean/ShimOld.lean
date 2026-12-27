/- What differs between versions of Lean, for Gate.lean. This is for Lean 4.33 to 4.36. -/
import Lean

open Lean

namespace Gate

/-- The version of the text format of lean4export. -/
def format := "3.1.0"

/-- Properties of an inductive type that stand in the text. -/
def flags (t : InductiveVal) : List (String × Json) := [("isReflexive", toJson t.isReflexive)]

/-- The names of the properties that a kernel wants to be told. -/
def wantedFlags : List String := []

def inductiveType (name : Name) (type : Expr) (ctors : List Constructor) (_ : List Bool) : InductiveType :=
  { name, type, ctors }

def literal : Literal → Json
  | .natVal n => Json.mkObj [("natVal", s!"{n}")]
  | .strVal s => Json.mkObj [("strVal", s)]

/-- Reads literals of other kinds than numbers and texts. -/
def readLiteral (_ : String) (_ : Json) : Option Literal := none

/-- What literals stand for, also where no term names it. -/
def literals : List Name := [``Nat, ``Char.ofNat, ``String.ofList]

end Gate
