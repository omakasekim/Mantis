/- What differs between versions of Lean, for Gate.lean. This is for Lean 4.38. -/
import Lean

open Lean

namespace Gate

/-- The version of the text format of lean4export. -/
def format := "3.2.0"

/-- Properties of an inductive type that stand in the text. -/
def flags (t : InductiveVal) : List (String × Json) :=
  [("isImpredicative", toJson t.isImpredicative), ("isK", toJson t.isK), ("hasProjections", toJson t.hasProjections),
    ("hasEta", toJson t.hasEta), ("hasLargeElim", toJson t.hasLargeElim)]

/-- The names of the properties that a kernel wants to be told. It refuses those that a type does not have. -/
def wantedFlags : List String := ["isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"]

def inductiveType (name : Name) (type : Expr) (ctors : List Constructor) (told : List Bool) : InductiveType :=
  let is (i : Nat) := told.getD i false
  { name, type, ctors
    isImpredicative := is 0, isK := is 1, hasProjections := is 2, hasEta := is 3, hasLargeElim := is 4 }

def hex (b : ByteArray) : String :=
  String.ofList (b.toList.flatMap fun x => [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])

def unhex (s : String) : Option ByteArray := do
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else none
  let rec go : List Char → ByteArray → Option ByteArray
    | [], b => some b
    | [_], _ => none
    | x :: y :: r, b => do go r (b.push (UInt8.ofNat ((← digit x) * 16 + (← digit y))))
  go s.toList .empty

def literal : Literal → Json
  | .natVal n => Json.mkObj [("natVal", s!"{n}")]
  | .strVal s => Json.mkObj [("strVal", s)]
  | .byteArrayVal b => Json.mkObj [("byteArrayVal", hex b)]

/-- Reads literals of other kinds than numbers and texts. -/
def readLiteral (key : String) (j : Json) : Option Literal := do
  if key != "byteArrayVal" then none
  let .str s := j | none
  return .byteArrayVal (← unhex s)

/-- What literals stand for, also where no term names it. -/
def literals : List Name := [``Nat, ``Char.ofNat, ``String.ofList, ``ByteArray, ``UInt8.ofNat]

end Gate
