-- Writes a value the way show.rs writes the same value in Rust.

def usizeOf (n : Nat) : Usize := ⟨BitVec.ofNat _ n⟩
def isizeOf (n : Int) : Isize := ⟨BitVec.ofInt _ n⟩

class Show (α : Type) where show_ : α → String
export Show (show_)

instance {t} : Show (UScalar t) := ⟨fun x => toString x.val⟩
instance {t} : Show (IScalar t) := ⟨fun x => toString x.val⟩
instance : Show Bool := ⟨toString⟩
instance : Show Char := ⟨fun x => s!"U+{x.toNat}"⟩
instance : Show Unit := ⟨fun _ => "()"⟩
instance {α} [Show α] : Show (Option α) := ⟨fun | none => "none" | some x => s!"some {show_ x}"⟩
instance {α β} [Show α] [Show β] : Show (α × β) := ⟨fun (x, y) => s!"({show_ x},{show_ y})"⟩
instance {α} [Show α] : Show (List α) := ⟨fun x => "[" ++ ",".intercalate (x.map show_) ++ "]"⟩
instance {α n} [Show α] : Show (Array α n) := ⟨fun x => show_ x.val⟩
instance {α} [Show α] : Show (alloc.vec.Vec α) := ⟨fun x => show_ x.val⟩

/-- What a call comes to: a value, a panic, or no end. -/
def outcome {α : Type} [Show α] (r : Result α) : String :=
  match r.match with
  | .ok x => show_ x
  | .div => "does not end"
  | .vis (.fail _) _ => "panic"

def calls (what : String) (all : List (Unit → String)) : IO Unit := do
  for (x, i) in all.zipIdx do IO.println s!"{what} {i} = {x ()}"
