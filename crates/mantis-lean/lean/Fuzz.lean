/-
Runs the implementation of a candidate on many inputs and looks for one on which a claim of the specification
is false; and looks at a specification for claims that say nothing. Neither proves anything. The first runs
code of the candidate, so it runs in the sandbox.
-/
import Lean

namespace Fuzz

/-- A source of random numbers, and how large values may get. `none`: no value was found. -/
abbrev Gen (α : Type u) := Nat → StdGen → Option (α × StdGen)

def below (n : Nat) : Gen Nat := fun _ g => let (x, g) := randNat g 0 (n - 1); some (x, g)

instance : Monad Gen where
  pure a := fun _ g => some (a, g)
  bind x f := fun s g => match x s g with | some (a, g) => f a s g | none => none

def none' : Gen α := fun _ _ => none
def small (x : Gen α) : Gen α := fun s g => if s == 0 then none else x (s / 2) g
def size : Gen Nat := fun s g => some (s, g)

class Sample (α : Type u) where
  gen : Gen α
  text : α → String

set_option linter.checkUnivs false

def words (bits : Nat) : Gen Nat := do
  let top := 2 ^ bits
  match ← below 10 with
  | 0 => return 0
  | 1 => return 1 % top
  | 2 => return top - 1
  | 3 => return top / 2
  | 4 => return (top / 2 - 1)
  | 5 | 6 => return (← below (min top (← size).succ))
  -- Any number of bits, for claims about numbers up to a bound.
  | 7 | 8 => return (← below (2 ^ ((← below bits) + 1)))
  | _ => below top

instance : Sample Nat where
  gen := do
    match ← below 12 with
    | 0 => below (2 ^ 9)
    | 1 => words 32
    | 2 => words 64
    | 3 => return 2 ^ (← below 70)
    | _ => below ((← size) + 2)
  text := toString

instance : Sample Int where
  gen := do
    let n ← Sample.gen (α := Nat)
    if (← below 2) == 0 then return n else return -(n : Int)
  text := toString

instance : Sample Bool := ⟨do return (← below 2) == 0, toString⟩
instance : Sample Unit := ⟨pure (), fun _ => "()"⟩
instance : Sample (BitVec n) := ⟨do return BitVec.ofNat n (← words n), fun x => s!"0x{x.toHex}#{n}"⟩
instance [NeZero n] : Sample (Fin n) := ⟨do
  match ← below 4 with
  | 0 => return Fin.ofNat n (n - 1)
  | 1 => return Fin.ofNat n (← size)
  | _ => return Fin.ofNat n (← below n), toString⟩
instance : Sample UInt8 := ⟨do return .ofNat (← words 8), toString⟩
instance : Sample UInt16 := ⟨do return .ofNat (← words 16), toString⟩
instance : Sample UInt32 := ⟨do return .ofNat (← words 32), toString⟩
instance : Sample UInt64 := ⟨do return .ofNat (← words 64), toString⟩
instance : Sample USize := ⟨do return .ofNat (← words 64), toString⟩
instance : Sample Int8 := ⟨do return .ofNat (← words 8), toString⟩
instance : Sample Int16 := ⟨do return .ofNat (← words 16), toString⟩
instance : Sample Int32 := ⟨do return .ofNat (← words 32), toString⟩
instance : Sample Int64 := ⟨do return .ofNat (← words 64), toString⟩
instance : Sample Char := ⟨do
  if (← below 4) == 0 then return Char.ofNat (← below 0x3000) else return Char.ofNat (32 + (← below 95)), fun c => reprStr c⟩

def list (α) [Sample α] : Gen (List α) := do
  let n ← below (min (← size) 40 + 1)
  let mut l := []
  for _ in [0:n] do l := (← Sample.gen) :: l
  return l

instance [Sample α] : Sample (List α) := ⟨list α, fun l => "[" ++ ", ".intercalate (l.map Sample.text) ++ "]"⟩
instance [Sample α] : Sample (Array α) :=
  ⟨do return (← list α).toArray, fun l => "#[" ++ ", ".intercalate (l.toList.map Sample.text) ++ "]"⟩
instance [Sample α] : Sample (Vector α n) := ⟨do
  let mut a := #[]
  for _ in [0:n] do a := a.push (← Sample.gen)
  if h : a.size = n then return ⟨a, h⟩ else none', fun l => "#v[" ++ ", ".intercalate (l.toList.map Sample.text) ++ "]"⟩
instance : Sample ByteArray := ⟨do return ⟨(← list UInt8).toArray⟩, toString⟩
instance : Sample String := ⟨do return String.ofList (← list Char), reprStr⟩
instance [Sample α] : Sample (Option α) :=
  ⟨do if (← below 4) == 0 then return none else return some (← Sample.gen),
    fun | none => "none" | some a => s!"some ({Sample.text a})"⟩
instance [Sample α] [Sample β] : Sample (α × β) :=
  ⟨do return (← Sample.gen, ← Sample.gen), fun (a, b) => s!"({Sample.text a}, {Sample.text b})"⟩
instance [Sample α] [Sample β] : Sample (α ⊕ β) :=
  ⟨do if (← below 2) == 0 then return .inl (← Sample.gen) else return .inr (← Sample.gen),
    fun | .inl a => s!"inl ({Sample.text a})" | .inr a => s!"inr ({Sample.text a})"⟩

def tries (α) [Sample α] (p : α → Prop) [DecidablePred p] : Nat → Gen { x // p x }
  | 0 => none'
  | n + 1 => do
    let x ← Sample.gen
    if h : p x then return ⟨x, h⟩ else tries α p n

instance [Sample α] (p : α → Prop) [DecidablePred p] : Sample { x // p x } :=
  ⟨tries α p 60, fun x => Sample.text x.val⟩

/-- A function as a table with a value for everything else. -/
structure Table (α : Type u) (β : Type v) where
  rows : List (α × β)
  rest : β

/-- The text of a function cannot be had from the function, so it shows what it does on a few inputs. -/
instance [DecidableEq α] [Sample α] [Sample β] : Sample (α → β) where
  gen := do
    let rest ← Sample.gen
    let mut rows : List (α × β) := []
    for _ in [0:← below 6] do rows := (← Sample.gen, ← Sample.gen) :: rows
    return fun x => (rows.lookup x).getD rest
  text f :=
    let some_ : Gen (List α) := do
      let mut l := []
      for _ in [0:8] do l := (← Sample.gen) :: l
      return l
    match some_ 4 (mkStdGen 7) with
    | none => "a function"
    | some (l, _) => "a function with " ++ ", ".intercalate (l.eraseDups.map fun x => s!"{Sample.text x} ↦ {Sample.text (f x)}")

inductive Result where
  | holds
  /-- A precondition was not met. -/
  | skipped
  | fails (values : List String)

class Testable (p : Prop) where
  run : Gen Result

instance (priority := low) decide' (p : Prop) [Decidable p] : Testable p :=
  ⟨return if p then .holds else .fails []⟩

instance all (α : Type u) (p : α → Prop) [Sample α] [∀ x, Testable (p x)] : Testable (∀ x, p x) := ⟨fun s g =>
  match (Sample.gen : Gen α) s g with
  | none => some (.skipped, (stdNext g).2)
  | some (x, g) => match Testable.run (p := p x) s g with
    | some (.fails v, g) => some (.fails (Sample.text x :: v), g)
    | r => r⟩

instance (priority := high) given (p : Prop) (q : p → Prop) [Decidable p] [∀ h, Testable (q h)] : Testable (∀ h, q h) :=
  ⟨if h : p then Testable.run (p := q h) else pure .skipped⟩

instance both (p q : Prop) [Testable p] [Testable q] : Testable (p ∧ q) := ⟨do
  match ← Testable.run (p := p) with
  | .holds => Testable.run (p := q)
  | r => return r⟩

structure Count where
  held : Nat := 0
  skipped : Nat := 0
  failed : Option (List String) := none

def loop (p : Prop) [Testable p] (runs seed : Nat) : Count := Id.run do
  let mut c : Count := {}
  let mut g := mkStdGen seed
  for i in [0:runs] do
    -- Small values first: what is found early is easy to read.
    match Testable.run (p := p) (1 + i * 60 / runs) g with
    | none => c := { c with skipped := c.skipped + 1 }; g := (stdNext g).2
    | some (r, g') =>
      g := g'
      match r with
      | .holds => c := { c with held := c.held + 1 }
      | .skipped => c := { c with skipped := c.skipped + 1 }
      | .fails v => return { c with failed := some v }
  return c

open Lean Meta Elab

/-- The fields of `Spec.Required` in order, the earlier ones as loose variables. -/
partial def fields : Expr → List (Name × Expr)
  | .forallE n t b _ => (n, t) :: fields b
  | _ => []

def required (env : Environment) : List (Name × Expr) :=
  match env.find? `Spec.Required with
  | some (.inductInfo i) => match i.ctors with
    | [c] => match env.find? c with
      | some k => fields k.type
      | none => []
    | _ => []
  | _ => []

/-- Text of commands that make values of the types a specification defines. A type for which it does not work has
none, and claims about it are not tested. -/
def samplers (env : Environment) : Array String := Id.run do
  let mut out := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let root := env.header.moduleNames[i].getRoot
    unless root == `Spec || root == `Solution do continue
    for ci in env.header.moduleData[i]!.constants do
      let .inductInfo v := ci | continue
      if v.numParams != 0 || v.numIndices != 0 || v.isUnsafe || v.type.isProp || v.name.isInternal || v.name == `Spec.Required then continue
      let mut arms := #[]
      let mut texts := #[]
      let mut plain := 0
      let mut order := #[]
      for c in v.ctors do
        let some (.ctorInfo k) := env.find? c | continue
        let rec types : Expr → List Expr | .forallE _ t b _ => t :: types b | _ => []
        let own := (types k.type).any fun t => (t.find? (·.isConstOf v.name)).isSome
        let args := " ".intercalate <| (List.range k.numFields).map fun _ => "(← Fuzz.Sample.gen)"
        let vars := (List.range k.numFields).map fun j => s!"x{j}"
        let shown := String.join <| vars.map fun x => " ++ \" (\" ++ Fuzz.Sample.text " ++ x ++ " ++ \")\""
        let short := c.replacePrefix v.name .anonymous
        order := if own then order.push (c, args) else order.insertIdx! plain (c, args)
        unless own do plain := plain + 1
        texts := texts.push s!" | @{c} {" ".intercalate vars} => \"{short}\"{shown}"
      if plain == 0 then continue
      for h : j in [0:order.size] do
        let (c, args) := order[j]
        arms := arms.push s!" | {if j + 1 == order.size then "_" else toString j} => return @{c} {args}"
      let armText := " ".intercalate arms.toList
      let textText := " ".intercalate texts.toList
      out := out.push <|
        s!"mutual\npartial def Fuzz.gen_{i}_{out.size} : Fuzz.Gen {v.name} := fun s g =>\n" ++
        s!"  let _ : Fuzz.Sample {v.name} := ⟨Fuzz.small Fuzz.gen_{i}_{out.size}, fun _ => \"\"⟩\n" ++
        s!"  (do match ← Fuzz.below (if s < 2 then {plain} else {order.size}) with {armText} : Fuzz.Gen {v.name}) s g\nend\n" ++
        s!"partial def Fuzz.text_{i}_{out.size} : {v.name} → String := fun x =>\n" ++
        s!"  let _ : Fuzz.Sample {v.name} := ⟨Fuzz.none', Fuzz.text_{i}_{out.size}⟩\n  match x with {textText}\n" ++
        s!"instance : Fuzz.Sample {v.name} := ⟨Fuzz.gen_{i}_{out.size}, Fuzz.text_{i}_{out.size}⟩"
  return out

/-- Runs commands one after the other and keeps what works. -/
def commands (texts : Array String) (env : Environment) : IO Environment := do
  let mut env := env
  for t in texts do
    let input := Parser.mkInputContext t "samplers"
    let s ← IO.processCommands input { : Parser.ModuleParserState } (Command.mkState env {} {})
    unless s.commandState.messages.hasErrors do env := s.commandState.env
  return env

/-- Definitions of the specification hide the shape of a claim. Opens those that stand where a claim is expected. -/
partial def openUp (e : Expr) (depth : Nat := 0) : MetaM Expr := do
  if depth > 12 then return e
  let hasTest (e : Expr) : MetaM Bool := do return (← synthInstance? (← mkAppM ``Testable #[e])).isSome
  if ← hasTest e then return e
  match e with
  | .forallE n t b bi =>
    let t ← if ← isProp t then openUp t (depth + 1) else pure t
    withLocalDecl n bi t fun x => do mkForallFVars #[x] (← openUp (b.instantiate1 x) (depth + 1))
  | _ =>
    if e.isAppOfArity ``And 2 then return mkAnd (← openUp e.appFn!.appArg! (depth + 1)) (← openUp e.appArg! (depth + 1))
    match ← unfoldDefinition? e with
    | some e => openUp e.headBeta (depth + 1)
    | none => return e

def coreRun (env : Environment) (x : MetaM α) : IO (α × Environment) := do
  let ((a, _), s) ← (x.run {} {}).toIO
    { fileName := "", fileMap := default, maxHeartbeats := 400000 * 1000, maxRecDepth := 4096 }
    { env, ngen := { namePrefix := `_fuzz } }
  return (a, s.env)

/-- Names of the variables of a claim that stand for data, in order. -/
partial def variables (e : Expr) : MetaM (List String) := do
  match e with
  | .forallE n t b bi => withLocalDecl n bi t fun x => do
    let rest ← variables (b.instantiate1 x)
    return if ← isProp t then rest else toString n.eraseMacroScopes :: rest
  | _ => return []

unsafe def testField (env : Environment) (claim : Expr) (runs seed : Nat) : IO Json := do
  let act : MetaM (Option (Count × List String)) := do
    let claim ← openUp claim
    let some inst ← synthInstance? (← mkAppM ``Testable #[claim]) | return none
    let value := mkApp4 (mkConst ``Fuzz.loop) claim inst (mkNatLit runs) (mkNatLit seed)
    let name := `Fuzz.now
    addAndCompile <| .defnDecl
      { name, levelParams := [], type := mkConst ``Count, value, hints := .opaque, safety := .unsafe }
    return some (← evalDecl Count name, ← variables claim)
  let r ← try some <$> coreRun env act catch _ => pure none
  match r with
  | some (some (c, names), _) =>
    let base := [("tested", toJson true), ("held", toJson c.held), ("skipped", toJson c.skipped)]
    match c.failed with
    | none => return Json.mkObj base
    | some v =>
      let v := v.zipIdx.map fun (x, i) => (names[i]?.getD s!"value {i + 1}", if x.length > 600 then (x.take 600).toString ++ " ..." else x)
      return Json.mkObj <| base ++ [("fails", toJson v)]
  | _ => return Json.mkObj [("tested", toJson false)]
where
  evalDecl (α) (n : Name) : MetaM α := do
    match (← getEnv).evalConst α {} n with
    | .ok a => return a
    | .error e => throwError e

def search (file : System.FilePath) (runs seed : Nat) : IO UInt32 := do
  let text ← IO.FS.readFile file
  let input := Parser.mkInputContext text file.toString
  let opts : Options := Elab.async.set {} false
  let (header, parser, _) ← Parser.parseHeader input
  let imports := HeaderSyntax.imports header ++ #[{ module := `Fuzz }, { module := `Spec }]
  let env ← importModules imports {} (trustLevel := 0) (loadExts := true)
  let s ← IO.processCommands input parser (Command.mkState (env.setMainModule `Solution) {} opts)
  -- With errors in the proofs the definitions are here all the same.
  let env ← commands (samplers s.commandState.env) s.commandState.env
  let mut given := #[]
  for (n, t) in required env do
    let type := t.instantiateRev given
    given := given.push (mkConst (`Solution ++ n))
    let (isClaim, _) ← try coreRun env (isProp type) catch _ => pure (false, env)
    unless isClaim do continue
    let j ← unsafe testField env type runs seed
    IO.println ((j.setObjVal! "name" (toString n)).compress)
    (← IO.getStdout).flush
  return 0

/-! ### Looking at a specification -/

def closes (goal : Expr) (tactic : String) : MetaM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic tactic | return false
  let m ← mkFreshExprSyntheticOpaqueMVar goal
  try
    let (rest, _) ← (Tactic.run m.mvarId! (Tactic.evalTactic stx)).run
    return rest.isEmpty && !(← instantiateMVars m).hasSorry
  catch _ => return false

def tryAll : String := "first | omega | (simp_all; done) | grind"

/-- Warnings about each claim, with the implementation as something unknown. -/
def vet : MetaM (Array String) := do
  let some (.inductInfo i) := (← getEnv).find? `Spec.Required | return #[]
  let [c] := i.ctors | return #[]
  forallTelescope (← getConstInfo c).type fun xs _ => do
    let mut out := #[]
    let mut claims := #[]
    for x in xs do
      let t ← inferType x
      unless ← isProp t do continue
      let name := (← x.fvarId!.getUserName)
      -- The claims themselves must not be there to help.
      let (w, bare) ← withReducible do
        let bare := claims.push x
        let r ← withErasedFVars (bare.map (·.fvarId!)) do
          forallTelescopeReducing t fun hs concl => do
            let props ← hs.filterM fun h => do isProp (← inferType h)
            if !props.isEmpty && (← closes (mkConst ``False) tryAll) then
              return some s!"{name}: its preconditions contradict each other, so it says nothing"
            if ← closes concl s!"first | trivial | {tryAll}" then
              return some s!"{name}: it holds for every implementation, so it asks for nothing"
            return none
        return (r, bare)
      claims := bare
      if let some w := w then out := out.push w
    if claims.isEmpty then
      out := out.push "Spec.Required has no claim, only definitions: every implementation of the right type meets it"
    else if ← closes (mkConst ``False) "grind" then
      out := out.push "the claims contradict each other: no implementation can meet them"
    let used ← xs.filterM fun x => do
      if ← isProp (← inferType x) then return false
      return !(← claims.anyM fun c => return (← inferType c).containsFVar x.fvarId!)
    for x in used do out := out.push s!"{← x.fvarId!.getUserName}: no claim speaks of it"
    return out

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  match args with
  | ["search", file, runs, seed] => search file (runs.toNat?.getD 1000) (seed.toNat?.getD 0)
  | ["vet"] =>
    let env ← importModules #[{ module := `Init }, { module := `Spec }] {} (trustLevel := 0) (loadExts := true)
    let (w, _) ← coreRun env vet
    IO.println (toJson w).compress
    return 0
  | _ => IO.eprintln "usage: search FILE RUNS SEED | vet"; return 2

end Fuzz
