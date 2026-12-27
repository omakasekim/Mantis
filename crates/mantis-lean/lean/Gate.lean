/-
The part of Mantis that decides about Lean tasks. It is run as a program with a command.

`export` runs where the code of an agent has run before, so nothing it prints is believed. It writes the
constants of some modules as text, in the format of lean4export (one JSON object in a line).

`judge` never loads a file an agent had a part in. It takes the text of the specification and the text of the
candidate, gives every declaration in them to the kernel of Lean, on top of the library alone, and then builds
the claim itself, out of the type that stands in the specification.

`same` and `uses` look at a module that a translator made of a program: whether Lean takes each name in it for what is
meant, and whether it uses only what is known to be right.
-/
import Lean
import Shim

open Lean Std

namespace Gate

/-! ### Writing -/

structure Out where
  names : HashMap Name Nat := HashMap.emptyWithCapacity 1024 |>.insert .anonymous 0
  levels : HashMap Level Nat := HashMap.emptyWithCapacity 64 |>.insert .zero 0
  exprs : HashMap Expr Nat := HashMap.emptyWithCapacity 65536
  done : NameSet := {}
  text : IO.FS.Stream

structure Source where
  find : Name → Option ConstantInfo
  /-- Whether a constant is to be written, or known to the reader already. -/
  mine : Name → Bool

abbrev W := ReaderT Source (StateRefT Out IO)

def line (j : Json) : W Unit := do
  (← get).text.putStrLn j.compress

partial def wName (n : Name) : W Nat := do
  if let some i := (← get).names[n]? then return i
  let j ← match n with
    | .anonymous => return 0
    | .str p s => pure <| Json.mkObj [("str", Json.mkObj [("pre", toJson (← wName p)), ("str", s)])]
    | .num p k => pure <| Json.mkObj [("num", Json.mkObj [("pre", toJson (← wName p)), ("i", k)])]
  let i := (← get).names.size
  line (j.setObjVal! "in" i)
  modify fun s => { s with names := s.names.insert n i }
  return i

partial def wLevel (l : Level) : W Nat := do
  if let some i := (← get).levels[l]? then return i
  let j ← match l with
    | .zero => return 0
    | .mvar _ => throw <| IO.userError "a universe is not determined"
    | .succ a => pure <| Json.mkObj [("succ", toJson (← wLevel a))]
    | .max a b => pure <| Json.mkObj [("max", toJson #[← wLevel a, ← wLevel b])]
    | .imax a b => pure <| Json.mkObj [("imax", toJson #[← wLevel a, ← wLevel b])]
    | .param n => pure <| Json.mkObj [("param", toJson (← wName n))]
  let i := (← get).levels.size
  line (j.setObjVal! "il" i)
  modify fun s => { s with levels := s.levels.insert l i }
  return i

def binder : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

/-- Without annotations: they mean nothing to a kernel, and other kernels do not know them. -/
partial def strip (e : Expr) : StateM (HashMap Expr Expr) Expr := do
  match e with
  | .bvar _ | .sort _ | .const .. | .lit _ | .fvar _ | .mvar _ => return e
  | _ =>
    if let some r := (← get)[e]? then return r
    let r ← match e with
      | .mdata _ a => strip a
      | .app f a => return e.updateApp! (← strip f) (← strip a)
      | .lam _ d b _ => return e.updateLambdaE! (← strip d) (← strip b)
      | .forallE _ d b _ => return e.updateForallE! (← strip d) (← strip b)
      | .letE n d v b _ => return .letE n (← strip d) (← strip v) (← strip b) false
      | .proj s i a => return .proj s i (← strip a)
      | _ => return e
    modify (·.insert e r)
    return r

partial def wExpr (e : Expr) : W Nat := do
  if let some i := (← get).exprs[e]? then return i
  let j ← match e with
    | .fvar _ | .mvar _ => throw <| IO.userError "an expression is not closed"
    | .mdata _ a => return ← wExpr a
    | .bvar i => pure <| Json.mkObj [("bvar", i)]
    | .lit l => pure (literal l)
    | .sort l => pure <| Json.mkObj [("sort", toJson (← wLevel l))]
    | .const n us =>
      pure <| Json.mkObj [("const", Json.mkObj [("name", toJson (← wName n)), ("us", toJson (← us.mapM wLevel))])]
    | .app f a => pure <| Json.mkObj [("app", Json.mkObj [("fn", toJson (← wExpr f)), ("arg", toJson (← wExpr a))])]
    | .lam n d b bi => pure <| Json.mkObj [("lam", Json.mkObj [("name", toJson (← wName n)),
        ("type", toJson (← wExpr d)), ("body", toJson (← wExpr b)), ("binderInfo", binder bi)])]
    | .forallE n d b bi => pure <| Json.mkObj [("forallE", Json.mkObj [("name", toJson (← wName n)),
        ("type", toJson (← wExpr d)), ("body", toJson (← wExpr b)), ("binderInfo", binder bi)])]
    | .letE n d v b _ => pure <| Json.mkObj [("letE", Json.mkObj [("name", toJson (← wName n)),
        ("type", toJson (← wExpr d)), ("value", toJson (← wExpr v)), ("body", toJson (← wExpr b)), ("nondep", false)])]
    | .proj s i a => pure <| Json.mkObj [("proj", Json.mkObj [("typeName", toJson (← wName s)), ("idx", i),
        ("struct", toJson (← wExpr a))])]
  let i := (← get).exprs.size
  line (j.setObjVal! "ie" i)
  modify fun s => { s with exprs := s.exprs.insert e i }
  return i

def wTerm (e : Expr) : W Nat := wExpr ((strip e).run' {})

def wNames (ns : List Name) : W Json := return toJson (← ns.mapM wName)

def common (name : Name) (levels : List Name) (type : Expr) : W (List (String × Json)) := do
  discard <| (levels.map Level.param).mapM wLevel
  return [("name", toJson (← wName name)), ("levelParams", ← wNames levels), ("type", toJson (← wTerm type))]

def hints : ReducibilityHints → Json
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular n => Json.mkObj [("regular", n.toNat)]

def safety : DefinitionSafety → String
  | .unsafe => "unsafe"
  | .safe => "safe"
  | .partial => "partial"

/-- Writes a constant after everything it needs. -/
partial def wConst (c : Name) : W Unit := do
  if (← get).done.contains c || !(← read).mine c then return
  let some ci := (← read).find c | return
  let needs (e : Expr) : W Unit := for n in e.getUsedConstants do wConst n
  let finish : W Unit := modify fun s => { s with done := s.done.insert c }
  match ci with
  | .axiomInfo v =>
    finish
    needs v.type
    line <| Json.mkObj [("axiom", Json.mkObj <| (← common v.name v.levelParams v.type) ++ [("isUnsafe", toJson v.isUnsafe)])]
  | .defnInfo v =>
    finish
    needs v.type; needs v.value
    line <| Json.mkObj [("def", Json.mkObj <| (← common v.name v.levelParams v.type) ++
      [("value", toJson (← wTerm v.value)), ("hints", hints v.hints), ("safety", toJson (safety v.safety)), ("all", ← wNames v.all)])]
  | .opaqueInfo v =>
    finish
    needs v.type; needs v.value
    line <| Json.mkObj [("opaque", Json.mkObj <| (← common v.name v.levelParams v.type) ++
      [("value", toJson (← wTerm v.value)), ("all", ← wNames v.all), ("isUnsafe", toJson v.isUnsafe)])]
  | .thmInfo v =>
    finish
    needs v.type; needs v.value
    line <| Json.mkObj [("thm", Json.mkObj <| (← common v.name v.levelParams v.type) ++
      [("value", toJson (← wTerm v.value)), ("all", ← wNames v.all)])]
  | .quotInfo _ =>
    wConst ``Eq
    for n in [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do
      if let some (.quotInfo v) := (← read).find n then
        modify fun s => { s with done := s.done.insert n }
        let kind := match v.kind with | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
        line <| Json.mkObj [("quot", Json.mkObj <| (← common v.name v.levelParams v.type) ++ [("kind", toJson kind)])]
  | .ctorInfo v => wConst v.induct
  | .recInfo v => for n in v.all do wConst n
  | .inductInfo v =>
    let types ← v.all.filterMapM fun n => do
      match (← read).find n with
      | some (.inductInfo i) => return some i
      | _ => return none
    let ctors ← (types.flatMap (·.ctors)).filterMapM fun n => do
      match (← read).find n with
      | some (.ctorInfo i) => return some i
      | _ => return none
    -- The recursors of a block: one for each type, and `rec_1`, `rec_2`, ... for the nested ones.
    let mut recs := []
    for t in types do
      if let some (.recInfo r) := (← read).find (mkRecName t.name) then recs := recs ++ [r]
    if let some t := types.head? then
      for i in [0:t.numNested] do
        if let some (.recInfo r) := (← read).find ((mkRecName t.name).appendIndexAfter (i + 1)) then recs := recs ++ [r]
    modify fun s => { s with done := (types.map (·.name) ++ ctors.map (·.name) ++ recs.map (·.name)).foldl (·.insert ·) s.done }
    for t in types do needs t.type
    for k in ctors do needs k.type
    for r in recs do
      needs r.type
      for rule in r.rules do needs rule.rhs
    let types ← types.mapM fun t => return Json.mkObj <| (← common t.name t.levelParams t.type) ++
      [("numParams", toJson t.numParams), ("numIndices", toJson t.numIndices), ("all", ← wNames t.all),
        ("ctors", ← wNames t.ctors), ("numNested", toJson t.numNested), ("isRec", toJson t.isRec),
        ("isUnsafe", toJson t.isUnsafe)] ++ flags t
    let ctors ← ctors.mapM fun k => return Json.mkObj <| (← common k.name k.levelParams k.type) ++
      [("induct", toJson (← wName k.induct)), ("cidx", toJson k.cidx), ("numParams", toJson k.numParams),
        ("numFields", toJson k.numFields), ("isUnsafe", toJson k.isUnsafe)]
    let recs' ← recs.mapM fun r => do
      let rules ← r.rules.mapM fun u => return Json.mkObj [("ctor", toJson (← wName u.ctor)),
        ("nfields", toJson u.nfields), ("rhs", toJson (← wTerm u.rhs))]
      return Json.mkObj <| (← common r.name r.levelParams r.type) ++ [("all", ← wNames r.all),
        ("numParams", toJson r.numParams), ("numIndices", toJson r.numIndices), ("numMotives", toJson r.numMotives),
        ("numMinors", toJson r.numMinors), ("rules", toJson rules), ("k", toJson r.k), ("isUnsafe", toJson r.isUnsafe)]
    line <| Json.mkObj [("inductive", Json.mkObj [("types", toJson types), ("ctors", toJson ctors), ("recs", toJson recs')])]

def header : Json :=
  Json.mkObj [("meta", Json.mkObj [
    ("exporter", Json.mkObj [("name", "mantis"), ("version", "1")]),
    ("lean", Json.mkObj [("version", Lean.versionString), ("githash", Lean.githash)]),
    ("format", Json.mkObj [("version", format)])])]

/-- The constants in the files of a module and of what it imports, as far as that is at or below `root`. The rest
of the library is not loaded: a constant that is not found here is one the reader knows. -/
partial def own (root mod : Name) (seen : NameSet) (all : HashMap Name ConstantInfo) :
    IO (NameSet × HashMap Name ConstantInfo) := do
  if seen.contains mod || !root.isPrefixOf mod then return (seen, all)
  let (data, _) ← readModuleData (← findOLean mod)
  let mut seen := seen.insert mod
  let mut all := all
  for i in data.imports do (seen, all) ← own root i.module seen all
  for n in data.constNames, c in data.constants do all := all.insert n c
  return (seen, all)

/-- Writes the constants of all modules at or below `root`: all of them, or what `wanted` needs. -/
def dump (mod root : Name) (wanted : List Name) : IO Unit := do
  let (_, all) ← own root mod {} {}
  -- In an order that does not depend on hashes, so that the same files give the same text.
  let wanted := if wanted.isEmpty then (all.toArray.map (·.1)).qsort Name.lt |>.toList else wanted
  let usable (n : Name) := match all[n]? with
    | some ci => !ci.isUnsafe && !ci.isPartial
    | none => false
  let source : Source := { find := (all[·]?), mine := usable }
  let act : W Unit := do
    line header
    for n in wanted do wConst n
  act.run source |>.run' { text := ← IO.getStdout }

/-! ### Two translations of one program

A translator writes the names of a program into Lean text, where one name can hide another. So there is a second
translation, in which the names of the program are such that nothing else has them. What Lean made of the two has to
be the same, but for these names. Of a proof only the statement is compared. -/

structure Pairs where
  there : HashMap Name Name := {}
  back : HashMap Name Name := {}
  todo : List (Name × Name) := []
  seen : HashSet (Expr × Expr) := {}

abbrev Same := ReaderT (HashMap Name ConstantInfo × HashMap Name ConstantInfo) (StateT Pairs (Except String))

/-- What a term is, for a person who looks for the name that was taken for another one. -/
def named (e : Expr) : String :=
  match e.getAppFn.consumeMData with
  | .const n _ => s!"`{n}`"
  | .bvar _ => "a variable"
  | .proj s i _ => s!"field {i + 1} of `{s}`"
  | .lit (.natVal n) => s!"the number {n}"
  | .lit (.strVal s) => s!"the text {repr s}"
  | .sort _ => "a type"
  | .lam .. => "a function"
  | .forallE .. => "a type of functions"
  | _ => "something else"

/-- `a` stands in the one where `b` stands in the other, and has to do so everywhere. -/
def pair (a b : Name) : Same Unit := do
  let (one, two) ← read
  if a == b && !one.contains a && !two.contains b then return
  let s ← get
  let new := !s.there.contains a && !s.back.contains b
  unless one.contains a && two.contains b && (new || s.there[a]? == some b) do
    throw s!"Lean takes `{a}` where `{b}` is meant"
  if new then
    set { s with there := s.there.insert a b, back := s.back.insert b a, todo := (a, b) :: s.todo }

partial def sameTerm (x y : Expr) : Same Unit := do
  let x := x.consumeMData
  let y := y.consumeMData
  if (← get).seen.contains (x, y) then return
  let differ : Same Unit := throw s!"Lean takes {named x} where {named y} is meant"
  match x, y with
  | .bvar i, .bvar j => unless i == j do throw "Lean takes one variable for another"
  | .sort l, .sort m => unless l == m do differ
  | .lit l, .lit m => unless l == m do differ
  | .const a us, .const b vs => do pair a b; unless us == vs do differ
  | .app f a, .app g b => do
    -- The head first, which says more than the arguments.
    unless f.getAppFn.isConst == g.getAppFn.isConst && x.getAppNumArgs == y.getAppNumArgs do differ
    sameTerm f g
    sameTerm a b
  | .lam _ t b _, .lam _ u c _ => do sameTerm t u; sameTerm b c
  | .forallE _ t b _, .forallE _ u c _ => do sameTerm t u; sameTerm b c
  | .letE _ t v b _, .letE _ u w c _ => do sameTerm t u; sameTerm v w; sameTerm b c
  | .proj s i e, .proj t j f => do pair s t; unless i == j do differ; sameTerm e f
  | _, _ => differ
  modify fun s => { s with seen := s.seen.insert (x, y) }

def sameConstant (x y : ConstantInfo) : Same Unit := do
  let differ : Same Unit := throw "Lean made two different things of it"
  let names (a b : List Name) : Same Unit := do
    unless a.length == b.length do differ
    for (n, m) in a.zip b do pair n m
  unless x.levelParams == y.levelParams do differ
  sameTerm x.type y.type
  match x, y with
  | .defnInfo a, .defnInfo b => sameTerm a.value b.value
  | .opaqueInfo a, .opaqueInfo b => sameTerm a.value b.value
  | .thmInfo _, .thmInfo _ => return
  | .inductInfo a, .inductInfo b => do
    names a.all b.all
    names a.ctors b.ctors
    unless a.numParams == b.numParams && a.numIndices == b.numIndices do differ
  | .ctorInfo a, .ctorInfo b => do
    pair a.induct b.induct
    unless a.cidx == b.cidx && a.numParams == b.numParams && a.numFields == b.numFields do differ
  | .recInfo a, .recInfo b => do
    names a.all b.all
    names (a.rules.map (·.ctor)) (b.rules.map (·.ctor))
    for (r, t) in a.rules.zip b.rules do sameTerm r.rhs t.rhs
  | _, _ => differ

partial def samePairs : Same Unit := do
  let s ← get
  let (a, b) :: rest := s.todo | return
  set { s with todo := rest }
  let (one, two) ← read
  if let (some x, some y) := (one[a]?, two[b]?) then
    try sameConstant x y catch e => throw s!"in `{a}`: {e}"
  samePairs

/-- Why the constants `wanted` of the two modules, and those that they rest on, are not the same. -/
def same (one two : HashMap Name ConstantInfo) (wanted : List (Name × Name)) : Except String Unit :=
  (do for (a, b) in wanted do
        unless one.contains a && two.contains b do throw s!"there is no `{a}`"
        pair a b
      samePairs : Same Unit) (one, two) |>.run' {}

def constantsOf (mod : Name) : IO (HashMap Name ConstantInfo) := do
  let (data, _) ← readModuleData (← findOLean mod)
  return data.constNames.zip data.constants |>.foldl (fun all (n, c) => all.insert n c) {}

/-! ### What a program uses of the library of a translator

That library says in Lean what the library of the language does, and a proof is about the program only as far as this is
right. So a program may use only what has been compared with the original. The walk is the one that made the list, in
`compare/uses.lean` of `mantis-aeneas`: everything that a function rests on, directly or through other parts of the
program, but for theorems, which do not change what it does.

Some of it agrees with Rust for one program and not for another. That is looked at in the terms. -/

/-- Whether there is one of these texts in a part of the name. -/
def says (n : Name) (texts : List String) : Bool :=
  n.components.any fun c => texts.any fun t => (c.toString.splitOn t).length > 1

def signed : List String := ["I8", "I16", "I32", "I64", "I128", "Isize"]

/-- A machine number that is written out, or a constant of the program that is one. -/
partial def numberOf (env : Environment) (own : Name → Bool) (e : Expr) : Option Int := do
  let e := e.consumeMData
  let .const n _ := e.getAppFn | none
  if own n then
    guard e.isConst
    numberOf env own (← (← env.find? n).value?)
  else
    guard (n matches .str _ "ofInt" && e.getAppNumArgs == 2)
    (e.getArg! 0).consumeMData.int?

/-- The term without what is fine in it. `fine` gives for that what is to be looked at further. -/
partial def without (fine : Expr → Option (List Expr)) (e : Expr) : Expr :=
  e.replace fun e => (fine e).map fun rest => mkAppN (.sort .zero) (rest.map (without fine)).toArray

/-- `x % y` for signed numbers, where `y` is a number that is known and is not -1. -/
def fineRemainder (env : Environment) (own : Name → Bool) (e : Expr) : Option (List Expr) := do
  guard (e.isAppOfArity ``HMod.hMod 6 && (e.getArg! 3).getAppFn.isConstOf `Aeneas.Std.instHModIScalarResult)
  guard ((← numberOf env own (e.getArg! 5)) != -1)
  return [e.getArg! 4]

/-- Functions that ask an `impl` of the program in another way than Rust's library does, where in their arguments it
stands, and what they are called in Rust. -/
def asksOtherwise : List (Name × Nat × String) := [
  (`Aeneas.Std.core.slice.Slice.contains, 1, "contains"),
  (`Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next, 2, "step_by"),
  (`Aeneas.Std.core.iter.traits.iterator.IteratorStepBy, 2, "step_by")]

/-- What a definition of the program has in it for which the translation is not what Rust does. -/
def otherwise (env : Environment) (own : Name → Bool) (c : ConstantInfo) : Option String := Id.run do
  let terms := c.type :: (c.value? (allowOpaque := true)).toList
  let used := terms.foldl (init := (#[] : Array Name)) fun all e => all ++ e.getUsedConstants
  let left (n : Name) (fine : Expr → Option (List Expr)) :=
    used.contains n && terms.any fun e => (without fine e).getUsedConstants.contains n
  if left `Aeneas.Std.instHModIScalarResult (fineRemainder env own) then
    return some "takes the remainder of signed numbers. For the smallest number and -1 Rust panics, and in the \
      translation it is 0. So after `%` there has to be a number that is written out, or a constant that is one, and \
      not -1. Or use unsigned numbers"
  if used.any fun n => n matches .str _ "checked_rem" && says n ("IScalar" :: signed) then
    return some "uses `checked_rem` of signed numbers. For the smallest number and -1 it is `None` in Rust, and 0 in the \
      translation. Use unsigned numbers"
  let back (n : Name) := !own n && (says n ["DoubleEnded"] || n.components.any [`next_back, `Rev, `rev].contains)
  if used.any (says · ("IScalarStep" :: signed.map ("Step" ++ ·))) && used.any back then
    return some "goes through a range of signed numbers from its end. In Rust that works below 0 too, and in the \
      translation it is a panic there. Use a range of unsigned numbers, or a loop that counts down"
  -- A type of the program may stand there, and what a generic function gets is not known.
  let foreign (e : Expr) := e.hasLooseBVars || e.getUsedConstants.any fun n =>
    own n && !(env.find? n).any (·.type.getForallBody.isSort)
  for (f, i, rust) in asksOtherwise do
    let fine (e : Expr) := if e.isAppOf f && e.getAppNumArgs > i && !foreign (e.getArg! i) then some e.getAppArgs.toList
      else none
    if left f fine then
      return some s!"uses `{rust}` with something that has an `impl` in the program, or in a generic function. Rust asks \
        such an `impl` in another way than the translation does. Write a loop"
  return none

/-- Why the functions `wanted` of the module `mod`, which was made of a program, may not do what they do there. `known`
is what has been compared of `library`. -/
def uses (env : Environment) (mod library : Name) (known : NameSet) (wanted : List Name) : Option String := Id.run do
  let within (n : Name) := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
  let own (n : Name) := within n == some mod
  let mut seen : NameSet := {}
  -- What is still to be looked at, and the function to name for it: Lean itself makes `f.match_1`.
  let mut next := wanted.map fun f => (f, f)
  repeat
    let (n, above) :: rest := next | break
    next := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    let f := if n.isInternalDetail then above else n
    if let some why := otherwise env own c then return s!"`{f}` {why}."
    for p in c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      if own p then next := (p, f) :: next
      else if (within p).any (·.getRoot == library) && !known.contains p && !(env.find? p matches some (.thmInfo _)) then
        return s!"`{f}` uses `{p.replacePrefix `Aeneas.Std .anonymous}`. Mantis has not compared what the translation \
          says about it with Rust's own. Write it without, for example with a loop of your own."
  return none

/-! ### Reading -/

structure In where
  names : Array Name := #[.anonymous]
  levels : Array Level := #[.zero]
  exprs : Array Expr := #[]

abbrev R := StateRefT In (ExceptT String IO)

def field (j : Json) (k : String) (α) [FromJson α] : R α :=
  match j.getObjValAs? α k with
  | .ok a => return a
  | .error e => throw s!"the export is damaged at {k}: {e}"

def rName (i : Nat) : R Name := do
  let some n := (← get).names[i]? | throw s!"the export has no name {i}"
  return n
def rLevel (i : Nat) : R Level := do
  let some n := (← get).levels[i]? | throw s!"the export has no universe {i}"
  return n
def rExpr (i : Nat) : R Expr := do
  let some n := (← get).exprs[i]? | throw s!"the export has no expression {i}"
  return n
def nameAt (j : Json) (k : String) : R Name := do rName (← field j k Nat)
def exprAt (j : Json) (k : String) : R Expr := do rExpr (← field j k Nat)
def namesAt (j : Json) (k : String) : R (List Name) := do (← field j k (List Nat)).mapM rName

def rBinder (j : Json) : R BinderInfo := do
  match ← field j "binderInfo" String with
  | "default" => return .default
  | "implicit" => return .implicit
  | "strictImplicit" => return .strictImplicit
  | "instImplicit" => return .instImplicit
  | s => throw s!"the export has a binder {s}"

def pushName (j : Json) (n : Name) : R Unit := do
  unless (← field j "in" Nat) == (← get).names.size do throw "the names of the export are out of order"
  modify fun s => { s with names := s.names.push n }
def pushLevel (j : Json) (l : Level) : R Unit := do
  unless (← field j "il" Nat) == (← get).levels.size do throw "the universes of the export are out of order"
  modify fun s => { s with levels := s.levels.push l }
def pushExpr (j : Json) (e : Expr) : R Unit := do
  unless (← field j "ie" Nat) == (← get).exprs.size do throw "the expressions of the export are out of order"
  modify fun s => { s with exprs := s.exprs.push e }

def rConst (j : Json) : R ConstantVal :=
  return { name := ← nameAt j "name", levelParams := ← namesAt j "levelParams", type := ← exprAt j "type" }

/-- A line of an export. `none` for one that only names a part of a declaration. -/
def rLine (j : Json) : R (Option Declaration) := do
  let .obj o := j | throw "a line of the export is no object"
  let some (key, body) := o.toList.find? (fun (k, _) => k != "in" && k != "il" && k != "ie") | throw "a line of the export is empty"
  match key with
  | "meta" => return none
  | "str" => pushName j (.str (← nameAt body "pre") (← field body "str" String)); return none
  | "num" => pushName j (.num (← nameAt body "pre") (← field body "i" Nat)); return none
  | "succ" => pushLevel j (.succ (← rLevel (← field j "succ" Nat))); return none
  | "param" => pushLevel j (.param (← rName (← field j "param" Nat))); return none
  | "max" | "imax" =>
    let [a, b] ← field j key (List Nat) | throw "a universe of the export is damaged"
    let (a, b) := (← rLevel a, ← rLevel b)
    pushLevel j (if key == "max" then .max a b else .imax a b)
    return none
  | "bvar" => pushExpr j (.bvar (← field j "bvar" Nat)); return none
  | "sort" => pushExpr j (.sort (← rLevel (← field j "sort" Nat))); return none
  | "natVal" =>
    let some n := (← field j "natVal" String).toNat? | throw "a number of the export is damaged"
    pushExpr j (.lit (.natVal n)); return none
  | "strVal" => pushExpr j (.lit (.strVal (← field j "strVal" String))); return none
  | "const" => pushExpr j (.const (← nameAt body "name") (← (← field body "us" (List Nat)).mapM rLevel)); return none
  | "app" => pushExpr j (.app (← exprAt body "fn") (← exprAt body "arg")); return none
  | "lam" => pushExpr j (.lam (← nameAt body "name") (← exprAt body "type") (← exprAt body "body") (← rBinder body)); return none
  | "forallE" =>
    pushExpr j (.forallE (← nameAt body "name") (← exprAt body "type") (← exprAt body "body") (← rBinder body)); return none
  | "letE" =>
    pushExpr j (.letE (← nameAt body "name") (← exprAt body "type") (← exprAt body "value") (← exprAt body "body") false)
    return none
  | "proj" => pushExpr j (.proj (← nameAt body "typeName") (← field body "idx" Nat) (← exprAt body "struct")); return none
  | "axiom" => return some (.axiomDecl { ← rConst body with isUnsafe := ← field body "isUnsafe" Bool })
  | "thm" => return some (.thmDecl { ← rConst body with value := ← exprAt body "value", all := ← namesAt body "all" })
  | "opaque" =>
    return some (.opaqueDecl { ← rConst body with
      value := ← exprAt body "value", all := ← namesAt body "all", isUnsafe := ← field body "isUnsafe" Bool })
  | "def" =>
    let safety ← match ← field body "safety" String with
      | "safe" => pure DefinitionSafety.safe
      | "partial" => pure .partial
      | _ => pure .unsafe
    let h ← field body "hints" Json
    let hints ← match h with
      | .str "opaque" => pure ReducibilityHints.opaque
      | .str "abbrev" => pure .abbrev
      | _ => pure (.regular (← field h "regular" Nat).toUInt32)
    return some (.defnDecl { ← rConst body with
      value := ← exprAt body "value", hints, safety, all := ← namesAt body "all" })
  | "inductive" =>
    let types ← field body "types" (List Json)
    let ctors ← (← field body "ctors" (List Json)).mapM fun c => return (← nameAt c "induct", ← rConst c)
    let some first := types.head? | throw "an inductive type of the export is empty"
    if ← types.anyM (field · "isUnsafe" Bool) then throw "an inductive type is unsafe"
    let types' : List InductiveType ← types.mapM fun t => do
      let c ← rConst t
      let own := ctors.filterMap fun (i, k) => if i == c.name then some { name := k.name, type := k.type } else none
      return inductiveType c.name c.type own (← wantedFlags.mapM (field t · Bool))
    return some (.inductDecl (← namesAt first "levelParams") (← field first "numParams" Nat) types' false)
  | k =>
    let some l := readLiteral k body | throw s!"the export has a line of the unknown kind {k}"
    pushExpr j (.lit l)
    return none

/-! ### Judging -/

/-- What came out. `forbidden` is for what no honest candidate does. -/
inductive Stop where
  | forbidden (what : String)
  | failed (what : String)
  | broken (what : String)

abbrev J := ExceptT Stop IO

def refusal (e : Kernel.Exception) : IO String := do
  let s ← (e.toMessageData {}).toString
  return if s.length > 4000 then (s.take 4000).toString ++ " ..." else s

/-- Everything goes through here: the kernel, with all its checks and with no limits of ours. -/
def add (env : Kernel.Environment) (d : Declaration) : IO (Except String Kernel.Environment) := do
  match env.addDeclCore 0 0 d none with
  | .ok e => return .ok e
  | .error e => return .error (← refusal e)

/-- Names that the kernel uses itself, or this program. -/
def badName (n : Name) : Bool :=
  n.isAnonymous || n.getRoot == `Mantis || n.components.any fun c =>
    match c with
    | .str _ s => s.startsWith "_kernel_fresh"
    | _ => false

/-- The library can hold a lemma that the elaborator, which sees only what a module makes public, makes anew. -/
def known (env : Kernel.Environment) (d : Declaration) : Bool :=
  match d with
  | .thmDecl v => match env.find? v.name with
    | some (.thmInfo w) => v.levelParams == w.levelParams && v.type == w.type
    | _ => false
  | .defnDecl v => match env.find? v.name with
    | some (.defnInfo w) => v.levelParams == w.levelParams && v.type == w.type && v.value == w.value
    | _ => false
  | _ => false

def blockNames (ts : List InductiveType) : List Name :=
  ts.flatMap fun t => t.name :: t.ctors.map (·.name)

structure Rules where
  axioms : List Name
  anyDefinition : Bool

def readInto (env : Kernel.Environment) (text : String) (ofCandidate : Bool) (rules : Rules) : J Kernel.Environment := do
  let who := if ofCandidate then "the candidate" else "the specification"
  let mut env := env
  let mut st : In := {}
  for l in text.splitOn "\n" do
    if l.isEmpty then continue
    let j ← match Json.parse l with
      | .ok j => pure j
      | .error e => throw (.broken s!"the export of {who} is damaged: {e}")
    let (d, st') ← match ← ((rLine j).run st).run with
      | .ok r => pure r
      | .error e => throw (.broken s!"{e} ({who})")
    st := st'
    let some d := d | continue
    let names := match d with
      | .inductDecl _ _ ts _ => blockNames ts
      | d => d.getNames
    for n in names do
      if badName n then throw (.forbidden s!"a declaration of {who} has the reserved name {n}")
    if known env d then continue
    match d with
    | .axiomDecl v =>
      if v.isUnsafe || !rules.axioms.contains v.name then
        throw (.forbidden s!"{who} rests on the axiom {v.name}, which is not allowed")
      if ofCandidate then throw (.forbidden s!"the candidate declares the axiom {v.name}")
    | .opaqueDecl v =>
      if ofCandidate then
        throw (.forbidden s!"{v.name} is opaque (`partial` or `opaque`): what it does cannot be known from its definition")
      if v.isUnsafe then throw (.forbidden s!"{v.name} is unsafe")
    | .defnDecl v =>
      if v.safety != .safe then throw (.forbidden s!"{v.name} is unsafe or partial")
    | _ => pure ()
    match ← add env d with
    | .ok e => env := e
    | .error e =>
      let what := s!"the kernel refuses {names.head?.getD .anonymous}: {e}"
      throw (if ofCandidate then .forbidden what else .broken what)
  return env

/-- All constants a constant rests on, itself too. With `run`, only what a program made of it would compute with:
theorems are not followed. -/
partial def closure (env : Kernel.Environment) (run : Bool) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some ci := env.find? n | return
  match ci with
  | .thmInfo _ => if run then return
  | _ => pure ()
  unless run do for c in ci.type.getUsedConstants do closure env run c
  if let some v := ci.value? (allowOpaque := true) then for c in v.getUsedConstants do closure env run c
  match ci with
  | .inductInfo i => unless run do for c in i.ctors do closure env run c
  | .ctorInfo i => unless run do closure env run i.induct
  | .recInfo i => unless run do for c in i.all do closure env run c
  | _ => pure ()

def axiomsOf (env : Kernel.Environment) (names : NameSet) : List Name :=
  names.toList.filter fun n => match env.find? n with | some (.axiomInfo _) => true | _ => false

/-- What a kernel would compute by running compiled code instead of the definition. -/
def compiled : List Name := [`Lean.reduceBool, `Lean.reduceNat, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

/-- What a program cannot be made of, or what may never end. -/
def notRun : List Name :=
  [``Classical.choice, `Lean.Order.fix, `Lean.Order.monotone, `Lean.Order.lfp, `Lean.Order.gfp, `Lean.Loop.forIn.loop]

/-- The fields of the structure, in order: name and type, the earlier ones as loose variables. -/
partial def fields : Expr → List (Name × Expr)
  | .forallE n t b _ => (n, t) :: fields b
  | _ => []

structure Field where
  name : String
  proof : Bool
  axioms : List Name
  millis : Nat

def required (env : Kernel.Environment) : J (Name × List (Name × Expr)) := do
  let some (.inductInfo i) := env.find? `Spec.Required
    | throw (.broken "Spec.lean has to define `structure Spec.Required`, with a field for each thing that is asked for")
  unless i.levelParams.isEmpty && i.numParams == 0 && i.numIndices == 0 && !i.isRec && i.all.length == 1 do
    throw (.broken "Spec.Required must be a structure without parameters")
  let [c] := i.ctors | throw (.broken "Spec.Required must be a structure")
  let some (.ctorInfo k) := env.find? c | throw (.broken "Spec.Required has no constructor")
  let fs := fields k.type
  if fs.isEmpty then throw (.broken "Spec.Required asks for nothing: it has no fields")
  return (c, fs)

def checkAxioms (env : Kernel.Environment) (rules : Rules) (what : String) (names : NameSet) : J (List Name) := do
  for n in compiled do
    if names.contains n then throw (.forbidden s!"{what} trusts compiled code ({n}), as `native_decide` does")
  let found := axiomsOf env names
  if found.contains ``sorryAx then throw (.failed s!"{what} rests on a `sorry`: it is not finished")
  for a in found do
    unless rules.axioms.contains a do throw (.forbidden s!"{what} rests on the axiom {a}, which is not allowed")
  return found

/-- Whether a field is a claim: the projection to it is a theorem only if its type is a proposition. -/
def isClaim (env : Kernel.Environment) (n : Name) : IO Bool := do
  let some p := env.find? (`Spec.Required ++ n) | return false
  let value := .lam `r (mkConst `Spec.Required) (.app (mkConst p.name) (.bvar 0)) .default
  return (← add env (.thmDecl { name := `Mantis.claim, levelParams := [], type := p.type, value })) matches .ok _

def judgeSpec (env : Kernel.Environment) (rules : Rules) : J (List Name) := do
  discard <| required env
  let ((), names) := (closure env false `Spec.Required).run {}
  checkAxioms env rules "the specification" names

def judge (env : Kernel.Environment) (rules : Rules) : J (Kernel.Environment × List Field) := do
  let (ctor, fs) ← required env
  let mut env := env
  let mut given : Array Expr := #[]
  let mut out := []
  for (n, t) in fs do
    let start ← IO.monoMsNow
    let sol := `Solution ++ n
    let some ci := env.find? sol | throw (.failed s!"{sol} is missing")
    unless ci.levelParams.isEmpty do
      throw (.failed s!"{sol} has universe parameters ({ci.levelParams}); write its types with fixed universes, such as Type")
    let type := t.instantiateRev given
    let value := mkConst sol
    let name := `Mantis.check ++ n
    -- The kernel accepts a theorem only if its type is a proposition, so it also says which of the two this is.
    let (env', proof) ← match ← add env (.thmDecl { name, levelParams := [], type, value }) with
      | .ok e => pure (e, true)
      | .error _ =>
        match ← add env (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }) with
        | .ok e => pure (e, false)
        | .error e => throw (.failed s!"{sol} does not have the type that Spec.Required asks for: {e}")
    env := env'
    let ((), names) := (closure env false name).run {}
    let axioms ← checkAxioms env rules s!"{sol}" names
    unless proof || rules.anyDefinition do
      let ((), run) := (closure env true sol).run {}
      for b in notRun do
        if run.contains b then
          throw (.failed s!"{sol} cannot be run, or may not end: it computes with {b}. Give a definition that computes.")
    given := given.push value
    out := { name := toString n, proof, axioms, millis := (← IO.monoMsNow) - start } :: out
  let whole := mkAppN (mkConst ctor) given
  let final (t : Bool) : Declaration :=
    let c : ConstantVal := { name := `Mantis.solution, levelParams := [], type := mkConst `Spec.Required }
    if t then .thmDecl { c with value := whole }
    else .defnDecl { c with value := whole, hints := .abbrev, safety := .safe }
  env ← match ← add env (final true) with
    | .ok e => pure e
    | .error _ => match ← add env (final false) with
      | .ok e => pure e
      | .error e => throw (.failed s!"the parts do not make up Spec.Required: {e}")
  return (env, out.reverse)

/-- Everything `Mantis.solution` rests on, down to nothing, for a kernel that is not Lean's. -/
def exportAll (env : Kernel.Environment) (path : System.FilePath) : IO Unit :=
  IO.FS.withFile path .write fun h => do
    let source : Source := { find := env.find?, mine := fun _ => true }
    let act : W Unit := do
      line header
      -- Literals stand for these, also where no term names them.
      for n in literals do wConst n
      wConst `Mantis.solution
    act.run source |>.run' { text := .ofHandle h }

def answer (r : Except Stop (List (String × Json))) : IO UInt32 := do
  let j := match r with
    | .ok l => Json.mkObj (("result", "accepted") :: l)
    | .error (.forbidden w) => Json.mkObj [("result", "forbidden"), ("what", w)]
    | .error (.failed w) => Json.mkObj [("result", "failed"), ("what", w)]
    | .error (.broken w) => Json.mkObj [("result", "broken"), ("what", w)]
  IO.println j.compress
  return 0

def strings (j : Json) (k : String) : IO (List String) :=
  IO.ofExcept (j.getObjValAs? (List String) k)

/-- The parts of a text between lines `---`. -/
def parts (lines : List String) : List (List String) :=
  let (last, done) := lines.foldl (init := ([], [])) fun (now, done) l =>
    if l == "---" then ([], now.reverse :: done) else (l :: now, done)
  (last.reverse :: done).reverse

/-- Input: a line of JSON with the rules, the export of the specification, a line `---`, that of the candidate.
Between the two, with one more `---`, may stand what was made from a program of the candidate by a translator: its
declarations come first, so the candidate cannot replace them. -/
def judgeMain (specOnly : Bool) (full : Option System.FilePath) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  let some (first, rest) := (match input.splitOn "\n" with | a :: r => some (a, r) | [] => none) | return 2
  let j ← IO.ofExcept (Json.parse first)
  let rules : Rules :=
    { axioms := (← strings j "axioms").map String.toName, anyDefinition := ← IO.ofExcept (j.getObjValAs? Bool "noncomputable") }
  let imports := (← strings j "imports").toArray.map fun s => { module := s.toName : Import }
  let all := parts rest
  let base ← importModules imports {} (trustLevel := 0) (loadExts := false) (level := .private)
  let act : J (List (String × Json)) := do
    let spec :: rest := all | throw (.broken "there is no specification")
    let mut e ← readInto base.toKernelEnv ("\n".intercalate spec) false rules
    let own ← judgeSpec e rules
    if specOnly then
      let fs ← (← required e).2.mapM fun (n, _) => return Json.mkObj [("name", toString n), ("proof", ← isClaim e n)]
      return [("fields", toJson fs), ("axioms", toJson (own.map toString))]
    unless rest.length == 1 || rest.length == 2 do throw (.broken "the input has the wrong number of parts")
    for part in rest do e ← readInto e ("\n".intercalate part) true rules
    let (env, fs) ← judge e rules
    if let some p := full then exportAll env p
    return [("fields", toJson <| fs.map fun f => Json.mkObj [("name", f.name), ("proof", f.proof),
      ("axioms", toJson (f.axioms.map toString)), ("millis", f.millis)])]
  answer (← act.run)

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | "export" :: mod :: root :: wanted => Gate.dump mod.toName root.toName (wanted.map String.toName); return 0
  | ["same", one, two] =>
    let wanted := (← (← IO.getStdin).readToEnd).splitOn "\n" |>.filterMap fun l =>
      match l.splitOn " " with
      | [a, b] => some (a.toName, b.toName)
      | _ => none
    if let .error e := same (← constantsOf one.toName) (← constantsOf two.toName) wanted then IO.println e
    return 0
  | ["uses", mod, library] =>
    -- The list, a line `---`, and the functions that the claims are about.
    let [known, wanted] := parts ((← (← IO.getStdin).readToEnd).splitOn "\n") | return 2
    let own := mod.toName
    let env ← importModules #[{ module := own }] {} (trustLevel := 1024) (loadExts := false) (level := .private)
    let names (l : List String) := l.filter (· != "") |>.map String.toName
    for n in names wanted do unless env.contains n do throw (.userError s!"there is no {n}")
    if let some why := uses env own library.toName (.ofList (names known)) (names wanted) then IO.println why
    return 0
  | ["judge"] => judgeMain false none
  | ["judge", path] => judgeMain false (some path)
  | ["judge-spec"] => judgeMain true none
  | _ => IO.eprintln "usage: export MODULE ROOT [NAME ...] | same MODULE MODULE | uses MODULE LIBRARY | judge [EXPORT] | \
    judge-spec"; return 2

end Gate
