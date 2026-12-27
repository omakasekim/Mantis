/-
Reads one file of a candidate the way Lean does and says, as JSON, which goals are open in it: where there is
an error, at each `sorry`, in a line, or after a tactic. It shows of a goal what somebody needs who has to
prove it: the target, the hypotheses that have to do with it, and the definitions it speaks of.

Nothing here decides about a proof. It runs code of the candidate, so it runs in the sandbox.
-/
import Lean

open Lean Meta Elab

namespace Probe

structure Goal where
  name : String
  hyps : Array String
  /-- Hypotheses that are there but seem to have nothing to do with the target. -/
  omitted : Array String
  target : String
  uses : Array String
  deriving ToJson

structure Place where
  line : Nat
  column : Nat
  kind : String
  message : String := ""
  goals : Array Goal
  deriving ToJson

def cut (n : Nat) (s : String) : String := if s.length ≤ n then s else (s.take n).toString ++ " ..."

def showType (e : Expr) : MetaM String := do
  return cut 2000 (toString (← ppExpr (← instantiateMVars e)))

def ofUs (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some i => match env.header.moduleNames[i]? with
    | some m => m.getRoot == `Spec || m.getRoot == `Solution
    | none => false

/-- What a constant is, in a few lines. -/
def describe (c : Name) : MetaM (Option String) := do
  let some ci := (← getEnv).find? c | return none
  let sig := toString (← PrettyPrinter.ppSignature c).fmt
  match ci with
  | .defnInfo _ =>
    if ← isProp ci.type then return some s!"theorem {sig}"
    let eqs ← try pure ((← getEqnsFor? c).getD #[]) catch _ => pure #[]
    let mut out := s!"def {sig}"
    for e in eqs.toList.take 8 do
      let t ← forallTelescope (← getConstInfo e).type fun _ b => showType b
      out := out ++ "\n  " ++ cut 600 t
    return some out
  | .inductInfo i =>
    let mut out := s!"inductive {sig}"
    for k in i.ctors.take 12 do out := out ++ s!"\n  | {toString (← PrettyPrinter.ppSignature k).fmt}"
    return some out
  | .thmInfo _ => return some s!"theorem {sig}"
  | _ => return some sig

/-- The hypotheses that matter for a target: everything its terms are built from, and each proposition that says
something about a variable among these. If the target is `False`, all propositions do. -/
def relevant (target : Expr) (named : NameSet) : MetaM FVarIdSet := do
  let lctx ← getLCtx
  let mut inside : FVarIdSet := {}
  -- Backwards: a variable depends only on earlier ones.
  let grow (start : FVarIdSet) : MetaM FVarIdSet := do
    let mut s := start
    for d in lctx.decls.toList.reverse.filterMap id do
      if s.contains d.fvarId then
        let mut e := collectFVars {} (← instantiateMVars d.type)
        if let some v := d.value? then e := collectFVars e (← instantiateMVars v)
        for f in e.fvarSet do s := s.insert f
    return s
  for f in (collectFVars {} (← instantiateMVars target)).fvarSet do inside := inside.insert f
  for d in lctx do if named.contains d.userName then inside := inside.insert d.fvarId
  inside ← grow inside
  let all := (← whnfR target).isFalse
  let mut more := inside
  for d in lctx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then
      let vars := (collectFVars {} (← instantiateMVars d.type)).fvarSet
      -- Types and instances are in everything; sharing one of them means nothing.
      let mut shares := all || vars.isEmpty
      for v in vars do
        if inside.contains v then
          let t ← v.getType
          unless (← whnfR t).isSort || (← isClass? t).isSome do shares := true
      if shares then more := more.insert d.fvarId
  grow more

def goalOf (g : MVarId) (named : NameSet) : MetaM Goal := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let keep ← relevant target named
  let mut hyps := #[]
  let mut omitted := #[]
  let mut consts : Array Name := target.getUsedConstants
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let name := toString d.userName.eraseMacroScopes
    let name := if d.userName.hasMacroScopes then name ++ "✝" else name
    unless keep.contains d.fvarId do
      omitted := omitted.push name
      continue
    let type ← instantiateMVars d.type
    consts := consts ++ type.getUsedConstants
    let value ← match d.value? with
      | some v => pure s!" := {← showType v}"
      | none => pure ""
    hyps := hyps.push s!"{name} : {← showType type}{value}"
  let mut uses := #[]
  let mut seen : NameSet := {}
  for c in consts do
    if seen.contains c || uses.size ≥ 8 then continue
    seen := seen.insert c
    if ofUs (← getEnv) c && !c.isInternalDetail then
      if let some s ← (try describe c catch _ => pure none) then uses := uses.push (cut 2500 s)
  let tag ← g.getTag
  return { name := if tag.isAnonymous then "" else toString tag.eraseMacroScopes, hyps, omitted, target := ← showType target, uses }

/-- The goals in a message, each with its context. -/
partial def goalsIn (n : NamingContext) (c : Option MessageDataContext) (d : MessageData) :
    BaseIO (Array (MessageDataContext × NamingContext × MVarId)) := do
  match d with
  | .ofGoal g => return match c with | some c => #[(c, n, g)] | none => #[]
  | .withContext c d => goalsIn n (some c) d
  | .withNamingContext n d => goalsIn n c d
  | .nest _ d | .group d | .tagged _ d | .ofWidget _ d | .ofOriginatingSyntax _ d => goalsIn n c d
  | .compose a b => return (← goalsIn n c a) ++ (← goalsIn n c b)
  | .trace _ d ds =>
    let mut all ← goalsIn n c d
    for d in ds do all := all ++ (← goalsIn n c d)
    return all
  | .ofLazy f _ =>
    let some c' := c | return #[]
    let dyn ← f (some { env := c'.env, mctx := c'.mctx, lctx := c'.lctx, opts := c'.opts,
                            currNamespace := n.currNamespace, openDecls := n.openDecls })
    let some d := dyn.get? MessageData | return #[]
    goalsIn n c d
  | .ofFormatWithInfos _ => return #[]

def runMeta (env : Environment) (mctx : MetavarContext) (lctx : LocalContext) (opts : Options) (n : NamingContext)
    (x : MetaM α) : IO α := do
  let ((a, _), _) ← (x.run { lctx } { mctx }).toIO
    { fileName := "", fileMap := default, options := opts, currNamespace := n.currNamespace, openDecls := n.openDecls,
      maxHeartbeats := 200000 * 1000, maxRecDepth := 4096 }
    { env, ngen := { namePrefix := `_probe } }
  return a

/-- Words of a failed tactic, so that a hypothesis it names is shown. -/
def wordsIn (stx : Syntax) : NameSet := Id.run do
  let mut s : NameSet := {}
  for i in stx.topDown do if let .ident _ _ n _ := i then s := s.insert n
  return s

structure Node where
  ctx : ContextInfo
  info : TacticInfo
  first : String.Pos.Raw
  last : String.Pos.Raw

def nodes (trees : PersistentArray InfoTree) : Array Node := Id.run do
  let mut all := #[]
  for t in trees do
    all := t.foldInfo (init := all) fun ctx i all => match i with
      | .ofTacticInfo info => match info.stx.getPos? true, info.stx.getTailPos? true with
        | some first, some last => all.push { ctx, info, first, last }
        | _, _ => all
      | _ => all
  return all

def nodeGoals (n : Node) (after : Bool) : IO (Array Goal) := do
  let (mctx, goals) := if after then (n.info.mctxAfter, n.info.goalsAfter) else (n.info.mctxBefore, n.info.goalsBefore)
  (goals.take 8).toArray.mapM fun g =>
    runMeta n.ctx.env mctx {} n.ctx.options { currNamespace := n.ctx.currNamespace, openDecls := n.ctx.openDecls }
      (goalOf g (wordsIn n.info.stx))

unsafe def main (args : List String) : IO UInt32 := do
  let file :: module :: mode :: rest := args | IO.eprintln "usage: FILE MODULE MODE [LINE [COLUMN]]"; return 2
  let num (i : Nat) : Nat := (rest[i]?.bind String.toNat?).getD 0
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let text ← IO.FS.readFile file
  let input := Parser.mkInputContext text file
  let opts : Options := Elab.async.set {} false
  let (header, parser, log) ← Parser.parseHeader input
  let (env, log) ← processHeader header opts log input
  if log.hasErrors then IO.eprintln "the header has errors"; return 3
  let state := Command.mkState (env.setMainModule module.toName) log opts
  let state := { state with infoState.enabled := true }
  let s ← IO.processCommands input parser state
  let map := input.fileMap
  let all := nodes s.commandState.infoState.trees
  let mut out : Array Place := #[]
  let errors := s.commandState.messages.toList.filter fun m => m.severity == .error
  match mode with
  | "errors" | "within" =>
    let (l0, l1) := if mode == "within" then (num 0, num 1) else (0, text.length + 1)
    for m in errors do
      if out.size ≥ 6 then break
      if m.pos.line < l0 || m.pos.line > l1 then continue
      let found ← goalsIn { currNamespace := .anonymous, openDecls := [] } none m.data
      -- The tactic it is about, for the names in it: the smallest one around the place.
      let at_ := map.ofPosition m.pos
      let near := all.filter fun n => n.first ≤ at_ && at_ < n.last
      let stx := near.foldl (init := none) fun (b : Option Node) n =>
        match b with | some b => if n.last.byteIdx - n.first.byteIdx ≤ b.last.byteIdx - b.first.byteIdx then some n else some b | none => some n
      let named := (stx.map fun n => wordsIn n.info.stx).getD {}
      let mut goals := #[]
      for (c, n, g) in found.toList.take 4 do
        goals := goals.push (← runMeta c.env c.mctx c.lctx c.opts n (goalOf g named))
      if goals.isEmpty then if let some n := stx then goals := (← nodeGoals n false).take 1
      out := out.push { line := m.pos.line, column := m.pos.column, kind := "error", message := cut 3000 (← m.data.toString), goals }
  | "holes" =>
    for n in all do
      if n.info.stx.isOfKind ``Parser.Tactic.tacticSorry || n.info.stx.isOfKind ``Parser.Tactic.tacticAdmit then
        let p := map.toPosition n.first
        unless out.any fun q => q.line == p.line && q.column == p.column do
          out := out.push { line := p.line, column := p.column, kind := "tactic", goals := (← nodeGoals n false).take 1 }
    for t in s.commandState.infoState.trees do
      let terms := t.foldInfo (init := #[]) fun ctx i a => match i with
        | .ofTermInfo i => if i.stx.isOfKind ``Parser.Term.sorry then a.push (ctx, i) else a
        | _ => a
      for (ctx, i) in terms do
        let some pos := i.stx.getPos? true | continue
        let p := map.toPosition pos
        if out.any fun q => q.line == p.line && q.column == p.column then continue
        let goal ← runMeta ctx.env ctx.mctx i.lctx ctx.options { currNamespace := ctx.currNamespace, openDecls := ctx.openDecls } do
          let t ← match i.expectedType? with | some t => pure t | none => inferType i.expr
          goalOf (← mkFreshExprSyntheticOpaqueMVar t).mvarId! {}
        out := out.push { line := p.line, column := p.column, kind := "term", goals := #[goal] }
    out := out.qsort fun a b => a.line < b.line || a.line == b.line && a.column < b.column
  | "line" =>
    -- The state before the first tactic that starts in the line, or else the one the line is in the middle of.
    let line := num 0
    let start := map.lineStart line
    let stop := map.lineStart (line + 1)
    let inLine := all.filter fun n => start ≤ n.first && n.first < stop
    let best := inLine.foldl (init := none) fun (b : Option Node) n =>
      match b with | some b => if n.first < b.first || n.first == b.first && n.last ≥ b.last then some n else some b | none => some n
    let around := all.foldl (init := none) fun (b : Option Node) n =>
      if n.first < start && start ≤ n.last then
        match b with | some b => if n.last.byteIdx - n.first.byteIdx ≤ b.last.byteIdx - b.first.byteIdx then some n else some b | none => some n
      else b
    if let some n := best <|> around then
      let p := map.toPosition n.first
      out := #[{ line := p.line, column := p.column, kind := "state", goals := ← nodeGoals n false }]
  | "after" =>
    let pos := map.ofPosition ⟨num 0, num 1⟩
    if let some n := all.find? fun n => n.first == pos && n.info.stx.isOfKind ``Parser.Tactic.paren then
      out := #[{ line := num 0, column := num 1, kind := "after", goals := ← nodeGoals n true }]
  | _ => IO.eprintln "no such mode"; return 2
  IO.println (toJson out).compress
  return 0

end Probe
