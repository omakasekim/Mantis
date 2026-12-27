-- For each function of the program: everything of Aeneas's library that it rests on, directly or through other parts of
-- the program, and what Aeneas has only declared by an axiom. Theorems are left out, since they do not change what a
-- function does.

open Lean in
run_cmd do
  let env ← getEnv
  let own (n : Name) := (env.getModuleIdxFor? n).isNone
  let library (n : Name) := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!.getRoot == `Aeneas && !(env.find? n matches some (.thmInfo _))
    | none => false
  let parts (n : Name) : Array Name := match env.find? n with
    | some c => c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    | none => #[]
  for (f, _) in env.constants.map₂.toList do
    if f.getPrefix != `program || f.isInternal then continue
    let mut seen : NameSet := {}
    let mut found : NameSet := {}
    let mut unknown : NameSet := {}
    let mut next := #[f]
    while !next.isEmpty do
      let n := next.back!
      next := next.pop
      if seen.contains n then continue
      seen := seen.insert n
      if env.find? n matches some (.axiomInfo _) then unknown := unknown.insert n
      for p in parts n do
        if own p then next := next.push p
        else if library p then found := found.insert p
    let words (s : NameSet) := " ".intercalate (s.toList.map toString)
    if !unknown.isEmpty then IO.println s!"{f.getString!} needs {words unknown}"
    IO.println s!"{f.getString!} rests on {words found}"
