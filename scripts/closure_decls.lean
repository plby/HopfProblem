/-
List, per module with a given name prefix, the top-level declarations in the transitive closure of
a constant (through proof terms), with their source line ranges, and the declarations of those
modules that are NOT in the closure.  Auxiliary constants (`_proof_n`, `match_n`, `_eq_n`, …)
are folded into their parent declaration.

Usage: lake env lean --run scripts/closure_decls.lean <module> <constant> [<prefix>]
-/
import Lean
open Lean

partial def closure (env : Environment) (roots : List Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some ci =>
      for u in ci.getUsedConstantsAsSet.toList do
        if !seen.contains u then stack := u :: stack
    | none => pure ()
  return seen

/-- Strip auxiliary suffixes to the user-facing parent declaration. -/
def parentDecl (env : Environment) (n : Name) : Name := Id.run do
  let mut m := n
  while true do
    match m with
    | .str p s =>
      if s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_"
          || s == "_sunfold" || s.startsWith "_unsafe_rec" then
        m := p
      else if (env.find? m).isNone then
        m := p
      else break
    | _ => break
  return m

unsafe def main (args : List String) : IO Unit := do
  let modName := args[0]!
  let constName := args[1]!.toName
  let pre := (args.getD 2 "Hopf").toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := modName.toName}] {} (loadExts := true)
  let cl := closure env [constName]
  -- parent declarations in the closure, grouped by module
  let mut inCl : Std.HashMap Name (Std.HashSet Name) := {}
  for n in cl.toList do
    let m := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `unknown
    if pre.isPrefixOf m then
      let p := parentDecl env n
      inCl := inCl.insert m ((inCl.getD m {}).insert p)
  for (m, decls) in inCl.toList do
    IO.println s!"## {m}"
    let mut rows : Array (Nat × Nat × Name) := #[]
    for d in decls.toList do
      match declRangeExt.find? env d with
      | some r => rows := rows.push (r.range.pos.line, r.range.endPos.line, d)
      | none => rows := rows.push (0, 0, d)
    let rowsS := rows.qsort (fun a b => a.1 < b.1)
    for (l, e, d) in rowsS do
      IO.println s!"  IN  {l}-{e} {d}"
    -- declarations of this module not in the closure
    let idx := (env.header.moduleNames.findIdx? (· == m)).get!
    let modData := env.header.moduleData[idx]!
    let mut outRows : Array (Nat × Nat × Name) := #[]
    let mut seenP : Std.HashSet Name := {}
    for ci in modData.constants do
      let p := parentDecl env ci.name
      if seenP.contains p || decls.contains p then continue
      seenP := seenP.insert p
      match declRangeExt.find? env p with
      | some r => outRows := outRows.push (r.range.pos.line, r.range.endPos.line, p)
      | none => outRows := outRows.push (0, 0, p)
    let outRowsS := outRows.qsort (fun a b => a.1 < b.1)
    for (l, e, d) in outRowsS do
      IO.println s!"  OUT {l}-{e} {d}"
