/-
Count the constants in the transitive dependency closure of a theorem (through proof terms),
grouped by the module they come from, restricted to modules with a given name prefix
(default `Hopf`).

Usage (from the repository root, after `lake build` of the modules involved):
  lake env lean --run scripts/closure_count.lean <module to import> <constant> [<prefix>]
The import is done by building the environment from the module's olean.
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

unsafe def main (args : List String) : IO Unit := do
  let modName := args[0]!
  let constName := args[1]!.toName
  let pre := (args.getD 2 "Hopf").toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := modName.toName}] {} (loadExts := true)
  let cl := closure env [constName]
  let mut byModule : Std.HashMap Name Nat := {}
  let mut total := 0
  for n in cl.toList do
    let m := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `unknown
    if pre.isPrefixOf m then
      total := total + 1
      byModule := byModule.insert m (byModule.getD m 0 + 1)
  IO.println s!"closure of {constName}: {cl.size} constants, {total} from modules with prefix {pre}"
  let sorted := byModule.toList.toArray.qsort (fun a b => a.2 > b.2)
  for (m, c) in sorted do
    IO.println s!"  {m}: {c}"
