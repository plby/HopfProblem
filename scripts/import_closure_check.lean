/-
List whether a module is in the transitive import closure of another, and if so through which
modules: for every loaded module importing the excluded one directly, a chain of imports from the
root down to it.

Usage (from the repository root, after `lake build` of the root module):
  lake env lean --run scripts/import_closure_check.lean <root module> <excluded module>
Prints the number of modules in the closure and either `absent` (exit code 0) or each direct
importer with one import chain from the root (exit code 1). Exit code 2: wrong usage or unknown
excluded module (no compiled `.olean` of that name).
-/
import Lean
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  unless args.length = 2 do
    IO.eprintln "usage: import_closure_check <root module> <excluded module>"
    return 2
  let root := args[0]!.toName
  let excluded := args[1]!.toName
  initSearchPath (← findSysroot)
  let known ← match ← (← searchPathRef.get).findWithExt "olean" excluded with
    | some p => p.pathExists
    | none => pure false
  unless known do
    IO.eprintln s!"{excluded}: no compiled module of this name (misspelt, or not built)"
    return 2
  let env ← importModules #[{module := root}] {} (loadExts := false)
  let names := env.header.moduleNames
  let imports : Std.HashMap Name (Array Name) := Id.run do
    let mut m := {}
    for i in [0:names.size] do
      m := m.insert names[i]! (env.header.moduleData[i]!.imports.map (·.module))
    return m
  IO.println s!"import closure of {root}: {names.size} modules"
  unless names.contains excluded do
    IO.println s!"{excluded}: absent"
    return 0
  -- breadth-first parents from the root, for one chain to each module
  let mut parent : Std.HashMap Name Name := {}
  let mut queue := #[root]
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
  let mut k := 0
  while k < queue.size do
    let m := queue[k]!
    k := k + 1
    for d in imports.getD m #[] do
      unless seen.contains d do
        seen := seen.insert d
        parent := parent.insert d m
        queue := queue.push d
  let chain (m : Name) : List Name := Id.run do
    let mut c := [m]
    let mut cur := m
    for _ in [0:names.size] do
      match parent.get? cur with
      | some p => c := p :: c; cur := p
      | none => break
    return c
  IO.println s!"{excluded}: PRESENT"
  for m in names do
    if (imports.getD m #[]).contains excluded then
      IO.println s!"  imported by {m}: {" → ".intercalate ((chain m).map toString)} → {excluded}"
  return 1
