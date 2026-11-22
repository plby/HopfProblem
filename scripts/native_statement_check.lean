/-
Compare the statement of `Mathoverflow1973.mathoverflow_1973` in `Challenge` and in
`NativeSolution` as elaborated expressions, together with the definition of
`Mathoverflow1973.unitSphere`, and compare the `Challenge` statement, with `unitSphere`
unfolded, to the type of `Center.Native.mathoverflow_1973_native`. The same comparisons are made
for `Solution`, whose `Mathoverflow1973.mathoverflow_1973` must moreover be the constant declared in
`NativeSolution` (the declaring module, the type and the proof term are compared).

Usage (from the repository root, after `lake build Challenge NativeSolution Solution`):
  lake env lean --run scripts/native_statement_check.lean
Each line ends in `true` exactly when the two expressions are equal (`Expr` equality, no
reduction); the exit code is 1 otherwise.
-/
import Lean
open Lean

def theoremName : Name := `Mathoverflow1973.mathoverflow_1973
def sphereName : Name := `Mathoverflow1973.unitSphere

unsafe def statement (m : Name) : IO (Expr × ConstantInfo × Environment) := do
  let env ← importModules #[{module := m}] {} (loadExts := false)
  let some t := env.find? theoremName | throw <| IO.userError s!"{theoremName} not in {m}"
  let some u := env.find? sphereName | throw <| IO.userError s!"{sphereName} not in {m}"
  return (t.type, u, env)

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let (t₁, u₁, _) ← statement `Challenge
  let (t₂, u₂, env) ← statement `NativeSolution
  let (t₃, u₃, env₃) ← statement `Solution
  let some v := u₂.value? | throw <| IO.userError s!"{sphereName} has no value"
  let unfolded := t₁.replace fun e =>
    if e.isAppOfArity sphereName 1 then some (v.beta #[e.appArg!]) else none
  let some n := env.find? `Center.Native.mathoverflow_1973_native
    | throw <| IO.userError "Center.Native.mathoverflow_1973_native not in NativeSolution"
  let declaringModule (e : Environment) : Option Name :=
    (e.getModuleIdxFor? theoremName).map fun i => e.header.moduleNames[i.toNat]!
  let some p₂ := env.find? theoremName | throw <| IO.userError s!"{theoremName} not in NativeSolution"
  let some p₃ := env₃.find? theoremName | throw <| IO.userError s!"{theoremName} not in Solution"
  let checks := [
    ("statement of mathoverflow_1973, Challenge = NativeSolution", t₁ == t₂),
    ("type of unitSphere, Challenge = NativeSolution", u₁.type == u₂.type),
    ("value of unitSphere, Challenge = NativeSolution", u₁.value? == u₂.value?),
    ("Challenge statement with unitSphere unfolded = type of Center.Native.mathoverflow_1973_native",
      unfolded == n.type),
    ("statement of mathoverflow_1973, Challenge = Solution", t₁ == t₃),
    ("type of unitSphere, Challenge = Solution", u₁.type == u₃.type),
    ("value of unitSphere, Challenge = Solution", u₁.value? == u₃.value?),
    ("mathoverflow_1973 of Solution is declared in NativeSolution",
      declaringModule env₃ == some `NativeSolution),
    ("mathoverflow_1973 of Solution is a theorem without universe parameters",
      (match p₃ with | .thmInfo _ => true | _ => false) && p₃.levelParams.isEmpty),
    ("proof of mathoverflow_1973, Solution = NativeSolution",
      (p₂.value? (allowOpaque := true)).isSome &&
        p₂.value? (allowOpaque := true) == p₃.value? (allowOpaque := true))]
  for (s, b) in checks do IO.println s!"{s}: {b}"
  return if checks.all (·.2) then 0 else 1
