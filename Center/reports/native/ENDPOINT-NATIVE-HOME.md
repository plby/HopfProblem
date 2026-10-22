# Native six-sphere endpoint import home

Date: 2026-10-22. Model and effort: codex (xhigh).
Worktree: `/home/goblin/hopf-endpoint-native-home`.
Branch: `seat/endpoint-native-home`. Base: `8fff36458234608490a312a0a6ec6e8dc46c3f8c`.
Implementation commit: `7e795ec2db7482ab9d011b5e52265b62e4e956ed`.

## Declarations and imports

`W4W1.NativeCircuit` now imports `Center.Native.ClosedCenterData` in place of
`Center.Native.AnalyticRealization`. The native data module supplies `closedCenter`,
its top integral homology theorem, and the `AnalyticRealization` structure from
`Center.Native.ClosedCenter` through native prerequisites.

Only `Center.Native.mathoverflow_1973_of_identification` moved, to
`W4W1/LegacyIdentificationEndpoint.lean`. Its namespace, complete statement, proof,
and docstring are byte-for-byte preserved. The new module imports
`W4W1.NativeCircuit` and `Center.Native.AnalyticRealization` and applies the old-threefold
identification to the native endpoint. `W4W1.lean` exports it. Its `#check` and
`#print axioms` probes remain in `W4W1/AxiomAudit.lean`, after the native endpoint
probes; that audit imports `W4W1` and therefore sees the new module.

All seven declarations retained in `NativeCircuit.lean`, including their docstrings,
are byte-for-byte unchanged: `native_threeStepCircuit`, `native_w2_iff`,
`nativeCarrierDataOfHomology`, `native_w1_zero_of_homology`,
`mathoverflow_1973_of_native_homology`, `native_w1_zero`, and
`mathoverflow_1973_of_native`. The module description, native progress file, and
placeholder register identify the legacy theorem's new location.
No theorem statement or registered hypothesis changed. `Hopf/`, `Shared/`, and every
`Challenge.lean` file are unchanged.

## Reproduction environment

All commands below run from the worktree root. Every Lake call uses the guarded
wrapper, pinned to cores 16–19, with:

```sh
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0='*'
```

Scratch files and logs are under `/home/goblin/seats/endpoint-native-home/scratch/`,
as required by the standing seat protocol. Builds ran under `nohup` with logs there.
The launching shell waited for its exact child PID to retain the sandbox session.

## Compiled transitive import closure

This check imports the built `W4W1.NativeCircuit` environment and inspects
`env.header.moduleNames`, Lean's complete transitive module list, including library
and toolchain dependencies. It checks string prefixes and fails if either has a match.
The command and complete scratch script are:

```sh
mkdir -p /home/goblin/seats/endpoint-native-home/scratch
cat > /home/goblin/seats/endpoint-native-home/scratch/ImportClosure.lean <<'EOF'
import Lean
open Lean

unsafe def main (_ : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `W4W1.NativeCircuit}] {} (loadExts := true)
  IO.println s!"W4W1.NativeCircuit: {env.header.moduleNames.size} modules in the compiled transitive import closure"
  for pre in #["Shared.Proof.LCP", "Hopf.Proof"] do
    let hits := env.header.moduleNames.filter (fun n => pre.isPrefixOf n.toString)
    IO.println s!"{pre}: {hits.size} imported modules"
    for n in hits do
      IO.println s!"  {n}"
    unless hits.isEmpty do
      throw (IO.userError s!"Forbidden import prefix: {pre}")
EOF
taskset -c 16-19 /home/goblin/seats/endpoint-native-home/lake.sh env lean --run /home/goblin/seats/endpoint-native-home/scratch/ImportClosure.lean
```

Result, exit 0 (`import-closure.log`):

```text
W4W1.NativeCircuit: 11143 modules in the compiled transitive import closure
Shared.Proof.LCP: 0 imported modules
Hopf.Proof: 0 imported modules
```

## Proof-term closures

```sh
taskset -c 16-19 /home/goblin/seats/endpoint-native-home/lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Shared.Proof.LCP
taskset -c 16-19 /home/goblin/seats/endpoint-native-home/lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf
```

Results, both exit 0 (`closure-LCP.log` and `closure-Hopf.log`):

```text
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Hopf
```

Both forbidden-prefix counts remain zero; the total remains 103200, as recorded for
the compatibility wrapper in `ENDPOINT-FACTOR.md`. The reduced import closure leaves
the proof-term closure unchanged.

## Validation

Each `build` line below is prefixed with
`taskset -c 16-19 /home/goblin/seats/endpoint-native-home/lake.sh`.

| Check | Result |
|---|---|
| `build W4W1.NativeCircuit W4W1.LegacyIdentificationEndpoint W4W1.AxiomAudit Center.Proof.AxiomAudit` | `Build completed successfully (9752 jobs).` |
| `build Lib Shared Center Center.Proof.AxiomAudit W4W1` | `Build completed successfully (9845 jobs).` |
| `build Solution S6Shortcuts S6 Challenge` | `Build completed successfully (9586 jobs).` |
| `build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` | `Build completed successfully (9811 jobs).` |
| `python3 scripts/lib_stock_census.py --check` | `ratchet PASS: 38 <= baseline 1648` |
| Isolation greps: Lib → Shared/Hopf/Center/W4W1; Shared → Hopf/Center; Center → Hopf | All empty |
| Verbatim declaration and docstring comparisons against `8fff3645` | Pass |
| Changed Lean sources: no `axiom`, `sorry`, `opaque`, `native_decide`, or `sorryAx` stand-ins | Pass |
| `Hopf/`, `Shared/`, and all `Challenge.lean` files | Unchanged |
| `git diff --check` | Pass |

The focused build has 3126 axiom reports; the standard build, solution chain, and four-target
audit have 487, 1, and 7383 respectively. Every report is within
`[propext, Classical.choice, Quot.sound]`; all four logs contain no `sorryAx`.
Every final guarded validation invocation exited 0 without a shared-package change.

An additional compiled-module probe imports `W4W1.LegacyIdentificationEndpoint` and runs:

```lean
#check Center.Native.mathoverflow_1973_of_native
#print axioms Center.Native.mathoverflow_1973_of_native
#check Center.Native.mathoverflow_1973_of_identification
#print axioms Center.Native.mathoverflow_1973_of_identification
```

Command:

```sh
taskset -c 16-19 /home/goblin/seats/endpoint-native-home/lake.sh env lean /home/goblin/seats/endpoint-native-home/scratch/EndpointAudit.lean
```

Exit 0; the two axiom lines are:

```text
'Center.Native.mathoverflow_1973_of_native' depends on axioms: [propext, Classical.choice, Quot.sound]
'Center.Native.mathoverflow_1973_of_identification' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The isolation commands are:

```sh
rg -n --glob '*.lean' '^\s*(?:(?:public|private)\s+)?import\s+.*\b(?:Shared|Hopf|Center|W4W1)(?:\.|\s|$)' Lib
rg -n --glob '*.lean' '^\s*(?:(?:public|private)\s+)?import\s+.*\b(?:Hopf|Center)(?:\.|\s|$)' Shared
rg -n --glob '*.lean' '^\s*(?:(?:public|private)\s+)?import\s+.*\bHopf(?:\.|\s|$)' Center
```

Each returned exit 1 with empty output (no forbidden import).
Logs: `focused.log`, `import-closure.log`, `closure-LCP.log`, `closure-Hopf.log`,
`endpoint-audit.log`, `standard-build.log`, `solution-chain.log`, `audits.log`,
`census.log`, and `source-checks.log`, all in the scratch directory above.

## Remaining work

No requested work remains; no open item or blocker was found. No native analytic atlas
was constructed and no registered hypothesis was discharged by this module split.
The subsequent Stage-5 ledger and aggregate/production recertification belong to the
packet owner and are outside this change.

Nothing was pushed or merged. The pre-existing untracked `SEAT.md` remains uncommitted.
Only this receipt and the report progress file changed after the implementation commit.
