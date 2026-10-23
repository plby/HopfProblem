# CF2 collapse formula — Stage 6 progress

Model: Claude Opus 5.5 (effort: high). Branch `seat/stage6-cf2-collapse-formula` from
`center/native` @ `05eeac1d5a0ab8077aa819de467176f308cffcf5`.
Frozen ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_CF2_COLLAPSE_FORMULA_LEDGER.md`,
sha256 `5ae7d7149f9ff5293038823edc70e2f1fdea1e1df7e155497c4973822051e03b` (verified).
The ChallengeNode records parse from ledger §2 (`### N..` + fenced JSON); signatures are the
`signature` field, copied verbatim without the `sorry` bodies.

## Done

| Boundary | Node | Commit | Notes |
|---|---|---|---|
| CF2-01 | N01 | — (retained) | recorded names elaborate with recorded types (imports of the record) |
| CF2-02 | N02 | — (retained) | as above |
| CF2-03 | N03 | `d9df05ba` | `Center/Native/CuspFibre/CollapseCoordinates.lean` |
| CF2-04 | N04 | `999546d3` | `Lib/AlgebraicTopology/SingularHomology/Relative/Disconnected.lean` (module) |
| CF2-05 | N05 | `f95529cb` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean` (legacy); 30 outputs, types compared with the ledger block (all match); extra import `Lib.AlgebraicTopology.SingularHomology.Relative.Support` (FREE Lib, relative-cycle classes) |
| CF2-06 | N06 | `2c2ea0a8` | `Lib/AlgebraicTopology/SingularHomology/GraphCylinder.lean` (legacy); 4 outputs, types match the ledger; extra import `Relative.Support`; `mixed_cycle` does not use `hgraph`, `hvertex`, `hsphere`, `hdistinct` (frozen statement kept; `linter.unusedVariables` silenced for it) |
| CF2-07 | N07 | `2b4a4bca` | `Center/Native/CuspFibre/CollapseSeparation.lean`; 7 outputs, types match; helper `pair_discrete` |
| CF2-08 | N08 | `157825a5` | `Center/Native/CuspFibre/CollapseEdges.lean`; 18 outputs, types match; helpers for the side ratio, the torus action on the first three boundary curves and edge injectivity |
| CF2-09 | N09 | `e5591856` | `Center/Native/CuspFibre/CollapsePeriods.lean`; 9 outputs, types match |
| CF2-10 | N10 | `3028f310` | `Center/Native/CuspFibre/MixedCollapse.lean`; 12 outputs, types match; `projectiveLineClass_eq_positiveClass` is `rfl` as recorded |
| CF2-11 | N11 | `269c7ed4` | `Lib/AlgebraicTopology/SingularHomology/OrientedPolygon.lean`; 21 outputs, types match; extra import `Lib.AlgebraicTopology.Hurewicz.PrismOperator.TwoTriangles` (FREE Lib) |
| CF2-12 | N12 | `b75bb65e` | `Center/Native/CuspFibre/PolygonClass.lean`; 9 outputs, types match; extra import `Center.Native.CuspFibre.Geometry`: the recorded `hexagonIntoPlane` carries no `[ModelHypotheses]`, its continuity uses the theorem `nativeModelHypotheses`; local orientation by the fan of the hexagon compared at `(2/3, 1/3)` with the sheared standard simplex and moved to `0`; base local class by the helper `torusLocal_of_lift` (the excision/sheet step of N11 for a lift to the plane) |
| CF2-13 | N13 | — (retained) | recorded names elaborate with recorded types |
| CF2-14 | N14 | `3a6c866f` | `Center/Native/CuspFibre/CollapseFormula.lean` (new; N14 content under the section comment `CF2 N14 — the collapse matrix formula`, self-contained imports); 1 output, type matches; helper `torusH2_decomposition` (the six coordinate classes) |
| CF2-15 | N15 | `a7622efe` | `Center/Native/CuspFibre/IntegralSpecialization.lean` (new); 7 outputs, types match; `nativeDegreeTwoCollapse_map` and `collapseMatrix_eq_native` are `rfl` as recorded |

## In progress

Final checks and the receipt `CF2-STAGE6.md`.

## Next

none after the receipt.

## Review fixes (2026-10-23, fix seat, Claude Fable 5.1)

Task list from the independent review
`/home/goblin/s6-notes/review/stage6-cf2-collapse-formula-FABLE-REVIEW.md` (verdict MERGEABLE
WITH FIXES). F1 (the three declaration clashes with S3) and §6 are NOT this seat's task: F1 is
resolved at integration, §6 awaits the owner. The 122 recorded signatures stay byte-identical.
One commit per finding; scratch under `/home/goblin/.claude/jobs/06995e68/tmp/fix-CF2/`.

| Finding | Status | Commit | Notes |
|---|---|---|---|
| F2 — duplicate `baseMatrix`/`angularMatrix` in MixedCollapse.lean | done | `6af43fb8` | deleted; import `Lib.Geometry.Toric.A2.HomologySurjectivity` |
| F3 — receipt: N06 `mixed_cycle` shortcut recorded as Stage-5 amendment candidate | done | `b0d4c45c` | receipt only; frozen statement kept; feeders kept |
| F5 — duplicates of Lib/Mathlib lemmas | partly done | `6b0eddb7` (MixedCollapse: `torusMatrixMap_add`, the `coordinateH1_matrix_natural` alias) | remaining, one commit per file: CollapseSeparation `pair_discrete` (→ `inferInstance` via Mathlib `Finite.instDiscreteTopology`); the two SimplexGenerator copies in ProjectiveLineCylinder (plan: move `SimplexGenerator.relativeHomologyClass_congr` and `pairConnecting_relativeHomologyClass` to `Relative/Support.lean`, which must gain `public import Lib.AlgebraicTopology.SingularHomology.CircleProduct` for `connectingMap_cycleClass`; consumers: SimplexGenerator 5, OrientedPolygon 2, PolygonClass 3, PLC 6); contractibility instances (no Mathlib instance for `unitInterval` or for Pi types; plan: one `ContractibleSpace unitInterval` and one `ContractibleSpace (ι → unitInterval)` in HomotopyInvariance.lean, delete PLC's, OrientedPolygon's and RelativeCup's `unitInterval_contractibleSpace`); `singularHomologyMap_comp_apply'` → HomotopyInvariance.lean beside `singularHomologyMap_comp` (deep edit: full Lib rebuild, do last); `baseLinear` from `hexLin`/`hexLinInv` and `torusLocal_of_lift` → OrientedPolygon together with F6 |
| F4 — N05 over the landed ℙ¹ | done by the integration seat (table below) | — | plan: PLC imports `Lib.Geometry.Toric.A2.ProjectiveLineHomology` directly (no cycle; names of the 44 certified inputs unchanged); recorded defs become `abbrev`/one-liners, duplicated proof text deleted |
| F6 — FREE declarations in CHARGED files → Lib | pending | — | targets as the review names |
| F7 — unrecorded public surface: `private` or receipt table | pending | — | grep across this worktree and the S3 worktree |
| F10 — `TotallyDisconnectedSpace ↥poles` instance | pending | — | |
| F12 — vacuous `∃ h` over Props | pending | — | |
| F13 — `squareBoundary` name clash | pending | — | check whether recorded |
| F8/F9/F11 — receipt notes | pending | — | |

Stopped 2026-10-23 on the owner's instruction after `6b0eddb7`; no uncommitted edits. Builds at the
stop: `lake.sh build Center.Native.CuspFibre.IntegralSpecialization` green (9235 jobs). The full
Finish checks (`lake.sh build Center`, closure line, `#print axioms` of the 122 outputs) were not
re-run after the three fix commits; the changes are confined to `MixedCollapse.lean` (plus the two
report files), whose only importers are `CollapseFormula.lean` and `IntegralSpecialization.lean`,
both rebuilt green. Scratch: `/home/goblin/.claude/jobs/06995e68/tmp/fix-CF2/` (`lk.sh`,
`probe1.lean`, `probe2.lean`).

## Integration with center/native (2026-10-23, integration seat, Claude Opus 5.5)

**Status: complete.** Steps 1–4 of the brief are done (table below); the pending rows of the
"Review fixes" table above are resolved there. Nothing left for a fresh agent except the
coordinator's merge and the ledger amendments listed in `CF2-STAGE6.md`.

Brief: `/home/goblin/seats/briefs/integrate-stage6-cf2.md` (steps 1 merge, 2 F1, 3 remaining
review fixes, 4 Finish checks). Paused on the owner's instruction before any step was committed.

State at the pause: head `1f464476` before this note (unchanged code); ledger sha256 re-verified
(`5ae7d714…51e03b`); center/native is at `991a9365`, merge base `05eeac1d`. A trial
`git merge --no-commit --no-ff center/native` was started and then **aborted** (`git merge --abort`);
nothing of it is in the tree. Its findings, for the next agent:

- Conflicts: `Center.lean`, `Center/Proof/AxiomAudit.lean`, `Lib/AxiomAudit.lean` (content;
  append-only on both sides) and `Center/Native/CuspFibre/CollapseFormula.lean`,
  `Center/Native/CuspFibre/IntegralSpecialization.lean` (add/add). `Lib.lean` merges cleanly.
- The three append-only files resolve by "ours, then theirs minus non-blank lines already in ours"
  (this drops the duplicate `import Center.Native.CuspFibre.CollapseFormula` and the duplicate
  `nativeDegreeTwoCollapse_coordinates` audit lines); the scratch script
  `/home/goblin/.claude/jobs/06995e68/tmp/fix-CF2/union.py FILE…` does exactly that and was checked:
  no markers left, no duplicate `import` lines. In `Center/Proof/AxiomAudit.lean` S3's side also
  imports `Center.Native.CuspFibre.Collapse`; keep it.
- In `Center/Proof/AxiomAudit.lean` the S3 side probes `NativeCollapseFormula`,
  `nativeSpecialization`, `nativeSpecialization_pullback` next to the shared
  `nativeDegreeTwoCollapse(_map,_coordinates)` lines; after F1 those three shared names refer to
  CF2's unconditional declarations; S3's `hCF2` versions move verbatim to `Unused/` (renamed only as
  the `Unused/` convention after the merge requires; audit them the way `Unused` is audited).
- The add/add files were not yet opened; F1 not started; no build run.

Steps (fresh integration agent, Claude Opus 5.5, 2026-10-23):

| Step | Status | Commit | Notes |
|---|---|---|---|
| 1+2 merge `991a9365` + F1 | done | `69c0d79d` | add/add files concatenated (S3 sections first); S3's three `hCF2` versions → `Unused/Center/Native/CuspFibre/IntegralSpecialization.lean` (namespace `…OfCollapseFormula`); `hCF2` discharged in 19 public + 10 private S3 consumers (table in `CF2-STAGE6.md` "Integration and review fixes"); `Center` + `Center.Proof.AxiomAudit` green |
| 3 review fixes | done | see below | pending list above, in order F5 rest, F4, F6, F7, F10, F12, F13, F8/F9/F11 |
| 3 · F5 CollapseSeparation `pair_discrete` | done | `17fc535b` | `inferInstance` |
| 3 · F5 PLC relative-class copies | done | `5bf22b3b` | PLC imports SimplexGenerator, copies deleted |
| 3 · F5 contractibility instances | done | `74fbafa1` | new `Lib/Topology/Homotopy/UnitIntervalContractible.lean`; Lib + CF2 chain green |
| 3 · F5 `singularHomologyMap_comp_apply` → HomotopyInvariance | done | `806acc34` | full Lib + Center green |
| 3 · F4 N05 over landed ℙ¹ | done | `3cdf0607` | Lib + Center green |
| 3 · F6 CollapseEdges → PolarSurface, TorusCoordinates | done | `1c225ead` | Lib + Center green |
| 3 · F6 CollapsePeriods → GraphWinding, TorusCoordinates | done | `4625efe0` | Lib + Center green |
| 3 · F6 MixedCollapse → new MixedCycleCoordinates.lean | done | `04f3f39c` | Lib + Center green |
| 3 · F6 PolygonClass → OrientedPolygon, new PlanarHexagon.lean, Unused | done | `22412bb0` | Lib + Center + Unused green |
| 3 · F7 unconsumed helpers private (157) | done | `241a2a2d` | Lib + Center green |
| 3 · F10 poles instance | done | `72116e89` | |
| 3 · F12, F13 (recorded, unchanged), F8/F9/F11 notes | done | `a46b7cce` | receipt only |
| 4 Finish checks | done | (this commit) | all green; closure lines 0/0 for the three targets; see CF2-STAGE6.md "Step 4" |

## Tooling (scratch, not committed)

`/home/goblin/.claude/jobs/06995e68/tmp/cf2/`: `parse.py` (ledger records → `Nxx.json`,
`Nxx.sig.lean`), `cmp.py NODE MODULE…` (elaborates the ledger block in namespace
`CF2InterfaceCheck` and compares every output's `#check` type with the real declaration),
`ax.sh MODULE NAMES…` (`#print axioms`), `lk.sh` (the seat wrapper with env and taskset).

## Blocked

none.

## Integration review fixes (2026-10-23, fix seat, Claude Opus 5.5, effort low)

Brief `/home/goblin/seats/briefs/fix-integrate-stage6-cf2.md`; review
`/home/goblin/s6-notes/review/integrate-stage6-cf2-FABLE-REVIEW.md` §6 F1, F2 (F3–F9 and §7 are not this
seat's). Start head `1b412a69`. One commit per item.

| Item | Status | Commit | Notes |
|---|---|---|---|
| 1 F1: four dead private PLC helpers → `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean` | done | (this commit) | `circleToTorusOne`, `torusOneToCircle`, `circleSupNorm`, `boundaryCircleHomeo` and also `boundaryCircleMap` (named by `boundaryCircleHomeo_apply`) lose `private`; PLC + `Unused` green |
| 2 F2: restore the declarations deleted since `1c42e9df` into `Unused/` (coordinator ruling) | done | (this commit) | 23 declarations: review list (21) plus own name-set diff `coordinateProjection_eq_iff` (CollapseEdges), `projection_trans` (CollapsePeriods); all compile verbatim, no sub-namespace needed; `mk_eq_mk_iff_minor`, `squareMap_boundary` of PLC lose `private`; PLC + `Unused` green, axioms standard |
| 3 receipt + `Unused/README.md` F7 wording | done | (this commit) | `CF2-STAGE6.md` "Integration review fixes (2026-10-23)"; `lake.sh build Lib Center Unused` green |

Integration review fixes: complete.

## Cleanup moves (2026-10-23, Stage-6 seat, Claude Opus 5.5, effort high)

Brief `/home/goblin/seats/briefs/move-inward-push-cf2.md`; spec: amendment receipt
`/home/goblin/s6-notes/S6-W1-W4/INWARD_PUSH_CF2_AMENDMENT_RECEIPT.md` ("RETIRED-candidates and exact
consumer evidence", "Dropped ledger imports", "CF2 records and Stage-4 destination amendments").
Branch `seat/move-inward-push-cf2`, start head `2943a052`. Frozen ledger hashes verified at start: S3
`8b19f4ee…a929`, CF2 `7805b51e…83ea`. All moves verbatim; one commit per step. Receipt:
`CF2-STAGE6.md` "Cleanup moves (2026-10-23)". Scratch (probes, logs):
`/home/goblin/.claude/jobs/06995e68/tmp/move-S3CF2/`.

| Step | Status | Commit | Notes |
|---|---|---|---|
| 0 progress section | done | `97eb9531` | |
| 1 dropped S3 imports (5 lines in 4 files) | done | `c64f49f1` | the four modules, `Center`, `Center.Proof.AxiomAudit`, `W4W1` green |
| 2a CF2 N08 → `Lib/Geometry/Toric/A2/GraphWinding.lean` | done | `ccc927a6` | 3 decls + 3 probe pairs; GraphWinding gains `import …SingularHomology.ProjectiveLineCylinder` (for `torusCharacter`); Lib, Center, both audits, W4W1, Unused green; env diff: module only |
| 2b CF2 N10 → `Lib/Geometry/Toric/A2/MixedCycleCoordinates.lean` | done | `2eec1497` | 4 decls + 4 probe pairs; MixedCycleCoordinates gains `import …SingularHomology.ProjectiveLineCylinder` (for `positiveClass`); module docs of both files name the moved results; Lib, Center, both audits, W4W1, Unused green; env diff: module only. CF2 "Pending Stage-6 move" (N08, N10) done |
| 3a S3 RETIRED-candidates → `Unused/Center/Native/CuspFibre/CollapseFormula.lean` | done | `e72b47c3` | `inwardPolygonClass`, `collapseFormula_iff_columns`, `collapseFormula_iff_mixed_base` + 7 private helpers (still private); consumer grep: component closed; 3 probe pairs → in-file `#print axioms`; registered in `Unused.lean`; Center, Center audit, W4W1, Unused green; env diff: module only |
| 3b `NativeCollapseFormula` → `Unused/Center/Native/CuspFibre/IntegralSpecialization.lean` | done | `00e2bf7f` | consumer grep: only the three `OfCollapseFormula` archives in that module; placed above them; probe pair → in-file `#print axioms`; Center, Center audit, W4W1, Unused green; env diff: module only |
| 4 receipt + finish checks | done | (this commit) | all green; closure 103200 and 65317, 0/0; ledger hashes unchanged; `CF2-STAGE6.md` "Cleanup moves (2026-10-23)", cross-reference in `SIMPLIFY-S3-STAGE6.md` |

Cleanup moves: complete. Nothing not moved; no Stage-5 return.
