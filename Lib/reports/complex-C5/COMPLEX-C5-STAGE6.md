# Holomorphic cusp filling (C5): Stage 6 receipt

Model: Claude Opus 5.5; effort: high. Author: Fabian Franz.
Worktree: `/home/goblin/hopf-stage6-complex-C5`; branch: `seat/stage6-complex-C5`.

## Frozen inputs

Verified before editing:

- `git rev-parse HEAD`: `729e943e2b6df91c4a8a717a8259185ee04adf42`, matching the handoff.
- Ledger SHA-256: `e2d5b6667cdbdf61d8b8316a2291efccb79538160c89c4370951879becb9aede`, matching the freeze.
- Textbook SHA-256: `ff32fc1c438cbd60353079fd0c02ed1e52b805ee91de5471df22b068927d8b91`.
- Decomposition SHA-256: `6045d25ebe24586943a44cdc75ff566533d8fe6e8fde1f3b01393147ceb197c0`.
- Initial status: only untracked `SEAT.md` (never committed).
- Lake only through `/home/goblin/seats/stage6-complex-C5/lake.sh` with the Git environment triple.
- Scratch: `/home/goblin/.claude/jobs/06995e68/tmp/complex-C5/`.

## Actual supplier signatures

See `SUPPLIER-SIGNATURES.md` beside this file. Every earlier interface name named by the C5
records (117), every declaration of the frozen supplier blocks (912) and every HEAD dependency
(839) resolves at `729e943e`. No supplier wait arises from a missing declaration.

Already landed at the head (222 of the 446 C5 public names): all outputs of C5-N09, C5-N12,
C5-N14, C5-N34, C5-N35, C5-N36, C5-N37 and 22 of the 32 outputs of C5-N23 (C3 landed these as its
own nodes). These boundaries are adoption boundaries; their status is recorded below.

## Boundaries

### C5-N01 — Holomorphic atlas and free quotient

- Destination: new `Lib/Geometry/Complex/Cusp/Characters.lean`; legacy header, recorded opens,
  namespace `ComplexGeometry.CuspFilling`, `universe u v w t`.
- Outputs (5): `regularCharacter`, `regularCharacter_chart`, `regularCharacter_holomorphic`,
  `quotient_character`, `atlas_real_smooth`; signatures verbatim from the record.
- Proof: the character value is constant on gluing classes by `faceEmbedding_character`;
  holomorphy through `toricChartMap_localDiffeomorph` and `characterEvaluation_holomorphic`; the
  quotient by `free_quotient_topology`, `quotient_isManifold`, `holomorphic_descent`; real
  smoothness by `contDiffOn_infty_of_one` and restriction of scalars.
- Imports differ from the record's production list: the record names
  `Lib.Geometry.Complex.Toric.CountableFan`, `Lib.Geometry.Complex.PeriodBasics`,
  `Lib.Geometry.Manifold.Complex.Biholomorph`; `complexCharts` (in the signature) lives in
  `Lib.Analysis.Complex.RiemannMapping.TriangleQuotient`, which none of them imports, and the
  free-quotient topology lives in `Lib.Geometry.Complex.PeriodQuotient`. The file imports
  `CountableFan`, `PeriodQuotient`, `TriangleQuotient` (no dead import). Import-only; no type change.
- Focused check: `lake.sh build Lib.Geometry.Complex.Cusp.Characters` —
  `Build completed successfully (8734 jobs).`
- Axioms: separate importing probe, all 5 within `[propext, Classical.choice, Quot.sound]`.
- Registered in `Lib.lean`; probed in `Lib/AxiomAudit.lean`.
- Commit: `8106c520`.

### C5-N02 — Native topological toric suppliers

- Destination: new `Center/Native/Complex/CuspTopology.lean`; legacy; recorded `open Topology`,
  namespace `Center.Native.Complex.CuspFilling`; import `Center.Native.ClosedCenterData`.
- Output: `native_topological_inputs`, verbatim signature; proof assembles the landed instances and
  `ToricCap.chart_isOpenEmbedding`, `ToricCap.isQuotientCoveringMap_capMk`.
- Focused check: `lake.sh build Center.Native.Complex.CuspTopology` — `Build completed successfully (9006 jobs).`
- Axioms: within `[propext, Classical.choice, Quot.sound]`. Registered in `Center.lean`, probed
  in `Center/Proof/AxiomAudit.lean`.
