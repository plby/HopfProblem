# Stage 6, holomorphic gluing and quotients (C1): progress

Seat `stage6-complex-C1`, branch `seat/stage6-complex-C1`, base `center/native @ e001c3bc`.
Ledger `/home/goblin/s6-notes/S6-W1-W4/LIB_HOLOMORPHIC_GLUING_AND_QUOTIENTS_LEDGER.md`
(SHA-256 `29a4ef999a2f4152e4d1e5486a120680e9ef30ae989135f4d5b7199cdc5f61ce`, frozen; read one
`### Nxx` record at a time with `grep -n '^### N'`). Boundaries C1-N01 … C1-N26 in order, one
commit each; receipt in `COMPLEX-C1-STAGE6.md` next to this file.

How to resume: read this file, the receipt, and the ledger record of the next boundary; build only
through `/home/goblin/seats/stage6-complex-C1/lake.sh` with the git env triple exported.

## Done

- C1-N01 — `Lib/Analysis/Calculus/ContDiff/ComplexBasic.lean`, outputs
  `ComplexManifold.holomorphic_id`, `holomorphic_comp`, `holomorphic_local`,
  `contDiffOn_infty_of_one`; audit probes added in `Lib/AxiomAudit.lean`. Commit `fb5f5453`.
- C1-N02 — `Lib/Geometry/Complex/Atlas.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), outputs `ComplexManifold.maxAtlas`, `crossCompatible`,
  `maxAtlas_eq_iff`, `identity_structomorph_iff`. Commit `f118ddf1`.
- C1-N03 — `Lib/Geometry/Complex/Atlas.lean`, outputs `open_inclusion`,
  `holomorphic_into_open_iff`, `holomorphic_on_open_iff`, `open_restriction_trans`; general
  helpers `mem_contDiffGroupoid_iff`, `contDiffOn_chartRep`, `contMDiffAt_of_chartRep`,
  `contMDiffAt_of_isLocalDiffeomorphAt_comp`, `contMDiff_of_isLocalDiffeomorph_comp`,
  `maxAtlas_eq_of_contMDiff_id`. RETURN (Stage 5, N03): the recorded `open_restriction_unique`
  is vacuous (its `inferInstance` elaborates to the binder `c`); the intended statement is proved
  as `open_restriction_maxAtlas_eq` (opens instance written explicitly) and the ledger name is
  left free for the corrected signature. Commit: see receipt.

## In progress

- none

## Next

- C1-N04 (`Lib/Geometry/Complex/Atlas.lean`): transport and model change. Plan: `transport_biholomorph`
  by `contMDiffAt_of_chartRep` (the transported chart at `h x` is `(chartAt E x).lift_openEmbedding`,
  so the chart representation of `h` and of `h.symm` is the identity on the chart target);
  the maximal-atlas equations by `maxAtlas_eq_of_contMDiff_id` with identities written as
  composites of the diffeomorphisms.

## Blocked

- `ComplexManifold.open_restriction_unique` (N03): returned to Stage 5 (signature defect, see
  receipt); not implemented. Nothing downstream can use the tautology; downstream uses of the
  intended fact go through `open_restriction_maxAtlas_eq`.
