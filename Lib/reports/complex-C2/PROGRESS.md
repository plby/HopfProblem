# Stage 6, holomorphic torus families (C2): progress

Seat `stage6-complex-C2`, branch `seat/stage6-complex-C2`, base `center/native @ a176d42d` (rebased; the N01 commit on that base is `60a9fc67`).
Ledger `/home/goblin/s6-notes/S6-W1-W4/LIB_HOLOMORPHIC_TORUS_FAMILIES_LEDGER.md`
(SHA-256 `c3d07f34e188868c2c6021ecfe19f7f2875b6814cdcf5d3b855757d78b4f8604`, frozen; read one
`### Nxx` record at a time with `grep -n '^### N'`; the §3 output lists start at line 2956).
Recert of the C1 suppliers: `/home/goblin/s6-notes/S6-W1-W4/LIB_HOLOMORPHIC_TORUS_FAMILIES_RECERT.md`.
Boundaries C2-N01 … C2-N30 in order, one commit each; receipt in `COMPLEX-C2-STAGE6.md` next to
this file (written at the end; the per-boundary data below is the receipt's source).

How to resume: read this file, the ledger record of the next boundary, and the C1 receipt
`Lib/reports/complex-C1/COMPLEX-C1-STAGE6.md` for the registration/probe pattern; build only
through `/home/goblin/seats/stage6-complex-C2/lake.sh` with the git env triple exported
(`GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0='*'`). Axiom probes
of each boundary run through a scratch file `/home/goblin/.claude/jobs/06995e68/tmp/c2_axioms_Nxx.lean`
with `lake.sh env lean`; every new module is registered in `Lib.lean` (resp. `Center.lean`) and
probed in `Lib/AxiomAudit.lean` (resp. `Center/Proof/AxiomAudit.lean`).

## Done

- C2-N01 — `Lib/Geometry/Complex/PeriodBasics.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), outputs `ComplexGeometry.Atlas` (+ `.mk`, `.charts`, `.manifold`),
  `Hol`, `HolOn`, `Smooth`, `Bihol`, `Submersive`, `complex_differentiable_iff`,
  `holomorphic_real_smooth`; helper `continuous_fderiv_of_differentiable` (the derivative of a
  complex-differentiable map is continuous: circle integral along complex lines, P002).
  Focused check `lake.sh build Lib.Geometry.Complex.PeriodBasics` →
  `Build completed successfully (8707 jobs).` Axioms: all within
  [propext, Classical.choice, Quot.sound]. Commit: see git log `(C2-N01)`.

- C2-N02 — `Lib/Geometry/Complex/PeriodPlane.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), the 25 recorded outputs (`RealForm` and its fields, `conjugate`,
  `mem_conjugate`, `ComplexStructure`, `negativePlane`, `mem_negativePlane`,
  `planeComplexStructureEquiv`, `negativePlane_equiv`, `realQuotientEquiv`,
  `realQuotientEquiv_apply`, `quotient_intertwines`, `plane_half_dimension`, `graphPlane`,
  `graphPlane_mem`, `graphPlane_unique`, `period_graph_open`). Helpers: `RealForm.conjMap`
  (conjugation of `W`, with `re_/im_/conjMap_conjMap/conjMap_smul/conjMap_I_smul`),
  `RealForm.extend` (complexification of a real endomorphism), `planeJ` (`-i` on `P`, `i` on
  `conjugate R P`, as `i·id − 2i·projection`), `planeComplexStructure`, `exists_add_of_isCompl`,
  `mem_conjugate_iff`, `conjugate_conjugate`, `mem_conjugate_negativePlane`,
  `isCompl_negativePlane`, `planeJ_negativePlane`. Openness in `period_graph_open` is the
  openness of bijective real-linear maps `D × D → W` (`ContinuousLinearEquiv.isOpen`) pulled back
  along the continuous map `A ↦ (u, u') ↦ s_A u + conj (s_A u')`.
  Focused check `lake.sh build Lib.Geometry.Complex.PeriodPlane` →
  `Build completed successfully (8708 jobs).` Axioms: all 25 within
  [propext, Classical.choice, Quot.sound]. Commit `d9be6461`.

## In progress

- C2-N03 — `Lib/Geometry/Complex/PeriodFrame.lean` (ledger record at line 321).

## Next

- C2-N04 — `Lib/Geometry/Complex/PeriodChart.lean` (ledger record at line 458).

## Blocked

- none
