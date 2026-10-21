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
  left free for the corrected signature. Commit `099cf3fc`.
- C1-N04 — `Lib/Geometry/Complex/Atlas.lean`, outputs `transport_biholomorph`, `transport_comp`,
  `modelChange`, `modelChange_isManifold`, `modelChange_identity`, `modelChange_atlas`,
  `transport_unique`, `transport_refl`, `transport_open`, `modelChange_chartAt`; helpers
  `lift_homeomorph_apply`, `contMDiff_of_chartRep_eventuallyEq_id`, `contMDiff_id_of_diffeomorphs`.
  Commit `c02a1936`.
- C1-N05 — `Lib/Geometry/Complex/Atlas.lean`, outputs `coverAtlas`, `coverAtlas_isManifold`,
  `coverAtlas_unique`, `coverAtlas_secondCountable`, `holomorphic_iff_on_openCover`,
  `glue_maps_openCover`, `compare_presentations`, `openEmbeddingCoverAtlas`,
  `openEmbeddingCover_isManifold`; helper `contMDiffAt_of_comp_isLocalDiffeomorphAt`.
  Commit `13645ba8`.
- C1-N06 — `Lib/Topology/Covering/Quotient.lean` (appended `namespace ComplexManifold`), outputs
  `disjoint_sheets`, `free_proper_cover`, `free_proper_quotient_topology`. Commit `6f92d278`.
- C1-N07 — `Lib/Topology/Covering/Quotient.lean`, outputs `lifts_eventuallyEq`,
  `orbit_lifts_eventually_smul`. Commit `e43478e7`.
- C1-N08 — `Lib/Geometry/Complex/Quotient.lean` (new; registered in `Lib.lean`, probed), outputs
  `quotient_isManifold`, `quotient_atlas_unique`, `quotientSheet`, `quotientSheet_representation`.
  Commit `c71a4aa8`.
- C1-N09 — `Lib/Geometry/Complex/Quotient.lean`, outputs `holomorphic_quotient_iff`,
  `holomorphic_quotient_on_iff`, `holomorphic_lift`, `holomorphic_descent`,
  `quotient_restriction`, `quotient_comparison`; helper `IsLocalDiffeomorph.restrictOpens`.
  Commit `d0f00609`.
- C1-N10 — `Lib/Geometry/Complex/Quotient.lean`, outputs `orbitHomeomorph`, `orbitHomeomorph_mk`,
  `fixedCarrier_cover`, `fixedCarrier_holomorphic`. Commit `cdf0d9bb`.
- C1-N11 — `Lib/Topology/Gluing/OpenEmbedding.lean` (appended `namespace ComplexManifold`),
  outputs `glue_t2_iff_graph_closed`, `glue_separated_iff_graph_closed`, `emptyGlueHomeomorph`,
  `emptyGlueHomeomorph_inl`, `emptyGlueHomeomorph_inr`; helpers `glue_inl_eq_inr_iff`,
  `glue_graph_eq`, `glue_separated_of_graph_closed`, `glue_graph_closed_of_separated`.
  Commit `07bccd5c`.
- C1-N12 — `Lib/Geometry/Complex/Gluing.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), outputs `glueAtlas`, `overlapHolomorphic`, `holomorphic_gluing`,
  `overlapHolomorphic_iff`, `glueAtlas_nonempty`; helpers `glue_inl_isLocalDiffeomorph`,
  `glue_inr_isLocalDiffeomorph`, `sum_inl_isLocalDiffeomorph`, `sum_inr_isLocalDiffeomorph`.
  Commit `612081d1`.
- C1-N13 — `Lib/Geometry/Complex/Gluing.lean`, outputs `holomorphic_glue_iff`,
  `holomorphic_glue_lift`, `glueDiffeomorph`, `glueAtlas_unique`; helper
  `isLocalDiffeomorphAt_of_comp`. Commit `f4a518c4`.
- C1-N14 — `Lib/Geometry/Complex/FiniteQuotient.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), output `finite_holomorphic_quotient`. Commit `a049d820`.
- C1-N15 — `Lib/Geometry/Complex/FiniteQuotient.lean`, outputs `cyclicAction`,
  `cyclicAction_smul`, `cyclicAction_free`, `cyclic_holomorphic_quotient`,
  `cyclicAction_holomorphic`; helper `iterate_mod_apply`. Commit `de6ce877`.
- C1-N16 — `Lib/Geometry/Complex/AffineLattice.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), outputs `lattice_extensions`, `lattice_extension_identities`,
  `affineLatticeHomeomorph`, `affineLatticeHomeomorph_apply`,
  `affineLatticeHomeomorph_symm_apply`, `affineLattice_iterate`, `affineLattice_period`,
  `affine_coprime_free`; helpers `clequiv_ext_of_basis`, `clm_ext_of_basis`,
  `constr_lattice_apply`, `pow_mem_of_mem`, `symm_mem_of_mem`. Commit `452e1483`.
- C1-N17 — `Lib/Geometry/Complex/FiniteQuotient.lean`, outputs `cyclic_base_descent`,
  `base_coordinate_power`. Commit `88a00f20`.
- C1-N18 — `Lib/Geometry/Complex/Real.lean` (new; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`), outputs `induced_real_isManifold`, `real_quotient_comparison`,
  `real_gluing_comparison`, `real_transport_iff`; helpers listed in the receipt. All FREE nodes
  N01–N18 are done. Commit `fac723ff`.
- C1-N19 — `Center/Native/Complex/OpenCenter.lean` (new; registered in `Center.lean`, probed in
  `Center/Proof/AxiomAudit.lean`), outputs `Center.Native.Complex.openAtlas`,
  `Center.Native.Complex.open_isManifold`. Commit `3ff9b792`.
- C1-N20 — `Center/Native/Complex/ToricCap.lean` (new; registered in `Center.lean`, probed in
  `Center/Proof/AxiomAudit.lean`), outputs `toricThreefold_isManifold`, `toricDeck_holomorphic`,
  `toricTube_isManifold`, `toricTube_action_holomorphic`, `toricCap_isManifold`, `capAtlas`,
  `cap_isManifold`; helpers `toricChart_holomorphic`, `toricCoordChart_holomorphicOn`,
  `holomorphic_of_chart`. Commit `5db5c701`.
- C1-N21 — `Center/Native/Complex/ClosedCenter.lean` (new; registered in `Center.lean`, probed
  in `Center/Proof/AxiomAudit.lean`), outputs `closedAtlas`, `closed_isManifold`. Commit
  `d9a1ab32` (amended trailer; supersedes `a94ce544`).
- C1-N22 — `Center/Native/Complex/ClosedCenter.lean`, outputs `analyticRealization`,
  `analyticRealization_chartedSpace`. Commit `0be32369`.
- C1-N23 — `Center/Native/Complex/ClosedCenter.lean`, output `projection_holomorphic`. Commit
  `10dbc86e`.
- C1-N24 — `Center/Native/Complex/FinitePointCharts.lean` (new; registered in `Center.lean`,
  probed in `Center/Proof/AxiomAudit.lean`), outputs `finitePoint_torus_free`,
  `finitePoint_family_free`. Commit `72486bf0`.
- C1-N25 — `Center/Native/Complex/FinitePointCharts.lean`, outputs `finiteQuotientAtlas`,
  `finiteNeighborhoodAtlas`, `finiteFamily_quotient`, `finiteNeighborhood_isManifold`. Commit
  `901d7cd7`.
- C1-N26 — `Center/Native/Complex/FinitePointCharts.lean`, output
  `finiteNeighborhood_atlas_unique`. All boundaries C1-N01 … C1-N26 are done. Commit: the
  `(C1-N26)` commit in the git log.

## In progress

- none

## Next

- Nothing of the ledger remains. The supplier obligations S19, S21, S23B, S23O, S23N, S25,
  S26 stay hypotheses exactly as recorded (they belong to lanes C2–C6). The standard checks
  are recorded in the receipt (§Standard checks).
  Axiom probes of CHARGED outputs are run through a scratch file
  `/home/goblin/.claude/jobs/06995e68/tmp/c1_axioms_Nxx.lean` with `lake.sh env lean` (the
  full `Center/Proof/AxiomAudit.lean` build is the coordinator's gate).
  Note for whoever continues: `Glue.chartL`/`chartR`/`chartedSpace` need `[Nonempty A] [Nonempty X]
  [Nonempty Y]`; a `let`-bound or binder structure of class type is a local instance, the most
  recent wins, so state facts about `d.symm` of a `Diffeomorph` under `(letI := …; …)`.
  Note for whoever continues: with two charted-space structures on one type in scope, dot-notation lemmas
  (`.contMDiff`, `.comp`, `.congr`) synthesize the most recent local instance; use
  `contMDiff_id_of_diffeomorphs` / fully explicit `@` applications in that situation.
  `IsLocalDiffeomorphAt.comp` takes the explicit model `K` and target `P` before the two proofs.

## Blocked

- `ComplexManifold.open_restriction_unique` (N03): returned to Stage 5 (signature defect, see
  receipt); not implemented. Nothing downstream can use the tautology; downstream uses of the
  intended fact go through `open_restriction_maxAtlas_eq`.
