# S3 — Stage 6 receipt: the cusp inward-push Challenge

Model: Claude Opus 5.5 (effort: high). Seat `stage6-simplify-S3`, branch `seat/stage6-simplify-S3`,
worktree `/home/goblin/hopf-stage6-simplify-S3`, base `center/native` @
`05eeac1d5a0ab8077aa819de467176f308cffcf5`.

Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_INWARD_PUSH_LEDGER.md`, SHA-256
`2f85396484c1c0549420e6b41b40c9bddc9f91852718472a56bdc9674b32a70d` (verified at the start of each
session). N01–N05 were done by the previous agent (head `94d40b6a` when this session started);
N06–N25 by this session.

Lake only through `/home/goblin/seats/stage6-simplify-S3/lake.sh` (`taskset -c 8-11`, git
safe-directory triple); the shared package checkout was never changed (the wrapper never exited 99).
No `sorry`, `axiom`, `opaque` or `native_decide` in any file of this packet. CF2
(`Geometry.Toric.A2.CollapseFormula`) is only *defined* as a proposition (N17) and appears
everywhere else as an explicit hypothesis `hCF2 : CollapseFormula` (resp.
`NativeCollapseFormula`); it is not asserted, not registered and not inhabited.

## Boundaries

Focused check of every boundary: `lake.sh build <destination module>` — `Build completed
successfully`. Axiom line of every boundary: every public output `#print axioms` within
`[propext, Classical.choice, Quot.sound]` (probed by a scratch file importing the module; all
outputs are also probed in `Lib/AxiomAudit.lean` resp. `Center/Proof/AxiomAudit.lean`).

| Boundary | Node | Commit | Destination | Outputs |
|---|---|---|---|---|
| IP01 | N01 | `24703b93` | `Lib/AlgebraicTopology/SingularCochains.lean` (reuse-only) | `AlgebraicTopology.SingularCochains.homologyMap_eq_of_homotopy` |
| IP02 | N02 | `e5903d18` | `Lib/Topology/Homotopy/InwardPush.lean` (new, module) | `Topology.InwardPush.{Corner, strictInterior, radialCutoff, cornerVector, radialPush, BoundaryChart, exists_supported_push}` |
| IP03 | N03 | `00e4cfba` | same | `Topology.InwardPush.{composeAt, finite_push, compact_boundary_push, collared_boundary_push}` |
| IP04 | N04 | `3031e5c0` | `Lib/Topology/Homotopy/EquivariantCoveringLift.lean` (existing) | `IsCoveringMap.liftHomotopy_equivariant` |
| IP05 | N05 | `94d40b6a` | `Lib/Topology/Homotopy/LatticeInterpolation.lean` (new, module) | `ContinuousMap.{equivariantDescend, equivariantDescend_mk, equalDisplacementHomotopy, equalDisplacementHomotopy_mk, equalDisplacementHomotopic_prod}` |
| IP06 | N06 | `40279640` | `Center/Native/CuspFibre/PositiveGeometry.lean` (new) | `inwardAngularChart, positiveInterior, PositiveCover, positiveCoverProjection, positiveCoverProjection_isCoveringMap, positiveCover_iff_chart, positiveDepth_nonnegative, positiveDepth_norm, positive_boundary_compact, positive_boundary_charts, inwardAngularChart_height, capAngularAction, capAngularAction_mk, capAngularAction_height, capAngularAction_central` |
| IP07 | N07 | `2a329ffc` | same | `inwardLambda, inwardHexagonRegion, inwardHexagonCoordinates, inwardHexagonHomeo, inwardHexagonInverse, normalized_hexagon_coordinates, normalized_hexagon_inverse, hexagon_balance_unique` |
| IP08 | N08 | `1818cc67` | same | `inwardSidePair, oppShift_eq_neg_B0_sidePair, side_coordinate_triples, hexInv_deck` |
| IP09 | N09 | `722f2332` | same | `inwardHexLinear, inwardOnSide, boundaryCell, boundaryCell_cover, boundaryCell_closed, boundaryCell_locallyFinite, boundaryCell_overlap` |
| IP10 | N10 | `b01fc317` | `Center/Native/CuspFibre/BoundaryLift.lean` (new) | `boundaryLift, boundaryLift_cell, boundaryLift_deck, boundaryLift_height, positiveBoundaryParam, boundaryParam_lift, collapseProd_boundaryParam` |
| IP11 | N11 | `33de841f` | `Center/Native/CuspFibre/PositiveLogarithms.lean` (new) | `PositiveInteriorTube, positiveExpCover, positiveExpCover_value, positiveLogLift, positiveLogLift_deck, positiveLogChart, positiveLogChart_height, positiveLogChart_lift, positiveLogChart_inverse` |
| IP12 | N12 | `c7f65353` | `Center/Native/CuspFibre/InwardPush.lean` (new) | `collapse_marking_homotopic` |
| IP13 | N13 | `6db0bce7` | `Center/Native/CuspFibre/Collapse.lean` (existing, append-only) | `Center.Native.CuspFibre.{native_marked_homotopy, native_marked_tube_homotopy}` |
| IP14 | N14 | `588a25cf` | `Center/Native/CuspFibre/InwardSpecialization.lean` (new) | `specialization_eq_collapse, specialization_shrink, collapse_monodromy_fixed` |
| IP15 | N15 | `b6c2a05e` | `Lib/LinearAlgebra/FreeModule/SplitSurjection.lean` (new, module) | `LinearMap.{bijective_of_surjective_of_equal_free_rank, leftInverse_of_rightInverse_of_equal_free_rank}` |
| IP16 | N16 | `704d9f9d` | `Center/Native/CuspFibre/LowDegrees.lean` (new) | `baseCohomologyA, baseCohomologyB, baseProjection_homology_one_bijective, baseSection_baseProjection_one, baseProjection_collapse, baseCohomologyA_pullback, baseCohomologyB_pullback, baseCohomology_basis` |
| IP17 | N17 | `8774bdd3` | `Center/Native/CuspFibre/CollapseFormula.lean` (new; own delimited section) | `inwardPolygonClass, CollapseFormula, collapseFormula_iff_columns, collapseFormula_iff_mixed_base` |
| IP18 | N18 | `369483d3` | `Center/Native/CuspFibre/DegreeTwoSpecialization.lean` (new) | `degreeTwoClassC, degreeTwoClassD, collapse_pullback_two, collapse_pullback_two_range, collapse_pullback_two_inverse, degreeTwoClassC_pullback, degreeTwoClassD_pullback` |
| IP19 | N19 | `957a3263` | `Lib/RingTheory/GradedAlgebra/Surjectivity.lean` (new, module) | `GradedAlgebra.{homogeneous_surjective_of_monomial_span, homogeneous_bijective_of_surjective}` |
| IP20 | N20 | `1da392fd` | `Lib/AlgebraicTopology/SingularCochains/IntegralRing/UnitPairing.lean` (new) | `SingularIntegralCohomology.{unit_pairing_section, unit_pairing_dual_basis}` |
| IP21 | N21 | `179bcf74` | `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean` (existing) | new: `SingularIntegralCohomology.orderedCup_evaluation_coordinates`; the other thirteen recorded outputs are reuse-only and present at HEAD |
| IP22 | N22 | `edf6c561` | `Center/Native/CuspFibre/CupSpecialization.lean` (new) | `cupAC, cupBD, cupDC, cupAC_pullback, cupBD_pullback, cupDC_pullback, higher_pullback_bijective` |
| IP23 | N23 | `ab0511bf` | `Center/Native/CuspFibre/CupSections.lean` (new) | `cupHomologySectionThree, cupHomologySectionThree_apply, cupHomologySectionFour, cupHomologySectionFour_apply, cupHomologySectionThree_rightInverse, cupHomologySectionFour_rightInverse, cupHomologyThree_basis, cupHomologyFour_basis` |
| IP24 | N24 | `5ad7a32d` | same | `cupCollapseHomologySection, cupCollapseHomologySection_{zero,one,two,three,four}, cupCollapseHomologySection_rightInverse` |
| IP25 | N25 | `3206c8fd` | `Center/Native/CuspFibre/IntegralSpecialization.lean` (new) | `torusExteriorCoordinates_zero, torusExteriorCoordinates_monodromy, specializationIso, specializationIso_eq_pullback, specialization_dual_matrix`; `Center.Native.CuspFibre.{NativeCollapseFormula, nativeDegreeTwoCollapse, nativeDegreeTwoCollapse_map, nativeSpecialization, nativeSpecialization_pullback, nativeDegreeTwoCollapse_coordinates}` |

Unqualified CHARGED names are in `Geometry.Toric.A2`. Every new module is registered in `Lib.lean`
resp. `Center.lean`. Per-boundary implementation notes are in `SIMPLIFY-S3-PROGRESS.md`.

## Returns and supplier waits

None. No Stage-5 return, no Stage-1–3 return, no supplier wait.

## Deviations worth a reviewer's look (none changes a recorded signature)

- **Landed helpers consumed under ruling (f).** Several proofs use declarations that exist at HEAD
  but that the ledger's frozen-only manifest lists among the former inputs (e.g.
  `isQuotientCoveringMap_capMk`, `hexagonHomeo`, `lam`, `hexagon_pair`, `collapseCell`,
  `hexagon_translate_cases`, `torusAct`, `deck_torusAct`, `deck_torusPoint`, `polarSurface`,
  `polygonClass`). They are used in proofs only; no recorded signature names them. In particular
  `inwardHexagonHomeo := hexagonHomeo` (the ratios `inwardLambda` are definitionally `lam`) and
  `inwardPolygonClass` is definitionally `polygonClass`.
- **N15 imports.** The recorded production imports (`Mathlib.LinearAlgebra.Dimension.Free`,
  `Mathlib.RingTheory.Noetherian.Orzech`) do not provide `IsNoetherianRing ℤ`; added
  `Mathlib.Algebra.EuclideanDomain.Int` and `Mathlib.RingTheory.PrincipalIdealDomain`.
- **N25 import.** Added `Lib.Topology.MappingTorus.RestrictionCohomology` for
  `MappingTorusCohomology.pullback_topClass` (top-degree monodromy).
- **N19 unused hypotheses.** `homogeneous_surjective_of_monomial_span` does not need its hypotheses
  `hf`, `h𝒥`, `himage`; kept verbatim, unused-variable linter silenced for that declaration.
- **N22 proof route.** Surjectivity onto the invariants is shown by explicit preimages and
  bijectivity by N15; the N19 lemma is not invoked (it would give the same).
- **N13.** `native_marked_homotopy` does not need its hypothesis `h : r < nativeRetraction.bound`
  (the model homotopy is used in the tube of radius `(r+1)/2 < 1`); kept verbatim.
- **N17 shared file.** `Center/Native/CuspFibre/CollapseFormula.lean` holds only this seat's
  section `S3 N17 — the collapse formula hypothesis and its reductions`; the CF2 seat writes its own
  section into the same path on its branch (merge by concatenation, as its brief says).
- **N25 shared path.** The CF2 seat's brief also lists `Center/Native/CuspFibre/IntegralSpecialization.lean`
  among its destinations; this seat's file is self-contained under `namespace Geometry.Toric.A2` and
  `namespace Center.Native.CuspFibre`.

## Final checks (run at head `3206c8fd` plus this receipt)

All through `/home/goblin/seats/stage6-simplify-S3/lake.sh` (`taskset -c 8-11`).

- `lake build Lib Shared Center Center.Proof.AxiomAudit W4W1`: `Build completed successfully (9904 jobs).`
  Every `#print axioms` line printed by the rebuilt `Center/Proof/AxiomAudit.lean` (756 lines) is
  within `[propext, Classical.choice, Quot.sound]`.
- `lake build Lib.AxiomAudit`: `Build completed successfully (9571 jobs).` All 5101 printed axiom
  lines within `[propext, Classical.choice, Quot.sound]`.
- Chain `lake build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9627 jobs).`
  The only `declaration uses 'sorry'` is the sanctioned `Challenge.lean:42:8`.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps (`.lean` files): Lib → Shared/Hopf/Center/W4W1: 0; Shared → Hopf/Center: 0;
  Center → Hopf: 0. No change under `Hopf/`, `Shared/Proof/` or to `Challenge.lean`. The FREE files
  of this packet name no project constant.
- Closure (`lake.sh env lean --run scripts/closure_count.lean <module> <constant> <prefix>`), all `0`
  for both prefixes `Shared.Proof.LCP` and `Hopf`:
  - `Center.Native.CuspFibre.InwardSpecialization Geometry.Toric.A2.specialization_eq_collapse`:
    39911 constants, 0 / 0.
  - `Center.Native.CuspFibre.InwardSpecialization Geometry.Toric.A2.collapse_monodromy_fixed`:
    40015 constants, 0 / 0.
  - `Center.Native.CuspFibre.IntegralSpecialization Center.Native.CuspFibre.nativeSpecialization`:
    60219 constants, 0 / 0.
  - `Center.Native.CuspFibre.IntegralSpecialization Center.Native.CuspFibre.nativeDegreeTwoCollapse_coordinates`:
    56080 constants, 0 / 0.
  - `Center.Native.CuspFibre.Collapse Center.Native.CuspFibre.native_marked_tube_homotopy`:
    35356 constants, 0 / 0.

## What is left

Nothing of this packet. Open mathematically (outside this seat): CF2 itself (the CF2 seat). The
coordinator merges; never pushed, never merged here.
