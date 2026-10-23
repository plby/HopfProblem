# S3 — Stage 6 receipt: the cusp inward-push Challenge

Model: Claude Opus 5.5 (effort: high). Seat `stage6-simplify-S3`, branch `seat/stage6-simplify-S3`,
worktree `/home/goblin/hopf-stage6-simplify-S3`, base `center/native` @
`05eeac1d5a0ab8077aa819de467176f308cffcf5`.

Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_INWARD_PUSH_LEDGER.md`, SHA-256
`2f85396484c1c0549420e6b41b40c9bddc9f91852718472a56bdc9674b32a70d` (verified at the start of each
session). N01–N05 were done by the previous agent (head `94d40b6a` when this session started);
N06–N25 by this session. The review fixes of 2026-10-23 (section "Review fixes" of
`SIMPLIFY-S3-PROGRESS.md`, after the independent review
`/home/goblin/s6-notes/review/stage6-simplify-S3-FABLE-REVIEW.md`) are by Claude Fable 5.1 (effort: high).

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
- **N17 import.** `Center/Native/CuspFibre/CollapseFormula.lean` imports
  `Lib.Geometry.Toric.A2.GraphWinding` (not in the recorded N17 import list) for `thetaCharacter`, used
  in the statement-side coordinates of the mixed/base reduction.
- **Unused hypotheses (beyond N13, N19 above; all kept verbatim in the signatures, unused-variable
  linter silenced per declaration).** N03 `collared_boundary_push` does not use `hBclosed : IsClosed B`
  or `hcollar : IsOpenEmbedding h` (the tube lemma on the compact `B` suffices). N04
  `liftHomotopy_equivariant` does not use `hΔ` (continuity of the Δ-action; the uniqueness lemma
  `IsCoveringMap.eq_liftHomotopy_iff` needs only the continuity of the candidate lift). N05: none of the
  five declarations uses `hΛ`, `hL` (span = ⊤), `[DiscreteTopology Λ]`, `[DiscreteTopology L]` or the
  section's `[FiniteDimensional ℝ E]`, `[FiniteDimensional ℝ F]`: descent and the straight-line homotopy
  only need `QuotientAddGroup` and the open quotient map, so the statements hold for arbitrary additive
  subgroups (the ledger §1 retains both span hypotheses deliberately). N06 `positive_boundary_charts`
  does not use `hp : positiveDepth p = 0` (every positive point has a corner chart). Each proof proves
  the recorded statement without the hypothesis; the recorded theorems are weaker than what was proved,
  never stronger, and every hypothesis set is satisfiable. Dropping them is a Stage-5 amendment, not
  this seat's.
- **Route changes (the recorded dependency edge is not realized; the conclusion is proved by an honest
  alternative).** N09 `boundaryCell_cover` uses Lib's floor/triangle case analysis `hexLin_sub_int_mem`
  rather than P054c's Q-minimization. N10 `boundaryLift` pastes the cells by `LocallyFinite.continuous`
  with the overlap agreement taken directly from N08 `hexInv_deck` at `n := m − n`; N09
  `boundaryCell_overlap` is not on the proof path. N12 `collapse_marking_homotopic` does not use N05
  `equalDisplacementHomotopic_prod` (the product homotopy is formed in place). N22
  `higher_pullback_bijective` does not use N21 `orderedCup_evaluation_coordinates` (coordinates come
  from `wedgeTwo_period`/`wedgeThree_period`/`orderedCup_top_period`) nor N19 (see above). N23 does not
  use N20 `unit_pairing_dual_basis` (only `unit_pairing_section`).
- **N07 realization.** The N07 homeomorphism is Lib's: `inwardHexagonHomeo := hexagonHomeo`, with
  `inwardLambda ≡ lam`, `inwardHexagonRegion ≡ hexagonRegion`, `inwardHexagonCoordinates ≡ hexagonCoords`
  and `inwardHexagonInverse ≡ hexInv` definitionally (the same formulas on the ordered line coordinates
  of `surfaceBlowupHomeo`); bijectivity and the compact-to-T2 argument come from Lib's
  `hexagonCoords_injective`/`hexagonCoords_surjective`. The N07 theorem `hexagon_balance_unique` (the
  textbook's strict-monotonicity + IVT uniqueness of P054a) is a correct re-proof consumed by nothing in
  the tree. Likewise `inwardSidePair ≡ sidePair`, `inwardHexLinear ≡ hexLin`, `inwardOnSide ≡ onSide`,
  `boundaryCell n = (fun z => (z, 0)) ⁻¹' collapseCell n`.

### Type certificates of the consumed landed helpers (ruling (f))

Verbatim `#check` output at the current head (`lake.sh env lean` on a scratch file importing
`Lib.Geometry.Toric.A2.{LocalTopology, PolarSurface, Collapse, Model, CentralHomology}`):

```text
@Geometry.Toric.A2.isQuotientCoveringMap_capMk : ∀ [Geometry.Toric.A2.ModelHypotheses],
  IsQuotientCoveringMap (⇑Geometry.Toric.A2.capMk) Geometry.Toric.A2.DeckGroup
@Geometry.Toric.A2.hexagonHomeo : [Geometry.Toric.A2.ModelHypotheses] →
  ↑Geometry.Toric.A2.Hexagon ≃ₜ ↑Geometry.Toric.A2.hexagonRegion
Geometry.Toric.A2.lam : Fin 3 → Geometry.Toric.A2.S → ℝ
Geometry.Toric.A2.hexagon_pair : ∀ (h h' : ↑Geometry.Toric.A2.Hexagon) {n : Fin 2 → ℤ},
  n ≠ 0 →
    Geometry.Toric.A2.hexagonCoords ↑h' = Geometry.Toric.A2.hexagonCoords ↑h + Geometry.Toric.A2.hexInt n →
      ∃ k,
        n = Geometry.Toric.A2.sidePair k ∧
          ↑h ∈ Geometry.Toric.A2.boundaryCurve k ∧ ↑↑h' = (Geometry.Toric.A2.deck (Geometry.Toric.A2.oppShift k)) ↑↑h
Geometry.Toric.A2.collapseCell : (Fin 2 → ℤ) → Set ((Fin 2 → ℝ) × Geometry.Toric.A2.Tf)
@Geometry.Toric.A2.hexagon_translate_cases : ∀ {P : ℝ × ℝ} {n : Fin 2 → ℤ},
  Geometry.Toric.A2.hexGauge P ≤ 1 →
    Geometry.Toric.A2.hexGauge (P + Geometry.Toric.A2.hexInt n) ≤ 1 →
      n ≠ 0 → ∃ k, n = Geometry.Toric.A2.sidePair k ∧ Geometry.Toric.A2.onSide k P
Geometry.Toric.A2.torusAct : Geometry.Toric.A2.Tf → Geometry.Toric.A2.Y → Geometry.Toric.A2.Y
Geometry.Toric.A2.deck_torusAct : ∀ (μ : Geometry.Toric.A2.L) (y : Geometry.Toric.A2.Tf) (p : Geometry.Toric.A2.Y),
  (Geometry.Toric.A2.deck μ) (Geometry.Toric.A2.torusAct y p) =
    Geometry.Toric.A2.torusAct y ((Geometry.Toric.A2.deck μ) p)
Geometry.Toric.A2.deck_torusPoint : ∀ (μ : Geometry.Toric.A2.L) (u : Geometry.Toric.A2.C3)
  (hu : ∀ (i : Fin 3), u i ≠ 0),
  (Geometry.Toric.A2.deck μ) (Geometry.Toric.A2.torusPoint u hu) =
    Geometry.Toric.A2.torusPoint ![u 0 * u 2 ^ μ 0, u 1 * u 2 ^ μ 1, u 2] ⋯
@Geometry.Toric.A2.polarSurface : [Geometry.Toric.A2.ModelHypotheses] →
  C(↑Geometry.Toric.A2.Hexagon × Geometry.Toric.A2.Tf, Geometry.Toric.A2.S)
@Geometry.Toric.A2.polygonClass : [Geometry.Toric.A2.ModelHypotheses] → ↑(Geometry.Toric.A2.H Geometry.Toric.A2.W 2)
```

## Review fixes (2026-10-23, Claude Fable 5.1)

Per-finding state: the "Review fixes" table of `SIMPLIFY-S3-PROGRESS.md`. Done: F1, F3, F4, F5,
F6, F8, F9, F11, F12, F2 (except the project-specific rotation helpers, which stay in Center);
F10/F13 noted above; not done: F7, F14. No recorded signature changed; every commit was made after
a green focused build of the touched modules. New Lib declarations (all FREE, importing nothing of
Shared/Hopf/Center/W4W1): `Geometry.Toric.A2.{q_positive, nonneg_of_capMk_eq}` (PositivePart),
`CompatibleRetraction.{retraction_of_zero, retraction_comp_inclusion}` (LocalCollapse/Retraction),
`AddMonoidHom.injective_of_surjective_coords` (FreeModule/SplitSurjection),
`Topology.InwardPush.{cornerPart, continuous_cornerPart, cornerPoint, continuous_cornerPoint,
cornerPoint_nonneg, cornerPart_cornerPoint, cornerPoint_cornerPart}` (Homotopy/InwardPush),
`Geometry.Toric.A2.{expVector, expVector_pos, expVector_complex, torusCoordinate_two_eq_height}`
(Marking), `Geometry.Toric.A2.{Hpull_comp, Hpull_homotopic, homeomorphPullbackEquiv}` (Model),
`SingularIntegralCohomology.{coefficientNormalization_liftedPullback, coefficientCup_normalization}`
(IntegralRing/CoefficientComparison), `PeriodTorusHigherHomology.{integerLattice, mem_integerLattice,
span_integerLattice, isOpenQuotientMap_coordinateProjection, isQuotientMap_coordinateProjection,
coordinateProjection_add_intCast, isQuotientMap_integerLatticeMk, latticeToTorus_factors,
latticeToTorus, latticeToTorus_mk, isQuotientMap_coordinateProjectionMap, torusToLattice_factors,
torusToLattice, torusToLattice_mk}` (SingularHomology/TorusCoordinates). New Lib import: `public
import Mathlib.Analysis.Complex.Basic` in `Lib/Topology/Homotopy/InwardPush.lean` (for the corner
points of `ℂⁿ`). Deleted: the private `composeAt_nil` (Lib InwardPush) and every private Center
copy the review listed, except `toCircle_coe` (kept as `toCircle_coe_exp`: a `ring`-normalized
composite of `AddCircle.toCircle_apply_mk` and `Circle.coe_exp`, consumed in that normal form).

## For the ledger

Matters that belong to a Stage-5 amendment, not to this packet (recorded here only): the dead
hypotheses listed under "Unused hypotheses" above (N03, N04, N05, N06, N13, N19); recorded outputs with
no consumer in the tree (N19 both lemmas, N20 `unit_pairing_dual_basis`, N21
`orderedCup_evaluation_coordinates`, N03 `collared_boundary_push`, N05 `equalDisplacementHomotopic_prod`,
N07 `hexagon_balance_unique`, N09 `boundaryCell_overlap` — candidates for the Unused tree or for a
ledger amendment); and recorded imports that no declaration uses (`Center.Native.CuspFibre.BoundaryLift`
and `PositiveGeometry` in LowDegrees.lean, `PositiveGeometry` in CollapseFormula.lean,
`Lib.LinearAlgebra.FreeModule.SplitSurjection` in DegreeTwoSpecialization.lean,
`Lib.RingTheory.GradedAlgebra.Surjectivity` in CupSpecialization.lean), kept because the ledger records
them.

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

## Cleanup moves (2026-10-23)

The frozen S3 amendment's dropped imports (N16, N17, N18, N22) are removed and its
RETIRED-candidates (`collapseFormula_iff_mixed_base`, `NativeCollapseFormula`, `inwardPolygonClass`,
`collapseFormula_iff_columns` and the seven private helpers) are moved verbatim to `Unused/`; see
`CF2-STAGE6.md`, "Cleanup moves (2026-10-23)".
