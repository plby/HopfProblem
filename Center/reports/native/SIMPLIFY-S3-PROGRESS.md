# S3 — Stage 6 progress: the cusp inward-push Challenge

Seat `stage6-simplify-S3`, branch `seat/stage6-simplify-S3` from `center/native` @ `05eeac1d`.
Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_INWARD_PUSH_LEDGER.md`, SHA-256
`2f85396484c1c0549420e6b41b40c9bddc9f91852718472a56bdc9674b32a70d` (verified).
Model: Claude Opus 5.5. Lake only through `/home/goblin/seats/stage6-simplify-S3/lake.sh`
(`taskset -c 8-11`, git safe-directory env triple).

Resume aid: the per-node signatures (Lean text with `sorry` placeholders) are the `signature` and
`representation.additional_aggregate_block` fields of the ledger's §2 JSON records; the reviewer's
`recreate.py` in `/home/goblin/seats/freeze-simplify-S3/scratch/rereview-frozen-only-20261022/`
extracts them into `nodes.json`. Header used for module FREE files: the ledger header minus
`open CategoryTheory` where no category theory is imported (the namespace does not exist there).
Each boundary: focused `lake.sh build <module>`, `#print axioms` of its outputs (all within
`[propext, Classical.choice, Quot.sound]`), registration in `Lib.lean`/`Center.lean` and probes in
`Lib/AxiomAudit.lean`/`Center/Proof/AxiomAudit.lean`.

## Done

| Boundary | Node | Commit | Note |
|---|---|---|---|
| IP01 | N01 | `24703b93` | `AlgebraicTopology.SingularCochains.homologyMap_eq_of_homotopy` exists at HEAD with the recorded type (reuse-only; no code change) |
| IP02 | N02 | `e5903d18` | new FREE module `Lib/Topology/Homotopy/InwardPush.lean` (registered in `Lib.lean`, probed in `Lib/AxiomAudit.lean`): `Corner` … `exists_supported_push`; chart pullback of the radially cut-off diagonal translation, identity off the compact preimage of the `b`-ball |
| IP03 | N03 | `00e4cfba` | same file: `composeAt`, `finite_push` (list induction; a point outside `J` is fixed until one push moves it in), `compact_boundary_push` (finite subcover of `Jᶜ` by the N02 neighbourhoods), `collared_boundary_push` (tube lemma on the compact `B` for the collar level) |
| IP04 | N04 | `3031e5c0` | `IsCoveringMap.liftHomotopy_equivariant` appended to the existing `Lib/Topology/Homotopy/EquivariantCoveringLift.lean` (added `public import Mathlib.Topology.Homotopy.Lifting`); `(d δ)⁻¹ • L(s, δ•a)` is a lift of `K` from `f`, so equals `L` by `eq_liftHomotopy_iff` |
| IP05 | N05 | `94d40b6a` | new FREE module `Lib/Topology/Homotopy/LatticeInterpolation.lean` (registered, probed): `equivariantDescend` (quotient lift), `equalDisplacementHomotopy` (descended straight-line homotopy; continuity through the open quotient map `id × mk`), `_mk` lemmas by `rfl`, `equalDisplacementHomotopic_prod` |
| IP06 | N06 | `40279640` | new CHARGED legacy file `Center/Native/CuspFibre/PositiveGeometry.lean` (registered in `Center.lean`, probed in `Center/Proof/AxiomAudit.lean`): covering by `restrictPreimage` of `isQuotientCoveringMap_capMk`; corner charts `n = k = 3` from the real parts of a local chart `capMk ∘ chart σ`; angular action = existing `torusAct` (formula identified by `inwardAngularChart_eq`), descended through `continuous_lift_prod_right` |
| IP07 | N07 | `2a329ffc` | same file: `inwardLambda` is definitionally the existing `lam` (blowupMap components), so `inwardHexagonHomeo := hexagonHomeo` (region equal by definition); `hexagon_balance_unique` from `exists_balance` plus strict monotonicity of the difference of the triple products |
| IP08 | N08 | `1818cc67` | same file: side triples from `curveMap_fixed_lines`/`lam_of_rep_zero`; `hexInv_deck` from `hexagon_pair` (n ≠ 0) and the identity (n = 0) |
| IP09 | N09 | `722f2332` | same file: cells are the slices `z ↦ (z,0)` of the existing `collapseCell` (closed, locally finite by preimage); cover from `hexLin_sub_int_mem`; overlaps from `hexagon_translate_cases` |
| IP10 | N10 | `b01fc317` | new CHARGED file `Center/Native/CuspFibre/BoundaryLift.lean` (registered, probed): lift pasted over the N09 cells (`LocallyFinite.continuous`), agreement by `hexInv_deck`; `positiveBoundaryParam` = `homeoOfEquivCompactToT2` of `z ↦ collapse(productF(z,0))` (injective by `collapse_strata`, surjective through `fibrePoint` and `collapse_polar`) |
| IP11 | N11 | `33de841f` | new CHARGED file `Center/Native/CuspFibre/PositiveLogarithms.lean` (registered, probed): torus coordinates of positive points are real positive (`charValue_positive`); chart descended along the covering restricted to the interior (quotient map by `IsCoveringMap.isQuotientMap`) and its inverse along `ℝ² × (0,ε) → T_L × (0,ε)` with `IsQuotientMap.lift` |
| IP12 | N12 | `c7f65353` | new CHARGED file `Center/Native/CuspFibre/InwardPush.lean` (registered, probed): push from N03 `compact_boundary_push` on `Positive` with `V = {depth < ε}`; lift by `liftHomotopy` from `boundaryLift`, displacement by N04 (local `MulAction`s of `Multiplicative L`); straight line by N05 on `ℝ² ⧸ ℤ²` (ZSpan of `Pi.basisFun`) transported to `T_B`; three homotopies chained on `T_B × T_L` and transported by `productF` |
| IP13 | N13 | `6db0bce7` | existing file `Center/Native/CuspFibre/Collapse.lean` (append-only; added import of `Center.Native.CuspFibre.InwardPush`): N12 transported by `nativeCapEquiv`; model marking = native collar at angle 0 via `native_marking`, `isotopy 0 = 0`, `collarTorus_toTorus`; full-cap version uses the tube of radius `(r+1)/2` (the bound hypothesis is not needed) |
| IP14 | N14 | `588a25cf` | new CHARGED file `Center/Native/CuspFibre/InwardSpecialization.lean` (registered, probed): `R_ε ∘ i_ε = id` by `fixes`; N12 composed with `R_ε`; N01 `homologyMap_eq_of_homotopy` and `pullback_comp`; monodromy from `marking_circuit_homotopic` at `ε = bound`, `r = bound/2` |
| IP15 | N15 | `b6c2a05e` | new FREE module `Lib/LinearAlgebra/FreeModule/SplitSurjection.lean` (registered in `Lib.lean`, probed in `Lib/AxiomAudit.lean`): `OrzechProperty.bijective_of_surjective_of_finrank_le`; added Mathlib imports `Mathlib.Algebra.EuclideanDomain.Int` and `Mathlib.RingTheory.PrincipalIdealDomain` beyond the recorded two, solely to supply the instance `IsNoetherianRing ℤ` (hence `OrzechProperty ℤ`); no signature change |
| IP16 | N16 | `704d9f9d` | new CHARGED file `Center/Native/CuspFibre/LowDegrees.lean` (registered, probed): N15 on `Hmap baseProjection 1` (ranks from `fibreHomologyCoordinates 1` and `coordinateH1Equiv 2`); `p ∘ c = torusMap !![1,0,0,0;0,1,0,0]` from `collapse_strata`; coefficient naturality `coefficientEquiv_pullback`; basis via `s^* p^* = 1` and N15 on `Hco` (ranks from `fibreCohomologyCoordinates 1`, `characterClassEquiv 2`); `collapse_degree_zero/one` reused at their homes |
| IP17 | N17 | `8774bdd3` | new CHARGED file `Center/Native/CuspFibre/CollapseFormula.lean` (registered, probed); my content sits under the section comment `S3 N17 — the collapse formula hypothesis and its reductions` (the CF2 seat adds its own delimited section at merge). `CollapseFormula` is only DEFINED (a Prop), never asserted/registered/inhabited. Column reduction by `LinearMap.pi_ext'`; mixed/base reduction from `inwardPolygonClass = polygonClass` (definitional), `fibreHomologyCoordinates_double`-style coordinates, `angular_two_killed` through `torusMatrixMap diag(0,0,1,1)` and `coordinateTorusH2Coordinates_matrix` |
| IP18 | N18 | `369483d3` | new CHARGED file `Center/Native/CuspFibre/DegreeTwoSpecialization.lean` (registered, probed): every theorem takes `hCF2 : CollapseFormula` as an explicit hypothesis; evaluation naturality via `uliftIntCohomologyEvaluation_natural` (pattern of `Center/Native/CuspFibre/Specialization.lean`), `torusExteriorCoordinates_evaluation`, `fibreCohomologyCoordinates_evaluation`; `invariant_degree_two` for the range |
| IP19 | N19 | `957a3263` | new FREE module `Lib/RingTheory/GradedAlgebra/Surjectivity.lean` (registered, probed): list induction with `SetLike.GradedOne.one_mem`/`GradedMul.mul_mem`, `Submodule.span_induction`; the bijection through `AddMonoidHom.toIntLinearMap` (the signature's `Module.Free ℤ P` instances use `AddCommGroup.toIntModule`) and N15. The hypotheses `hf`, `h𝒥`, `himage` of the recorded signature are not needed by the proof (kept verbatim; `linter.unusedVariables` silenced for that declaration) |
| IP20 | N20 | `1da392fd` | new FREE legacy file `Lib/AlgebraicTopology/SingularCochains/IntegralRing/UnitPairing.lean` (registered, probed): evaluation `e` and `t = f_* ∘ linearCombination q` with `e t = 1` by `evaluation_natural`, `t e = 1` by N15; basis `Pi.basisFun.map e.symm`; the signature's `•` on `Hom` is `zsmul` while `Fintype.linearCombination` uses the `ModuleCat` smul, bridged by `int_smul_eq_zsmul` |
| IP21 | N21 | `179bcf74` | existing FREE file `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`: appended `orderedCup_evaluation_coordinates` (from `coordinateCohomologyBasis_apply` and `Basis.repr_self`); the other thirteen outputs are reuse-only at their existing homes (all present at HEAD: seven in `IntegralRing/CoefficientComparison.lean`, six in `TorusExterior.lean`) |
| IP22 | N22 | `edf6c561` | new CHARGED file `Center/Native/CuspFibre/CupSpecialization.lean` (registered, probed): exterior coordinates of ordered character products from `wedgeTwo_period`/`wedgeThree_period`/`orderedCup_top_period` (via `torusExteriorCoordinates_evaluation` and `coefficientNormalization_evaluation`); cup naturality `coefficientPullback_cup`; `cup (orderedCup v) (orderedCup w) = orderedCup (Fin.append v w)` in the total ring; bijectivity onto invariants by N15 on a two- resp. one-coordinate projection (`mem_invariants_three`). N19 is not used (N15 suffices) |
| IP23 | N23 | `ab0511bf` | new CHARGED file `Center/Native/CuspFibre/CupSections.lean` (registered, probed): definitions verbatim from the record; unit pairings from N22's pullbacks through `coefficientEquiv_pullback`/`coefficientNormalization_evaluation`/`torusExteriorCoordinates_evaluation`; sections and bases from N20 `unit_pairing_section` (ranks from `fibreHomologyCoordinates 3/4`); `zsmul` vs module smul bridged by `int_smul_eq_zsmul` |
| IP24 | N24 | `5ad7a32d` | same file `CupSections.lean` (added the recorded imports `CollapseMatrix`, `HomologySurjectivity`): degree 1 by `baseSection = collapse ∘ baseIncl` and N16; degree 2 by CF2 and `collapseMatrix_section`; degrees 3/4 by N23 |
| IP25 | N25 | `3206c8fd` | new CHARGED file `Center/Native/CuspFibre/IntegralSpecialization.lean` (registered, probed): degree-zero values via cocycle representatives (`zeroCochainEvaluate_pullback`, `evaluation_cocycleClass` on point classes); monodromy by evaluation naturality and `coordinateH1_matrix_natural`/`coordinateTorusH2/H3Coordinates_matrix`, top degree by `MappingTorusCohomology.pullback_topClass` (added import `Lib.Topology.MappingTorus.RestrictionCohomology`); specialization iso from N16/N18/N22 plus new degree-0/1 bijectivity; native part by `nativeFibreEquiv` and the model/native monodromy equality (`T0 = T₀`) |

## In progress

None: all 25 boundaries done; final checks run and recorded in `SIMPLIFY-S3-STAGE6.md`.

## Next

Nothing left for this seat (coordinator: merge). Probe helper used: a scratch file importing the module with `#print axioms` lines, run by `lake.sh env lean`.

## Blocked

None.

## Review fixes (2026-10-23)

Fix agent: Claude Fable 5.1 (effort: high), fresh seat on the same branch, brief
`/home/goblin/seats/briefs/fix-stage6-simplify-S3.md`; findings from
`/home/goblin/s6-notes/review/stage6-simplify-S3-FABLE-REVIEW.md` §3c, §3d, §4 (verdict MERGEABLE WITH
FIXES). Binding: no recorded signature changes (public names and statements of all 153 recorded outputs
byte-identical); no `sorry`/`axiom`/`opaque`/`native_decide`; nothing under `Shared/Proof`, `Hopf/Proof`;
S3's content in `CollapseFormula.lean` and `IntegralSpecialization.lean` stays in delimited `/-! ## … -/`
sections with unchanged public names (the CF2 seat concatenates into those files). Order of work:
F1+F3, F8, F12, F5, F6, F9, F11, F4, F2, F14, F7. One commit per finding; a fresh agent resumes from
this table and the committed state.

| Finding | Status | Note |
|---|---|---|
| F1 receipt deviations (extra import N17; unused hypotheses N03/N04/N05/N06; route changes N09/N10/N12/N22/N23) | done | receipt "Deviations" section; dead hypotheses stay in the signatures (Stage-5 matter) |
| F3 receipt: N07 homeomorphism is Lib's, `hexagon_balance_unique` unconsumed; HEAD `#check` certificates for the eleven consumed landed helpers | done | receipt "N07 realization" item and "Type certificates" subsection (verbatim `lake.sh env lean` output) |
| F8 CollapseFormula.lean section header without seat/node label | done | `/-! ## The collapse formula hypothesis and its reductions -/` |
| F12 DegreeTwoSpecialization.lean docstring "onto the monodromy invariants" | done | docstring of `collapse_pullback_two_range` |
| F5 LatticeInterpolation.lean: file-wide linter options → `set_option … in` per declaration | done | `unusedVariables` on `equivariantDescend` only (`hΛ`, `hL`); `unusedSectionVars` on the three theorems (the section's `FiniteDimensional` instances); the other declarations need no option |
| F6 `equalDisplacementHomotopic_prod` via Mathlib `Homotopy.prodMap` | done | `⟨(equalDisplacementHomotopy …).prodMap (ContinuousMap.Homotopy.refl _)⟩` |
| F9 delete private `composeAt_nil`; audit probes for `BoundaryChart.{n,k,k_pos,k_le,chart}` and the three reuse-only N21 names | done | probes appended to the S3-N02/N03 and S3-N21 blocks of `Lib/AxiomAudit.lean`; all eight within `[propext, Classical.choice, Quot.sound]` (scratch probe) |
| F11 IntegralSpecialization.lean: use `Center.Native.exteriorSquare_transpose`/`exteriorCube_transpose` (`.symm`); Lib home if cheap | done | private duplicates deleted; the two `rw`s use the `Center.Native` lemmas forward (their sides are the flipped ones). Not moved to Lib: TorusInvariants.lean's copies are in its frozen chain and may not be touched, so a Lib copy would be a third statement of the same fact |
| F4 copied code: `q_positive`, `nonneg_of_capMk_eq` → Lib PositivePart lemmas; `clemensToW_fibreIntoTube` → Lib Retraction lemma; Center InwardPush.lean:185–189 → `coverDeck` | done | (a) done: `Geometry.Toric.A2.q_positive`, `nonneg_of_capMk_eq` are public in `Lib/Geometry/Toric/A2/PositivePart.lean` (extracted from `positive_compact`, which now uses them); the private Center copies are deleted. (b) done: `CompatibleRetraction.retraction_of_zero` and `retraction_comp_inclusion` in `Lib/Topology/Homotopy/LocalCollapse/Retraction.lean` (the former inline `h` of `homotopyEquiv`, which now uses it); `clemensToW_fibreIntoTube` is an application of `retraction_of_zero`. (c) done: one private `capMk_smul` in Center InwardPush.lean serves `coverDeck` and the equivariance argument of `pushLift_deck` |
| F2 generic helpers: one copy of the `Hpull` lemmas next to `Hpull`; generic lemmas to Lib; Mathlib names for `det_two`/`det_three`/`convex_mem`/`toCircle_coe`/`log_ne_zero_of_mem` | done | Round A: `det_two`/`det_three` → `Matrix.det_fin_two/three` (by `erw`: the goal's matrices are function-typed, which is why the packet had restated them); `convex_mem` → `convex_Ioo`; `log_ne_zero_of_mem` → `Real.log_ne_zero_of_pos_of_ne_one`; `toCircle_coe` KEPT as private `toCircle_coe_exp` (it is `AddCircle.toCircle_apply_mk` + `Circle.coe_exp` + a `ring` normalization of the exponent, consumed in that normal form by the `Complex.exp_add` chain; the name no longer resembles Mathlib's `AddCircle.toCircle_coe`); `AddMonoidHom.injective_of_surjective_coords` → `Lib/LinearAlgebra/FreeModule/SplitSurjection.lean`; `cornerPart`/`cornerPoint` family (generalized to `Corner n n`) → `Lib/Topology/Homotopy/InwardPush.lean` (new `public import Mathlib.Analysis.Complex.Basic`); `expVector` family and `torusCoordinate_two_eq_height` → `Lib/Geometry/Toric/A2/Marking.lean`. Round B: `Hpull_comp`, `Hpull_homotopic`, `homeomorphPullbackEquiv` next to `Hpull` in `Lib/Geometry/Toric/A2/Model.lean`; `coefficientNormalization_liftedPullback` and `coefficientCup_normalization` in `Lib/AlgebraicTopology/SingularCochains/IntegralRing/CoefficientComparison.lean` (no Lib A2 file imports the coefficient comparison, so `Hpull_normalization` cannot sit next to `Hpull`; LowDegrees.lean keeps a one-line definitional bridge `hpull_normalization := coefficientNormalization_liftedPullback (TopCat.ofHom f) r a`); the ℤⁿ-lattice/torus block for all `n` (`integerLattice`, `mem_integerLattice`, `span_integerLattice`, `isOpenQuotientMap_coordinateProjection`, `isQuotientMap_coordinateProjection`, `coordinateProjection_add_intCast`, `isQuotientMap_integerLatticeMk`, `latticeToTorus(_factors,_mk)`, `isQuotientMap_coordinateProjectionMap`, `torusToLattice(_factors,_mk)`) in `Lib/AlgebraicTopology/SingularHomology/TorusCoordinates.lean`, namespace `PeriodTorusHigherHomology`; Center InwardPush.lean keeps `planeLattice := integerLattice 2` and the `L`-typed `mem_planeLattice`/`span_planeLattice` bridges; `isQuotientMap_logBase` is one line. Focused builds of every touched module green (last: 9180 jobs). Not done inside F2: the rotation helpers `rotHom`/`rotLattice`/`rotC` stay in Center (they name `B0`/`marking_deck_displacement`) |
| F14 minor items (`d * 1`, unused `open scoped`, redundant `open _root_…`, `composeAt_cons` visibility) | not done | stopped by owner instruction (2026-10-23) before this finding; the review's list stands |
| F7 drop the three unused `public import`s (record in receipt) | not done | stopped by owner instruction before this finding; note for whoever does it: `Lib/Topology/Homotopy/LatticeInterpolation.lean` now needs `Mathlib.Topology.Homotopy.Basic` for `Homotopy.prodMap` (F6), currently reached through `Mathlib.Topology.Homotopy.Affine`, so dropping `Affine` must add `Basic` |

Final checks after the fixes: not re-run by this seat (owner stop); the comprehensive gate is the
coordinator's. Every finding was committed only after a green focused `lake.sh build` of the
touched modules; `git diff --check` clean; isolation greps (Lib → Shared/Hopf/Center/W4W1, Center →
Hopf) empty at head.
| F10, F13 | done (ledger matters) | noted in the receipt's "For the ledger" paragraph only |
