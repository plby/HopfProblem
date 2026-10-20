# Torus cohomology ring — Stage 6 receipt

Model: Claude Opus 5.5. Seat `stage6-torus-ring`, branch `seat/stage6-torus-ring`.

## Verified inputs

- Ledger `/home/goblin/s6-notes/S6-W1-W4/LIB_TORUS_COHOMOLOGY_RING_LEDGER.md`:
  `sha256sum` = `f033d07a2d6af83d417afef8e6306e3aff135518fc11f7b4c04434e024f7dc2d`
  (equals the reviewed hash).
- Starting HEAD: `git rev-parse HEAD` = `75930f3bca77786819d804379750543b72308c51` (equals the
  recorded head of `center/native`).

Every boundary's signatures are copied verbatim from ledger §2.  New declarations of a legacy
file are placed in a reopened `namespace SingularIntegralCohomology` carrying exactly the
recorded `open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains` context:
legacy header, no `public`/`private` modifiers.  Helper lemmas (named in each entry) expose
only definitional or coercion steps or standard sublemmas of the cited paragraphs.

## Boundaries

### TR001 / N01 — singular objects and evaluation

- Commit: `0a5eec2f`.
- Files: `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean`.
- Outputs (12): `SingularIntegralCohomology.evaluation_natural`, `SingularIntegralCohomology.evaluation_eq_localUCT`, `SingularIntegralCohomology.pullback_homotopy`, `SingularIntegralCohomology.pullback_id`, `SingularIntegralCohomology.pullback_comp`, `SingularIntegralCohomology.pointCohSucc_subsingleton`, `SingularIntegralCohomology.pushforward_eq_singularHomologyMap`, `SingularIntegralCohomology.Coh`, `SingularIntegralCohomology.Hom`, `SingularIntegralCohomology.pullback`, `SingularIntegralCohomology.pushforward`, `SingularIntegralCohomology.evaluation`.
- Notes: Added import `Lib.AlgebraicTopology.SingularCochains.Vanishing` (point computation). Helpers: `pullback_cocycleClass`, `pushforward_cycleClass`.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.IntegralRing` — `Build completed successfully (8796 jobs).`
- Axioms (`#print axioms` of every output): all 12 outputs within [propext, Classical.choice, Quot.sound].

### TR002 / N02 — cup descent and categorical representatives

- Commit: `dd6400c4`.
- Files: `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean`.
- Outputs (12): `SingularIntegralCohomology.cupCochain_toCochain`, `SingularIntegralCohomology.cupCycle`, `SingularIntegralCohomology.cupCycle_cochain`, `SingularIntegralCohomology.cup_representative`, `SingularIntegralCohomology.categoricalCocycle`, `SingularIntegralCohomology.categoricalCocycle_val`, `SingularIntegralCohomology.categoricalCocycle_class`, `SingularIntegralCohomology.cup_eq_cupProduct`, `SingularIntegralCohomology.cup`, `SingularIntegralCohomology.frontFace`, `SingularIntegralCohomology.backFace`, `SingularIntegralCohomology.cupCochain`.
- Notes: Declaration order inside the file: the three categoricalCocycle declarations precede cupCycle, which is built from them. Helpers: ofCochain_cupChain, cupCochain_closed.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.IntegralRing` — `Build completed successfully (8796 jobs).`
- Axioms (`#print axioms` of every output): all 12 outputs within [propext, Classical.choice, Quot.sound].

### TR003 / N03 — associativity and the constant unit

- Commit: `dd687579`.
- Files: `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean`.
- Outputs (13): `SingularIntegralCohomology.unitCochain`, `SingularIntegralCohomology.unitCochain_closed`, `SingularIntegralCohomology.unitClass`, `SingularIntegralCohomology.unitClass_representative`, `SingularIntegralCohomology.cupCochain_assoc`, `SingularIntegralCohomology.unitCochain_cup`, `SingularIntegralCohomology.cup_unitCochain`, `SingularIntegralCohomology.cup_assoc`, `SingularIntegralCohomology.unitClass_cup`, `SingularIntegralCohomology.cup_unitClass`, `SingularIntegralCohomology.pullback_cup`, `SingularIntegralCohomology.pullback_unitClass`, `SingularIntegralCohomology.unitClass_period`.
- Notes: unitClass is defined as the class of the closed unit cochain, so unitClass_representative is rfl. Helpers: frontFace_eq_simplexMap, backFace_eq_simplexMap, cupCochain_simplex, cast_cochain_simplex, simplexChain_comp_simplexMap_congr, unitCochain_simplex, cupCochain_cocycle_closed, cupCocycleOf, cup_cocycleClass, cast_cocycleClass, cast_cocycle_val, pullback_cupCochain.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.IntegralRing` — `Build completed successfully (8796 jobs).`
- Axioms (`#print axioms` of every output): all 13 outputs within [propext, Classical.choice, Quot.sound].

### TR004 / N04 — total cup ring and algebra pullback

- Commit: `5cebe7fa`.
- Files: `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean`.
- Outputs (9): `SingularIntegralCohomology.gradedRing`, `SingularIntegralCohomology.gradedRing_mul`, `SingularIntegralCohomology.gradedRing_one`, `SingularIntegralCohomology.gradedRing_intCast`, `SingularIntegralCohomology.totalPullback`, `SingularIntegralCohomology.totalPullback_of`, `SingularIntegralCohomology.totalPullback_id`, `SingularIntegralCohomology.totalPullback_comp`, `SingularIntegralCohomology.Total`.
- Notes: GRing record as recorded: mul := cup, one := unitClass, natCast/intCast := scalar multiples of unitClass, gnpow the standard gnpowRec with gnpow_zero'/gnpow_succ' supplied explicitly through @-instances of the multiplication and unit. totalPullback := (DirectSum.toSemiring …).toIntAlgHom over the canonical integer algebra. Helpers: cast_coh_heq, totalPullback_one, totalPullback_mul.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.IntegralRing` — `Build completed successfully (8796 jobs).`
- Axioms (`#print axioms` of every output): all 9 outputs within [propext, Classical.choice, Quot.sound].

### TR005 / N05 — tensor diagonal and graded commutativity

- Commit: `8a6111f5`.
- Files: `Lib/AlgebraicTopology/SingularCochains/IntegralRing/GradedCommutativity.lean`, `Lib.lean`.
- Outputs (25): `SingularIntegralCohomology.tensorChains`, `SingularIntegralCohomology.tensorDiagonal`, `SingularIntegralCohomology.tensorSwap`, `SingularIntegralCohomology.tensorSwap_tmul`, `SingularIntegralCohomology.tensorDiagonal_natural`, `SingularIntegralCohomology.tensorEvaluate`, `SingularIntegralCohomology.tensorEvaluate_tmul`, `SingularIntegralCohomology.tensorEvaluate_diagonal`, `SingularIntegralCohomology.simplexSpace`, `SingularIntegralCohomology.simplexProjector`, `SingularIntegralCohomology.simplexProjector_zero`, `SingularIntegralCohomology.simplexProjector_succ`, `SingularIntegralCohomology.coneSimplex`, `SingularIntegralCohomology.coneSimplex_apply`, `SingularIntegralCohomology.simplexCone`, `SingularIntegralCohomology.simplexCone_simplex`, `SingularIntegralCohomology.simplexContraction`, `SingularIntegralCohomology.simplexContraction_hom`, `SingularIntegralCohomology.simplexTensorContraction`, `SingularIntegralCohomology.simplexTensorContraction_tmul`, `SingularIntegralCohomology.tensorDiagonalHomotopy`, `SingularIntegralCohomology.tensorDiagonalHomotopy_natural`, `SingularIntegralCohomology.tensorDiagonalHomotopy_zero`, `SingularIntegralCohomology.tensorDiagonalHomotopy_simplex`, `SingularIntegralCohomology.cup_graded_comm`.
- Notes: New legacy file, imported from Lib.lean (`lake build Lib`: Build completed successfully (9478 jobs)). D is a chain map by testing against all cochain pairs (tensorChains_ext + tensorEval_d + Leibniz). The homotopy is built by recursion over all spaces at once (diagonalHomotopyChain) exactly by the recorded identity-simplex recursion; tensorDiagonalHomotopy.hom n (n+1) = diagonalHomotopyChain n. Main helpers: tensor_d_tmul(_succ_succ/_zero_succ/_succ_zero), pairEval, tensorEval(_tmul/_d), tensorChains_ext, diagonalChain, swapChain, coneCoord/coneValue (cone via quotient map of compact→Hausdorff), coneSimplex_comp_face_*, cone_boundary_*, tensorContractionChain, diagonalHomotopy_identity, graded_comm_classes.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.IntegralRing.GradedCommutativity` — `Build completed successfully (8797 jobs).`
- Axioms (`#print axioms` of every output): all 25 outputs within [propext, Classical.choice, Quot.sound].

### TR006 / N06 — recursive edge normalization

- Commit: `99494572`.
- Files: `Lib/AlgebraicTopology/SingularCochains/CapProduct/CrossEvaluation.lean`, `Lib.lean`.
- Outputs (2): `SingularIntegralCohomology.oneCocycle_constantEdge`, `SingularIntegralCohomology.formalEdgeCrossProduct_firstVertex`.
- Notes: New legacy file, imported from Lib.lean.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.CapProduct.CrossEvaluation` — `Build completed successfully (8797 jobs).`
- Axioms (`#print axioms` of every output): all 2 outputs within [propext, Classical.choice, Quot.sound].

### TR007 / N07 — cup-cross evaluation

- Commit: `f70eed3f`.
- Files: `Lib/AlgebraicTopology/SingularCochains/CapProduct/CrossEvaluation.lean`, `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean`, `Lib/AlgebraicTopology/SingularCochains/IntegralRing/GradedCommutativity.lean`.
- Outputs (2): `SingularIntegralCohomology.cup_cross_cochain`, `SingularIntegralCohomology.cup_cross_evaluation`.
- Notes: Helper toCochain_cast_cupCochain moved verbatim (with explicit X) from GradedCommutativity.lean into IntegralRing.lean so both files share it. Helpers: simplexMap_eq_affineSimplex, affineSimplex_comp_simplexMap, formalChain_eq_zero_of_support, cupCross_formalSimplex(_eq_zero), cup_cross_simplex.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.CapProduct.CrossEvaluation Lib.AlgebraicTopology.SingularCochains.IntegralRing.GradedCommutativity` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 2 outputs within [propext, Classical.choice, Quot.sound].

### REUSE-N08 / N08 — positive circle splitting (existing-API reuse, no code)

- Commit: `75930f3b (existing)`.
- Files: `Lib/AlgebraicTopology/SingularHomology/CirclePaths.lean`.
- Outputs (9): `SingularHomology.circleBoundaryCoordinates`, `SingularHomology.circleBoundary`, `SingularHomology.circleProductHomologyEquiv`, `SingularHomology.circleProductHomologyZeroEquiv`, `PeriodTorusHigherHomology.positiveCircleCross`, `PeriodTorusHigherHomology.circleBoundaryCoordinates_positiveCircleCross`, `PeriodTorusHigherHomology.circleBoundary_positiveCircleCross`, `PeriodTorusHigherHomology.circleProductHomologyEquiv_positiveCircleCross`, `PeriodTorusHigherHomology.circleProductHomologyEquiv_symm_eq_section_add_cross`.
- Notes: No declaration added. All 9 recorded explicit type certificates (#check (name : type)) elaborate verbatim against `import Lib.AlgebraicTopology.SingularHomology.CirclePaths` (scratch/n08check.lean, 0 errors).
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularHomology.CirclePaths` — `(reuse; checked by lake env lean, 0 errors)`
- Axioms (`#print axioms` of every output): all 9 outputs within [propext, Classical.choice, Quot.sound].

### TR009 / N09 — coordinate homology basis

- Commit: `01c49788`.
- Files: `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`, `Lib.lean`.
- Outputs (14): `SingularIntegralCohomology.coordinateIndexEquiv`, `SingularIntegralCohomology.coordinateSubtorus`, `SingularIntegralCohomology.coordinateClass`, `SingularIntegralCohomology.coordinateIndexEquiv_map`, `SingularIntegralCohomology.coordinateHomologyBasis`, `SingularIntegralCohomology.coordinateHomologyBasis_apply`, `PeriodTorusHigherHomology.productTorusHomologyEquiv`, `PeriodTorusHigherHomology.productTorus_homology_free`, `PeriodTorusHigherHomology.productTorus_homology_finite`, `PeriodTorusHigherHomology.productTorus_homology_finrank`, `PeriodTorusHigherHomology.productTorus_homology_subsingleton_of_lt`, `PeriodTorusHigherHomology.productTorusTopClass`, `PeriodTorusHigherHomology.productTorusTopClass_zero`, `PeriodTorusHigherHomology.productTorusTopClass_succ_cross`.
- Notes: New legacy file, imported from Lib.lean. The 8 reused PeriodTorusHigherHomology outputs elaborate against their recorded certificates (scratch/reusecheck.py). Helpers: coordinateEmbedding (Pascal recursion), coordinateEmbedding_omit/_take_zero/_take_succ, coordinateEmbedding_injective, coordinateTorusMatrix_eq; coordinateIndexEquiv := Equiv.ofBijective by injectivity and Nat.card via Set.powersetCard.ofFinEmbEquiv.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.TorusExterior` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 14 outputs within [propext, Classical.choice, Quot.sound].

### TR010 / N10 — canonical evaluation isomorphisms

- Commit: `81eaccf0`.
- Files: `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean`.
- Outputs (9): `SingularIntegralCohomology.evaluationZeroEquiv`, `SingularIntegralCohomology.evaluationZeroEquiv_apply`, `SingularIntegralCohomology.evaluationSuccEquiv`, `SingularIntegralCohomology.evaluationSuccEquiv_apply`, `SingularIntegralCohomology.torusEvaluationEquiv`, `SingularIntegralCohomology.torusEvaluationEquiv_apply`, `SingularIntegralCohomology.dualEvaluationZero`, `SingularIntegralCohomology.dualEvaluationZero_representative`, `AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear_isIso_of_free_of_projective`.
- Notes: torusEvaluationEquiv uses the freeness PeriodTorusHigherHomology.productTorus_homology_free of torus homology directly (homology side, already imported by IntegralRing), so IntegralRing does not import the cohomological TorusExterior (which imports IntegralRing). Helpers: zeroCocycle_isClosed, zeroCocycleEvaluation, dualEvaluationZeroHom(_class/_bijective), zeroCycle, evaluation_succ_bijective.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.IntegralRing` — `Build completed successfully (8796 jobs).`
- Axioms (`#print axioms` of every output): all 9 outputs within [propext, Classical.choice, Quot.sound].

### TR011 / N11 — positive circle generator

- Commit: `3c6988e0`.
- Files: `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean`.
- Outputs (8): `SingularIntegralCohomology.circleTorusOne`, `SingularIntegralCohomology.circleTorusOne_positiveLoop`, `SingularIntegralCohomology.circleGenerator`, `SingularIntegralCohomology.circleGenerator_period`, `SingularIntegralCohomology.circleGenerator_unique`, `SingularIntegralCohomology.circleCoh_two_subsingleton`, `SingularIntegralCohomology.circleGenerator_sq`, `SingularIntegralCohomology.circle`.
- Notes: circleGenerator := (evaluationSuccEquiv circle 0).symm of the coordinate functional H1(S1) ≅ ℤ; the positive loop corresponds to 1 by the circle boundary of the positive cross product (N08 reuse). Helpers: circleHomologyOneEquiv_positiveLoop, circle_dual_apply, circleH1Functional, instances circle_homology_zero_free / circle_homology_one_free.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.IntegralRing` — `Build completed successfully (8796 jobs).`
- Axioms (`#print axioms` of every output): all 8 outputs within [propext, Classical.choice, Quot.sound].

### TR012 / N12 — character marking

- Commit: `b5f9b660`.
- Files: `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`.
- Outputs (7): `SingularIntegralCohomology.characterClass`, `SingularIntegralCohomology.characterClass_apply`, `SingularIntegralCohomology.characterClass_period`, `SingularIntegralCohomology.characterClassEquiv`, `SingularIntegralCohomology.characterClassEquiv_apply`, `SingularIntegralCohomology.characterClass_natural`, `SingularIntegralCohomology.character`.
- Notes: Linearity of v ↦ χ_v^* e by periods against coordinate loops and injectivity of degree-one evaluation (P033). Helpers: rowMatrix, character_eq_comp, torusH1 (coordinateH1 typed in Hom (torus n) 1), circleLoop, torusH1_surjective, pushforward_torusMap_torusH1, pushforward_circleTorusOne, pushforward_comp, pushforward_character_torusH1, characterPullback_period, torusCoh_one_ext, characterClass_torusH1, characterClass_bijective.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.TorusExterior` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 7 outputs within [propext, Classical.choice, Quot.sound].

### TR013 / N13 — character squares and anticommutation

- Commit: `9e8a06c0`.
- Files: `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`.
- Outputs (3): `SingularIntegralCohomology.characterClass_sq`, `SingularIntegralCohomology.characterClass_anticomm`, `SingularIntegralCohomology.characterClass_total_sq`.
- Notes: Squares from the circle (pullback_cup, circleGenerator_sq), then polarization; no use of the general sign theorem (P034).
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.TorusExterior` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 3 outputs within [propext, Classical.choice, Quot.sound].

### TR014 / N14 — exterior algebra and its coordinate basis

- Commit: `cd828862`.
- Files: `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`.
- Outputs (9): `SingularIntegralCohomology.exteriorBasis`, `SingularIntegralCohomology.exteriorBasis_apply`, `ExteriorAlgebra.lift`, `ExteriorAlgebra.lift_ι_apply`, `ExteriorAlgebra.hom_ext`, `ExteriorAlgebra.gradedAlgebra`, `Module.Basis.exteriorPower`, `exteriorPower.basis_apply`, `exteriorPower.finrank_eq`.
- Notes: Body of exteriorBasis exactly as recorded. The 7 reused Mathlib outputs (ExteriorAlgebra.lift, lift_ι_apply, hom_ext, gradedAlgebra, Module.Basis.exteriorPower, exteriorPower.basis_apply, exteriorPower.finrank_eq) elaborate against their recorded certificates.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.TorusExterior` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 9 outputs within [propext, Classical.choice, Quot.sound].

### TR015 / N15 — universal graded marking map

- Commit: `86704e42`.
- Files: `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`.
- Outputs (7): `SingularIntegralCohomology.markingHom`, `SingularIntegralCohomology.markingHom_generator`, `SingularIntegralCohomology.gradedMarkingHom`, `SingularIntegralCohomology.gradedMarkingHom_coherence`, `SingularIntegralCohomology.orderedCup`, `SingularIntegralCohomology.orderedCup_total`, `SingularIntegralCohomology.orderedCup_gradedMarkingHom`.
- Notes: markingHom body as recorded. gradedMarkingHom := degree-r component of markingHom on Λ^r; coherence by exteriorPower.linearMap_ext and homogeneity of ordered products of degree-one classes. orderedCup := gradedMarkingHom of ιMulti (so orderedCup_gradedMarkingHom is rfl). Helpers: list_prod_of_one_homogeneous, markingHom_ιMulti.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.TorusExterior` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 7 outputs within [propext, Classical.choice, Quot.sound].

### TR016 / N16 — positive top cup period

- Commit: `9deb2a34`.
- Files: `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`.
- Outputs (1): `SingularIntegralCohomology.topCup_period`.
- Notes: Induction over the splitting S × Tʳ ≅ Tʳ⁺¹: the top class pulls back to pr_S^*e ∪ pr_T^*ω_r and the cup–cross evaluation gives ⟨e,l⟩⟨ω_r,u_r⟩ (P037). Helpers: of_cast_coh, torusSplit, torusSplit_character_zero/_succ, pullback_torusSplit_topCup.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.TorusExterior` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 1 outputs within [propext, Classical.choice, Quot.sound].

### TR017 / N17 — integral Kronecker matrix

- Commit: `99b9b642`.
- Files: `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`.
- Outputs (1): `SingularIntegralCohomology.orderedCup_coordinate_period`.
- Notes: Pullback along ι_J sends a_I to the ordered cup of Jᵀ-images; for I = J this is the top cup (period 1), otherwise a factor vanishes (P038). Helpers: orderedCup_natural, orderedCup_eq_zero_of_zero, orderEmbedding_eq_of_range_subset, coordMatrix, coordinateSubtorus_eq.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.TorusExterior` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 1 outputs within [propext, Classical.choice, Quot.sound].

### TR018 / N18 — coherent exterior isomorphisms

- Commit: `15533f5f`.
- Files: `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`.
- Outputs (15): `SingularIntegralCohomology.coordinateCohomologyBasis`, `SingularIntegralCohomology.coordinateCohomologyBasis_apply`, `SingularIntegralCohomology.markingHom_bijective`, `SingularIntegralCohomology.marking`, `SingularIntegralCohomology.marking_toAlgHom`, `SingularIntegralCohomology.marking_generator`, `SingularIntegralCohomology.gradedMarkingHom_bijective`, `SingularIntegralCohomology.gradedMarking`, `SingularIntegralCohomology.gradedMarking_toLinearMap`, `SingularIntegralCohomology.gradedMarking_product`, `SingularIntegralCohomology.torusCoh_free`, `SingularIntegralCohomology.torusCoh_finite`, `SingularIntegralCohomology.torusCoh_finrank`, `SingularIntegralCohomology.torusCoh_subsingleton`, `SingularIntegralCohomology.marked_period`.
- Notes: Bodies of marking and gradedMarking exactly as recorded. coordinateCohomologyBasis := evaluation-dual of the coordinate homology basis; the Kronecker matrix identifies its vectors with a_I (P039); κ_r sends the basis e_I to a_I (P040); κ is the direct sum of the κ_r through the exterior grading. In-file order: gradedMarkingHom_bijective and gradedMarking precede markingHom_bijective, which uses them. Helpers: finite_orderEmbedding (instance), gradedMarkingHom_basis, markingHom_eq_sum.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.TorusExterior` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 15 outputs within [propext, Classical.choice, Quot.sound].

### TR019 / N19 — determinantal periods

- Commit: `21eeba9f`.
- Files: `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`.
- Outputs (1): `SingularIntegralCohomology.determinant_period`.
- Notes: Pull back along ι_J, then the top-class period of an ordered cup of r characters is an alternating form with value 1 on the standard basis, hence the determinant (P041, AlternatingMap.eq_smul_basis_det). Helper: orderedCup_top_period.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.TorusExterior` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 1 outputs within [propext, Classical.choice, Quot.sound].

### TR020 / N20 — matrix naturality

- Commit: `64f3698b`.
- Files: `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`.
- Outputs (2): `SingularIntegralCohomology.marking_natural`, `SingularIntegralCohomology.gradedMarking_natural`.
- Notes: Algebra homs agreeing on generators (ExteriorAlgebra.hom_ext) and linear maps on Λ^r agreeing on wedges (exteriorPower.linearMap_ext) (P042).
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.TorusExterior` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 2 outputs within [propext, Classical.choice, Quot.sound].

### TR021 / N21 — affine naturality and intrinsic lattices

- Commit: `985a1a7c`.
- Files: `Lib/AlgebraicTopology/SingularCochains/LatticeTorus.lean`, `Lib.lean`.
- Outputs (19): `SingularIntegralCohomology.marking_affine`, `SingularIntegralCohomology.pullback_affine`, `SingularIntegralCohomology.LatticeReal`, `SingularIntegralCohomology.latticeRealTopology`, `SingularIntegralCohomology.latticeEmbedding`, `SingularIntegralCohomology.latticeTorus`, `SingularIntegralCohomology.latticeCharacter`, `SingularIntegralCohomology.latticeCharacter_tmul`, `SingularIntegralCohomology.latticeTorusMap`, `SingularIntegralCohomology.latticeTorusMap_tmul`, `SingularIntegralCohomology.latticeCoordinates`, `SingularIntegralCohomology.latticeCoordinates_tmul`, `SingularIntegralCohomology.latticeMarking`, `SingularIntegralCohomology.latticeMarking_generator`, `SingularIntegralCohomology.latticeMarking_unique`, `SingularIntegralCohomology.latticeMarking_natural`, `SingularIntegralCohomology.latticeGradedMarking`, `SingularIntegralCohomology.latticeGradedMarking_product`, `SingularIntegralCohomology.latticeGradedMarking_natural`.
- Notes: New legacy file, imported from Lib.lean. Bodies of LatticeReal, latticeRealTopology, latticeEmbedding, latticeTorus exactly as recorded. Affine maps via the straight-line homotopy (P043). The lattice marking is transported from the coordinate marking through Module.finBasis, its dual coordinates and the coordinate homeomorphism T_Λ ≅ Tⁿ (continuous open bijection); it is characterized by its generator values (latticeMarking_unique), which gives naturality (P044). Helper global instances: latticeReal_isModuleTopology, latticeReal_topologicalAddGroup.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.LatticeTorus` — `Build completed successfully (8799 jobs).`
- Axioms (`#print axioms` of every output): all 19 outputs within [propext, Classical.choice, Quot.sound].

### TR022 / N22 — Pontryagin comparison and dimension four

- Commit: `c8c322ec`.
- Files: `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`.
- Outputs (11): `SingularIntegralCohomology.periodProduct`, `SingularIntegralCohomology.periodProduct_zero`, `SingularIntegralCohomology.periodProduct_succ`, `SingularIntegralCohomology.periodProduct_coordinate`, `SingularIntegralCohomology.periodProduct_evaluation`, `SingularIntegralCohomology.wedgeTwo_period`, `SingularIntegralCohomology.wedgeThree_period`, `SingularIntegralCohomology.torusFour_ranks`, `PeriodTorusHigherHomology.productTorusTopClass_succ_product`, `PeriodTorusHigherHomology.coordinateTorusWedgeTwo_apply_ιMulti_periodLoops`, `PeriodTorusHigherHomology.coordinateTorusWedgeThree_apply_ιMulti_periodLoops`.
- Notes: Body of periodProduct exactly as recorded. The matrix image of the top class is the right-associated Pontryagin product of period-loop classes (top class recursion + naturality of the Pontryagin product for additive maps), and its periods are the determinants of the integer pairings (P045); degree two and three wedges of T^4 are these products; ranks 1,4,6,4,1 (P046). Helpers: colMatrix, periodProduct_eq, pontryagin_product_pointClass_zero.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.TorusExterior` — `Build completed successfully (8798 jobs).`
- Axioms (`#print axioms` of every output): all 11 outputs within [propext, Classical.choice, Quot.sound].

### TR023 / N23 — Coefficient presentations of the integral ring

- Commit: `b248e909`.
- Files: `Lib/AlgebraicTopology/SingularCochains/IntegralRing/CoefficientComparison.lean`, `Lib.lean`.
- Outputs (38): `SingularIntegralCohomology.CoefficientCoh`, `SingularIntegralCohomology.coefficientComplexIso`, `SingularIntegralCohomology.coefficientComplexIso_apply`, `SingularIntegralCohomology.coefficientEquiv`, `SingularIntegralCohomology.coefficientEquiv_representative`, `SingularIntegralCohomology.coefficientCupCochain`, `SingularIntegralCohomology.coefficientCup`, `SingularIntegralCohomology.coefficientCupCycle`, `SingularIntegralCohomology.coefficientCupCycle_cochain`, `SingularIntegralCohomology.coefficientCup_representative`, `SingularIntegralCohomology.coefficientPullback`, `SingularIntegralCohomology.coefficientEquiv_pullback`, `SingularIntegralCohomology.coefficientEvaluation`, `SingularIntegralCohomology.coefficientEvaluation_representative`, `SingularIntegralCohomology.coefficientUnit`, `SingularIntegralCohomology.coefficientGradedRing`, `SingularIntegralCohomology.CoefficientTotal`, `SingularIntegralCohomology.coefficientTotalEquiv`, `SingularIntegralCohomology.coefficientTotalEquiv_of`, `SingularIntegralCohomology.coefficientGradedRing_mul`, `SingularIntegralCohomology.coefficientGradedRing_one`, `SingularIntegralCohomology.LiftedCoh`, `SingularIntegralCohomology.LiftedTotal`, `SingularIntegralCohomology.coefficientNormalization`, `SingularIntegralCohomology.liftedGradedRing`, `SingularIntegralCohomology.totalCoefficientNormalization`, `SingularIntegralCohomology.liftedPullback`, `SingularIntegralCohomology.liftedTotalPullback`, `SingularIntegralCohomology.liftedTotalPullback_of`, `SingularIntegralCohomology.coefficientNormalization_evaluation`, `SingularIntegralCohomology.coefficientEquiv_cup`, `SingularIntegralCohomology.coefficientEquiv_unit`, `SingularIntegralCohomology.coefficientUnit_representative`, `SingularIntegralCohomology.coefficientEquiv_evaluation`, `SingularIntegralCohomology.coefficientTotalPullback`, `SingularIntegralCohomology.coefficientTotalPullback_of`, `SingularIntegralCohomology.coefficientTotalEquiv_natural`, `SingularIntegralCohomology.liftedTotalPullback_eq`.
- Notes: Postcomposition with a ring isomorphism theta : R = Z gives a cochain-complex isomorphism; cup, unit, pullback, evaluation and the graded ring are transported through it. ULift Z specialization as global instance. Signatures checked verbatim (sigcheck letI-aware).
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.IntegralRing.CoefficientComparison` — `Build completed successfully (8797 jobs).`
- Axioms (`#print axioms` of every output): all 38 outputs within [propext, Classical.choice, Quot.sound].

### TR024 / N24 — Fixed characters and native coordinates

- Commit: `9c9af04d`.
- Files: `Center/Native/TorusCohomologyRing.lean`, `Center.lean`.
- Outputs (12): `Center.Native.paperCharacterClass`, `Center.Native.paperGradedMarking`, `Center.Native.paperMarking`, `Center.Native.paperCharacterClass_period`, `Center.Native.paperCoordinateClass_period`, `Center.Native.eq_paperCharacterClass_of_periods`, `Center.Native.paperGradedMarking_normalize`, `Center.Native.paperGradedMarking_product`, `Center.Native.paperGradedMarking_dual_two`, `Center.Native.paperGradedMarking_dual_three`, `Center.Native.paperGamma_period`, `Center.Native.totalCoefficientNormalization_paperMarking`.
- Notes: CHARGED. Native torus classes are the Lib marking transported through the ULift coefficient normalization; periods, determinant formulas and gamma via characterClass_period, coefficientNormalization_evaluation and wedgeTwo/Three_period. One extra public helper: totalCoefficientNormalization_paperMarking.
- Focused check: `lake.sh build Center.Native.TorusCohomologyRing` — `Build completed successfully (9057 jobs).`
- Axioms (`#print axioms` of every output): all 12 outputs within [propext, Classical.choice, Quot.sound].

### TR025 / N25 — Inverse-action monodromy

- Commit: `87843207`.
- Files: `Center/Native/TorusCohomologyRing.lean`.
- Outputs (7): `Center.Native.paperMarking_action`, `Center.Native.paperGradedMarking_action`, `Center.Native.paperGradedMarking_a₁`, `Center.Native.paperGradedMarking_a₂`, `Center.Native.paperMarking_a₁`, `Center.Native.paperMarking_a₂`, `Center.Native.exists_torusActionMap_affine`.
- Notes: CHARGED. torusActionMap g is affine with a real lift of its translation (exists_torusActionMap_affine, extra public helper); marking_affine / pullback_affine plus coefficient naturality give the action; T1_eq, T2_eq for the generators. Import deviation: Lib.AlgebraicTopology.SingularCochains.LatticeTorus added to the recorded three imports, since N21's marking_affine/pullback_affine live there (recorded N21 destination); no type/API change.
- Focused check: `lake.sh build Center.Native.TorusCohomologyRing` — `Build completed successfully (9058 jobs).`
- Axioms (`#print axioms` of every output): all 7 outputs within [propext, Classical.choice, Quot.sound].

## Returns

None.

## Final standard checks (head `87843207`, run sequentially through `lake.sh`)

- `lake build Lib Shared Center Center.Proof.AxiomAudit W4W1` — exit 0, `Build completed successfully (9784 jobs).`
- `lake build Solution S6Shortcuts S6 Challenge` — exit 0, `Build completed successfully (9538 jobs).`
- `lake build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` — exit 0, `Build completed successfully (9761 jobs).`; no `sorryAx`, every axiom list within [propext, Classical.choice, Quot.sound].
- `python3 scripts/lib_stock_census.py --check` — exit 0, `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps: Lib imports nothing of Shared/Hopf/Center/W4W1; Shared imports nothing of Hopf/Center; Center imports nothing of Hopf — all empty. No `sorry`/`axiom`/`opaque`/`native_decide` in the touched files. `Hopf/Proof` untouched (`git diff 75930f3b..HEAD -- Hopf/Proof` empty).
- N04k consumer check (scratch, uncommitted; `lake.sh env lean scratch/n04kcheck.lean`, exit 0): `example {n r : ℕ} (I J : Fin r ↪o Fin n) : … := marked_period I J` elaborates with implicit dimension binders; `DirectSum.GRing (fun n => Coh X n)`, `Ring (Total X)`, `Ring (LiftedTotal X)` and `Algebra ℤ (LiftedTotal X)` are synthesized.

## N04h supply table (the 13 missing outputs)

| Output | Supplied by | File |
|---|---|---|
| `cupCycle`, `cupCycle_cochain`, `cup_representative` | TR002 / N02 | `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean` |
| `gradedRing`, `gradedRing_mul`, `totalPullback`, `totalPullback_of` | TR004 / N04 | `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean` |
| `circleGenerator`, `circleGenerator_period` | TR011 / N11 | `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean` |
| `marking`, `marking_generator`, `gradedMarking`, `gradedMarking_product` | TR018 / N18 | `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean` |

The completed N04h consumer must import `Lib.AlgebraicTopology.SingularCochains.TorusExterior` in addition to IntegralRing (ledger §5).

## Recorded deviations

- TR025: `Center/Native/TorusCohomologyRing.lean` also imports `Lib.AlgebraicTopology.SingularCochains.LatticeTorus` (the recorded N21 destination of `marking_affine`/`pullback_affine`), on top of the three recorded imports. No type, API or visibility change.
- Extra public helpers beyond the 206 ledger declarations are named in each boundary entry (e.g. `coefficientTotalRingHom`, `coefficientTotalPullbackRingHom`, `totalCoefficientNormalization_paperMarking`, `exists_torusActionMap_affine`).

## Audit probes (append-only)

- `Lib/AxiomAudit.lean`: appended `#check` / `#print axioms` for the 189 FREE ledger declarations of N01–N07, N09–N23. `Center/Proof/AxiomAudit.lean`: added `import Center.Native.TorusCohomologyRing` after the last import and appended `#check @` / `#print axioms` for the 17 CHARGED declarations of N24–N25 (206 in total).
- `lake.sh build Lib.AxiomAudit`: exit 0, `Build completed successfully (9482 jobs).` `lake.sh build Center.Proof.AxiomAudit`: exit 0, `Build completed successfully (9426 jobs).` No `sorryAx`. Every axiom list in both logs is within [propext, Classical.choice, Quot.sound].

