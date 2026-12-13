/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1

/-!
# Exhaustive W4--W1 trust audit

Every public source declaration in `CenterBoundary`, `CenterMatrices`,
`CenterDegreeTwoExteriorMatrices`, `ConcreteGammaConsumer`,
`CenterFamily`, `CenterFamilySmooth`, `CenterFamilyManifold`, `CenterTopology`,
`CenterRegularLocalProductZero`, `CenterRegularCompactBallZero`, `CenterH1DualEvaluation`,
`CenterH1CuspSpecialization`, `CenterHigherCuspSpecialization`, `CenterRegularOpenBallZero`,
`CenterProjectionFibres`, `CenterFinitePatchBridge`, `CenterFiniteRadiusRetraction`,
`CenterFiniteRadiusPreimage`, `CenterCuspRadiusPreimage`, `CenterCuspRegularCoordinateDisc`,
`CenterCuspPuncturedMonodromy`, `CenterCuspRadiusSections`, `CenterCuspH1PatchFibre`,
`CenterCuspH1LiteralFibre`, `CenterCuspPositiveLiteralPullback`, `CenterCuspH1PatchEvaluation`,
`CenterCuspPositivePatchEvaluation`, `CenterCuspPositiveTargetStalk`,
`CenterCuspPositiveGlobalGerms`,
`CenterCuspPositiveUnitMonicity`, `CenterCuspPositiveGlobalRange`, `CenterCuspH1UnitMonicity`,
`CenterCuspRadiusRestriction`,
`CenterCuspH1MonodromyBridge`,
`CenterCuspLocalContractible`,
`CenterCuspCofinalEvaluation`, `CenterConstantPushforward`, `CenterR0Comparison`,
`CenterPageEntrance`, `CenterR0H2Coordinate`,
`CenterR1ResolutionModel`, `CenterRegularPreimageZero`, `CenterR1ZeroStalkCriterion`,
`CenterZeroCompactProductH1`, `CenterZeroOpenProductChart`, `CenterZeroCompactSandwichMaps`,
`CenterZeroOpenFibreH1`, `CenterR1ZeroCompactKill`, `CenterR1ZeroCompactLift`,
`CenterR1ZeroStalkIso`, `CenterRegularH1Monodromy`, `CenterRegularHigherMonodromy`,
`CenterRegularH2Coinvariants`, `CenterRegularH2TopCellCokernel`,
`CenterHigherFiniteCoordinates`, `CenterHigherFiniteSpecialization`,
`CenterHigherCohomologySpecialization`, `CenterHigherCohomologyMonicity`,
`CenterHigherNearbyUnit`,
`CenterHigherNearbyComparison`, `CenterFiniteFibreComparison`, `CenterFiniteCofinalEvaluation`,
`CenterRegularH1LocalSystem`,
`CenterRegularHigherLocalSystem`, `CenterRegularHigherNearbyModels`,
`CenterRelativeFrameInvariant`,
`CenterHigherNearbyRemainder`, `CenterHigherNearbyCompatibility`,
`CenterHigherNearbyCompatibilityZero`, `CenterPuncturedRadiusSections`,
`CenterNormalizedPunctureMonodromy`, `CenterNativeTailInvariant`,
`CenterHigherNearbyRegularRadiusBridge`, `CenterNormalizedRadiusEvaluationCore`,
`CenterHigherNearbyNativeRadius`,
`CenterHigherNearbyNativeReduction`, `CenterHigherNearbyRelativeFrameReduction`,
`CenterHigherNearbyNativeHomologyReduction`, `CenterHigherNearbyNativeGeometry`,
`CenterHigherNearbyNormalizedFinal`, `CenterHigherNearbyUnitMonicity`,
`CenterFiniteHigherGlobalGerms`, `CenterHigherGlobalSections`,
`CenterFiniteH1NearbyComparison`, `CenterFiniteH1ExtensionRange`,
`CenterR2ConstructibleComplex`,
`CenterRegularHigherComparison`, `CenterRegularHigherProductConstancy`,
`CenterRegularHigherNeighborhoodEvaluation`, `CenterRegularHigherLocalConstancy`,
`CenterRegularHigherComparisonActual`, `CenterRegularH1GlobalSectionsActual`,
`CenterCuspH1RadiusComparison`, `CenterCuspH1RadiusRestriction`, `CenterCuspH1TargetStalk`,
`CenterCuspH1GlobalGerms`,
`CenterFiniteH1GlobalGerms`, `CenterR1WholeBaseSections`, all fifteen
`CoreAH1LocalSystem` owners from `DiagonalQuotientFibreMarking` through `SheafComparison`, `Worlds`,
`OfficialSphereEndpoint`, `CenterSphereCohomology`, `CenterLerayAbutment`,
`CenterPostnikovD2Comparison`, `CenterThirdResolutionTransgression`,
`CenterFinitePageStabilization`, `CenterBottomDifferential`, `CenterSecondDifferential`,
`CenterThirdDifferential`, `CenterFirstMiddleVanishing`, `CenterSecondMiddleVanishing`,
`CenterLowerPage`, `UnitVanKampenConsumer`,
`CenterCuspGamma`,
`CenterCuspBase`,
`CenterResidualCharacter`, `CenterCuspResidual`, `CenterPeriodicLoop`,
`CenterEllipticResidual`, `CenterChargedAssembly`, `CenterResidualDescent`, and
`CenterResidualAssembly` is queried in exact source order.
The audit includes data definitions and semantic abbreviations as well as theorems, so its name
census is mechanically comparable with the production sources.
-/

/-! ## `W4W1.CenterBoundary` -/

#check W4W1.CenterBoundary.p
#print axioms W4W1.CenterBoundary.p
#check W4W1.CenterBoundary.paperRelationMatrix
#print axioms W4W1.CenterBoundary.paperRelationMatrix
#check W4W1.CenterBoundary.paperRelationMatrix_eq_transpose_gluingRelationMatrix
#print axioms W4W1.CenterBoundary.paperRelationMatrix_eq_transpose_gluingRelationMatrix
#check W4W1.CenterBoundary.gluingDefect_eq_p
#print axioms W4W1.CenterBoundary.gluingDefect_eq_p
#check W4W1.CenterBoundary.det_paperRelationMatrix
#print axioms W4W1.CenterBoundary.det_paperRelationMatrix
#check W4W1.CenterBoundary.ResidualBoundaryCokernel
#print axioms W4W1.CenterBoundary.ResidualBoundaryCokernel
#check W4W1.CenterBoundary.residualBoundaryCokernelEquivZMod
#print axioms W4W1.CenterBoundary.residualBoundaryCokernelEquivZMod
#check W4W1.CenterBoundary.residualBoundaryCokernel_subsingleton_iff_isUnit
#print axioms W4W1.CenterBoundary.residualBoundaryCokernel_subsingleton_iff_isUnit
#check W4W1.CenterBoundary.p_isUnit_iff
#print axioms W4W1.CenterBoundary.p_isUnit_iff
#check W4W1.CenterBoundary.residualBoundaryCokernel_subsingleton_iff
#print axioms W4W1.CenterBoundary.residualBoundaryCokernel_subsingleton_iff
#check W4W1.CenterBoundary.paperRelationMatrix_isUnit_iff_p_isUnit
#print axioms W4W1.CenterBoundary.paperRelationMatrix_isUnit_iff_p_isUnit
#check W4W1.CenterBoundary.paperRelationMatrix_isUnit_iff
#print axioms W4W1.CenterBoundary.paperRelationMatrix_isUnit_iff
#check W4W1.CenterBoundary.p_zero
#print axioms W4W1.CenterBoundary.p_zero
#check W4W1.CenterBoundary.paperRelationMatrix_zero
#print axioms W4W1.CenterBoundary.paperRelationMatrix_zero
#check W4W1.CenterBoundary.det_paperRelationMatrix_zero
#print axioms W4W1.CenterBoundary.det_paperRelationMatrix_zero
#check W4W1.CenterBoundary.sourceRelationMatrixInverse
#print axioms W4W1.CenterBoundary.sourceRelationMatrixInverse
#check W4W1.CenterBoundary.sourceRelationMatrix_mul_inverse
#print axioms W4W1.CenterBoundary.sourceRelationMatrix_mul_inverse
#check W4W1.CenterBoundary.sourceRelationMatrix_inverse_mul
#print axioms W4W1.CenterBoundary.sourceRelationMatrix_inverse_mul
#check W4W1.CenterBoundary.sourceRelationMatrix_isUnit
#print axioms W4W1.CenterBoundary.sourceRelationMatrix_isUnit
#check W4W1.CenterBoundary.sourceResidualBoundaryCokernel_subsingleton
#print axioms W4W1.CenterBoundary.sourceResidualBoundaryCokernel_subsingleton

/-! ## `W4W1.CenterMatrices` -/

#check W4W1.CenterMatrices.CohomologyOne
#print axioms W4W1.CenterMatrices.CohomologyOne
#check W4W1.CenterMatrices.HomologyOne
#print axioms W4W1.CenterMatrices.HomologyOne
#check W4W1.CenterMatrices.MatrixFour
#print axioms W4W1.CenterMatrices.MatrixFour
#check W4W1.CenterMatrices.T1
#print axioms W4W1.CenterMatrices.T1
#check W4W1.CenterMatrices.T2
#print axioms W4W1.CenterMatrices.T2
#check W4W1.CenterMatrices.T0
#print axioms W4W1.CenterMatrices.T0
#check W4W1.CenterMatrices.A1
#print axioms W4W1.CenterMatrices.A1
#check W4W1.CenterMatrices.A2
#print axioms W4W1.CenterMatrices.A2
#check W4W1.CenterMatrices.M0
#print axioms W4W1.CenterMatrices.M0
#check W4W1.CenterMatrices.epsilon
#print axioms W4W1.CenterMatrices.epsilon
#check W4W1.CenterMatrices.epsilonPrime
#print axioms W4W1.CenterMatrices.epsilonPrime
#check W4W1.CenterMatrices.eGamma
#print axioms W4W1.CenterMatrices.eGamma
#check W4W1.CenterMatrices.gammaChar
#print axioms W4W1.CenterMatrices.gammaChar
#check W4W1.CenterMatrices.B0
#print axioms W4W1.CenterMatrices.B0
#check W4W1.CenterMatrices.cuspProjection
#print axioms W4W1.CenterMatrices.cuspProjection
#check W4W1.CenterMatrices.cuspInclusion
#print axioms W4W1.CenterMatrices.cuspInclusion
#check W4W1.CenterMatrices.T1_order_three
#print axioms W4W1.CenterMatrices.T1_order_three
#check W4W1.CenterMatrices.T2_order_four
#print axioms W4W1.CenterMatrices.T2_order_four
#check W4W1.CenterMatrices.T1_ne_one
#print axioms W4W1.CenterMatrices.T1_ne_one
#check W4W1.CenterMatrices.T2_sq_ne_one
#print axioms W4W1.CenterMatrices.T2_sq_ne_one
#check W4W1.CenterMatrices.T1_exact_order
#print axioms W4W1.CenterMatrices.T1_exact_order
#check W4W1.CenterMatrices.T2_exact_order
#print axioms W4W1.CenterMatrices.T2_exact_order
#check W4W1.CenterMatrices.det_T1
#print axioms W4W1.CenterMatrices.det_T1
#check W4W1.CenterMatrices.det_T2
#print axioms W4W1.CenterMatrices.det_T2
#check W4W1.CenterMatrices.T0_mul_T1_mul_T2
#print axioms W4W1.CenterMatrices.T0_mul_T1_mul_T2
#check W4W1.CenterMatrices.T1_mul_T2_mul_T0
#print axioms W4W1.CenterMatrices.T1_mul_T2_mul_T0
#check W4W1.CenterMatrices.A1_order_three
#print axioms W4W1.CenterMatrices.A1_order_three
#check W4W1.CenterMatrices.A2_order_four
#print axioms W4W1.CenterMatrices.A2_order_four
#check W4W1.CenterMatrices.A1_ne_one
#print axioms W4W1.CenterMatrices.A1_ne_one
#check W4W1.CenterMatrices.A2_sq_ne_one
#print axioms W4W1.CenterMatrices.A2_sq_ne_one
#check W4W1.CenterMatrices.A1_exact_order
#print axioms W4W1.CenterMatrices.A1_exact_order
#check W4W1.CenterMatrices.A2_exact_order
#print axioms W4W1.CenterMatrices.A2_exact_order
#check W4W1.CenterMatrices.M0_mul_A1_mul_A2
#print axioms W4W1.CenterMatrices.M0_mul_A1_mul_A2
#check W4W1.CenterMatrices.A1_mul_A2_mul_M0
#print axioms W4W1.CenterMatrices.A1_mul_A2_mul_M0
#check W4W1.CenterMatrices.A1_eq_transpose_T1_sq
#print axioms W4W1.CenterMatrices.A1_eq_transpose_T1_sq
#check W4W1.CenterMatrices.A2_eq_transpose_T2_cube
#print axioms W4W1.CenterMatrices.A2_eq_transpose_T2_cube
#check W4W1.CenterMatrices.M0_eq_transpose_T1_mul_T2
#print axioms W4W1.CenterMatrices.M0_eq_transpose_T1_mul_T2
#check W4W1.CenterMatrices.T0_sub_one_square_zero
#print axioms W4W1.CenterMatrices.T0_sub_one_square_zero
#check W4W1.CenterMatrices.cuspCohomologyNilpotent
#print axioms W4W1.CenterMatrices.cuspCohomologyNilpotent
#check W4W1.CenterMatrices.cuspCohomologyNilpotent_square_zero
#print axioms W4W1.CenterMatrices.cuspCohomologyNilpotent_square_zero
#check W4W1.CenterMatrices.T0_toEnd_eq_oneAddSMul
#print axioms W4W1.CenterMatrices.T0_toEnd_eq_oneAddSMul
#check W4W1.CenterMatrices.T0LinearEquiv
#print axioms W4W1.CenterMatrices.T0LinearEquiv
#check W4W1.CenterMatrices.T0LinearEquiv_toLinearMap
#print axioms W4W1.CenterMatrices.T0LinearEquiv_toLinearMap
#check W4W1.CenterMatrices.A1_mulVec_epsilon
#print axioms W4W1.CenterMatrices.A1_mulVec_epsilon
#check W4W1.CenterMatrices.A2_mulVec_epsilonPrime
#print axioms W4W1.CenterMatrices.A2_mulVec_epsilonPrime
#check W4W1.CenterMatrices.A2_mulVec_neg_epsilonPrime
#print axioms W4W1.CenterMatrices.A2_mulVec_neg_epsilonPrime
#check W4W1.CenterMatrices.A1_orbitSum_eGamma
#print axioms W4W1.CenterMatrices.A1_orbitSum_eGamma
#check W4W1.CenterMatrices.A2_orbitSum_eGamma
#print axioms W4W1.CenterMatrices.A2_orbitSum_eGamma
#check W4W1.CenterMatrices.gammaChar_A1
#print axioms W4W1.CenterMatrices.gammaChar_A1
#check W4W1.CenterMatrices.gammaChar_A2
#print axioms W4W1.CenterMatrices.gammaChar_A2
#check W4W1.CenterMatrices.gammaChar_M0
#print axioms W4W1.CenterMatrices.gammaChar_M0
#check W4W1.CenterMatrices.gammaChar_eGamma
#print axioms W4W1.CenterMatrices.gammaChar_eGamma
#check W4W1.CenterMatrices.gammaChar_epsilon
#print axioms W4W1.CenterMatrices.gammaChar_epsilon
#check W4W1.CenterMatrices.gammaChar_epsilonPrime
#print axioms W4W1.CenterMatrices.gammaChar_epsilonPrime
#check W4W1.CenterMatrices.gammaChar_neg_epsilonPrime
#print axioms W4W1.CenterMatrices.gammaChar_neg_epsilonPrime
#check W4W1.CenterMatrices.B0_det
#print axioms W4W1.CenterMatrices.B0_det
#check W4W1.CenterMatrices.B0_mul_B0
#print axioms W4W1.CenterMatrices.B0_mul_B0
#check W4W1.CenterMatrices.cuspProjection_apply
#print axioms W4W1.CenterMatrices.cuspProjection_apply
#check W4W1.CenterMatrices.cuspInclusion_apply
#print axioms W4W1.CenterMatrices.cuspInclusion_apply
#check W4W1.CenterMatrices.M0_sub_one_factorization
#print axioms W4W1.CenterMatrices.M0_sub_one_factorization
#check W4W1.CenterMatrices.M0_sub_one_mulVec
#print axioms W4W1.CenterMatrices.M0_sub_one_mulVec
#check W4W1.CenterMatrices.M0_sub_one_square_zero
#print axioms W4W1.CenterMatrices.M0_sub_one_square_zero
#check W4W1.CenterMatrices.mem_ker_M0_sub_one_iff
#print axioms W4W1.CenterMatrices.mem_ker_M0_sub_one_iff
#check W4W1.CenterMatrices.mem_range_M0_sub_one_iff
#print axioms W4W1.CenterMatrices.mem_range_M0_sub_one_iff
#check W4W1.CenterMatrices.ker_M0_sub_one_eq_range
#print axioms W4W1.CenterMatrices.ker_M0_sub_one_eq_range
#check W4W1.CenterMatrices.A1_sub_one_mulVec_eW
#print axioms W4W1.CenterMatrices.A1_sub_one_mulVec_eW
#check W4W1.CenterMatrices.cuspTorus_sup_monodromyRanges_eq_ker_gammaChar
#print axioms W4W1.CenterMatrices.cuspTorus_sup_monodromyRanges_eq_ker_gammaChar

/-! ## `W4W1.CenterDegreeTwoExteriorMatrices` -/

/-! ## `W4W1.CuspGammaFraming` -/

#check W4W1.CuspGammaFraming.gammaData
#print axioms W4W1.CuspGammaFraming.gammaData
#check W4W1.CuspGammaFraming.gammaData_windingLift
#print axioms W4W1.CuspGammaFraming.gammaData_windingLift
#check W4W1.CuspGammaFraming.gammaShear
#print axioms W4W1.CuspGammaFraming.gammaShear
#check W4W1.CuspGammaFraming.gammaShear_zero
#print axioms W4W1.CuspGammaFraming.gammaShear_zero
#check W4W1.CuspGammaFraming.gammaShear_add_apply
#print axioms W4W1.CuspGammaFraming.gammaShear_add_apply
#check W4W1.CuspGammaFraming.gammaShear_base
#print axioms W4W1.CuspGammaFraming.gammaShear_base
#check W4W1.CuspGammaFraming.gammaShear_mk
#print axioms W4W1.CuspGammaFraming.gammaShear_mk
#check W4W1.CuspGammaFraming.gammaShear_injective
#print axioms W4W1.CuspGammaFraming.gammaShear_injective

/-! ## `W4W1.CenterFamily` -/

#check W4W1.CenterFamily.CuspData
#print axioms W4W1.CenterFamily.CuspData
#check W4W1.CenterFamily.CuspBoundary
#print axioms W4W1.CenterFamily.CuspBoundary
#check W4W1.CenterFamily.CuspPuncturedPiece
#print axioms W4W1.CenterFamily.CuspPuncturedPiece
#check W4W1.CenterFamily.heightBoundaryShear
#print axioms W4W1.CenterFamily.heightBoundaryShear
#check W4W1.CenterFamily.puncturedQuotientShear
#print axioms W4W1.CenterFamily.puncturedQuotientShear
#check W4W1.CenterFamily.puncturedPieceShear
#print axioms W4W1.CenterFamily.puncturedPieceShear
#check W4W1.CenterFamily.puncturedPieceShear_zero
#print axioms W4W1.CenterFamily.puncturedPieceShear_zero
#check W4W1.CenterFamily.puncturedProduct_projection_symm_mk
#print axioms W4W1.CenterFamily.puncturedProduct_projection_symm_mk
#check W4W1.CenterFamily.puncturedQuotientShear_projection
#print axioms W4W1.CenterFamily.puncturedQuotientShear_projection
#check W4W1.CenterFamily.puncturedPieceShear_projection
#print axioms W4W1.CenterFamily.puncturedPieceShear_projection
#check W4W1.CenterFamily.puncturedPieceShear_preserves_base
#print axioms W4W1.CenterFamily.puncturedPieceShear_preserves_base
#check W4W1.CenterFamily.puncturedPieceShear_injective
#print axioms W4W1.CenterFamily.puncturedPieceShear_injective
#check W4W1.CenterFamily.cuspPuncturedPiece_open
#print axioms W4W1.CenterFamily.cuspPuncturedPiece_open
#check W4W1.CenterFamily.cuspPuncturedPieceVal
#print axioms W4W1.CenterFamily.cuspPuncturedPieceVal
#check W4W1.CenterFamily.cuspPuncturedPieceVal_isOpenEmbedding
#print axioms W4W1.CenterFamily.cuspPuncturedPieceVal_isOpenEmbedding
#check W4W1.CenterFamily.cuspPuncturedPiece_nonempty
#print axioms W4W1.CenterFamily.cuspPuncturedPiece_nonempty
#check W4W1.CenterFamily.cuspSourceShear
#print axioms W4W1.CenterFamily.cuspSourceShear
#check W4W1.CenterFamily.cuspSourceShear_source
#print axioms W4W1.CenterFamily.cuspSourceShear_source
#check W4W1.CenterFamily.cuspSourceShear_target
#print axioms W4W1.CenterFamily.cuspSourceShear_target
#check W4W1.CenterFamily.cuspSourceShear_apply
#print axioms W4W1.CenterFamily.cuspSourceShear_apply
#check W4W1.CenterFamily.cuspSourceShear_zero_apply
#print axioms W4W1.CenterFamily.cuspSourceShear_zero_apply
#check W4W1.CenterFamily.cuspSourceShear_preserves_base
#print axioms W4W1.CenterFamily.cuspSourceShear_preserves_base
#check W4W1.CenterFamily.cuspOverlap
#print axioms W4W1.CenterFamily.cuspOverlap
#check W4W1.CenterFamily.cuspOverlap_source
#print axioms W4W1.CenterFamily.cuspOverlap_source
#check W4W1.CenterFamily.cuspOverlap_target
#print axioms W4W1.CenterFamily.cuspOverlap_target
#check W4W1.CenterFamily.cuspOverlap_preserves_base
#print axioms W4W1.CenterFamily.cuspOverlap_preserves_base
#check W4W1.CenterFamily.localBaseMap
#print axioms W4W1.CenterFamily.localBaseMap
#check W4W1.CenterFamily.localBaseMap_eq
#print axioms W4W1.CenterFamily.localBaseMap_eq
#check W4W1.CenterFamily.localOverlap
#print axioms W4W1.CenterFamily.localOverlap
#check W4W1.CenterFamily.localOverlap_zero_eqOnSource
#print axioms W4W1.CenterFamily.localOverlap_zero_eqOnSource
#check W4W1.CenterFamily.localOverlap_source
#print axioms W4W1.CenterFamily.localOverlap_source
#check W4W1.CenterFamily.localOverlap_source_native
#print axioms W4W1.CenterFamily.localOverlap_source_native
#check W4W1.CenterFamily.localOverlap_target
#print axioms W4W1.CenterFamily.localOverlap_target
#check W4W1.CenterFamily.localOverlap_preserves_base
#print axioms W4W1.CenterFamily.localOverlap_preserves_base
#check W4W1.CenterFamily.twistedStar
#print axioms W4W1.CenterFamily.twistedStar
#check W4W1.CenterFamily.TwistedSpace
#print axioms W4W1.CenterFamily.TwistedSpace
#check W4W1.CenterFamily.zeroTransition_eqOnSource
#print axioms W4W1.CenterFamily.zeroTransition_eqOnSource
#check W4W1.CenterFamily.zeroDiagramIso
#print axioms W4W1.CenterFamily.zeroDiagramIso
#check W4W1.CenterFamily.zeroComparison
#print axioms W4W1.CenterFamily.zeroComparison
#check W4W1.CenterFamily.zeroComparison_inclusion
#print axioms W4W1.CenterFamily.zeroComparison_inclusion
#check W4W1.CenterFamily.zeroComparison_projection
#print axioms W4W1.CenterFamily.zeroComparison_projection
#check W4W1.CenterFamily.instTwistedPieceNonempty
#print axioms W4W1.CenterFamily.instTwistedPieceNonempty
#check W4W1.CenterFamily.instTwistedPieceChartedSpace
#print axioms W4W1.CenterFamily.instTwistedPieceChartedSpace
#check W4W1.CenterFamily.twistedChartedSpace
#print axioms W4W1.CenterFamily.twistedChartedSpace
#check W4W1.CenterFamily.CenterSpace
#print axioms W4W1.CenterFamily.CenterSpace
#check W4W1.CenterFamily.chartedSpace
#print axioms W4W1.CenterFamily.chartedSpace
#check W4W1.CenterFamily.centerSpace_zero
#print axioms W4W1.CenterFamily.centerSpace_zero
#check W4W1.CenterFamily.chartedSpace_zero
#print axioms W4W1.CenterFamily.chartedSpace_zero
#check W4W1.CenterFamily.projectionHom
#print axioms W4W1.CenterFamily.projectionHom
#check W4W1.CenterFamily.projection
#print axioms W4W1.CenterFamily.projection
#check W4W1.CenterFamily.projection_zero
#print axioms W4W1.CenterFamily.projection_zero
#check W4W1.CenterFamily.projection_continuous
#print axioms W4W1.CenterFamily.projection_continuous

/-! ## `W4W1.CenterFamilySmooth` -/

/-! ## `W4W1.CenterFamilyManifold` -/

/-! ## `W4W1.CenterTopology` -/

#check W4W1.CenterFamily.twistedLocalProjection_eq
#print axioms W4W1.CenterFamily.twistedLocalProjection_eq
#check W4W1.CenterFamily.twistedLocalProjection_proper
#print axioms W4W1.CenterFamily.twistedLocalProjection_proper
#check W4W1.CenterFamily.twistedLocalProjection_fibre_isConnected
#print axioms W4W1.CenterFamily.twistedLocalProjection_fibre_isConnected
#check W4W1.CenterFamily.twistedProjection_proper
#print axioms W4W1.CenterFamily.twistedProjection_proper
#check W4W1.CenterFamily.instTwistedSpaceCompact
#print axioms W4W1.CenterFamily.instTwistedSpaceCompact
#check W4W1.CenterFamily.instTwistedSpaceT2
#print axioms W4W1.CenterFamily.instTwistedSpaceT2
#check W4W1.CenterFamily.instTwistedSpaceSecondCountable
#print axioms W4W1.CenterFamily.instTwistedSpaceSecondCountable
#check W4W1.CenterFamily.instTwistedSpaceConnected
#print axioms W4W1.CenterFamily.instTwistedSpaceConnected
#check W4W1.CenterFamily.instCenterSpaceCompact
#print axioms W4W1.CenterFamily.instCenterSpaceCompact
#check W4W1.CenterFamily.instCenterSpaceT2
#print axioms W4W1.CenterFamily.instCenterSpaceT2
#check W4W1.CenterFamily.instCenterSpaceSecondCountable
#print axioms W4W1.CenterFamily.instCenterSpaceSecondCountable
#check W4W1.CenterFamily.instCenterSpaceConnected
#print axioms W4W1.CenterFamily.instCenterSpaceConnected
#check W4W1.CenterFamily.centerSpace_zero_isSmoothRealManifold
#print axioms W4W1.CenterFamily.centerSpace_zero_isSmoothRealManifold
#check W4W1.CenterFamily.projection_proper
#print axioms W4W1.CenterFamily.projection_proper

/-! ## `W4W1.CenterProjectionFibres` -/

#check W4W1.CenterFamily.centerProjection_fibre_isConnected
#print axioms W4W1.CenterFamily.centerProjection_fibre_isConnected
#check W4W1.CenterFamily.centerProjection_surjective
#print axioms W4W1.CenterFamily.centerProjection_surjective
#check W4W1.CenterFamily.centerProjection_isQuotientMap
#print axioms W4W1.CenterFamily.centerProjection_isQuotientMap
#check W4W1.CenterFamily.centerProjection_preimage_isConnected
#print axioms W4W1.CenterFamily.centerProjection_preimage_isConnected
#check W4W1.CenterFamily.centerProjection_preimage_isPathConnected
#print axioms W4W1.CenterFamily.centerProjection_preimage_isPathConnected
#check W4W1.CenterFamily.centerProjection_patch_preimage_isPathConnected
#print axioms W4W1.CenterFamily.centerProjection_patch_preimage_isPathConnected

/-! ## `W4W1.CenterFinitePatchBridge` -/

#check W4W1.CenterFinitePatchBridge.Base
#print axioms W4W1.CenterFinitePatchBridge.Base
#check W4W1.CenterFinitePatchBridge.ellipticIndex
#print axioms W4W1.CenterFinitePatchBridge.ellipticIndex
#check W4W1.CenterFinitePatchBridge.ellipticPatch
#print axioms W4W1.CenterFinitePatchBridge.ellipticPatch
#check W4W1.CenterFinitePatchBridge.ellipticPreimage
#print axioms W4W1.CenterFinitePatchBridge.ellipticPreimage
#check W4W1.CenterFinitePatchBridge.centerToTwistedHomeomorph
#print axioms W4W1.CenterFinitePatchBridge.centerToTwistedHomeomorph
#check W4W1.CenterFinitePatchBridge.centerToTwistedHomeomorph_projection
#print axioms W4W1.CenterFinitePatchBridge.centerToTwistedHomeomorph_projection
#check W4W1.CenterFinitePatchBridge.ellipticPatchPreimageHomeomorphOfNe
#print axioms W4W1.CenterFinitePatchBridge.ellipticPatchPreimageHomeomorphOfNe
#check W4W1.CenterFinitePatchBridge.centerToTwistedHomeomorph_ellipticPatchPreimageHomeomorphOfNe
#print axioms W4W1.CenterFinitePatchBridge.centerToTwistedHomeomorph_ellipticPatchPreimageHomeomorphOfNe
#check W4W1.CenterFinitePatchBridge.ellipticPatchPreimageHomeomorph
#print axioms W4W1.CenterFinitePatchBridge.ellipticPatchPreimageHomeomorph
#check W4W1.CenterFinitePatchBridge.ellipticPatchPreimageHomeomorph_projection
#print axioms W4W1.CenterFinitePatchBridge.ellipticPatchPreimageHomeomorph_projection

/-! ## `W4W1.CenterFiniteRadiusRetraction` -/

#check W4W1.CenterFiniteRadiusRetraction.RadiusPiece
#print axioms W4W1.CenterFiniteRadiusRetraction.RadiusPiece
#check W4W1.CenterFiniteRadiusRetraction.centralIntoRadiusPiece
#print axioms W4W1.CenterFiniteRadiusRetraction.centralIntoRadiusPiece
#check W4W1.CenterFiniteRadiusRetraction.radiusPieceRetraction
#print axioms W4W1.CenterFiniteRadiusRetraction.radiusPieceRetraction
#check W4W1.CenterFiniteRadiusRetraction.pieceStrongDeformationRetraction_parameter_norm_le
#print axioms W4W1.CenterFiniteRadiusRetraction.pieceStrongDeformationRetraction_parameter_norm_le
#check W4W1.CenterFiniteRadiusRetraction.radiusPieceRetraction_comp_centralIntoRadiusPiece
#print axioms W4W1.CenterFiniteRadiusRetraction.radiusPieceRetraction_comp_centralIntoRadiusPiece
#check W4W1.CenterFiniteRadiusRetraction.radiusPieceStrongDeformationRetraction
#print axioms W4W1.CenterFiniteRadiusRetraction.radiusPieceStrongDeformationRetraction
#check W4W1.CenterFiniteRadiusRetraction.radiusPieceSurfaceHomotopyEquiv
#print axioms W4W1.CenterFiniteRadiusRetraction.radiusPieceSurfaceHomotopyEquiv

/-! ## `W4W1.CenterFiniteRadiusPreimage` -/

#check W4W1.CenterFiniteRadiusPreimage.finiteCoordinateDisc
#print axioms W4W1.CenterFiniteRadiusPreimage.finiteCoordinateDisc
#check W4W1.CenterFiniteRadiusPreimage.punctureChart_specialEllipticPieceProjectionToBase
#print axioms W4W1.CenterFiniteRadiusPreimage.punctureChart_specialEllipticPieceProjectionToBase
#check W4W1.CenterFiniteRadiusPreimage.specialEllipticPieceProjection_mem_coordinateDisc_iff
#print axioms W4W1.CenterFiniteRadiusPreimage.specialEllipticPieceProjection_mem_coordinateDisc_iff
#check W4W1.CenterFiniteRadiusPreimage.specialEllipticPieceProjection_eq_finitePoint_iff
#print axioms W4W1.CenterFiniteRadiusPreimage.specialEllipticPieceProjection_eq_finitePoint_iff
#check W4W1.CenterFiniteRadiusPreimage.finiteCoordinateDisc_subset_ellipticPatch
#print axioms W4W1.CenterFiniteRadiusPreimage.finiteCoordinateDisc_subset_ellipticPatch
#check W4W1.CenterFiniteRadiusPreimage.finiteCoordinatePreimageInPatch
#print axioms W4W1.CenterFiniteRadiusPreimage.finiteCoordinatePreimageInPatch
#check W4W1.CenterFiniteRadiusPreimage.finiteCoordinatePreimage
#print axioms W4W1.CenterFiniteRadiusPreimage.finiteCoordinatePreimage
#check W4W1.CenterFiniteRadiusPreimage.finiteCoordinatePreimageInPatchHomeomorph
#print axioms W4W1.CenterFiniteRadiusPreimage.finiteCoordinatePreimageInPatchHomeomorph
#check W4W1.CenterFiniteRadiusPreimage.radiusPiecePreimageHomeomorph
#print axioms W4W1.CenterFiniteRadiusPreimage.radiusPiecePreimageHomeomorph
#check W4W1.CenterFiniteRadiusPreimage.radiusPieceActualPreimageHomeomorph
#print axioms W4W1.CenterFiniteRadiusPreimage.radiusPieceActualPreimageHomeomorph
#check W4W1.CenterFiniteRadiusPreimage.centralSurfaceActualPreimageHomotopyEquiv
#print axioms W4W1.CenterFiniteRadiusPreimage.centralSurfaceActualPreimageHomotopyEquiv
#check W4W1.CenterFiniteRadiusPreimage.finiteFibre
#print axioms W4W1.CenterFiniteRadiusPreimage.finiteFibre
#check W4W1.CenterFiniteRadiusPreimage.pieceZeroFibre
#print axioms W4W1.CenterFiniteRadiusPreimage.pieceZeroFibre
#check W4W1.CenterFiniteRadiusPreimage.centralSurfacePieceZeroHomeomorph
#print axioms W4W1.CenterFiniteRadiusPreimage.centralSurfacePieceZeroHomeomorph
#check W4W1.CenterFiniteRadiusPreimage.finiteFibreInPatch
#print axioms W4W1.CenterFiniteRadiusPreimage.finiteFibreInPatch
#check W4W1.CenterFiniteRadiusPreimage.pieceZeroFiniteFibreInPatchHomeomorph
#print axioms W4W1.CenterFiniteRadiusPreimage.pieceZeroFiniteFibreInPatchHomeomorph
#check W4W1.CenterFiniteRadiusPreimage.finiteFibreInPatchHomeomorph
#print axioms W4W1.CenterFiniteRadiusPreimage.finiteFibreInPatchHomeomorph
#check W4W1.CenterFiniteRadiusPreimage.centralSurfaceFiniteFibreHomeomorph
#print axioms W4W1.CenterFiniteRadiusPreimage.centralSurfaceFiniteFibreHomeomorph
#check W4W1.CenterFiniteRadiusPreimage.exists_finiteCoordinateDisc_subset
#print axioms W4W1.CenterFiniteRadiusPreimage.exists_finiteCoordinateDisc_subset
#check W4W1.CenterFiniteRadiusPreimage.finitePoint_mem_finiteCoordinateDisc
#print axioms W4W1.CenterFiniteRadiusPreimage.finitePoint_mem_finiteCoordinateDisc
#check W4W1.CenterFiniteRadiusPreimage.finiteFibreIntoCoordinatePreimage
#print axioms W4W1.CenterFiniteRadiusPreimage.finiteFibreIntoCoordinatePreimage
#check W4W1.CenterFiniteRadiusPreimage.finiteFibreCoordinatePreimageHomotopyEquiv
#print axioms W4W1.CenterFiniteRadiusPreimage.finiteFibreCoordinatePreimageHomotopyEquiv
#check W4W1.CenterFiniteRadiusPreimage.finiteFibreCoordinatePreimageHomotopyEquiv_toFun
#print axioms W4W1.CenterFiniteRadiusPreimage.finiteFibreCoordinatePreimageHomotopyEquiv_toFun
#check W4W1.CenterFiniteRadiusPreimage.exists_finiteCoordinatePreimage_homotopyEquiv
#print axioms W4W1.CenterFiniteRadiusPreimage.exists_finiteCoordinatePreimage_homotopyEquiv

/-! ## `W4W1.CenterCuspRadiusPreimage` -/

#check W4W1.CenterCuspRadiusPreimage.Base
#print axioms W4W1.CenterCuspRadiusPreimage.Base
#check W4W1.CenterCuspRadiusPreimage.cuspPoint
#print axioms W4W1.CenterCuspRadiusPreimage.cuspPoint
#check W4W1.CenterCuspRadiusPreimage.cuspIndex
#print axioms W4W1.CenterCuspRadiusPreimage.cuspIndex
#check W4W1.CenterCuspRadiusPreimage.cuspPatch
#print axioms W4W1.CenterCuspRadiusPreimage.cuspPatch
#check W4W1.CenterCuspRadiusPreimage.cuspPreimage
#print axioms W4W1.CenterCuspRadiusPreimage.cuspPreimage
#check W4W1.CenterCuspRadiusPreimage.cuspPatchPreimageHomeomorph
#print axioms W4W1.CenterCuspRadiusPreimage.cuspPatchPreimageHomeomorph
#check W4W1.CenterCuspRadiusPreimage.cuspPatchPreimageHomeomorph_projection
#print axioms W4W1.CenterCuspRadiusPreimage.cuspPatchPreimageHomeomorph_projection
#check W4W1.CenterCuspRadiusPreimage.cuspCoordinateDisc
#print axioms W4W1.CenterCuspRadiusPreimage.cuspCoordinateDisc
#check W4W1.CenterCuspRadiusPreimage.punctureChart_specialCuspPieceProjectionToBase
#print axioms W4W1.CenterCuspRadiusPreimage.punctureChart_specialCuspPieceProjectionToBase
#check W4W1.CenterCuspRadiusPreimage.specialCuspPieceProjection_mem_coordinateDisc_iff
#print axioms W4W1.CenterCuspRadiusPreimage.specialCuspPieceProjection_mem_coordinateDisc_iff
#check W4W1.CenterCuspRadiusPreimage.cuspCoordinateDisc_subset_cuspPatch
#print axioms W4W1.CenterCuspRadiusPreimage.cuspCoordinateDisc_subset_cuspPatch
#check W4W1.CenterCuspRadiusPreimage.cuspCoordinatePreimageInPatch
#print axioms W4W1.CenterCuspRadiusPreimage.cuspCoordinatePreimageInPatch
#check W4W1.CenterCuspRadiusPreimage.cuspCoordinatePreimage
#print axioms W4W1.CenterCuspRadiusPreimage.cuspCoordinatePreimage
#check W4W1.CenterCuspRadiusPreimage.cuspCoordinatePreimageInPatchHomeomorph
#print axioms W4W1.CenterCuspRadiusPreimage.cuspCoordinatePreimageInPatchHomeomorph
#check W4W1.CenterCuspRadiusPreimage.smallerQuotientPreimageHomeomorph
#print axioms W4W1.CenterCuspRadiusPreimage.smallerQuotientPreimageHomeomorph
#check W4W1.CenterCuspRadiusPreimage.smallerQuotientActualPreimageHomeomorph
#print axioms W4W1.CenterCuspRadiusPreimage.smallerQuotientActualPreimageHomeomorph
#check W4W1.CenterCuspRadiusPreimage.cuspFibre
#print axioms W4W1.CenterCuspRadiusPreimage.cuspFibre
#check W4W1.CenterCuspRadiusPreimage.cuspPieceZeroFibre
#print axioms W4W1.CenterCuspRadiusPreimage.cuspPieceZeroFibre
#check W4W1.CenterCuspRadiusPreimage.specialCuspPieceProjection_eq_cuspPoint_iff
#print axioms W4W1.CenterCuspRadiusPreimage.specialCuspPieceProjection_eq_cuspPoint_iff
#check W4W1.CenterCuspRadiusPreimage.cuspFibreInPatch
#print axioms W4W1.CenterCuspRadiusPreimage.cuspFibreInPatch
#check W4W1.CenterCuspRadiusPreimage.cuspPieceZeroFibreInPatchHomeomorph
#print axioms W4W1.CenterCuspRadiusPreimage.cuspPieceZeroFibreInPatchHomeomorph
#check W4W1.CenterCuspRadiusPreimage.cuspFibreInPatchHomeomorph
#print axioms W4W1.CenterCuspRadiusPreimage.cuspFibreInPatchHomeomorph
#check W4W1.CenterCuspRadiusPreimage.cuspPieceZeroFibreHomeomorph
#print axioms W4W1.CenterCuspRadiusPreimage.cuspPieceZeroFibreHomeomorph
#check W4W1.CenterCuspRadiusPreimage.exists_cuspCoordinateDisc_subset
#print axioms W4W1.CenterCuspRadiusPreimage.exists_cuspCoordinateDisc_subset
#check W4W1.CenterCuspRadiusPreimage.cuspPoint_mem_cuspCoordinateDisc
#print axioms W4W1.CenterCuspRadiusPreimage.cuspPoint_mem_cuspCoordinateDisc
#check W4W1.CenterCuspRadiusPreimage.cuspFibreIntoCoordinatePreimage
#print axioms W4W1.CenterCuspRadiusPreimage.cuspFibreIntoCoordinatePreimage
#check W4W1.CenterCuspRadiusPreimage.cuspFibreCoordinatePreimageHomotopyEquiv
#print axioms W4W1.CenterCuspRadiusPreimage.cuspFibreCoordinatePreimageHomotopyEquiv
#check W4W1.CenterCuspRadiusPreimage.cuspFibreCoordinatePreimageHomotopyEquiv_toFun
#print axioms W4W1.CenterCuspRadiusPreimage.cuspFibreCoordinatePreimageHomotopyEquiv_toFun
#check W4W1.CenterCuspRadiusPreimage.exists_cuspCoordinatePreimage_homotopyEquiv
#print axioms W4W1.CenterCuspRadiusPreimage.exists_cuspCoordinatePreimage_homotopyEquiv

/-! ## `W4W1.CenterCuspRegularCoordinateDisc` -/

#check W4W1.CenterCuspRegularCoordinateDisc.Base
#print axioms W4W1.CenterCuspRegularCoordinateDisc.Base
#check W4W1.CenterCuspRegularCoordinateDisc.regularOpen
#print axioms W4W1.CenterCuspRegularCoordinateDisc.regularOpen
#check W4W1.CenterCuspRegularCoordinateDisc.regularCuspCoordinateDisc
#print axioms W4W1.CenterCuspRegularCoordinateDisc.regularCuspCoordinateDisc
#check W4W1.CenterCuspRegularCoordinateDisc.regularCuspCoordinateDiscSwap
#print axioms W4W1.CenterCuspRegularCoordinateDisc.regularCuspCoordinateDiscSwap
#check W4W1.CenterCuspRegularCoordinateDisc.cuspCoordinateDiscRegularHomeomorphPuncturedBall
#print axioms W4W1.CenterCuspRegularCoordinateDisc.cuspCoordinateDiscRegularHomeomorphPuncturedBall
#check W4W1.CenterCuspRegularCoordinateDisc.regularCuspCoordinateDiscHomeomorphPuncturedBall
#print axioms W4W1.CenterCuspRegularCoordinateDisc.regularCuspCoordinateDiscHomeomorphPuncturedBall
#check W4W1.CenterCuspRegularCoordinateDisc.cuspPuncturedCoordinateBallSwap
#print axioms W4W1.CenterCuspRegularCoordinateDisc.cuspPuncturedCoordinateBallSwap
#check W4W1.CenterCuspRegularCoordinateDisc.cuspPuncturedCoordinateBall_pathConnectedSpace
#print axioms W4W1.CenterCuspRegularCoordinateDisc.cuspPuncturedCoordinateBall_pathConnectedSpace
#check W4W1.CenterCuspRegularCoordinateDisc.regularCuspCoordinateDisc_pathConnectedSpace
#print axioms W4W1.CenterCuspRegularCoordinateDisc.regularCuspCoordinateDisc_pathConnectedSpace
#check W4W1.CenterCuspRegularCoordinateDisc.regularCuspCoordinateDisc_mono
#print axioms W4W1.CenterCuspRegularCoordinateDisc.regularCuspCoordinateDisc_mono
#check W4W1.CenterCuspRegularCoordinateDisc.exists_regularCuspCoordinateDisc_subset
#print axioms W4W1.CenterCuspRegularCoordinateDisc.exists_regularCuspCoordinateDisc_subset

/-! ## `W4W1.CenterCuspPuncturedMonodromy` -/

#check W4W1.CenterCuspPuncturedMonodromy.coverProjection
#print axioms W4W1.CenterCuspPuncturedMonodromy.coverProjection
#check W4W1.CenterCuspPuncturedMonodromy.coverProjection_isQuotientCoveringMap
#print axioms W4W1.CenterCuspPuncturedMonodromy.coverProjection_isQuotientCoveringMap
#check W4W1.CenterCuspPuncturedMonodromy.cuspPeripheralWord
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspPeripheralWord
#check W4W1.CenterCuspPuncturedMonodromy.exists_outerCircle_in_cuspCoordinateDisc
#print axioms W4W1.CenterCuspPuncturedMonodromy.exists_outerCircle_in_cuspCoordinateDisc
#check W4W1.CenterCuspPuncturedMonodromy.cuspOuterRadius
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspOuterRadius
#check W4W1.CenterCuspPuncturedMonodromy.cuspOuterRadius_ge_two
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspOuterRadius_ge_two
#check W4W1.CenterCuspPuncturedMonodromy.outerCircle_mem_cuspCoordinateDisc
#print axioms W4W1.CenterCuspPuncturedMonodromy.outerCircle_mem_cuspCoordinateDisc
#check W4W1.CenterCuspPuncturedMonodromy.regularSourceFiber
#print axioms W4W1.CenterCuspPuncturedMonodromy.regularSourceFiber
#check W4W1.CenterCuspPuncturedMonodromy.cuspOuterRegularTail
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspOuterRegularTail
#check W4W1.CenterCuspPuncturedMonodromy.cuspOuterRegularLoop
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspOuterRegularLoop
#check W4W1.CenterCuspPuncturedMonodromy.cuspOuterAmbientFiber
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspOuterAmbientFiber
#check W4W1.CenterCuspPuncturedMonodromy.cuspRadiusBase
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspRadiusBase
#check W4W1.CenterCuspPuncturedMonodromy.cuspRadiusBase_project
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspRadiusBase_project
#check W4W1.CenterCuspPuncturedMonodromy.cuspRadiusOuterLoop
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspRadiusOuterLoop
#check W4W1.CenterCuspPuncturedMonodromy.cuspRadius_localDeckMonodromy_outerLoop
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspRadius_localDeckMonodromy_outerLoop
#check W4W1.CenterCuspPuncturedMonodromy.cuspCoordinatePuncturedBallHomeomorph
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspCoordinatePuncturedBallHomeomorph
#check W4W1.CenterCuspPuncturedMonodromy.regularCuspCoordinateDisc_exists_cyclic_range
#print axioms W4W1.CenterCuspPuncturedMonodromy.regularCuspCoordinateDisc_exists_cyclic_range
#check W4W1.CenterCuspPuncturedMonodromy.cuspRadius_localDeckMonodromy_range
#print axioms W4W1.CenterCuspPuncturedMonodromy.cuspRadius_localDeckMonodromy_range

/-! ## `W4W1.CenterCuspRadiusSections` -/

#check W4W1.CenterCuspRadiusSections.coverProjection
#print axioms W4W1.CenterCuspRadiusSections.coverProjection
#check W4W1.CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
#print axioms W4W1.CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
#check W4W1.CenterCuspRadiusSections.CuspRadiusLiftedOpen
#print axioms W4W1.CenterCuspRadiusSections.CuspRadiusLiftedOpen
#check W4W1.CenterCuspRadiusSections.cuspRadiusLiftedOpen_locallyPathConnectedSpace
#print axioms W4W1.CenterCuspRadiusSections.cuspRadiusLiftedOpen_locallyPathConnectedSpace
#check W4W1.CenterCuspRadiusSections.cuspRadiusComponentStabilizer
#print axioms W4W1.CenterCuspRadiusSections.cuspRadiusComponentStabilizer
#check W4W1.CenterCuspRadiusSections.cuspRadiusCyclicComponentData
#print axioms W4W1.CenterCuspRadiusSections.cuspRadiusCyclicComponentData
#check W4W1.CenterCuspRadiusSections.cuspPeripheralInvariantAddSubgroup
#print axioms W4W1.CenterCuspRadiusSections.cuspPeripheralInvariantAddSubgroup
#check W4W1.CenterCuspRadiusSections.mem_cuspPeripheralInvariantAddSubgroup_iff
#print axioms W4W1.CenterCuspRadiusSections.mem_cuspPeripheralInvariantAddSubgroup_iff
#check W4W1.CenterCuspRadiusSections.cuspRadiusSectionEvaluation
#print axioms W4W1.CenterCuspRadiusSections.cuspRadiusSectionEvaluation
#check W4W1.CenterCuspRadiusSections.cuspRadiusSectionEvaluation_bijective
#print axioms W4W1.CenterCuspRadiusSections.cuspRadiusSectionEvaluation_bijective
#check W4W1.CenterCuspRadiusSections.cuspRadiusSectionEvaluation_restrict
#print axioms W4W1.CenterCuspRadiusSections.cuspRadiusSectionEvaluation_restrict
#check W4W1.CenterCuspRadiusSections.cuspRadiusPushforwardEvaluation
#print axioms W4W1.CenterCuspRadiusSections.cuspRadiusPushforwardEvaluation
#check W4W1.CenterCuspRadiusSections.cuspRadiusPushforwardEvaluation_bijective
#print axioms W4W1.CenterCuspRadiusSections.cuspRadiusPushforwardEvaluation_bijective

/-! ## `W4W1.CenterCuspRadiusRestriction` -/

#check W4W1.CenterCuspRadiusRestriction.conjugate_cuspPeripheralWord_eq_self_of_mem_zpowers
#print axioms W4W1.CenterCuspRadiusRestriction.conjugate_cuspPeripheralWord_eq_self_of_mem_zpowers
#check W4W1.CenterCuspRadiusRestriction.exists_commuting_component_transport
#print axioms W4W1.CenterCuspRadiusRestriction.exists_commuting_component_transport
#check W4W1.CenterCuspRadiusRestriction.cuspRadiusRestriction_bijective
#print axioms W4W1.CenterCuspRadiusRestriction.cuspRadiusRestriction_bijective

/-! ## `W4W1.CenterCuspH1MonodromyBridge` -/

#check W4W1.CenterCuspH1MonodromyBridge.sourceFreeTriangleHom_cuspPeripheralWord_inv
#print axioms W4W1.CenterCuspH1MonodromyBridge.sourceFreeTriangleHom_cuspPeripheralWord_inv
#check W4W1.CenterCuspH1MonodromyBridge.regularHomologyRepresentation_cuspPeripheralWord_inv
#print axioms W4W1.CenterCuspH1MonodromyBridge.regularHomologyRepresentation_cuspPeripheralWord_inv
#check W4W1.CenterCuspH1MonodromyBridge.regularCohomologyRepresentation_cuspPeripheralWord
#print axioms W4W1.CenterCuspH1MonodromyBridge.regularCohomologyRepresentation_cuspPeripheralWord
#check W4W1.CenterCuspH1MonodromyBridge.cuspPeripheral_fixedSubmodule_eq_cuspMonodromy_fixedSubmodule
#print axioms W4W1.CenterCuspH1MonodromyBridge.cuspPeripheral_fixedSubmodule_eq_cuspMonodromy_fixedSubmodule
#check W4W1.CenterCuspH1MonodromyBridge.mem_cuspPeripheralInvariantAddSubgroup_iff_native
#print axioms W4W1.CenterCuspH1MonodromyBridge.mem_cuspPeripheralInvariantAddSubgroup_iff_native
#check W4W1.CenterCuspH1MonodromyBridge.cuspPeripheralInvariantAddSubgroup_eq_native
#print axioms W4W1.CenterCuspH1MonodromyBridge.cuspPeripheralInvariantAddSubgroup_eq_native

/-! ## `W4W1.CenterCuspLocalContractible` -/

#check W4W1.CenterCuspLocalContractible.cuspPieceZeroFibre_locallyContractibleSpace
#print axioms W4W1.CenterCuspLocalContractible.cuspPieceZeroFibre_locallyContractibleSpace
#check W4W1.CenterCuspLocalContractible.cuspFibre_locallyContractibleSpace
#print axioms W4W1.CenterCuspLocalContractible.cuspFibre_locallyContractibleSpace

/-! ## `W4W1.CenterCuspCofinalEvaluation` -/

#check W4W1.CenterCuspCofinalEvaluation.Coeff
#print axioms W4W1.CenterCuspCofinalEvaluation.Coeff
#check W4W1.CenterCuspCofinalEvaluation.SpecialCuspFibre
#print axioms W4W1.CenterCuspCofinalEvaluation.SpecialCuspFibre
#check W4W1.CenterCuspCofinalEvaluation.CuspFilling
#print axioms W4W1.CenterCuspCofinalEvaluation.CuspFilling
#check W4W1.CenterCuspCofinalEvaluation.specialCuspFibreHomeomorph
#print axioms W4W1.CenterCuspCofinalEvaluation.specialCuspFibreHomeomorph
#check W4W1.CenterCuspCofinalEvaluation.coordinateOpenPreimageHomeomorph
#print axioms W4W1.CenterCuspCofinalEvaluation.coordinateOpenPreimageHomeomorph
#check W4W1.CenterCuspCofinalEvaluation.coordinateEvaluationHomotopyEquiv
#print axioms W4W1.CenterCuspCofinalEvaluation.coordinateEvaluationHomotopyEquiv
#check W4W1.CenterCuspCofinalEvaluation.coordinateEvaluationHomotopyEquiv_toFun
#print axioms W4W1.CenterCuspCofinalEvaluation.coordinateEvaluationHomotopyEquiv_toFun
#check W4W1.CenterCuspCofinalEvaluation.coordinatePullback_positive_isIso
#print axioms W4W1.CenterCuspCofinalEvaluation.coordinatePullback_positive_isIso
#check W4W1.CenterCuspCofinalEvaluation.cofinalEvaluation_bijective
#print axioms W4W1.CenterCuspCofinalEvaluation.cofinalEvaluation_bijective
#check W4W1.CenterCuspCofinalEvaluation.CuspFibreExt
#print axioms W4W1.CenterCuspCofinalEvaluation.CuspFibreExt
#check W4W1.CenterCuspCofinalEvaluation.stalkToFibreExt
#print axioms W4W1.CenterCuspCofinalEvaluation.stalkToFibreExt
#check W4W1.CenterCuspCofinalEvaluation.stalkToFibreExt_isIso
#print axioms W4W1.CenterCuspCofinalEvaluation.stalkToFibreExt_isIso
#check W4W1.CenterCuspCofinalEvaluation.specialCuspFibreIntoFilling
#print axioms W4W1.CenterCuspCofinalEvaluation.specialCuspFibreIntoFilling
#check W4W1.CenterCuspCofinalEvaluation.specialCuspFibreFillingHomotopyEquiv
#print axioms W4W1.CenterCuspCofinalEvaluation.specialCuspFibreFillingHomotopyEquiv
#check W4W1.CenterCuspCofinalEvaluation.specialCuspFibreFillingHomotopyEquiv_toFun
#print axioms W4W1.CenterCuspCofinalEvaluation.specialCuspFibreFillingHomotopyEquiv_toFun
#check W4W1.CenterCuspCofinalEvaluation.fibreExtToFilling
#print axioms W4W1.CenterCuspCofinalEvaluation.fibreExtToFilling
#check W4W1.CenterCuspCofinalEvaluation.stalkToFilling
#print axioms W4W1.CenterCuspCofinalEvaluation.stalkToFilling

/-! ## `W4W1.CenterConstantPushforward` -/

#check W4W1.CenterFamily.centerProjection_integralConstant_pushforwardHom_isIso
#print axioms W4W1.CenterFamily.centerProjection_integralConstant_pushforwardHom_isIso

/-! ## `W4W1.CenterR0Comparison` -/

#check W4W1.CenterFamily.centerProjection_integralConstant_r0Iso
#print axioms W4W1.CenterFamily.centerProjection_integralConstant_r0Iso

/-! ## `W4W1.Worlds` -/

#check W4W1.SixSphere
#print axioms W4W1.SixSphere
#check W4W1.W4
#print axioms W4W1.W4
#check W4W1.W3
#print axioms W4W1.W3
#check W4W1.LowerTransferCondition
#print axioms W4W1.LowerTransferCondition
#check W4W1.W2
#print axioms W4W1.W2
#check W4W1.W1
#print axioms W4W1.W1
#check W4W1.WorldCircuit.w4_to_w3
#print axioms W4W1.WorldCircuit.w4_to_w3
#check W4W1.WorldCircuit.w3_to_w4
#print axioms W4W1.WorldCircuit.w3_to_w4

/-! ## `W4W1.OfficialSphereEndpoint` -/

#check W4W1.OfficialSphereEndpoint.simplyConnectedSpace_of_w1
#print axioms W4W1.OfficialSphereEndpoint.simplyConnectedSpace_of_w1

/-! ## `W4W1.CenterSphereCohomology` -/

#check W4W1.CenterSphereCohomology.IntegralCoefficients
#print axioms W4W1.CenterSphereCohomology.IntegralCoefficients
#check W4W1.CenterSphereCohomology.CenterIntegralSingularCohomology
#print axioms W4W1.CenterSphereCohomology.CenterIntegralSingularCohomology
#check W4W1.CenterSphereCohomology.CenterIntegralCohomology
#print axioms W4W1.CenterSphereCohomology.CenterIntegralCohomology
#check W4W1.CenterSphereCohomology.sixSphere_integralSingularCohomology_one_subsingleton
#print axioms W4W1.CenterSphereCohomology.sixSphere_integralSingularCohomology_one_subsingleton
#check W4W1.CenterSphereCohomology.sixSphere_integralSingularCohomology_subsingleton
#print axioms W4W1.CenterSphereCohomology.sixSphere_integralSingularCohomology_subsingleton
#check W4W1.CenterSphereCohomology.centerHomologyZeroEquiv
#print axioms W4W1.CenterSphereCohomology.centerHomologyZeroEquiv
#check W4W1.CenterSphereCohomology.centerHomologySixEquiv
#print axioms W4W1.CenterSphereCohomology.centerHomologySixEquiv
#check W4W1.CenterSphereCohomology.centerTopClass
#print axioms W4W1.CenterSphereCohomology.centerTopClass
#check W4W1.CenterSphereCohomology.centerHomologySixEquiv_topClass
#print axioms W4W1.CenterSphereCohomology.centerHomologySixEquiv_topClass
#check W4W1.CenterSphereCohomology.eq_smul_centerTopClass
#print axioms W4W1.CenterSphereCohomology.eq_smul_centerTopClass
#check W4W1.CenterSphereCohomology.centerHomology_subsingleton
#print axioms W4W1.CenterSphereCohomology.centerHomology_subsingleton
#check W4W1.CenterSphereCohomology.centerIntegralSingularCohomology_one_subsingleton
#print axioms W4W1.CenterSphereCohomology.centerIntegralSingularCohomology_one_subsingleton
#check W4W1.CenterSphereCohomology.centerIntegralSingularCohomology_subsingleton
#print axioms W4W1.CenterSphereCohomology.centerIntegralSingularCohomology_subsingleton
#check W4W1.CenterSphereCohomology.centerIntegralCohomology_subsingleton
#print axioms W4W1.CenterSphereCohomology.centerIntegralCohomology_subsingleton
#check W4W1.CenterSphereCohomology.centerH1_subsingleton
#print axioms W4W1.CenterSphereCohomology.centerH1_subsingleton
#check W4W1.CenterSphereCohomology.centerH2_subsingleton
#print axioms W4W1.CenterSphereCohomology.centerH2_subsingleton
#check W4W1.CenterSphereCohomology.centerH3_subsingleton
#print axioms W4W1.CenterSphereCohomology.centerH3_subsingleton
#check W4W1.CenterSphereCohomology.centerH4_subsingleton
#print axioms W4W1.CenterSphereCohomology.centerH4_subsingleton
#check W4W1.CenterSphereCohomology.centerH2H3_subsingleton
#print axioms W4W1.CenterSphereCohomology.centerH2H3_subsingleton
#check W4W1.CenterSphereCohomology.centerH1H2H3_subsingleton
#print axioms W4W1.CenterSphereCohomology.centerH1H2H3_subsingleton
#check W4W1.CenterSphereCohomology.centerH1H2H3H4_subsingleton
#print axioms W4W1.CenterSphereCohomology.centerH1H2H3H4_subsingleton

/-! ## `W4W1.CenterUnitVanKampen` -/

#check W4W1.CenterUnitVanKampen.attachmentCover
#print axioms W4W1.CenterUnitVanKampen.attachmentCover
#check W4W1.CenterUnitVanKampen.attachmentLeftGroupEquiv
#print axioms W4W1.CenterUnitVanKampen.attachmentLeftGroupEquiv
#check W4W1.CenterUnitVanKampen.attachmentRightGroupEquiv
#print axioms W4W1.CenterUnitVanKampen.attachmentRightGroupEquiv
#check W4W1.CenterUnitVanKampen.attachmentOverlapGroupEquiv
#print axioms W4W1.CenterUnitVanKampen.attachmentOverlapGroupEquiv
#check W4W1.CenterUnitVanKampen.attachmentLeftGroupEquiv_inclusion
#print axioms W4W1.CenterUnitVanKampen.attachmentLeftGroupEquiv_inclusion
#check W4W1.CenterUnitVanKampen.attachmentRightGroupEquiv_overlap
#print axioms W4W1.CenterUnitVanKampen.attachmentRightGroupEquiv_overlap
#check W4W1.CenterUnitVanKampen.previousStageHom_surjective_of_overlapFillingHom_surjective
#print axioms W4W1.CenterUnitVanKampen.previousStageHom_surjective_of_overlapFillingHom_surjective
#check W4W1.CenterUnitVanKampen.stageRegularInclusion_fundamentalGroup_map_surjective
#print axioms W4W1.CenterUnitVanKampen.stageRegularInclusion_fundamentalGroup_map_surjective
#check W4W1.CenterUnitVanKampen.regularLiftedInclusion_fundamentalGroup_map_surjective
#print axioms W4W1.CenterUnitVanKampen.regularLiftedInclusion_fundamentalGroup_map_surjective
#check W4W1.CenterUnitVanKampen.sourceRegularFamilyInclusion_fundamentalGroup_surjective
#print axioms W4W1.CenterUnitVanKampen.sourceRegularFamilyInclusion_fundamentalGroup_surjective
#check W4W1.CenterUnitVanKampen.sourceRegularHom_surjective
#print axioms W4W1.CenterUnitVanKampen.sourceRegularHom_surjective
#check W4W1.CenterUnitVanKampen.sourceHom_ext
#print axioms W4W1.CenterUnitVanKampen.sourceHom_ext
#check W4W1.CenterUnitVanKampen.sourceHom_eq_one
#print axioms W4W1.CenterUnitVanKampen.sourceHom_eq_one
#check W4W1.CenterUnitVanKampen.sourceFundamentalGroup_eq_one
#print axioms W4W1.CenterUnitVanKampen.sourceFundamentalGroup_eq_one
#check W4W1.CenterUnitVanKampen.sourcePathConnectedSpace
#print axioms W4W1.CenterUnitVanKampen.sourcePathConnectedSpace
#check W4W1.CenterUnitVanKampen.sourceSimplyConnectedSpace
#print axioms W4W1.CenterUnitVanKampen.sourceSimplyConnectedSpace
#check W4W1.CenterUnitVanKampen.w3_to_centerSpace_simplyConnected
#print axioms W4W1.CenterUnitVanKampen.w3_to_centerSpace_simplyConnected

-- CenterPageEntrance: every public source declaration in source order.
#check W4W1.CenterPageEntrance.centerProjection
#print axioms W4W1.CenterPageEntrance.centerProjection
#check W4W1.CenterPageEntrance.integralCoefficients
#print axioms W4W1.CenterPageEntrance.integralCoefficients
#check W4W1.CenterPageEntrance.E₂
#print axioms W4W1.CenterPageEntrance.E₂
#check W4W1.CenterPageEntrance.e₂AddCommGroup
#print axioms W4W1.CenterPageEntrance.e₂AddCommGroup
#check W4W1.CenterPageEntrance.resolutionDifferential
#print axioms W4W1.CenterPageEntrance.resolutionDifferential
#check W4W1.CenterPageEntrance.resolutionDifferential_eq_centerProjection
#print axioms W4W1.CenterPageEntrance.resolutionDifferential_eq_centerProjection

/-! ## `W4W1.CenterR0H2Coordinate` -/

#check W4W1.CenterR0H2Coordinate.Base
#print axioms W4W1.CenterR0H2Coordinate.Base
#check W4W1.CenterR0H2Coordinate.IntegralCoefficients
#print axioms W4W1.CenterR0H2Coordinate.IntegralCoefficients
#check W4W1.CenterR0H2Coordinate.baseCohomologyAddCommGroup
#print axioms W4W1.CenterR0H2Coordinate.baseCohomologyAddCommGroup
#check W4W1.CenterR0H2Coordinate.SphereTwo
#print axioms W4W1.CenterR0H2Coordinate.SphereTwo
#check W4W1.CenterR0H2Coordinate.baseSphereHomeomorph
#print axioms W4W1.CenterR0H2Coordinate.baseSphereHomeomorph
#check W4W1.CenterR0H2Coordinate.baseHomologyTwoEquivInt
#print axioms W4W1.CenterR0H2Coordinate.baseHomologyTwoEquivInt
#check W4W1.CenterR0H2Coordinate.baseHomologyOne_subsingleton
#print axioms W4W1.CenterR0H2Coordinate.baseHomologyOne_subsingleton
#check W4W1.CenterR0H2Coordinate.baseSingularH2EquivInt
#print axioms W4W1.CenterR0H2Coordinate.baseSingularH2EquivInt
#check W4W1.CenterR0H2Coordinate.baseConstantH2EquivInt
#print axioms W4W1.CenterR0H2Coordinate.baseConstantH2EquivInt
#check W4W1.CenterR0H2Coordinate.centerE₂TwoZeroEquivInt
#print axioms W4W1.CenterR0H2Coordinate.centerE₂TwoZeroEquivInt

/-! ## `W4W1.CenterR0HigherVanishing` -/

#check W4W1.CenterR0HigherVanishing.baseHomologyThree_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.baseHomologyThree_subsingleton
#check W4W1.CenterR0HigherVanishing.baseHomologyFour_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.baseHomologyFour_subsingleton
#check W4W1.CenterR0HigherVanishing.baseHomologyFive_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.baseHomologyFive_subsingleton
#check W4W1.CenterR0HigherVanishing.baseSingularH3_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.baseSingularH3_subsingleton
#check W4W1.CenterR0HigherVanishing.baseSingularH4_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.baseSingularH4_subsingleton
#check W4W1.CenterR0HigherVanishing.baseSingularH5_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.baseSingularH5_subsingleton
#check W4W1.CenterR0HigherVanishing.baseConstantH3_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.baseConstantH3_subsingleton
#check W4W1.CenterR0HigherVanishing.baseConstantH4_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.baseConstantH4_subsingleton
#check W4W1.CenterR0HigherVanishing.baseConstantH5_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.baseConstantH5_subsingleton
#check W4W1.CenterR0HigherVanishing.actualE₂ThreeZero_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.actualE₂ThreeZero_subsingleton
#check W4W1.CenterR0HigherVanishing.actualE₂FourZero_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.actualE₂FourZero_subsingleton
#check W4W1.CenterR0HigherVanishing.actualE₂FiveZero_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.actualE₂FiveZero_subsingleton
#check W4W1.CenterR0HigherVanishing.pageTwoThreeZero_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.pageTwoThreeZero_subsingleton
#check W4W1.CenterR0HigherVanishing.pageTwoThreeZero_isZero
#print axioms W4W1.CenterR0HigherVanishing.pageTwoThreeZero_isZero
#check W4W1.CenterR0HigherVanishing.pageTwoFourZero_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.pageTwoFourZero_subsingleton
#check W4W1.CenterR0HigherVanishing.pageTwoFourZero_isZero
#print axioms W4W1.CenterR0HigherVanishing.pageTwoFourZero_isZero
#check W4W1.CenterR0HigherVanishing.pageTwoFiveZero_subsingleton
#print axioms W4W1.CenterR0HigherVanishing.pageTwoFiveZero_subsingleton
#check W4W1.CenterR0HigherVanishing.pageTwoFiveZero_isZero
#print axioms W4W1.CenterR0HigherVanishing.pageTwoFiveZero_isZero

/-! ## `W4W1.CenterR1ResolutionModel` -/

#check W4W1.CenterR1ResolutionModel.R1
#print axioms W4W1.CenterR1ResolutionModel.R1
#check W4W1.CenterR1ResolutionModel.integralResolution
#print axioms W4W1.CenterR1ResolutionModel.integralResolution
#check W4W1.CenterR1ResolutionModel.resolutionPresheaf
#print axioms W4W1.CenterR1ResolutionModel.resolutionPresheaf
#check W4W1.CenterR1ResolutionModel.r1SheafificationIso
#print axioms W4W1.CenterR1ResolutionModel.r1SheafificationIso
#check W4W1.CenterR1ResolutionModel.restriction
#print axioms W4W1.CenterR1ResolutionModel.restriction
#check W4W1.CenterR1ResolutionModel.regularOpen
#print axioms W4W1.CenterR1ResolutionModel.regularOpen
#check W4W1.CenterR1ResolutionModel.regularResolutionCohomology
#print axioms W4W1.CenterR1ResolutionModel.regularResolutionCohomology
#check W4W1.CenterR1ResolutionModel.resolutionPresheafRegularIso
#print axioms W4W1.CenterR1ResolutionModel.resolutionPresheafRegularIso
#check W4W1.CenterR1ResolutionModel.r1StalkResolutionIso
#print axioms W4W1.CenterR1ResolutionModel.r1StalkResolutionIso

/-! ## `W4W1.CenterRegularPreimageZero` -/

/-! ## `W4W1.CenterR1ZeroStalkCriterion` -/

#check W4W1.CenterR1ZeroStalkCriterion.A
#print axioms W4W1.CenterR1ZeroStalkCriterion.A
#check W4W1.CenterR1ZeroStalkCriterion.centerFibre
#print axioms W4W1.CenterR1ZeroStalkCriterion.centerFibre
#check W4W1.CenterR1ZeroStalkCriterion.r1StalkToFibreExtH1
#print axioms W4W1.CenterR1ZeroStalkCriterion.r1StalkToFibreExtH1
#check W4W1.CenterR1ZeroStalkCriterion.r1StalkToFibreExtH1_isIso
#print axioms W4W1.CenterR1ZeroStalkCriterion.r1StalkToFibreExtH1_isIso

/-! ## `W4W1.CenterRegularH1Monodromy` -/

#check W4W1.CenterRegularH1Monodromy.regularInclusionInTwistedSpace
#print axioms W4W1.CenterRegularH1Monodromy.regularInclusionInTwistedSpace
#check W4W1.CenterRegularH1Monodromy.twistedProjection_regularInclusion
#print axioms W4W1.CenterRegularH1Monodromy.twistedProjection_regularInclusion
#check W4W1.CenterRegularH1Monodromy.centerSpace_eq_twistedSpace_of_ne
#print axioms W4W1.CenterRegularH1Monodromy.centerSpace_eq_twistedSpace_of_ne
#check W4W1.CenterRegularH1Monodromy.projection_zero_regularInclusion
#print axioms W4W1.CenterRegularH1Monodromy.projection_zero_regularInclusion
#check W4W1.CenterRegularH1Monodromy.regularHomologyRepresentation
#print axioms W4W1.CenterRegularH1Monodromy.regularHomologyRepresentation
#check W4W1.CenterRegularH1Monodromy.regularCohomologyRepresentation
#print axioms W4W1.CenterRegularH1Monodromy.regularCohomologyRepresentation
#check W4W1.CenterRegularH1Monodromy.homologyGenerator
#print axioms W4W1.CenterRegularH1Monodromy.homologyGenerator
#check W4W1.CenterRegularH1Monodromy.regularHomologyRepresentation_generator
#print axioms W4W1.CenterRegularH1Monodromy.regularHomologyRepresentation_generator
#check W4W1.CenterRegularH1Monodromy.singularH1Generator_first_coordinates
#print axioms W4W1.CenterRegularH1Monodromy.singularH1Generator_first_coordinates
#check W4W1.CenterRegularH1Monodromy.singularH1Generator_second_coordinates
#print axioms W4W1.CenterRegularH1Monodromy.singularH1Generator_second_coordinates
#check W4W1.CenterRegularH1Monodromy.regularCohomologyRepresentation_generator
#print axioms W4W1.CenterRegularH1Monodromy.regularCohomologyRepresentation_generator
#check W4W1.CenterRegularH1Monodromy.cohomologyCoordinates
#print axioms W4W1.CenterRegularH1Monodromy.cohomologyCoordinates
#check W4W1.CenterRegularH1Monodromy.regularCohomologyRepresentation_first_coordinates
#print axioms W4W1.CenterRegularH1Monodromy.regularCohomologyRepresentation_first_coordinates
#check W4W1.CenterRegularH1Monodromy.regularCohomologyRepresentation_second_coordinates
#print axioms W4W1.CenterRegularH1Monodromy.regularCohomologyRepresentation_second_coordinates
#check W4W1.CenterRegularH1Monodromy.gammaVector
#print axioms W4W1.CenterRegularH1Monodromy.gammaVector
#check W4W1.CenterRegularH1Monodromy.commonGeneratorFixed_iff
#print axioms W4W1.CenterRegularH1Monodromy.commonGeneratorFixed_iff
#check W4W1.CenterRegularH1Monodromy.regularCohomologyRepresentation_invariant_iff
#print axioms W4W1.CenterRegularH1Monodromy.regularCohomologyRepresentation_invariant_iff

/-! ## `W4W1.CenterRegularHigherMonodromy` -/

#check W4W1.CenterRegularHigherMonodromy.FibreHomology
#print axioms W4W1.CenterRegularHigherMonodromy.FibreHomology
#check W4W1.CenterRegularHigherMonodromy.regularHomologyRepresentation
#print axioms W4W1.CenterRegularHigherMonodromy.regularHomologyRepresentation
#check W4W1.CenterRegularHigherMonodromy.regularCohomologyRepresentation
#print axioms W4W1.CenterRegularHigherMonodromy.regularCohomologyRepresentation
#check W4W1.CenterRegularHigherMonodromy.regularHomologyRepresentation_generator
#print axioms W4W1.CenterRegularHigherMonodromy.regularHomologyRepresentation_generator
#check W4W1.CenterRegularHigherMonodromy.regularCohomologyRepresentation_generator
#print axioms W4W1.CenterRegularHigherMonodromy.regularCohomologyRepresentation_generator
#check W4W1.CenterRegularHigherMonodromy.dual_symm_fixed_iff
#print axioms W4W1.CenterRegularHigherMonodromy.dual_symm_fixed_iff
#check W4W1.CenterRegularHigherMonodromy.generators_fixed_iff_sourceDifference_annihilated
#print axioms W4W1.CenterRegularHigherMonodromy.generators_fixed_iff_sourceDifference_annihilated
#check W4W1.CenterRegularHigherMonodromy.dual_eq_smul_quotientCoordinate
#print axioms W4W1.CenterRegularHigherMonodromy.dual_eq_smul_quotientCoordinate
#check W4W1.CenterRegularHigherMonodromy.commonCharacterTwo
#print axioms W4W1.CenterRegularHigherMonodromy.commonCharacterTwo
#check W4W1.CenterRegularHigherMonodromy.commonCharacterThree
#print axioms W4W1.CenterRegularHigherMonodromy.commonCharacterThree
#check W4W1.CenterRegularHigherMonodromy.commonCharacterTwo_sourceDifference
#print axioms W4W1.CenterRegularHigherMonodromy.commonCharacterTwo_sourceDifference
#check W4W1.CenterRegularHigherMonodromy.commonCharacterThree_sourceDifference
#print axioms W4W1.CenterRegularHigherMonodromy.commonCharacterThree_sourceDifference
#check W4W1.CenterRegularHigherMonodromy.regularCohomologyTwo_invariant_iff
#print axioms W4W1.CenterRegularHigherMonodromy.regularCohomologyTwo_invariant_iff
#check W4W1.CenterRegularHigherMonodromy.regularCohomologyThree_invariant_iff
#print axioms W4W1.CenterRegularHigherMonodromy.regularCohomologyThree_invariant_iff

/-! ## `W4W1.CenterHigherFiniteCoordinates` -/

#check W4W1.CenterHigherFiniteCoordinates.NearbyH2X
#print axioms W4W1.CenterHigherFiniteCoordinates.NearbyH2X
#check W4W1.CenterHigherFiniteCoordinates.NearbyH3X
#print axioms W4W1.CenterHigherFiniteCoordinates.NearbyH3X
#check W4W1.CenterHigherFiniteCoordinates.finiteSourceCoordinatesTwoX
#print axioms W4W1.CenterHigherFiniteCoordinates.finiteSourceCoordinatesTwoX
#check W4W1.CenterHigherFiniteCoordinates.finiteSourceCoordinatesThreeX
#print axioms W4W1.CenterHigherFiniteCoordinates.finiteSourceCoordinatesThreeX
#check W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_zero_formula
#print axioms W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_zero_formula
#check W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_one_formula
#print axioms W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_one_formula
#check W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_common_formula
#print axioms W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_common_formula
#check W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_second_exact
#print axioms W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_second_exact
#check W4W1.CenterHigherFiniteCoordinates.finiteSourceThree_common_formula
#print axioms W4W1.CenterHigherFiniteCoordinates.finiteSourceThree_common_formula
#check W4W1.CenterHigherFiniteCoordinates.requested_h2_bare_second_formula_is_false
#print axioms W4W1.CenterHigherFiniteCoordinates.requested_h2_bare_second_formula_is_false
#check W4W1.CenterHigherFiniteCoordinates.requested_h3_unsigned_formula_is_false
#print axioms W4W1.CenterHigherFiniteCoordinates.requested_h3_unsigned_formula_is_false

/-! ## `W4W1.CenterHigherFiniteSpecialization` -/

#check W4W1.CenterHigherFiniteSpecialization.Vec2
#print axioms W4W1.CenterHigherFiniteSpecialization.Vec2
#check W4W1.CenterHigherFiniteSpecialization.NearbyH2
#print axioms W4W1.CenterHigherFiniteSpecialization.NearbyH2
#check W4W1.CenterHigherFiniteSpecialization.NearbyH3
#print axioms W4W1.CenterHigherFiniteSpecialization.NearbyH3
#check W4W1.CenterHigherFiniteSpecialization.FiniteFillingH2
#print axioms W4W1.CenterHigherFiniteSpecialization.FiniteFillingH2
#check W4W1.CenterHigherFiniteSpecialization.FiniteFillingH3
#print axioms W4W1.CenterHigherFiniteSpecialization.FiniteFillingH3
#check W4W1.CenterHigherFiniteSpecialization.finiteSpecializationTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteSpecializationTwo
#check W4W1.CenterHigherFiniteSpecialization.finiteSpecializationThree
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteSpecializationThree
#check W4W1.CenterHigherFiniteSpecialization.finiteTargetCoordinatesTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteTargetCoordinatesTwo
#check W4W1.CenterHigherFiniteSpecialization.finiteTargetCoordinatesThree
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteTargetCoordinatesThree
#check W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesTwo
#check W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesThree
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesThree
#check W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesTwo
#check W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesThree
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesThree
#check W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesTwo_surjective
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesTwo_surjective
#check W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesThree_surjective
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesThree_surjective
#check W4W1.CenterHigherFiniteSpecialization.periodCircleHomologyEquiv_centralPeriodTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.periodCircleHomologyEquiv_centralPeriodTwo
#check W4W1.CenterHigherFiniteSpecialization.periodCircleHomologyEquiv_centralPeriodThree
#print axioms W4W1.CenterHigherFiniteSpecialization.periodCircleHomologyEquiv_centralPeriodThree
#check W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesTwo_common_formula
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesTwo_common_formula
#check W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesTwo_second_exact
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesTwo_second_exact
#check W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesThree_second_formula
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesThree_second_formula
#check W4W1.CenterHigherFiniteSpecialization.bareSecondTwo_ne_commonQ
#print axioms W4W1.CenterHigherFiniteSpecialization.bareSecondTwo_ne_commonQ
#check W4W1.CenterHigherFiniteSpecialization.bareSecondThree_ne_unsignedCommon
#print axioms W4W1.CenterHigherFiniteSpecialization.bareSecondThree_ne_unsignedCommon
#check W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesTwo_dualRange
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesTwo_dualRange
#check W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesThree_dualRange
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesThree_dualRange
#check W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesTwo_eq_surfaceCover
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesTwo_eq_surfaceCover
#check W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesThree_eq_surfaceCover
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesThree_eq_surfaceCover
#check W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesTwo_factor
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesTwo_factor
#check W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesThree_factor
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteActualSpecializationCoordinatesThree_factor
#check W4W1.CenterHigherFiniteSpecialization.finiteInvariantCharacterTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteInvariantCharacterTwo
#check W4W1.CenterHigherFiniteSpecialization.finiteInvariantCharacterThree
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteInvariantCharacterThree
#check W4W1.CenterHigherFiniteSpecialization.smul_finiteInvariantCharacterTwo_mem_actual_dualRange_iff
#print axioms W4W1.CenterHigherFiniteSpecialization.smul_finiteInvariantCharacterTwo_mem_actual_dualRange_iff
#check W4W1.CenterHigherFiniteSpecialization.smul_finiteInvariantCharacterThree_mem_actual_dualRange_iff
#print axioms W4W1.CenterHigherFiniteSpecialization.smul_finiteInvariantCharacterThree_mem_actual_dualRange_iff
#check W4W1.CenterHigherFiniteSpecialization.orderThree_two_all_extend
#print axioms W4W1.CenterHigherFiniteSpecialization.orderThree_two_all_extend
#check W4W1.CenterHigherFiniteSpecialization.orderFour_two_extend_iff_even
#print axioms W4W1.CenterHigherFiniteSpecialization.orderFour_two_extend_iff_even
#check W4W1.CenterHigherFiniteSpecialization.orderThree_three_all_extend
#print axioms W4W1.CenterHigherFiniteSpecialization.orderThree_three_all_extend
#check W4W1.CenterHigherFiniteSpecialization.orderFour_three_extend_iff_even
#print axioms W4W1.CenterHigherFiniteSpecialization.orderFour_three_extend_iff_even
#check W4W1.CenterHigherFiniteSpecialization.paperCoordinateAdapterTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCoordinateAdapterTwo
#check W4W1.CenterHigherFiniteSpecialization.paperOrientationUnit
#print axioms W4W1.CenterHigherFiniteSpecialization.paperOrientationUnit
#check W4W1.CenterHigherFiniteSpecialization.paperOrientationUnit_val
#print axioms W4W1.CenterHigherFiniteSpecialization.paperOrientationUnit_val
#check W4W1.CenterHigherFiniteSpecialization.paperCoordinateAdapterThree
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCoordinateAdapterThree
#check W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterTwo
#check W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterThree
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterThree
#check W4W1.CenterHigherFiniteSpecialization.capCommonCharacterTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.capCommonCharacterTwo
#check W4W1.CenterHigherFiniteSpecialization.capCommonCharacterTwo_eq_paper
#print axioms W4W1.CenterHigherFiniteSpecialization.capCommonCharacterTwo_eq_paper
#check W4W1.CenterHigherFiniteSpecialization.paperCoordinateAdapterTwo_carries_q
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCoordinateAdapterTwo_carries_q
#check W4W1.CenterHigherFiniteSpecialization.paperCoordinateAdapterThree_carries_gamma
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCoordinateAdapterThree_carries_gamma
#check W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesTwo_splitCircleClass
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteSourceCoordinatesTwo_splitCircleClass
#check W4W1.CenterHigherFiniteSpecialization.periodCoverCoinvariantH2Map_secondAxis
#print axioms W4W1.CenterHigherFiniteSpecialization.periodCoverCoinvariantH2Map_secondAxis
#check W4W1.CenterHigherFiniteSpecialization.correctedTargetFirstCharacterTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.correctedTargetFirstCharacterTwo
#check W4W1.CenterHigherFiniteSpecialization.correctedTargetFirstCharacterTwo_pullback
#print axioms W4W1.CenterHigherFiniteSpecialization.correctedTargetFirstCharacterTwo_pullback
#check W4W1.CenterHigherFiniteSpecialization.finiteFirstCharacterTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteFirstCharacterTwo
#check W4W1.CenterHigherFiniteSpecialization.finiteFirstCharacterTwo_mem_actual_dualRange
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteFirstCharacterTwo_mem_actual_dualRange
#check W4W1.CenterHigherFiniteSpecialization.capCommonCharacterTwo_eq_first_add_twist_second
#print axioms W4W1.CenterHigherFiniteSpecialization.capCommonCharacterTwo_eq_first_add_twist_second
#check W4W1.CenterHigherFiniteSpecialization.smul_capCommonCharacterTwo_mem_actual_dualRange_iff
#print axioms W4W1.CenterHigherFiniteSpecialization.smul_capCommonCharacterTwo_mem_actual_dualRange_iff
#check W4W1.CenterHigherFiniteSpecialization.smul_paperCommonCharacterTwo_mem_actual_dualRange_iff
#print axioms W4W1.CenterHigherFiniteSpecialization.smul_paperCommonCharacterTwo_mem_actual_dualRange_iff
#check W4W1.CenterHigherFiniteSpecialization.orderThree_paperTwo_all_extend
#print axioms W4W1.CenterHigherFiniteSpecialization.orderThree_paperTwo_all_extend
#check W4W1.CenterHigherFiniteSpecialization.orderFour_paperTwo_extend_iff_even
#print axioms W4W1.CenterHigherFiniteSpecialization.orderFour_paperTwo_extend_iff_even
#check W4W1.CenterHigherFiniteSpecialization.finiteInvariantCharacterThree_eq_orientation_smul_paper
#print axioms W4W1.CenterHigherFiniteSpecialization.finiteInvariantCharacterThree_eq_orientation_smul_paper
#check W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterThree_eq_orientation_smul_finite
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterThree_eq_orientation_smul_finite
#check W4W1.CenterHigherFiniteSpecialization.smul_paperCommonCharacterThree_mem_actual_dualRange_iff
#print axioms W4W1.CenterHigherFiniteSpecialization.smul_paperCommonCharacterThree_mem_actual_dualRange_iff
#check W4W1.CenterHigherFiniteSpecialization.orderThree_paperThree_all_extend
#print axioms W4W1.CenterHigherFiniteSpecialization.orderThree_paperThree_all_extend
#check W4W1.CenterHigherFiniteSpecialization.orderFour_paperThree_extend_iff_even
#print axioms W4W1.CenterHigherFiniteSpecialization.orderFour_paperThree_extend_iff_even
#check W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsTwo
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsTwo
#check W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsTwo_three
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsTwo_three
#check W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsTwo_four
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsTwo_four
#check W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsTwo_three_index
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsTwo_three_index
#check W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsTwo_four_index
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsTwo_four_index
#check W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsThree
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsThree
#check W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsThree_three
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsThree_three
#check W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsThree_four
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsThree_four
#check W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsThree_three_index
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsThree_three_index
#check W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsThree_four_index
#print axioms W4W1.CenterHigherFiniteSpecialization.paperCommonExtensionCoefficientsThree_four_index

/-! ## `W4W1.CenterHigherCohomologySpecialization` -/

#check W4W1.CenterHigherCohomologySpecialization.A
#print axioms W4W1.CenterHigherCohomologySpecialization.A
#check W4W1.CenterHigherCohomologySpecialization.FiniteFilling
#print axioms W4W1.CenterHigherCohomologySpecialization.FiniteFilling
#check W4W1.CenterHigherCohomologySpecialization.NearbyCohomologyTwo
#print axioms W4W1.CenterHigherCohomologySpecialization.NearbyCohomologyTwo
#check W4W1.CenterHigherCohomologySpecialization.NearbyCohomologyThree
#print axioms W4W1.CenterHigherCohomologySpecialization.NearbyCohomologyThree
#check W4W1.CenterHigherCohomologySpecialization.FiniteCohomologyTwo
#print axioms W4W1.CenterHigherCohomologySpecialization.FiniteCohomologyTwo
#check W4W1.CenterHigherCohomologySpecialization.FiniteCohomologyThree
#print axioms W4W1.CenterHigherCohomologySpecialization.FiniteCohomologyThree
#check W4W1.CenterHigherCohomologySpecialization.finitePullbackTwo
#print axioms W4W1.CenterHigherCohomologySpecialization.finitePullbackTwo
#check W4W1.CenterHigherCohomologySpecialization.finitePullbackTwo_eq_actual_pullback
#print axioms W4W1.CenterHigherCohomologySpecialization.finitePullbackTwo_eq_actual_pullback
#check W4W1.CenterHigherCohomologySpecialization.finitePullbackThree
#print axioms W4W1.CenterHigherCohomologySpecialization.finitePullbackThree
#check W4W1.CenterHigherCohomologySpecialization.finitePullbackThree_eq_actual_pullback
#print axioms W4W1.CenterHigherCohomologySpecialization.finitePullbackThree_eq_actual_pullback
#check W4W1.CenterHigherCohomologySpecialization.nearbyEvaluationTwo
#print axioms W4W1.CenterHigherCohomologySpecialization.nearbyEvaluationTwo
#check W4W1.CenterHigherCohomologySpecialization.nearbyEvaluationThree
#print axioms W4W1.CenterHigherCohomologySpecialization.nearbyEvaluationThree
#check W4W1.CenterHigherCohomologySpecialization.finiteEvaluationTwo
#print axioms W4W1.CenterHigherCohomologySpecialization.finiteEvaluationTwo
#check W4W1.CenterHigherCohomologySpecialization.finiteEvaluationThree
#print axioms W4W1.CenterHigherCohomologySpecialization.finiteEvaluationThree
#check W4W1.CenterHigherCohomologySpecialization.finiteTargetCoordinatesOne
#print axioms W4W1.CenterHigherCohomologySpecialization.finiteTargetCoordinatesOne
#check W4W1.CenterHigherCohomologySpecialization.nearbyEvaluationTwo_isIso
#print axioms W4W1.CenterHigherCohomologySpecialization.nearbyEvaluationTwo_isIso
#check W4W1.CenterHigherCohomologySpecialization.nearbyEvaluationThree_isIso
#print axioms W4W1.CenterHigherCohomologySpecialization.nearbyEvaluationThree_isIso
#check W4W1.CenterHigherCohomologySpecialization.finiteEvaluationTwo_isIso
#print axioms W4W1.CenterHigherCohomologySpecialization.finiteEvaluationTwo_isIso
#check W4W1.CenterHigherCohomologySpecialization.finiteEvaluationThree_isIso
#print axioms W4W1.CenterHigherCohomologySpecialization.finiteEvaluationThree_isIso
#check W4W1.CenterHigherCohomologySpecialization.finitePullbackTwo_evaluation
#print axioms W4W1.CenterHigherCohomologySpecialization.finitePullbackTwo_evaluation
#check W4W1.CenterHigherCohomologySpecialization.finitePullbackThree_evaluation
#print axioms W4W1.CenterHigherCohomologySpecialization.finitePullbackThree_evaluation
#check W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackTwo
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackTwo
#check W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackThree
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackThree
#check W4W1.CenterHigherCohomologySpecialization.finiteEvaluationTwoLinear
#print axioms W4W1.CenterHigherCohomologySpecialization.finiteEvaluationTwoLinear
#check W4W1.CenterHigherCohomologySpecialization.finiteEvaluationThreeLinear
#print axioms W4W1.CenterHigherCohomologySpecialization.finiteEvaluationThreeLinear
#check W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackTwo_eq
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackTwo_eq
#check W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackThree_eq
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackThree_eq
#check W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackTwo_range
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackTwo_range
#check W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackThree_range
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedFinitePullbackThree_range
#check W4W1.CenterHigherCohomologySpecialization.smul_paperCommonCharacterTwo_mem_evaluatedFinitePullback_range_iff
#print axioms W4W1.CenterHigherCohomologySpecialization.smul_paperCommonCharacterTwo_mem_evaluatedFinitePullback_range_iff
#check W4W1.CenterHigherCohomologySpecialization.smul_paperCommonCharacterThree_mem_evaluatedFinitePullback_range_iff
#print axioms W4W1.CenterHigherCohomologySpecialization.smul_paperCommonCharacterThree_mem_evaluatedFinitePullback_range_iff
#check W4W1.CenterHigherCohomologySpecialization.orderThree_paperTwo_all_in_evaluatedFinitePullback_range
#print axioms W4W1.CenterHigherCohomologySpecialization.orderThree_paperTwo_all_in_evaluatedFinitePullback_range
#check W4W1.CenterHigherCohomologySpecialization.orderFour_paperTwo_mem_evaluatedFinitePullback_range_iff
#print axioms W4W1.CenterHigherCohomologySpecialization.orderFour_paperTwo_mem_evaluatedFinitePullback_range_iff
#check W4W1.CenterHigherCohomologySpecialization.orderThree_paperThree_all_in_evaluatedFinitePullback_range
#print axioms W4W1.CenterHigherCohomologySpecialization.orderThree_paperThree_all_in_evaluatedFinitePullback_range
#check W4W1.CenterHigherCohomologySpecialization.orderFour_paperThree_mem_evaluatedFinitePullback_range_iff
#print axioms W4W1.CenterHigherCohomologySpecialization.orderFour_paperThree_mem_evaluatedFinitePullback_range_iff
#check W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsTwo
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsTwo
#check W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsThree
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsThree
#check W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsTwo_eq
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsTwo_eq
#check W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsThree_eq
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsThree_eq
#check W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsTwo_three_index
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsTwo_three_index
#check W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsTwo_four_index
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsTwo_four_index
#check W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsThree_three_index
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsThree_three_index
#check W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsThree_four_index
#print axioms W4W1.CenterHigherCohomologySpecialization.evaluatedCommonExtensionCoefficientsThree_four_index

/-! ## `W4W1.CenterHigherCohomologyMonicity` -/

#check W4W1.CenterHigherCohomologyMonicity.finiteActualSpecializationCoordinatesTwo_dualMap_injective
#print axioms W4W1.CenterHigherCohomologyMonicity.finiteActualSpecializationCoordinatesTwo_dualMap_injective
#check W4W1.CenterHigherCohomologyMonicity.finiteActualSpecializationCoordinatesThree_dualMap_injective
#print axioms W4W1.CenterHigherCohomologyMonicity.finiteActualSpecializationCoordinatesThree_dualMap_injective
#check W4W1.CenterHigherCohomologyMonicity.finiteSpecializationTwo_dualMap_injective
#print axioms W4W1.CenterHigherCohomologyMonicity.finiteSpecializationTwo_dualMap_injective
#check W4W1.CenterHigherCohomologyMonicity.finiteSpecializationThree_dualMap_injective
#print axioms W4W1.CenterHigherCohomologyMonicity.finiteSpecializationThree_dualMap_injective
#check W4W1.CenterHigherCohomologyMonicity.finitePullbackTwo_injective
#print axioms W4W1.CenterHigherCohomologyMonicity.finitePullbackTwo_injective
#check W4W1.CenterHigherCohomologyMonicity.finitePullbackThree_injective
#print axioms W4W1.CenterHigherCohomologyMonicity.finitePullbackThree_injective
#check W4W1.CenterHigherCohomologyMonicity.finitePullbackTwo_mono
#print axioms W4W1.CenterHigherCohomologyMonicity.finitePullbackTwo_mono
#check W4W1.CenterHigherCohomologyMonicity.finitePullbackThree_mono
#print axioms W4W1.CenterHigherCohomologyMonicity.finitePullbackThree_mono

/-! ## `W4W1.CenterHigherNearbyUnit` -/

#check W4W1.CenterHigherNearbyUnit.Base
#print axioms W4W1.CenterHigherNearbyUnit.Base
#check W4W1.CenterHigherNearbyUnit.regularOpen
#print axioms W4W1.CenterHigherNearbyUnit.regularOpen
#check W4W1.CenterHigherNearbyUnit.finitePoint
#print axioms W4W1.CenterHigherNearbyUnit.finitePoint
#check W4W1.CenterHigherNearbyUnit.R
#print axioms W4W1.CenterHigherNearbyUnit.R
#check W4W1.CenterHigherNearbyUnit.finitePoint_not_mem_regularOpen
#print axioms W4W1.CenterHigherNearbyUnit.finitePoint_not_mem_regularOpen
#check W4W1.CenterHigherNearbyUnit.finiteNearbySections
#print axioms W4W1.CenterHigherNearbyUnit.finiteNearbySections
#check W4W1.CenterHigherNearbyUnit.finiteNearbyUnit
#print axioms W4W1.CenterHigherNearbyUnit.finiteNearbyUnit
#check W4W1.CenterHigherNearbyUnit.finiteNearbyUnitTwo
#print axioms W4W1.CenterHigherNearbyUnit.finiteNearbyUnitTwo
#check W4W1.CenterHigherNearbyUnit.finiteNearbyUnitThree
#print axioms W4W1.CenterHigherNearbyUnit.finiteNearbyUnitThree
#check W4W1.CenterHigherNearbyUnit.finiteNearbySections_eq_colimit
#print axioms W4W1.CenterHigherNearbyUnit.finiteNearbySections_eq_colimit

/-! ## `W4W1.CenterHigherNearbyComparison` -/

#check W4W1.CenterHigherNearbyComparison.SpecialFibre
#print axioms W4W1.CenterHigherNearbyComparison.SpecialFibre
#check W4W1.CenterHigherNearbyComparison.SpecialFibreExt
#print axioms W4W1.CenterHigherNearbyComparison.SpecialFibreExt
#check W4W1.CenterHigherNearbyComparison.specialStalkToFibreExt
#print axioms W4W1.CenterHigherNearbyComparison.specialStalkToFibreExt
#check W4W1.CenterHigherNearbyComparison.RequiredCofinalFibreEvaluation
#print axioms W4W1.CenterHigherNearbyComparison.RequiredCofinalFibreEvaluation
#check W4W1.CenterHigherNearbyComparison.specialStalkToFibreExt_isIso_of_cofinalEvaluation
#print axioms W4W1.CenterHigherNearbyComparison.specialStalkToFibreExt_isIso_of_cofinalEvaluation
#check W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison
#print axioms W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison
#check W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.mk
#print axioms W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.mk
#check W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.stalkToFibreExt_isIso
#print axioms W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.stalkToFibreExt_isIso
#check W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.fibreExtToFilling
#print axioms W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.fibreExtToFilling
#check W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.rec
#print axioms W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.rec
#check W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.recOn
#print axioms W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.recOn
#check W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.casesOn
#print axioms W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.casesOn
#check W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.ofCofinalEvaluation
#print axioms W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.ofCofinalEvaluation
#check W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.specialStalkToFilling
#print axioms W4W1.CenterHigherNearbyComparison.RequiredSpecialFibreComparison.specialStalkToFilling
#check W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl
#print axioms W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl
#check W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.mk
#print axioms W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.mk
#check W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.RegularModel
#print axioms W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.RegularModel
#check W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.regularComparison
#print axioms W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.regularComparison
#check W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.Invariants
#print axioms W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.Invariants
#check W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.regularNearbyIso
#print axioms W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.regularNearbyIso
#check W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.invariantsToNearby
#print axioms W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.invariantsToNearby
#check W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.invariantsToNearby_mono
#print axioms W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.invariantsToNearby_mono
#check W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.rec
#print axioms W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.rec
#check W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.recOn
#print axioms W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.recOn
#check W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.casesOn
#print axioms W4W1.CenterHigherNearbyComparison.RequiredRegularNearbyControl.casesOn
#check W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison
#print axioms W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison
#check W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.mk
#print axioms W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.mk
#check W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.special
#print axioms W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.special
#check W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.regular
#print axioms W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.regular
#check W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.compatibility
#print axioms W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.compatibility
#check W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.rec
#print axioms W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.rec
#check W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.recOn
#print axioms W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.recOn
#check W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.casesOn
#print axioms W4W1.CenterHigherNearbyComparison.RequiredHigherNearbyComparison.casesOn
#check W4W1.CenterHigherNearbyComparison.RequiredDegreeTwoNearbyComparison
#print axioms W4W1.CenterHigherNearbyComparison.RequiredDegreeTwoNearbyComparison
#check W4W1.CenterHigherNearbyComparison.RequiredDegreeThreeNearbyComparison
#print axioms W4W1.CenterHigherNearbyComparison.RequiredDegreeThreeNearbyComparison
#check W4W1.CenterHigherNearbyComparison.controlledNearbyMap
#print axioms W4W1.CenterHigherNearbyComparison.controlledNearbyMap
#check W4W1.CenterHigherNearbyComparison.controlledNearbyMap_eq_actual_pullback
#print axioms W4W1.CenterHigherNearbyComparison.controlledNearbyMap_eq_actual_pullback
#check W4W1.CenterHigherNearbyComparison.specialStalkToFillingLinear
#print axioms W4W1.CenterHigherNearbyComparison.specialStalkToFillingLinear
#check W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyTwo
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyTwo
#check W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyThree
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyThree
#check W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyTwo_eq
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyTwo_eq
#check W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyThree_eq
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyThree_eq
#check W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyTwo_range
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyTwo_range
#check W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyThree_range
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedFiniteNearbyThree_range
#check W4W1.CenterHigherNearbyComparison.smul_paperCommonCharacterTwo_mem_evaluatedFiniteNearby_range_iff
#print axioms W4W1.CenterHigherNearbyComparison.smul_paperCommonCharacterTwo_mem_evaluatedFiniteNearby_range_iff
#check W4W1.CenterHigherNearbyComparison.smul_paperCommonCharacterThree_mem_evaluatedFiniteNearby_range_iff
#print axioms W4W1.CenterHigherNearbyComparison.smul_paperCommonCharacterThree_mem_evaluatedFiniteNearby_range_iff
#check W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsTwo
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsTwo
#check W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsThree
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsThree
#check W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsTwo_eq
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsTwo_eq
#check W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsThree_eq
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsThree_eq
#check W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsTwo_three_index
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsTwo_three_index
#check W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsTwo_four_index
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsTwo_four_index
#check W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsThree_three_index
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsThree_three_index
#check W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsThree_four_index
#print axioms W4W1.CenterHigherNearbyComparison.evaluatedCommonExtensionCoefficientsThree_four_index

/-! ## `W4W1.CenterFiniteFibreComparison` -/

#check W4W1.CenterFiniteFibreComparison.specialFibreHomeomorph
#print axioms W4W1.CenterFiniteFibreComparison.specialFibreHomeomorph
#check W4W1.CenterFiniteFibreComparison.localSpaceFiniteFillingHomeomorph
#print axioms W4W1.CenterFiniteFibreComparison.localSpaceFiniteFillingHomeomorph
#check W4W1.CenterFiniteFibreComparison.specialFibreFillingHomotopyEquiv
#print axioms W4W1.CenterFiniteFibreComparison.specialFibreFillingHomotopyEquiv
#check W4W1.CenterFiniteFibreComparison.fibreExtToFilling
#print axioms W4W1.CenterFiniteFibreComparison.fibreExtToFilling
#check W4W1.CenterFiniteFibreComparison.requiredSpecialComparisonOfCofinalEvaluation
#print axioms W4W1.CenterFiniteFibreComparison.requiredSpecialComparisonOfCofinalEvaluation

/-! ## `W4W1.CenterFiniteCofinalEvaluation` -/

#check W4W1.CenterFiniteCofinalEvaluation.coordinateOpenPreimageHomeomorph
#print axioms W4W1.CenterFiniteCofinalEvaluation.coordinateOpenPreimageHomeomorph
#check W4W1.CenterFiniteCofinalEvaluation.coordinateEvaluationHomotopyEquiv
#print axioms W4W1.CenterFiniteCofinalEvaluation.coordinateEvaluationHomotopyEquiv
#check W4W1.CenterFiniteCofinalEvaluation.coordinateEvaluationHomotopyEquiv_toFun
#print axioms W4W1.CenterFiniteCofinalEvaluation.coordinateEvaluationHomotopyEquiv_toFun
#check W4W1.CenterFiniteCofinalEvaluation.RequiredCoordinatePullbackIso
#print axioms W4W1.CenterFiniteCofinalEvaluation.RequiredCoordinatePullbackIso
#check W4W1.CenterFiniteCofinalEvaluation.requiredCoordinatePullbackIso
#print axioms W4W1.CenterFiniteCofinalEvaluation.requiredCoordinatePullbackIso
#check W4W1.CenterFiniteCofinalEvaluation.requiredCofinalFibreEvaluation_of_coordinatePullbackIso
#print axioms W4W1.CenterFiniteCofinalEvaluation.requiredCofinalFibreEvaluation_of_coordinatePullbackIso
#check W4W1.CenterFiniteCofinalEvaluation.requiredCofinalFibreEvaluation
#print axioms W4W1.CenterFiniteCofinalEvaluation.requiredCofinalFibreEvaluation
#check W4W1.CenterFiniteCofinalEvaluation.specialStalkToFibreExt_isIso
#print axioms W4W1.CenterFiniteCofinalEvaluation.specialStalkToFibreExt_isIso
#check W4W1.CenterFiniteCofinalEvaluation.requiredSpecialFibreComparison
#print axioms W4W1.CenterFiniteCofinalEvaluation.requiredSpecialFibreComparison

/-! ## `W4W1.CenterRegularH1LocalSystem` -/

#check SpecialPeriods.Triangle.freeGroupCover_totalSpace_pathConnectedSpace
#print axioms SpecialPeriods.Triangle.freeGroupCover_totalSpace_pathConnectedSpace
#check W4W1.CenterRegularH1LocalSystem.regularCoverBaseHomeomorph
#print axioms W4W1.CenterRegularH1LocalSystem.regularCoverBaseHomeomorph
#check W4W1.CenterRegularH1LocalSystem.regularCoverProjection
#print axioms W4W1.CenterRegularH1LocalSystem.regularCoverProjection
#check W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap
#print axioms W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap
#check W4W1.CenterRegularH1LocalSystem.regularCohomologyAction
#print axioms W4W1.CenterRegularH1LocalSystem.regularCohomologyAction
#check W4W1.CenterRegularH1LocalSystem.regularGeometricH1LocalSystem
#print axioms W4W1.CenterRegularH1LocalSystem.regularGeometricH1LocalSystem
#check W4W1.CenterRegularH1LocalSystem.regularGeometricH1InvariantCoefficientsEquivInt
#print axioms W4W1.CenterRegularH1LocalSystem.regularGeometricH1InvariantCoefficientsEquivInt
#check W4W1.CenterRegularH1LocalSystem.regularGeometricH1GlobalSectionsEquivInt
#print axioms W4W1.CenterRegularH1LocalSystem.regularGeometricH1GlobalSectionsEquivInt

/-! ## `W4W1.CenterRegularHigherLocalSystem` -/

#check W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction
#print axioms W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction
#check W4W1.CenterRegularHigherLocalSystem.regularGeometricH2LocalSystem
#print axioms W4W1.CenterRegularHigherLocalSystem.regularGeometricH2LocalSystem
#check W4W1.CenterRegularHigherLocalSystem.regularGeometricH3LocalSystem
#print axioms W4W1.CenterRegularHigherLocalSystem.regularGeometricH3LocalSystem
#check W4W1.CenterRegularHigherLocalSystem.commonCharacterTwoWitness
#print axioms W4W1.CenterRegularHigherLocalSystem.commonCharacterTwoWitness
#check W4W1.CenterRegularHigherLocalSystem.commonCharacterThreeWitness
#print axioms W4W1.CenterRegularHigherLocalSystem.commonCharacterThreeWitness
#check W4W1.CenterRegularHigherLocalSystem.commonCharacterTwo_witness
#print axioms W4W1.CenterRegularHigherLocalSystem.commonCharacterTwo_witness
#check W4W1.CenterRegularHigherLocalSystem.commonCharacterThree_witness
#print axioms W4W1.CenterRegularHigherLocalSystem.commonCharacterThree_witness
#check W4W1.CenterRegularHigherLocalSystem.regularGeometricH2InvariantCoefficientsEquivInt
#print axioms W4W1.CenterRegularHigherLocalSystem.regularGeometricH2InvariantCoefficientsEquivInt
#check W4W1.CenterRegularHigherLocalSystem.regularGeometricH3InvariantCoefficientsEquivInt
#print axioms W4W1.CenterRegularHigherLocalSystem.regularGeometricH3InvariantCoefficientsEquivInt
#check W4W1.CenterRegularHigherLocalSystem.regularGeometricH2GlobalSectionsEquivInt
#print axioms W4W1.CenterRegularHigherLocalSystem.regularGeometricH2GlobalSectionsEquivInt
#check W4W1.CenterRegularHigherLocalSystem.regularGeometricH3GlobalSectionsEquivInt
#print axioms W4W1.CenterRegularHigherLocalSystem.regularGeometricH3GlobalSectionsEquivInt

/-! ## `W4W1.CenterRegularHigherNearbyModels` -/

#check W4W1.CenterRegularHigherNearbyModels.invariantTwoCoordinate
#print axioms W4W1.CenterRegularHigherNearbyModels.invariantTwoCoordinate
#check W4W1.CenterRegularHigherNearbyModels.invariantTwoCoordinate_mono
#print axioms W4W1.CenterRegularHigherNearbyModels.invariantTwoCoordinate_mono
#check W4W1.CenterRegularHigherNearbyModels.invariantTwoToNearby
#print axioms W4W1.CenterRegularHigherNearbyModels.invariantTwoToNearby
#check W4W1.CenterRegularHigherNearbyModels.invariantTwoToNearby_evaluation
#print axioms W4W1.CenterRegularHigherNearbyModels.invariantTwoToNearby_evaluation
#check W4W1.CenterRegularHigherNearbyModels.invariantTwoToNearby_mono
#print axioms W4W1.CenterRegularHigherNearbyModels.invariantTwoToNearby_mono
#check W4W1.CenterRegularHigherNearbyModels.invariantThreeCoordinate
#print axioms W4W1.CenterRegularHigherNearbyModels.invariantThreeCoordinate
#check W4W1.CenterRegularHigherNearbyModels.invariantThreeCoordinate_mono
#print axioms W4W1.CenterRegularHigherNearbyModels.invariantThreeCoordinate_mono
#check W4W1.CenterRegularHigherNearbyModels.invariantThreeToNearby
#print axioms W4W1.CenterRegularHigherNearbyModels.invariantThreeToNearby
#check W4W1.CenterRegularHigherNearbyModels.invariantThreeToNearby_evaluation
#print axioms W4W1.CenterRegularHigherNearbyModels.invariantThreeToNearby_evaluation
#check W4W1.CenterRegularHigherNearbyModels.invariantThreeToNearby_mono
#print axioms W4W1.CenterRegularHigherNearbyModels.invariantThreeToNearby_mono
#check W4W1.CenterRegularHigherNearbyModels.ellipticGenerator
#print axioms W4W1.CenterRegularHigherNearbyModels.ellipticGenerator
#check W4W1.CenterRegularHigherNearbyModels.localInvariantSubmodule
#print axioms W4W1.CenterRegularHigherNearbyModels.localInvariantSubmodule
#check W4W1.CenterRegularHigherNearbyModels.LocalInvariantCoefficients
#print axioms W4W1.CenterRegularHigherNearbyModels.LocalInvariantCoefficients
#check W4W1.CenterRegularHigherNearbyModels.mem_localInvariantSubmodule_iff
#print axioms W4W1.CenterRegularHigherNearbyModels.mem_localInvariantSubmodule_iff
#check W4W1.CenterRegularHigherNearbyModels.localInvariantTwoCoordinate
#print axioms W4W1.CenterRegularHigherNearbyModels.localInvariantTwoCoordinate
#check W4W1.CenterRegularHigherNearbyModels.localInvariantTwoCoordinate_mono
#print axioms W4W1.CenterRegularHigherNearbyModels.localInvariantTwoCoordinate_mono
#check W4W1.CenterRegularHigherNearbyModels.localInvariantTwoToNearby
#print axioms W4W1.CenterRegularHigherNearbyModels.localInvariantTwoToNearby
#check W4W1.CenterRegularHigherNearbyModels.localInvariantTwoToNearby_evaluation
#print axioms W4W1.CenterRegularHigherNearbyModels.localInvariantTwoToNearby_evaluation
#check W4W1.CenterRegularHigherNearbyModels.localInvariantTwoToNearby_mono
#print axioms W4W1.CenterRegularHigherNearbyModels.localInvariantTwoToNearby_mono
#check W4W1.CenterRegularHigherNearbyModels.localInvariantThreeCoordinate
#print axioms W4W1.CenterRegularHigherNearbyModels.localInvariantThreeCoordinate
#check W4W1.CenterRegularHigherNearbyModels.localInvariantThreeCoordinate_mono
#print axioms W4W1.CenterRegularHigherNearbyModels.localInvariantThreeCoordinate_mono
#check W4W1.CenterRegularHigherNearbyModels.localInvariantThreeToNearby
#print axioms W4W1.CenterRegularHigherNearbyModels.localInvariantThreeToNearby
#check W4W1.CenterRegularHigherNearbyModels.localInvariantThreeToNearby_evaluation
#print axioms W4W1.CenterRegularHigherNearbyModels.localInvariantThreeToNearby_evaluation
#check W4W1.CenterRegularHigherNearbyModels.localInvariantThreeToNearby_mono
#print axioms W4W1.CenterRegularHigherNearbyModels.localInvariantThreeToNearby_mono
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.mk
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.mk
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.regularComparison
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.regularComparison
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.regularNearbyIso
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.regularNearbyIso
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.rec
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.rec
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.recOn
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.recOn
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.casesOn
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeTwoSheafLinks.casesOn
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.mk
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.mk
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.regularComparison
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.regularComparison
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.regularNearbyIso
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.regularNearbyIso
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.rec
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.rec
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.recOn
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.recOn
#check W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.casesOn
#print axioms W4W1.CenterRegularHigherNearbyModels.RequiredDegreeThreeSheafLinks.casesOn
#check W4W1.CenterRegularHigherNearbyModels.degreeTwoControl
#print axioms W4W1.CenterRegularHigherNearbyModels.degreeTwoControl
#check W4W1.CenterRegularHigherNearbyModels.degreeThreeControl
#print axioms W4W1.CenterRegularHigherNearbyModels.degreeThreeControl

/-! ## `W4W1.CenterRelativeFrameInvariant` -/

#check W4W1.CenterRelativeFrameInvariant.sourceFreeTriangleHom_localEllipticGenerator
#print axioms W4W1.CenterRelativeFrameInvariant.sourceFreeTriangleHom_localEllipticGenerator
#check W4W1.CenterRelativeFrameInvariant.regularCohomologyRepresentation_pow_fixed
#print axioms W4W1.CenterRelativeFrameInvariant.regularCohomologyRepresentation_pow_fixed
#check W4W1.CenterRelativeFrameInvariant.exists_freeWord_relativeFrame_inv_fixed
#print axioms W4W1.CenterRelativeFrameInvariant.exists_freeWord_relativeFrame_inv_fixed
#check W4W1.CenterRelativeFrameInvariant.exists_freeWord_relativeFrame_inv_fixed_localInvariant
#print axioms W4W1.CenterRelativeFrameInvariant.exists_freeWord_relativeFrame_inv_fixed_localInvariant

/-! ## `W4W1.CenterHigherNearbyRemainder` -/

#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.mk
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.mk
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.sheaf
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.sheaf
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.compatibility
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.compatibility
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.rec
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.rec
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.recOn
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.recOn
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.casesOn
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks.casesOn
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.mk
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.mk
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.sheaf
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.sheaf
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.compatibility
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.compatibility
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.rec
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.rec
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.recOn
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.recOn
#check W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.casesOn
#print axioms W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks.casesOn
#check W4W1.CenterHigherNearbyRemainder.degreeTwoComparison
#print axioms W4W1.CenterHigherNearbyRemainder.degreeTwoComparison
#check W4W1.CenterHigherNearbyRemainder.degreeThreeComparison
#print axioms W4W1.CenterHigherNearbyRemainder.degreeThreeComparison

/-! ## `W4W1.CenterHigherNearbyCompatibility` -/

#check W4W1.CenterHigherNearbyCompatibility.regularNearbyMap
#print axioms W4W1.CenterHigherNearbyCompatibility.regularNearbyMap
#check W4W1.CenterHigherNearbyCompatibility.pushedRegularComparisonHom
#print axioms W4W1.CenterHigherNearbyCompatibility.pushedRegularComparisonHom
#check W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation
#check W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.mk
#print axioms W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.mk
#check W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.evaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.evaluation
#check W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.iso_hom
#print axioms W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.iso_hom
#check W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.rec
#print axioms W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.rec
#check W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.recOn
#print axioms W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.recOn
#check W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.casesOn
#print axioms W4W1.CenterHigherNearbyCompatibility.CharacterizedRegularNearbyEvaluation.casesOn
#check W4W1.CenterHigherNearbyCompatibility.coordinateSpecialEvaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.coordinateSpecialEvaluation
#check W4W1.CenterHigherNearbyCompatibility.coordinateOpenExtToNative
#print axioms W4W1.CenterHigherNearbyCompatibility.coordinateOpenExtToNative
#check W4W1.CenterHigherNearbyCompatibility.coordinateIntrinsicOpenClass
#print axioms W4W1.CenterHigherNearbyCompatibility.coordinateIntrinsicOpenClass
#check W4W1.CenterHigherNearbyCompatibility.coordinateNativeToNearby
#print axioms W4W1.CenterHigherNearbyCompatibility.coordinateNativeToNearby
#check W4W1.CenterHigherNearbyCompatibility.coordinateSpecialToNearby
#print axioms W4W1.CenterHigherNearbyCompatibility.coordinateSpecialToNearby
#check W4W1.CenterHigherNearbyCompatibility.coordinateSpecialToNearby_apply_eq_native
#print axioms W4W1.CenterHigherNearbyCompatibility.coordinateSpecialToNearby_apply_eq_native
#check W4W1.CenterHigherNearbyCompatibility.canonicalNeighborhoodGerm_comp_specialPullback
#print axioms W4W1.CenterHigherNearbyCompatibility.canonicalNeighborhoodGerm_comp_specialPullback
#check W4W1.CenterHigherNearbyCompatibility.RequiredCoordinateCompatibility
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredCoordinateCompatibility
#check W4W1.CenterHigherNearbyCompatibility.RequiredNativeCoordinateCompatibility
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredNativeCoordinateCompatibility
#check W4W1.CenterHigherNearbyCompatibility.evaluatedRegularNearbyMap
#print axioms W4W1.CenterHigherNearbyCompatibility.evaluatedRegularNearbyMap
#check W4W1.CenterHigherNearbyCompatibility.coordinateHigherDirectImageSection
#print axioms W4W1.CenterHigherNearbyCompatibility.coordinateHigherDirectImageSection
#check W4W1.CenterHigherNearbyCompatibility.evaluatedCoordinateSectionToNearby
#print axioms W4W1.CenterHigherNearbyCompatibility.evaluatedCoordinateSectionToNearby
#check W4W1.CenterHigherNearbyCompatibility.regularNearbyMap_eq_evaluated
#print axioms W4W1.CenterHigherNearbyCompatibility.regularNearbyMap_eq_evaluated
#check W4W1.CenterHigherNearbyCompatibility.canonicalNeighborhoodGerm_comp_evaluatedRegularNearbyMap
#print axioms W4W1.CenterHigherNearbyCompatibility.canonicalNeighborhoodGerm_comp_evaluatedRegularNearbyMap
#check W4W1.CenterHigherNearbyCompatibility.RequiredEvaluatedNativeCoordinateCompatibility
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredEvaluatedNativeCoordinateCompatibility
#check W4W1.CenterHigherNearbyCompatibility.RequiredSectionNativeCoordinateCompatibility
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredSectionNativeCoordinateCompatibility
#check W4W1.CenterHigherNearbyCompatibility.evaluatedNativeCoordinateCompatibility_of_section
#print axioms W4W1.CenterHigherNearbyCompatibility.evaluatedNativeCoordinateCompatibility_of_section
#check W4W1.CenterHigherNearbyCompatibility.nativeCoordinateCompatibility_of_evaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.nativeCoordinateCompatibility_of_evaluation
#check W4W1.CenterHigherNearbyCompatibility.coordinateCompatibility_of_native
#print axioms W4W1.CenterHigherNearbyCompatibility.coordinateCompatibility_of_native
#check W4W1.CenterHigherNearbyCompatibility.compatibility_of_coordinate
#print axioms W4W1.CenterHigherNearbyCompatibility.compatibility_of_coordinate
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.mk
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.mk
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.sheaf
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.sheaf
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.coordinate
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.coordinate
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.rec
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.rec
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.recOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.recOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.casesOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoCoordinateLinks.casesOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.mk
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.mk
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.sheaf
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.sheaf
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.coordinate
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.coordinate
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.rec
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.rec
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.recOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.recOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.casesOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeCoordinateLinks.casesOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.mk
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.mk
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.sheaf
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.sheaf
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.coordinate
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.coordinate
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.rec
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.rec
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.recOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.recOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.casesOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoNativeCoordinateLinks.casesOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.mk
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.mk
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.sheaf
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.sheaf
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.coordinate
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.coordinate
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.rec
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.rec
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.recOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.recOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.casesOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeNativeCoordinateLinks.casesOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.mk
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.mk
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.sheaf
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.sheaf
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.evaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.evaluation
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.coordinate
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.coordinate
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.rec
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.rec
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.recOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.recOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.casesOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoEvaluatedNativeLinks.casesOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.mk
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.mk
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.sheaf
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.sheaf
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.evaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.evaluation
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.coordinate
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.coordinate
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.rec
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.rec
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.recOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.recOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.casesOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeEvaluatedNativeLinks.casesOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.mk
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.mk
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.sheaf
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.sheaf
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.evaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.evaluation
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.coordinate
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.coordinate
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.rec
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.rec
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.recOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.recOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.casesOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeTwoSectionEvaluatedLinks.casesOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.mk
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.mk
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.sheaf
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.sheaf
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.evaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.evaluation
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.coordinate
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.coordinate
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.rec
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.rec
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.recOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.recOn
#check W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.casesOn
#print axioms W4W1.CenterHigherNearbyCompatibility.RequiredDegreeThreeSectionEvaluatedLinks.casesOn
#check W4W1.CenterHigherNearbyCompatibility.degreeTwoFinalLinks
#print axioms W4W1.CenterHigherNearbyCompatibility.degreeTwoFinalLinks
#check W4W1.CenterHigherNearbyCompatibility.degreeThreeFinalLinks
#print axioms W4W1.CenterHigherNearbyCompatibility.degreeThreeFinalLinks
#check W4W1.CenterHigherNearbyCompatibility.degreeTwoFinalLinksOfNative
#print axioms W4W1.CenterHigherNearbyCompatibility.degreeTwoFinalLinksOfNative
#check W4W1.CenterHigherNearbyCompatibility.degreeThreeFinalLinksOfNative
#print axioms W4W1.CenterHigherNearbyCompatibility.degreeThreeFinalLinksOfNative
#check W4W1.CenterHigherNearbyCompatibility.degreeTwoFinalLinksOfEvaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.degreeTwoFinalLinksOfEvaluation
#check W4W1.CenterHigherNearbyCompatibility.degreeThreeFinalLinksOfEvaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.degreeThreeFinalLinksOfEvaluation
#check W4W1.CenterHigherNearbyCompatibility.degreeTwoFinalLinksOfSectionEvaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.degreeTwoFinalLinksOfSectionEvaluation
#check W4W1.CenterHigherNearbyCompatibility.degreeThreeFinalLinksOfSectionEvaluation
#print axioms W4W1.CenterHigherNearbyCompatibility.degreeThreeFinalLinksOfSectionEvaluation

/-! ## `W4W1.CenterHigherNearbyCompatibilityZero` -/

#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.mk
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.mk
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.evaluation
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.evaluation
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.evaluation_stalkMap_isIso
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.evaluation_stalkMap_isIso
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.coordinate
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.coordinate
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.rec
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.rec
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.recOn
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.recOn
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.casesOn
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeTwoPunctureOutput.casesOn
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.mk
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.mk
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.evaluation
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.evaluation
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.evaluation_stalkMap_isIso
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.evaluation_stalkMap_isIso
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.coordinate
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.coordinate
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.rec
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.rec
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.recOn
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.recOn
#check W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.casesOn
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.RequiredDegreeThreePunctureOutput.casesOn
#check W4W1.CenterHigherNearbyCompatibilityZero.degreeTwoFinalLinks
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.degreeTwoFinalLinks
#check W4W1.CenterHigherNearbyCompatibilityZero.degreeThreeFinalLinks
#print axioms W4W1.CenterHigherNearbyCompatibilityZero.degreeThreeFinalLinks

/-! ## `W4W1.CenterPuncturedRadiusSections` -/

#check W4W1.CenterPuncturedRadiusSections.regularCoordinateDisc
#print axioms W4W1.CenterPuncturedRadiusSections.regularCoordinateDisc
#check W4W1.CenterPuncturedRadiusSections.regularCoordinateDiscSwap
#print axioms W4W1.CenterPuncturedRadiusSections.regularCoordinateDiscSwap
#check W4W1.CenterPuncturedRadiusSections.coordinateDiscRegularHomeomorphPuncturedBall
#print axioms W4W1.CenterPuncturedRadiusSections.coordinateDiscRegularHomeomorphPuncturedBall
#check W4W1.CenterPuncturedRadiusSections.regularCoordinateDiscHomeomorphPuncturedBall
#print axioms W4W1.CenterPuncturedRadiusSections.regularCoordinateDiscHomeomorphPuncturedBall
#check W4W1.CenterPuncturedRadiusSections.puncturedCoordinateBallSwap
#print axioms W4W1.CenterPuncturedRadiusSections.puncturedCoordinateBallSwap
#check W4W1.CenterPuncturedRadiusSections.puncturedCoordinateBall_pathConnectedSpace
#print axioms W4W1.CenterPuncturedRadiusSections.puncturedCoordinateBall_pathConnectedSpace
#check W4W1.CenterPuncturedRadiusSections.regularCoordinateDisc_pathConnectedSpace
#print axioms W4W1.CenterPuncturedRadiusSections.regularCoordinateDisc_pathConnectedSpace
#check W4W1.CenterPuncturedRadiusSections.regularCoordinateDisc_mono
#print axioms W4W1.CenterPuncturedRadiusSections.regularCoordinateDisc_mono
#check W4W1.CenterPuncturedRadiusSections.coverProjection
#print axioms W4W1.CenterPuncturedRadiusSections.coverProjection
#check W4W1.CenterPuncturedRadiusSections.coverProjection_isQuotientCoveringMap
#print axioms W4W1.CenterPuncturedRadiusSections.coverProjection_isQuotientCoveringMap
#check W4W1.CenterPuncturedRadiusSections.RadiusLiftedOpen
#print axioms W4W1.CenterPuncturedRadiusSections.RadiusLiftedOpen
#check W4W1.CenterPuncturedRadiusSections.RadiusComponentStabilizer
#print axioms W4W1.CenterPuncturedRadiusSections.RadiusComponentStabilizer
#check W4W1.CenterPuncturedRadiusSections.radiusLiftedOpen_locallyPathConnectedSpace
#print axioms W4W1.CenterPuncturedRadiusSections.radiusLiftedOpen_locallyPathConnectedSpace
#check W4W1.CenterPuncturedRadiusSections.radiusComponentStabilizer_iff_localDeckMonodromy_range
#print axioms W4W1.CenterPuncturedRadiusSections.radiusComponentStabilizer_iff_localDeckMonodromy_range
#check W4W1.CenterPuncturedRadiusSections.radiusCyclicComponentData
#print axioms W4W1.CenterPuncturedRadiusSections.radiusCyclicComponentData
#check W4W1.CenterPuncturedRadiusSections.localInvariantAddSubgroup
#print axioms W4W1.CenterPuncturedRadiusSections.localInvariantAddSubgroup
#check W4W1.CenterPuncturedRadiusSections.mem_localInvariantAddSubgroup_iff
#print axioms W4W1.CenterPuncturedRadiusSections.mem_localInvariantAddSubgroup_iff
#check W4W1.CenterPuncturedRadiusSections.radiusSectionEvaluation
#print axioms W4W1.CenterPuncturedRadiusSections.radiusSectionEvaluation
#check W4W1.CenterPuncturedRadiusSections.radiusSectionEvaluation_bijective
#print axioms W4W1.CenterPuncturedRadiusSections.radiusSectionEvaluation_bijective
#check W4W1.CenterPuncturedRadiusSections.radiusSectionEvaluation_restrict
#print axioms W4W1.CenterPuncturedRadiusSections.radiusSectionEvaluation_restrict
#check W4W1.CenterPuncturedRadiusSections.radiusH2PushforwardEvaluation
#print axioms W4W1.CenterPuncturedRadiusSections.radiusH2PushforwardEvaluation
#check W4W1.CenterPuncturedRadiusSections.radiusH2PushforwardEvaluation_bijective
#print axioms W4W1.CenterPuncturedRadiusSections.radiusH2PushforwardEvaluation_bijective
#check W4W1.CenterPuncturedRadiusSections.radiusH3PushforwardEvaluation
#print axioms W4W1.CenterPuncturedRadiusSections.radiusH3PushforwardEvaluation
#check W4W1.CenterPuncturedRadiusSections.radiusH3PushforwardEvaluation_bijective
#print axioms W4W1.CenterPuncturedRadiusSections.radiusH3PushforwardEvaluation_bijective

/-! ## `W4W1.CenterNormalizedPunctureMonodromy` -/

#check W4W1.CenterPuncturedRadiusSections.LoopSquare.homotopic_tailSymm_whisker
#print axioms W4W1.CenterPuncturedRadiusSections.LoopSquare.homotopic_tailSymm_whisker
#check W4W1.CenterPuncturedRadiusSections.attachingLoop
#print axioms W4W1.CenterPuncturedRadiusSections.attachingLoop
#check W4W1.CenterPuncturedRadiusSections.attachingSquare
#print axioms W4W1.CenterPuncturedRadiusSections.attachingSquare
#check W4W1.CenterPuncturedRadiusSections.normalizedAttachingTail
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedAttachingTail
#check W4W1.CenterPuncturedRadiusSections.normalizedAttachingTail_source_project
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedAttachingTail_source_project
#check W4W1.CenterPuncturedRadiusSections.coverProjection_freeCoverLiftSourceBasepoint
#print axioms W4W1.CenterPuncturedRadiusSections.coverProjection_freeCoverLiftSourceBasepoint
#check W4W1.CenterPuncturedRadiusSections.normalizedAttachingCoverPoint
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedAttachingCoverPoint
#check W4W1.CenterPuncturedRadiusSections.normalizedAttachingCoverPoint_project
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedAttachingCoverPoint_project
#check W4W1.CenterPuncturedRadiusSections.compatiblePlanarMeridian_freeWord
#print axioms W4W1.CenterPuncturedRadiusSections.compatiblePlanarMeridian_freeWord
#check W4W1.CenterPuncturedRadiusSections.freeCover_monodromy_compatibleMeridian
#print axioms W4W1.CenterPuncturedRadiusSections.freeCover_monodromy_compatibleMeridian
#check W4W1.CenterPuncturedRadiusSections.compatibleRegularPatchMeridian
#print axioms W4W1.CenterPuncturedRadiusSections.compatibleRegularPatchMeridian
#check W4W1.CenterPuncturedRadiusSections.freeCompatibleMeridianLift
#print axioms W4W1.CenterPuncturedRadiusSections.freeCompatibleMeridianLift
#check W4W1.CenterPuncturedRadiusSections.freeCompatibleMeridianLift_lifts_regular
#print axioms W4W1.CenterPuncturedRadiusSections.freeCompatibleMeridianLift_lifts_regular
#check W4W1.CenterPuncturedRadiusSections.compatibleRegularPatchMeridian_source_project
#print axioms W4W1.CenterPuncturedRadiusSections.compatibleRegularPatchMeridian_source_project
#check W4W1.CenterPuncturedRadiusSections.regularCover_monodromy_compatibleMeridian
#print axioms W4W1.CenterPuncturedRadiusSections.regularCover_monodromy_compatibleMeridian
#check W4W1.CenterPuncturedRadiusSections.regularCover_deckMonodromy_compatibleMeridian
#print axioms W4W1.CenterPuncturedRadiusSections.regularCover_deckMonodromy_compatibleMeridian
#check W4W1.CenterPuncturedRadiusSections.attachingRegularPatchLoop
#print axioms W4W1.CenterPuncturedRadiusSections.attachingRegularPatchLoop
#check W4W1.CenterPuncturedRadiusSections.normalized_whiskered_attachingPatchLoop_homotopic
#print axioms W4W1.CenterPuncturedRadiusSections.normalized_whiskered_attachingPatchLoop_homotopic
#check W4W1.CenterPuncturedRadiusSections.normalizedAttachingCoverPoint_eq_monodromy
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedAttachingCoverPoint_eq_monodromy
#check W4W1.CenterPuncturedRadiusSections.normalizedAttachingCoverFiber
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedAttachingCoverFiber
#check W4W1.CenterPuncturedRadiusSections.normalizedAttachingCoverFiber_val
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedAttachingCoverFiber_val
#check W4W1.CenterPuncturedRadiusSections.normalizedAttaching_deckMonodromy_attachingLoop
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedAttaching_deckMonodromy_attachingLoop
#check W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter
#print axioms W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter
#check W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter_im_pos
#print axioms W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter_im_pos
#check W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter_bound
#print axioms W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter_bound
#check W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter_bound_radius
#print axioms W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter_bound_radius
#check W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter_bound_meridian
#print axioms W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter_bound_meridian
#check W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter_bound_filling
#print axioms W4W1.CenterPuncturedRadiusSections.radiusAttachingParameter_bound_filling
#check W4W1.CenterPuncturedRadiusSections.attachingRegularPatchLoop_mem_regularCoordinateDisc
#print axioms W4W1.CenterPuncturedRadiusSections.attachingRegularPatchLoop_mem_regularCoordinateDisc
#check W4W1.CenterPuncturedRadiusSections.radiusParameter
#print axioms W4W1.CenterPuncturedRadiusSections.radiusParameter
#check W4W1.CenterPuncturedRadiusSections.radiusParameterImPos
#print axioms W4W1.CenterPuncturedRadiusSections.radiusParameterImPos
#check W4W1.CenterPuncturedRadiusSections.radiusParameterFillingBound
#print axioms W4W1.CenterPuncturedRadiusSections.radiusParameterFillingBound
#check W4W1.CenterPuncturedRadiusSections.radiusParameterMeridianBound
#print axioms W4W1.CenterPuncturedRadiusSections.radiusParameterMeridianBound
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusBase
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusBase
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusBase_project
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusBase_project
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusAttachingLoop
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusAttachingLoop
#check W4W1.CenterPuncturedRadiusSections.normalizedAttaching_monodromy_attachingLoop
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedAttaching_monodromy_attachingLoop
#check W4W1.CenterPuncturedRadiusSections.normalizedRadius_localDeckMonodromy_attachingLoop
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadius_localDeckMonodromy_attachingLoop
#check W4W1.CenterPuncturedRadiusSections.coordinatePuncturedBallHomeomorph
#print axioms W4W1.CenterPuncturedRadiusSections.coordinatePuncturedBallHomeomorph
#check W4W1.CenterPuncturedRadiusSections.regularCoordinateDisc_exists_cyclic_range
#print axioms W4W1.CenterPuncturedRadiusSections.regularCoordinateDisc_exists_cyclic_range
#check W4W1.CenterPuncturedRadiusSections.normalizedRadius_localDeckMonodromy_range
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadius_localDeckMonodromy_range
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusComponentStabilizer
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusComponentStabilizer
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusTrianglePoint
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusTrianglePoint
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativePoint
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativePoint
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusTrianglePoint_project
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusTrianglePoint_project
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeLiftPath
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeLiftPath
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeFiber
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeFiber
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangleFiber
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangleFiber
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeFrame
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeFrame
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeFrame_smul
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeFrame_smul
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusFreeCoverLiftPath
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusFreeCoverLiftPath
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangleLiftMap
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangleLiftMap
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangleLiftMap_zero
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangleLiftMap_zero
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangleLiftMap_one
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangleLiftMap_one
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangleLiftMap_projection
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangleLiftMap_projection
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusNative_monodromy
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusNative_monodromy
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangle_monodromy
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusTriangle_monodromy
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeFrame_commute
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeFrame_commute
#check W4W1.CenterPuncturedRadiusSections.exists_freeCoverLift_normalizedRadiusBase_eq_smul_native_commute
#print axioms W4W1.CenterPuncturedRadiusSections.exists_freeCoverLift_normalizedRadiusBase_eq_smul_native_commute

/-! ## `W4W1.CenterNativeTailInvariant` -/

/-! ## `W4W1.CenterHigherNearbyRegularRadiusBridge` -/

#check W4W1.CenterHigherNearbyRegularRadiusBridge.restrictedCoordinateSection
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.restrictedCoordinateSection
#check W4W1.CenterHigherNearbyRegularRadiusBridge.comparedCoordinateSection
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.comparedCoordinateSection
#check W4W1.CenterHigherNearbyRegularRadiusBridge.radiusSectionEvaluation_comparedCoordinateSection_val
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.radiusSectionEvaluation_comparedCoordinateSection_val
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.mk
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.mk
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.evaluation
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.evaluation
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.evaluation_stalkMap_isIso
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.evaluation_stalkMap_isIso
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.base
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.base
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.stabilizer
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.stabilizer
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.evaluation_app
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.evaluation_app
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.native
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.native
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.rec
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.rec
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.recOn
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.recOn
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.casesOn
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeTwoRadiusOutput.casesOn
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.mk
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.mk
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.evaluation
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.evaluation
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.evaluation_stalkMap_isIso
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.evaluation_stalkMap_isIso
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.base
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.base
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.stabilizer
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.stabilizer
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.evaluation_app
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.evaluation_app
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.native
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.native
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.rec
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.rec
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.recOn
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.recOn
#check W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.casesOn
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.RequiredDegreeThreeRadiusOutput.casesOn
#check W4W1.CenterHigherNearbyRegularRadiusBridge.degreeTwoPunctureOutput
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.degreeTwoPunctureOutput
#check W4W1.CenterHigherNearbyRegularRadiusBridge.degreeThreePunctureOutput
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.degreeThreePunctureOutput
#check W4W1.CenterHigherNearbyRegularRadiusBridge.degreeTwoFinalLinks
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.degreeTwoFinalLinks
#check W4W1.CenterHigherNearbyRegularRadiusBridge.degreeThreeFinalLinks
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.degreeThreeFinalLinks

/-! ## `W4W1.CenterNormalizedRadiusEvaluationCore` -/

#check W4W1.CenterPuncturedRadiusSections.localBase_mem_regularCoordinateDisc
#print axioms W4W1.CenterPuncturedRadiusSections.localBase_mem_regularCoordinateDisc
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusRootStar
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusRootStar
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusRootStar_norm_pow_lt
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusRootStar_norm_pow_lt
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusRootPowerDisc
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusRootPowerDisc
#check W4W1.CenterPuncturedRadiusSections.radius_lt_one
#print axioms W4W1.CenterPuncturedRadiusSections.radius_lt_one
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusRootPath
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusRootPath
#check W4W1.CenterPuncturedRadiusSections.powerDiscPuncturedToBaseStar
#print axioms W4W1.CenterPuncturedRadiusSections.powerDiscPuncturedToBaseStar
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeConnectingPath
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusNativeConnectingPath
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusRegularConnectingPath
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusRegularConnectingPath
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusAmbientConnectingPath
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusAmbientConnectingPath
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusFreeConnectingLift
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusFreeConnectingLift
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusFreeConnectingLift_project
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusFreeConnectingLift_project
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusFreeConnectingEndpoint
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusFreeConnectingEndpoint
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusLiftedConnectingPath
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusLiftedConnectingPath
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusFramedNativeConnectingMap
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusFramedNativeConnectingMap
#check W4W1.CenterPuncturedRadiusSections.freeCoverLift_normalizedRadiusFreeConnectingLift
#print axioms W4W1.CenterPuncturedRadiusSections.freeCoverLift_normalizedRadiusFreeConnectingLift
#check W4W1.CenterPuncturedRadiusSections.freeCoverLift_normalizedRadiusFreeConnectingEndpoint
#print axioms W4W1.CenterPuncturedRadiusSections.freeCoverLift_normalizedRadiusFreeConnectingEndpoint
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusFreeConnectingEndpoint_project
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusFreeConnectingEndpoint_project
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusEndpointDeck
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusEndpointDeck
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusEndpointDeck_smul
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusEndpointDeck_smul
#check W4W1.CenterPuncturedRadiusSections.sourceFreeTriangleHom_normalizedRadiusEndpointDeck
#print axioms W4W1.CenterPuncturedRadiusSections.sourceFreeTriangleHom_normalizedRadiusEndpointDeck
#check W4W1.CenterPuncturedRadiusSections.sourceFreeTriangleHom_normalizedRadiusEndpointDeck_commute
#print axioms W4W1.CenterPuncturedRadiusSections.sourceFreeTriangleHom_normalizedRadiusEndpointDeck_commute
#check W4W1.CenterPuncturedRadiusSections.regularHomologyRepresentation_eq_of_sourceFreeTriangleHom_eq
#print axioms W4W1.CenterPuncturedRadiusSections.regularHomologyRepresentation_eq_of_sourceFreeTriangleHom_eq
#check W4W1.CenterPuncturedRadiusSections.regularCohomologyRepresentation_eq_of_sourceFreeTriangleHom_eq
#print axioms W4W1.CenterPuncturedRadiusSections.regularCohomologyRepresentation_eq_of_sourceFreeTriangleHom_eq
#check W4W1.CenterPuncturedRadiusSections.regularCohomologyRepresentation_fixed_of_source_commute
#print axioms W4W1.CenterPuncturedRadiusSections.regularCohomologyRepresentation_fixed_of_source_commute
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusEndpointDeck_fixed
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusEndpointDeck_fixed
#check W4W1.CenterPuncturedRadiusSections.normalizedRadiusSectionEvaluation_restrict
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedRadiusSectionEvaluation_restrict
#check W4W1.CenterPuncturedRadiusSections.regularGeometricDegreeLocalSystem
#print axioms W4W1.CenterPuncturedRadiusSections.regularGeometricDegreeLocalSystem
#check W4W1.CenterPuncturedRadiusSections.regularNearbyDegreePresheaf
#print axioms W4W1.CenterPuncturedRadiusSections.regularNearbyDegreePresheaf
#check W4W1.CenterPuncturedRadiusSections.chosenNeighborhoodRadius
#print axioms W4W1.CenterPuncturedRadiusSections.chosenNeighborhoodRadius
#check W4W1.CenterPuncturedRadiusSections.chosenNeighborhoodRadius_pos
#print axioms W4W1.CenterPuncturedRadiusSections.chosenNeighborhoodRadius_pos
#check W4W1.CenterPuncturedRadiusSections.chosenNeighborhoodRadius_small
#print axioms W4W1.CenterPuncturedRadiusSections.chosenNeighborhoodRadius_small
#check W4W1.CenterPuncturedRadiusSections.chosenNeighborhoodDisc_subset
#print axioms W4W1.CenterPuncturedRadiusSections.chosenNeighborhoodDisc_subset
#check W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluationApp
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluationApp
#check W4W1.CenterPuncturedRadiusSections.commonNeighborhoodRadius
#print axioms W4W1.CenterPuncturedRadiusSections.commonNeighborhoodRadius
#check W4W1.CenterPuncturedRadiusSections.commonNeighborhoodRadius_pos
#print axioms W4W1.CenterPuncturedRadiusSections.commonNeighborhoodRadius_pos
#check W4W1.CenterPuncturedRadiusSections.commonNeighborhoodRadius_le_left
#print axioms W4W1.CenterPuncturedRadiusSections.commonNeighborhoodRadius_le_left
#check W4W1.CenterPuncturedRadiusSections.commonNeighborhoodRadius_le_right
#print axioms W4W1.CenterPuncturedRadiusSections.commonNeighborhoodRadius_le_right
#check W4W1.CenterPuncturedRadiusSections.commonNeighborhoodRadius_small
#print axioms W4W1.CenterPuncturedRadiusSections.commonNeighborhoodRadius_small
#check W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluationApp_naturality
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluationApp_naturality
#check W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluation
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluation
#check W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluationApp_eq_radius_of_subset
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluationApp_eq_radius_of_subset
#check W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluation_app_coordinateDisc
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluation_app_coordinateDisc
#check W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluation_stalkMap_isIso
#print axioms W4W1.CenterPuncturedRadiusSections.normalizedNeighborhoodEvaluation_stalkMap_isIso
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.mk
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.mk
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.evaluation
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.evaluation
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.evaluation_stalkMap_isIso
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.evaluation_stalkMap_isIso
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.base
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.base
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.stabilizer
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.stabilizer
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.evaluation_app
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.evaluation_app
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.rec
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.rec
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.recOn
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.recOn
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.casesOn
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusEvaluationCore.casesOn
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusNative
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeTwoRadiusNative
#check W4W1.CenterHigherNearbyRegularRadiusBridge.degreeTwoRadiusOutputOfCore
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.degreeTwoRadiusOutputOfCore
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.mk
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.mk
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.evaluation
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.evaluation
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.evaluation_stalkMap_isIso
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.evaluation_stalkMap_isIso
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.base
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.base
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.stabilizer
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.stabilizer
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.evaluation_app
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.evaluation_app
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.rec
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.rec
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.recOn
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.recOn
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.casesOn
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusEvaluationCore.casesOn
#check W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusNative
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.DegreeThreeRadiusNative
#check W4W1.CenterHigherNearbyRegularRadiusBridge.degreeThreeRadiusOutputOfCore
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.degreeThreeRadiusOutputOfCore
#check W4W1.CenterHigherNearbyRegularRadiusBridge.normalizedDegreeTwoRadiusEvaluationCore
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.normalizedDegreeTwoRadiusEvaluationCore
#check W4W1.CenterHigherNearbyRegularRadiusBridge.normalizedDegreeThreeRadiusEvaluationCore
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.normalizedDegreeThreeRadiusEvaluationCore
#check W4W1.CenterHigherNearbyRegularRadiusBridge.normalizedDegreeOneNeighborhoodEvaluation
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.normalizedDegreeOneNeighborhoodEvaluation
#check W4W1.CenterHigherNearbyRegularRadiusBridge.normalizedDegreeOneNeighborhoodEvaluation_stalkMap_isIso
#print axioms W4W1.CenterHigherNearbyRegularRadiusBridge.normalizedDegreeOneNeighborhoodEvaluation_stalkMap_isIso

/-! ## `W4W1.CenterHigherNearbyNativeRadius` -/

#check W4W1.CenterHigherNearbyNativeRadius.regularFibreIntoCoordinatePreimage
#print axioms W4W1.CenterHigherNearbyNativeRadius.regularFibreIntoCoordinatePreimage
#check W4W1.CenterHigherNearbyNativeRadius.markedRegularFibreIntoCoordinatePreimage
#print axioms W4W1.CenterHigherNearbyNativeRadius.markedRegularFibreIntoCoordinatePreimage
#check W4W1.CenterHigherNearbyNativeRadius.finiteRouteIntoCoordinatePreimage
#print axioms W4W1.CenterHigherNearbyNativeRadius.finiteRouteIntoCoordinatePreimage
#check W4W1.CenterHigherNearbyNativeRadius.RequiredRadiusMarkedFibreHomotopy
#print axioms W4W1.CenterHigherNearbyNativeRadius.RequiredRadiusMarkedFibreHomotopy
#check W4W1.CenterHigherNearbyNativeRadius.stalkIso_inv_restrictedCoordinateSection_germ
#print axioms W4W1.CenterHigherNearbyNativeRadius.stalkIso_inv_restrictedCoordinateSection_germ
#check W4W1.CenterHigherNearbyNativeRadius.RequiredRadiusNativeCoordinateIdentity
#print axioms W4W1.CenterHigherNearbyNativeRadius.RequiredRadiusNativeCoordinateIdentity
#check W4W1.CenterHigherNearbyNativeRadius.degreeTwo_native_of_radiusNativeCoordinateIdentity
#print axioms W4W1.CenterHigherNearbyNativeRadius.degreeTwo_native_of_radiusNativeCoordinateIdentity
#check W4W1.CenterHigherNearbyNativeRadius.degreeThree_native_of_radiusNativeCoordinateIdentity
#print axioms W4W1.CenterHigherNearbyNativeRadius.degreeThree_native_of_radiusNativeCoordinateIdentity

/-! ## `W4W1.CenterHigherNearbyNativeReduction` -/

#check W4W1.CenterHigherNearbyNativeRadius.Coeff
#print axioms W4W1.CenterHigherNearbyNativeRadius.Coeff
#check W4W1.CenterHigherNearbyNativeRadius.regularFibreIntoCoordinatePreimage_eq_induced
#print axioms W4W1.CenterHigherNearbyNativeRadius.regularFibreIntoCoordinatePreimage_eq_induced
#check W4W1.CenterHigherNearbyNativeRadius.regularFibreIntoCoordinatePreimage_eq_induced_hom
#print axioms W4W1.CenterHigherNearbyNativeRadius.regularFibreIntoCoordinatePreimage_eq_induced_hom
#check W4W1.CenterHigherNearbyNativeRadius.coordinateCoverStalkValue
#print axioms W4W1.CenterHigherNearbyNativeRadius.coordinateCoverStalkValue
#check W4W1.CenterHigherNearbyNativeRadius.coordinateRegularNativeValue
#print axioms W4W1.CenterHigherNearbyNativeRadius.coordinateRegularNativeValue
#check W4W1.CenterHigherNearbyNativeRadius.coordinateCoverStalkValue_eq_coordinateRegularNativeValue
#print axioms W4W1.CenterHigherNearbyNativeRadius.coordinateCoverStalkValue_eq_coordinateRegularNativeValue

/-! ## `W4W1.CenterHigherNearbyRelativeFrameReduction` -/

#check W4W1.CenterHigherNearbyNativeRadius.coordinateRegularNativeValue_eq_of_relativeFrame
#print axioms W4W1.CenterHigherNearbyNativeRadius.coordinateRegularNativeValue_eq_of_relativeFrame
#check W4W1.CenterHigherNearbyNativeRadius.normalizedCoordinateRegularNativeValue_eq_nativePoint
#print axioms W4W1.CenterHigherNearbyNativeRadius.normalizedCoordinateRegularNativeValue_eq_nativePoint

/-! ## `W4W1.CenterHigherNearbyNativeHomologyReduction` -/

#check W4W1.CenterHigherNearbyNativeRadius.coherentMarkingInverseContinuousMap
#print axioms W4W1.CenterHigherNearbyNativeRadius.coherentMarkingInverseContinuousMap
#check W4W1.CenterHigherNearbyNativeRadius.markedRegularFibreIntoCoordinatePreimageAt
#print axioms W4W1.CenterHigherNearbyNativeRadius.markedRegularFibreIntoCoordinatePreimageAt
#check W4W1.CenterHigherNearbyNativeRadius.RequiredRadiusNativeHomologyMapIdentity
#print axioms W4W1.CenterHigherNearbyNativeRadius.RequiredRadiusNativeHomologyMapIdentity
#check W4W1.CenterHigherNearbyNativeRadius.markedRegularFibreIntoCoordinatePreimage_eq_comp
#print axioms W4W1.CenterHigherNearbyNativeRadius.markedRegularFibreIntoCoordinatePreimage_eq_comp
#check W4W1.CenterHigherNearbyNativeRadius.nativePullback_coherentMarkingInverse_comp_torusEvaluation
#print axioms W4W1.CenterHigherNearbyNativeRadius.nativePullback_coherentMarkingInverse_comp_torusEvaluation
#check W4W1.CenterHigherNearbyNativeRadius.fibreNativeValue_eq_markedPullback_torusValue
#print axioms W4W1.CenterHigherNearbyNativeRadius.fibreNativeValue_eq_markedPullback_torusValue
#check W4W1.CenterHigherNearbyNativeRadius.coordinateNativeToNearby_eq_finiteRoutePullback
#print axioms W4W1.CenterHigherNearbyNativeRadius.coordinateNativeToNearby_eq_finiteRoutePullback
#check W4W1.CenterHigherNearbyNativeRadius.normalizedRadiusNativeCoordinateIdentity_of_homologyMapIdentity
#print axioms W4W1.CenterHigherNearbyNativeRadius.normalizedRadiusNativeCoordinateIdentity_of_homologyMapIdentity

/-! ## `W4W1.CenterHigherNearbyNativeGeometry` -/

#check W4W1.CenterHigherNearbyNativeRadius.NativeData
#print axioms W4W1.CenterHigherNearbyNativeRadius.NativeData
#check W4W1.CenterHigherNearbyNativeRadius.nativeRootStar
#print axioms W4W1.CenterHigherNearbyNativeRadius.nativeRootStar
#check W4W1.CenterHigherNearbyNativeRadius.nativeFillingFamilyStar
#print axioms W4W1.CenterHigherNearbyNativeRadius.nativeFillingFamilyStar
#check W4W1.CenterHigherNearbyNativeRadius.nativeTautologicalFamilyStar
#print axioms W4W1.CenterHigherNearbyNativeRadius.nativeTautologicalFamilyStar
#check W4W1.CenterHigherNearbyNativeRadius.nativeFillingStar
#print axioms W4W1.CenterHigherNearbyNativeRadius.nativeFillingStar
#check W4W1.CenterHigherNearbyNativeRadius.nativeFillingStar_projection
#print axioms W4W1.CenterHigherNearbyNativeRadius.nativeFillingStar_projection
#check W4W1.CenterHigherNearbyNativeRadius.nativeLocalFibrePoint
#print axioms W4W1.CenterHigherNearbyNativeRadius.nativeLocalFibrePoint
#check W4W1.CenterHigherNearbyNativeRadius.nativeLocalFibre
#print axioms W4W1.CenterHigherNearbyNativeRadius.nativeLocalFibre
#check W4W1.CenterHigherNearbyNativeRadius.parameter_nativeLocalFibrePoint_ne_zero
#print axioms W4W1.CenterHigherNearbyNativeRadius.parameter_nativeLocalFibrePoint_ne_zero
#check W4W1.CenterHigherNearbyNativeRadius.gaugeMap_nativeFillingFamilyStar
#print axioms W4W1.CenterHigherNearbyNativeRadius.gaugeMap_nativeFillingFamilyStar
#check W4W1.CenterHigherNearbyNativeRadius.specialEllipticOverlap_nativeLocalFibre
#print axioms W4W1.CenterHigherNearbyNativeRadius.specialEllipticOverlap_nativeLocalFibre
#check W4W1.CenterHigherNearbyNativeRadius.patchHomeomorph_quotient
#print axioms W4W1.CenterHigherNearbyNativeRadius.patchHomeomorph_quotient
#check W4W1.CenterHigherNearbyNativeRadius.fibreHomeomorphOver_quotient
#print axioms W4W1.CenterHigherNearbyNativeRadius.fibreHomeomorphOver_quotient
#check W4W1.CenterHigherNearbyNativeRadius.zeroFibreToRegularFamily_coherent_symm
#print axioms W4W1.CenterHigherNearbyNativeRadius.zeroFibreToRegularFamily_coherent_symm
#check W4W1.CenterHigherNearbyNativeRadius.nativeLocalFibrePoint_mem_overlap
#print axioms W4W1.CenterHigherNearbyNativeRadius.nativeLocalFibrePoint_mem_overlap
#check W4W1.CenterHigherNearbyNativeRadius.coherentMarkedPoint_eq_nativeLocalInclusion
#print axioms W4W1.CenterHigherNearbyNativeRadius.coherentMarkedPoint_eq_nativeLocalInclusion
#check W4W1.CenterHigherNearbyNativeRadius.normalizedNativeRadiusFibre
#print axioms W4W1.CenterHigherNearbyNativeRadius.normalizedNativeRadiusFibre
#check W4W1.CenterHigherNearbyNativeRadius.radiusPieceActualPreimageHomeomorph_zero_val
#print axioms W4W1.CenterHigherNearbyNativeRadius.radiusPieceActualPreimageHomeomorph_zero_val
#check W4W1.CenterHigherNearbyNativeRadius.radiusPieceToCoordinateOpen
#print axioms W4W1.CenterHigherNearbyNativeRadius.radiusPieceToCoordinateOpen
#check W4W1.CenterHigherNearbyNativeRadius.radiusPieceToCoordinateOpen_val
#print axioms W4W1.CenterHigherNearbyNativeRadius.radiusPieceToCoordinateOpen_val
#check W4W1.CenterHigherNearbyNativeRadius.normalizedRadiusNativePoint_baseQuotient
#print axioms W4W1.CenterHigherNearbyNativeRadius.normalizedRadiusNativePoint_baseQuotient
#check W4W1.CenterHigherNearbyNativeRadius.normalizedMarkedRegularFibre_eq_radiusHomeomorph_nativeFibre
#print axioms W4W1.CenterHigherNearbyNativeRadius.normalizedMarkedRegularFibre_eq_radiusHomeomorph_nativeFibre
#check W4W1.CenterHigherNearbyNativeRadius.radiusPieceRetraction_normalizedNativeRadiusFibre_apply
#print axioms W4W1.CenterHigherNearbyNativeRadius.radiusPieceRetraction_normalizedNativeRadiusFibre_apply
#check W4W1.CenterHigherNearbyNativeRadius.normalizedNativeTranslation
#print axioms W4W1.CenterHigherNearbyNativeRadius.normalizedNativeTranslation
#check W4W1.CenterHigherNearbyNativeRadius.radiusPieceRetraction_comp_normalizedNativeRadiusFibre
#print axioms W4W1.CenterHigherNearbyNativeRadius.radiusPieceRetraction_comp_normalizedNativeRadiusFibre
#check W4W1.CenterHigherNearbyNativeRadius.radiusPieceRetraction_normalizedNativeRadiusFibre_homology
#print axioms W4W1.CenterHigherNearbyNativeRadius.radiusPieceRetraction_normalizedNativeRadiusFibre_homology
#check W4W1.CenterHigherNearbyNativeRadius.radiusPieceCoordinateOpenHomeomorph
#print axioms W4W1.CenterHigherNearbyNativeRadius.radiusPieceCoordinateOpenHomeomorph
#check W4W1.CenterHigherNearbyNativeRadius.coordinatePreimageRadiusRetraction
#print axioms W4W1.CenterHigherNearbyNativeRadius.coordinatePreimageRadiusRetraction
#check W4W1.CenterHigherNearbyNativeRadius.specialFibreFillingHomotopyEquiv_invFun_val
#print axioms W4W1.CenterHigherNearbyNativeRadius.specialFibreFillingHomotopyEquiv_invFun_val
#check W4W1.CenterHigherNearbyNativeRadius.radiusPieceActualPreimageHomeomorph_symm_central
#print axioms W4W1.CenterHigherNearbyNativeRadius.radiusPieceActualPreimageHomeomorph_symm_central
#check W4W1.CenterHigherNearbyNativeRadius.coordinatePreimageRadiusRetraction_comp_finiteRoute
#print axioms W4W1.CenterHigherNearbyNativeRadius.coordinatePreimageRadiusRetraction_comp_finiteRoute
#check W4W1.CenterHigherNearbyNativeRadius.coordinatePreimageRadiusRetraction_homology_injective
#print axioms W4W1.CenterHigherNearbyNativeRadius.coordinatePreimageRadiusRetraction_homology_injective
#check W4W1.CenterHigherNearbyNativeRadius.coordinatePreimageRadiusRetraction_comp_normalizedMarkedRegularFibre
#print axioms W4W1.CenterHigherNearbyNativeRadius.coordinatePreimageRadiusRetraction_comp_normalizedMarkedRegularFibre
#check W4W1.CenterHigherNearbyNativeRadius.normalizedRadiusNativeHomologyMapIdentity
#print axioms W4W1.CenterHigherNearbyNativeRadius.normalizedRadiusNativeHomologyMapIdentity
#check W4W1.CenterHigherNearbyNativeRadius.normalizedRadiusNativeCoordinateIdentity
#print axioms W4W1.CenterHigherNearbyNativeRadius.normalizedRadiusNativeCoordinateIdentity

/-! ## `W4W1.CenterHigherNearbyNormalizedFinal` -/

#check W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeTwoRadiusNative
#print axioms W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeTwoRadiusNative
#check W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeTwoRadiusOutput
#print axioms W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeTwoRadiusOutput
#check W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeTwoFinalLinks
#print axioms W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeTwoFinalLinks
#check W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeThreeRadiusNative
#print axioms W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeThreeRadiusNative
#check W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeThreeRadiusOutput
#print axioms W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeThreeRadiusOutput
#check W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeThreeFinalLinks
#print axioms W4W1.CenterHigherNearbyNormalizedFinal.normalizedDegreeThreeFinalLinks

/-! ## `W4W1.CenterHigherNearbyUnitMonicity` -/

#check W4W1.CenterHigherNearbyUnitMonicity.finiteNearbyUnitTwo_mono_of_comparison
#print axioms W4W1.CenterHigherNearbyUnitMonicity.finiteNearbyUnitTwo_mono_of_comparison
#check W4W1.CenterHigherNearbyUnitMonicity.finiteNearbyUnitThree_mono_of_comparison
#print axioms W4W1.CenterHigherNearbyUnitMonicity.finiteNearbyUnitThree_mono_of_comparison
#check W4W1.CenterHigherNearbyUnitMonicity.normalizedFiniteNearbyUnitTwo_mono
#print axioms W4W1.CenterHigherNearbyUnitMonicity.normalizedFiniteNearbyUnitTwo_mono
#check W4W1.CenterHigherNearbyUnitMonicity.normalizedFiniteNearbyUnitThree_mono
#print axioms W4W1.CenterHigherNearbyUnitMonicity.normalizedFiniteNearbyUnitThree_mono

/-! ## `W4W1.CenterR2ConstructibleComplex` -/

/-! ## `W4W1.CenterRegularHigherComparison` -/

#check W4W1.CenterRegularHigherComparison.A
#print axioms W4W1.CenterRegularHigherComparison.A
#check W4W1.CenterRegularHigherComparison.RPositive
#print axioms W4W1.CenterRegularHigherComparison.RPositive
#check W4W1.CenterRegularHigherComparison.restrictedRPositive
#print axioms W4W1.CenterRegularHigherComparison.restrictedRPositive
#check W4W1.CenterRegularHigherComparison.Fibre
#print axioms W4W1.CenterRegularHigherComparison.Fibre
#check W4W1.CenterRegularHigherComparison.fibreCohomologyAddCommGroup
#print axioms W4W1.CenterRegularHigherComparison.fibreCohomologyAddCommGroup
#check W4W1.CenterRegularHigherComparison.stalkToFibreExt
#print axioms W4W1.CenterRegularHigherComparison.stalkToFibreExt
#check W4W1.CenterRegularHigherComparison.fibreExtToNative
#print axioms W4W1.CenterRegularHigherComparison.fibreExtToNative
#check W4W1.CenterRegularHigherComparison.homologyCoordinates
#print axioms W4W1.CenterRegularHigherComparison.homologyCoordinates
#check W4W1.CenterRegularHigherComparison.evaluationTargetEquiv
#print axioms W4W1.CenterRegularHigherComparison.evaluationTargetEquiv
#check W4W1.CenterRegularHigherComparison.fibreNativeToDual
#print axioms W4W1.CenterRegularHigherComparison.fibreNativeToDual
#check W4W1.CenterRegularHigherComparison.fibreNativeToDual_isIso
#print axioms W4W1.CenterRegularHigherComparison.fibreNativeToDual_isIso
#check W4W1.CenterRegularHigherComparison.stalkToDual
#print axioms W4W1.CenterRegularHigherComparison.stalkToDual
#check W4W1.CenterRegularHigherComparison.stalkToDual_isIso
#print axioms W4W1.CenterRegularHigherComparison.stalkToDual_isIso
#check W4W1.CenterRegularHigherComparison.coherentZeroFibreHomeomorph_sourceFree_deck
#print axioms W4W1.CenterRegularHigherComparison.coherentZeroFibreHomeomorph_sourceFree_deck
#check W4W1.CenterRegularHigherComparison.homologyCoordinates_sourceFree_deck
#print axioms W4W1.CenterRegularHigherComparison.homologyCoordinates_sourceFree_deck
#check W4W1.CenterRegularHigherComparison.fibreNativeToDual_sourceFree_deck_apply
#print axioms W4W1.CenterRegularHigherComparison.fibreNativeToDual_sourceFree_deck_apply
#check W4W1.CenterRegularHigherComparison.stalkToDual_sourceFree_deck_apply
#print axioms W4W1.CenterRegularHigherComparison.stalkToDual_sourceFree_deck_apply
#check W4W1.CenterRegularHigherComparison.CoverSource
#print axioms W4W1.CenterRegularHigherComparison.CoverSource
#check W4W1.CenterRegularHigherComparison.coverProjection
#print axioms W4W1.CenterRegularHigherComparison.coverProjection
#check W4W1.CenterRegularHigherComparison.coverProjection_isQuotientCoveringMap
#print axioms W4W1.CenterRegularHigherComparison.coverProjection_isQuotientCoveringMap
#check W4W1.CenterRegularHigherComparison.sourceLift
#print axioms W4W1.CenterRegularHigherComparison.sourceLift
#check W4W1.CenterRegularHigherComparison.sourceLift_baseQuotient
#print axioms W4W1.CenterRegularHigherComparison.sourceLift_baseQuotient
#check W4W1.CenterRegularHigherComparison.coverStalkMap
#print axioms W4W1.CenterRegularHigherComparison.coverStalkMap
#check W4W1.CenterRegularHigherComparison.coverStalkMap_isIso
#print axioms W4W1.CenterRegularHigherComparison.coverStalkMap_isIso
#check W4W1.CenterRegularHigherComparison.coverStalkMap_section_equivariant
#print axioms W4W1.CenterRegularHigherComparison.coverStalkMap_section_equivariant
#check W4W1.CenterRegularHigherComparison.regularGeometricLocalSystem
#print axioms W4W1.CenterRegularHigherComparison.regularGeometricLocalSystem
#check W4W1.CenterRegularHigherComparison.regularGeometricLocalSystem_two
#print axioms W4W1.CenterRegularHigherComparison.regularGeometricLocalSystem_two
#check W4W1.CenterRegularHigherComparison.regularGeometricLocalSystem_three
#print axioms W4W1.CenterRegularHigherComparison.regularGeometricLocalSystem_three
#check W4W1.CenterRegularHigherComparison.RequiredRegularComparison
#print axioms W4W1.CenterRegularHigherComparison.RequiredRegularComparison
#check W4W1.CenterRegularHigherComparison.RequiredRegularComparison.mk
#print axioms W4W1.CenterRegularHigherComparison.RequiredRegularComparison.mk
#check W4W1.CenterRegularHigherComparison.RequiredRegularComparison.stalkToFibre_isIso
#print axioms W4W1.CenterRegularHigherComparison.RequiredRegularComparison.stalkToFibre_isIso
#check W4W1.CenterRegularHigherComparison.RequiredRegularComparison.section_isLocallyConstant
#print axioms W4W1.CenterRegularHigherComparison.RequiredRegularComparison.section_isLocallyConstant
#check W4W1.CenterRegularHigherComparison.RequiredRegularComparison.rec
#print axioms W4W1.CenterRegularHigherComparison.RequiredRegularComparison.rec
#check W4W1.CenterRegularHigherComparison.RequiredRegularComparison.recOn
#print axioms W4W1.CenterRegularHigherComparison.RequiredRegularComparison.recOn
#check W4W1.CenterRegularHigherComparison.RequiredRegularComparison.casesOn
#print axioms W4W1.CenterRegularHigherComparison.RequiredRegularComparison.casesOn
#check W4W1.CenterRegularHigherComparison.comparisonData
#print axioms W4W1.CenterRegularHigherComparison.comparisonData
#check W4W1.CenterRegularHigherComparison.comparisonHom
#print axioms W4W1.CenterRegularHigherComparison.comparisonHom
#check W4W1.CenterRegularHigherComparison.comparisonHom_isIso
#print axioms W4W1.CenterRegularHigherComparison.comparisonHom_isIso
#check W4W1.CenterRegularHigherComparison.comparisonHomTwo
#print axioms W4W1.CenterRegularHigherComparison.comparisonHomTwo
#check W4W1.CenterRegularHigherComparison.comparisonHomThree
#print axioms W4W1.CenterRegularHigherComparison.comparisonHomThree
#check W4W1.CenterRegularHigherComparison.comparisonHomTwo_isIso
#print axioms W4W1.CenterRegularHigherComparison.comparisonHomTwo_isIso
#check W4W1.CenterRegularHigherComparison.comparisonHomThree_isIso
#print axioms W4W1.CenterRegularHigherComparison.comparisonHomThree_isIso

/-! ## `W4W1.CenterRegularPositiveCofinalEvaluation` -/

#check W4W1.CenterRegularPositiveCofinalEvaluation.Coeff
#print axioms W4W1.CenterRegularPositiveCofinalEvaluation.Coeff
#check W4W1.CenterRegularPositiveCofinalEvaluation.fibreToZeroOpenBall_positive_isIso
#print axioms W4W1.CenterRegularPositiveCofinalEvaluation.fibreToZeroOpenBall_positive_isIso
#check W4W1.CenterRegularPositiveCofinalEvaluation.cofinalEvaluation_bijective
#print axioms W4W1.CenterRegularPositiveCofinalEvaluation.cofinalEvaluation_bijective
#check W4W1.CenterRegularPositiveCofinalEvaluation.stalkToFibreExt_isIso_actual
#print axioms W4W1.CenterRegularPositiveCofinalEvaluation.stalkToFibreExt_isIso_actual

/-! ## `W4W1.CenterRegularHigherProductConstancy` -/

#check W4W1.CenterRegularHigherProductConstancy.Coeff
#print axioms W4W1.CenterRegularHigherProductConstancy.Coeff
#check W4W1.CenterRegularHigherProductConstancy.torusExtAddCommGroup
#print axioms W4W1.CenterRegularHigherProductConstancy.torusExtAddCommGroup
#check W4W1.CenterRegularHigherProductConstancy.fibreExtAddCommGroup
#print axioms W4W1.CenterRegularHigherProductConstancy.fibreExtAddCommGroup
#check W4W1.CenterRegularHigherProductConstancy.compactProductExtAddCommGroup
#print axioms W4W1.CenterRegularHigherProductConstancy.compactProductExtAddCommGroup
#check W4W1.CenterRegularHigherProductConstancy.coordinateEvaluationPositive
#print axioms W4W1.CenterRegularHigherProductConstancy.coordinateEvaluationPositive
#check W4W1.CenterRegularHigherProductConstancy.coordinateEvaluationPositive_pullback
#print axioms W4W1.CenterRegularHigherProductConstancy.coordinateEvaluationPositive_pullback
#check W4W1.CenterRegularHigherProductConstancy.torusNativeToDual
#print axioms W4W1.CenterRegularHigherProductConstancy.torusNativeToDual
#check W4W1.CenterRegularHigherProductConstancy.fibreNativeToDual_eq_coordinateEvaluation
#print axioms W4W1.CenterRegularHigherProductConstancy.fibreNativeToDual_eq_coordinateEvaluation
#check W4W1.CenterRegularHigherProductConstancy.coherentMarkingContinuousMap
#print axioms W4W1.CenterRegularHigherProductConstancy.coherentMarkingContinuousMap
#check W4W1.CenterRegularHigherProductConstancy.coherentMarking_homologyCoordinates
#print axioms W4W1.CenterRegularHigherProductConstancy.coherentMarking_homologyCoordinates
#check W4W1.CenterRegularHigherProductConstancy.nativePullback_coherentMarking_comp_fibreEvaluation
#print axioms W4W1.CenterRegularHigherProductConstancy.nativePullback_coherentMarking_comp_fibreEvaluation
#check W4W1.CenterRegularHigherProductConstancy.torusExtComparison
#print axioms W4W1.CenterRegularHigherProductConstancy.torusExtComparison
#check W4W1.CenterRegularHigherProductConstancy.coherentMarkingMap
#print axioms W4W1.CenterRegularHigherProductConstancy.coherentMarkingMap
#check W4W1.CenterRegularHigherProductConstancy.coherentMarkingMap_isClosedMap
#print axioms W4W1.CenterRegularHigherProductConstancy.coherentMarkingMap_isClosedMap
#check W4W1.CenterRegularHigherProductConstancy.coherentMarkingMap_finite_fibres
#print axioms W4W1.CenterRegularHigherProductConstancy.coherentMarkingMap_finite_fibres
#check W4W1.CenterRegularHigherProductConstancy.extPullback_coherentMarking_comp_fibreEvaluation
#print axioms W4W1.CenterRegularHigherProductConstancy.extPullback_coherentMarking_comp_fibreEvaluation
#check W4W1.CenterRegularHigherProductConstancy.fibreToCompactProductMapAtLift_eq_marking_comp_basedFibre
#print axioms W4W1.CenterRegularHigherProductConstancy.fibreToCompactProductMapAtLift_eq_marking_comp_basedFibre
#check W4W1.CenterRegularHigherProductConstancy.coherentFibreExtEvaluation
#print axioms W4W1.CenterRegularHigherProductConstancy.coherentFibreExtEvaluation
#check W4W1.CenterRegularHigherProductConstancy.coherentFibreExtEvaluation_eq_basedFibre
#print axioms W4W1.CenterRegularHigherProductConstancy.coherentFibreExtEvaluation_eq_basedFibre
#check W4W1.CenterRegularHigherProductConstancy.coherentFibreExtEvaluation_eq
#print axioms W4W1.CenterRegularHigherProductConstancy.coherentFibreExtEvaluation_eq

/-! ## `W4W1.CenterRegularHigherNeighborhoodEvaluation` -/

#check W4W1.CenterRegularHigherNeighborhoodEvaluation.Coeff
#print axioms W4W1.CenterRegularHigherNeighborhoodEvaluation.Coeff
#check W4W1.CenterRegularHigherNeighborhoodEvaluation.centerConstant
#print axioms W4W1.CenterRegularHigherNeighborhoodEvaluation.centerConstant
#check W4W1.CenterRegularHigherNeighborhoodEvaluation.fibreExtAddCommGroup
#print axioms W4W1.CenterRegularHigherNeighborhoodEvaluation.fibreExtAddCommGroup
#check W4W1.CenterRegularHigherNeighborhoodEvaluation.compactProductExtAddCommGroup
#print axioms W4W1.CenterRegularHigherNeighborhoodEvaluation.compactProductExtAddCommGroup
#check W4W1.CenterRegularHigherNeighborhoodEvaluation.canonicalEvaluation_eq_coherentFibreExtEvaluation
#print axioms W4W1.CenterRegularHigherNeighborhoodEvaluation.canonicalEvaluation_eq_coherentFibreExtEvaluation
#check W4W1.CenterRegularHigherNeighborhoodEvaluation.canonicalEvaluation_eq_coherentFibreExtEvaluation_of_eq
#print axioms W4W1.CenterRegularHigherNeighborhoodEvaluation.canonicalEvaluation_eq_coherentFibreExtEvaluation_of_eq

/-! ## `W4W1.CenterRegularHigherLocalConstancy` -/

#check W4W1.CenterRegularHigherLocalConstancy.Source
#print axioms W4W1.CenterRegularHigherLocalConstancy.Source
#check W4W1.CenterRegularHigherLocalConstancy.Coeff
#print axioms W4W1.CenterRegularHigherLocalConstancy.Coeff
#check W4W1.CenterRegularHigherLocalConstancy.LiftedOpen
#print axioms W4W1.CenterRegularHigherLocalConstancy.LiftedOpen
#check W4W1.CenterRegularHigherLocalConstancy.resolutionPresheafPositive
#print axioms W4W1.CenterRegularHigherLocalConstancy.resolutionPresheafPositive
#check W4W1.CenterRegularHigherLocalConstancy.section_isLocallyConstant
#print axioms W4W1.CenterRegularHigherLocalConstancy.section_isLocallyConstant

/-! ## `W4W1.CenterRegularHigherComparisonActual` -/

#check W4W1.CenterRegularHigherComparisonActual.requiredRegularComparison
#print axioms W4W1.CenterRegularHigherComparisonActual.requiredRegularComparison
#check W4W1.CenterRegularHigherComparisonActual.comparisonHomActual
#print axioms W4W1.CenterRegularHigherComparisonActual.comparisonHomActual
#check W4W1.CenterRegularHigherComparisonActual.comparisonHomActual_isIso
#print axioms W4W1.CenterRegularHigherComparisonActual.comparisonHomActual_isIso
#check W4W1.CenterRegularHigherComparisonActual.comparisonHomTwo
#print axioms W4W1.CenterRegularHigherComparisonActual.comparisonHomTwo
#check W4W1.CenterRegularHigherComparisonActual.comparisonHomThree
#print axioms W4W1.CenterRegularHigherComparisonActual.comparisonHomThree
#check W4W1.CenterRegularHigherComparisonActual.comparisonHomTwo_isIso
#print axioms W4W1.CenterRegularHigherComparisonActual.comparisonHomTwo_isIso
#check W4W1.CenterRegularHigherComparisonActual.comparisonHomThree_isIso
#print axioms W4W1.CenterRegularHigherComparisonActual.comparisonHomThree_isIso

/-! ## `W4W1.CenterRegularLocalProductZero` -/

#check W4W1.CenterRegularLocalProductZero.Base
#print axioms W4W1.CenterRegularLocalProductZero.Base
#check W4W1.CenterRegularLocalProductZero.Regular
#print axioms W4W1.CenterRegularLocalProductZero.Regular
#check W4W1.CenterRegularLocalProductZero.QuotientBase
#print axioms W4W1.CenterRegularLocalProductZero.QuotientBase
#check W4W1.CenterRegularLocalProductZero.D
#print axioms W4W1.CenterRegularLocalProductZero.D
#check W4W1.CenterRegularLocalProductZero.baseHomeomorph
#print axioms W4W1.CenterRegularLocalProductZero.baseHomeomorph
#check W4W1.CenterRegularLocalProductZero.covering
#print axioms W4W1.CenterRegularLocalProductZero.covering
#check W4W1.CenterRegularLocalProductZero.quotientPoint
#print axioms W4W1.CenterRegularLocalProductZero.quotientPoint
#check W4W1.CenterRegularLocalProductZero.liftPoint
#print axioms W4W1.CenterRegularLocalProductZero.liftPoint
#check W4W1.CenterRegularLocalProductZero.baseQuotient_liftPoint
#print axioms W4W1.CenterRegularLocalProductZero.baseQuotient_liftPoint
#check W4W1.CenterRegularLocalProductZero.quotientPatch
#print axioms W4W1.CenterRegularLocalProductZero.quotientPatch
#check W4W1.CenterRegularLocalProductZero.quotientPoint_mem_patch
#print axioms W4W1.CenterRegularLocalProductZero.quotientPoint_mem_patch
#check W4W1.CenterRegularLocalProductZero.regularToQuotient
#print axioms W4W1.CenterRegularLocalProductZero.regularToQuotient
#check W4W1.CenterRegularLocalProductZero.regularPatchAt
#print axioms W4W1.CenterRegularLocalProductZero.regularPatchAt
#check W4W1.CenterRegularLocalProductZero.mem_regularPatchAt
#print axioms W4W1.CenterRegularLocalProductZero.mem_regularPatchAt
#check W4W1.CenterRegularLocalProductZero.ambientPatchAt
#print axioms W4W1.CenterRegularLocalProductZero.ambientPatchAt
#check W4W1.CenterRegularLocalProductZero.mem_ambientPatchAt
#print axioms W4W1.CenterRegularLocalProductZero.mem_ambientPatchAt
#check W4W1.CenterRegularLocalProductZero.ambientPatchAt_le_regular
#print axioms W4W1.CenterRegularLocalProductZero.ambientPatchAt_le_regular
#check W4W1.CenterRegularLocalProductZero.regularPatchToAmbientPatch
#print axioms W4W1.CenterRegularLocalProductZero.regularPatchToAmbientPatch
#check W4W1.CenterRegularLocalProductZero.regularPatchToAmbientPatch_apply
#print axioms W4W1.CenterRegularLocalProductZero.regularPatchToAmbientPatch_apply
#check W4W1.CenterRegularLocalProductZero.quotientPatchToRegularPatch
#print axioms W4W1.CenterRegularLocalProductZero.quotientPatchToRegularPatch
#check W4W1.CenterRegularLocalProductZero.specialProjection_preimage_patch
#print axioms W4W1.CenterRegularLocalProductZero.specialProjection_preimage_patch
#check W4W1.CenterRegularLocalProductZero.specialPatchHomeomorph
#print axioms W4W1.CenterRegularLocalProductZero.specialPatchHomeomorph
#check W4W1.CenterRegularLocalProductZero.specialPatchHomeomorph_projection
#print axioms W4W1.CenterRegularLocalProductZero.specialPatchHomeomorph_projection
#check W4W1.CenterRegularLocalProductZero.specialProjectionToBase_preimage_ambientPatch
#print axioms W4W1.CenterRegularLocalProductZero.specialProjectionToBase_preimage_ambientPatch
#check W4W1.CenterRegularLocalProductZero.specialAmbientPatchHomeomorph
#print axioms W4W1.CenterRegularLocalProductZero.specialAmbientPatchHomeomorph
#check W4W1.CenterRegularLocalProductZero.specialAmbientPatchHomeomorph_projection
#print axioms W4W1.CenterRegularLocalProductZero.specialAmbientPatchHomeomorph_projection
#check W4W1.CenterRegularLocalProductZero.zeroRegularPreimage
#print axioms W4W1.CenterRegularLocalProductZero.zeroRegularPreimage
#check W4W1.CenterRegularLocalProductZero.zeroRegularPreimageHomeomorph
#print axioms W4W1.CenterRegularLocalProductZero.zeroRegularPreimageHomeomorph
#check W4W1.CenterRegularLocalProductZero.zeroRegularPreimageHomeomorph_projection
#print axioms W4W1.CenterRegularLocalProductZero.zeroRegularPreimageHomeomorph_projection
#check W4W1.CenterRegularLocalProductZero.zeroPatchPreimage
#print axioms W4W1.CenterRegularLocalProductZero.zeroPatchPreimage
#check W4W1.CenterRegularLocalProductZero.zeroPatchPreimage_le_regular
#print axioms W4W1.CenterRegularLocalProductZero.zeroPatchPreimage_le_regular
#check W4W1.CenterRegularLocalProductZero.specialToZeroPatchHomeomorph
#print axioms W4W1.CenterRegularLocalProductZero.specialToZeroPatchHomeomorph
#check W4W1.CenterRegularLocalProductZero.specialToZeroPatchHomeomorph_apply_val
#print axioms W4W1.CenterRegularLocalProductZero.specialToZeroPatchHomeomorph_apply_val
#check W4W1.CenterRegularLocalProductZero.zeroPatchHomeomorph
#print axioms W4W1.CenterRegularLocalProductZero.zeroPatchHomeomorph
#check W4W1.CenterRegularLocalProductZero.zeroPatchHomeomorph_projection
#print axioms W4W1.CenterRegularLocalProductZero.zeroPatchHomeomorph_projection

/-! ## `W4W1.CenterRegularCompactBallZero` -/

#check W4W1.CenterRegularCompactBallZero.Plane
#print axioms W4W1.CenterRegularCompactBallZero.Plane
#check W4W1.CenterRegularCompactBallZero.regularPlaneHomeomorph
#print axioms W4W1.CenterRegularCompactBallZero.regularPlaneHomeomorph
#check W4W1.CenterRegularCompactBallZero.regularTargetOpen
#print axioms W4W1.CenterRegularCompactBallZero.regularTargetOpen
#check W4W1.CenterRegularCompactBallZero.planeTargetOpen
#print axioms W4W1.CenterRegularCompactBallZero.planeTargetOpen
#check W4W1.CenterRegularCompactBallZero.complexTargetOpen
#print axioms W4W1.CenterRegularCompactBallZero.complexTargetOpen
#check W4W1.CenterRegularCompactBallZero.regularCenter
#print axioms W4W1.CenterRegularCompactBallZero.regularCenter
#check W4W1.CenterRegularCompactBallZero.regularCenter_mem_planeTargetOpen
#print axioms W4W1.CenterRegularCompactBallZero.regularCenter_mem_planeTargetOpen
#check W4W1.CenterRegularCompactBallZero.regularCenter_mem_complexTargetOpen
#print axioms W4W1.CenterRegularCompactBallZero.regularCenter_mem_complexTargetOpen
#check W4W1.CenterRegularCompactBallZero.exists_compactBallRadius
#print axioms W4W1.CenterRegularCompactBallZero.exists_compactBallRadius
#check W4W1.CenterRegularCompactBallZero.compactBallRadius
#print axioms W4W1.CenterRegularCompactBallZero.compactBallRadius
#check W4W1.CenterRegularCompactBallZero.compactBallRadius_pos
#print axioms W4W1.CenterRegularCompactBallZero.compactBallRadius_pos
#check W4W1.CenterRegularCompactBallZero.compactBall_subset_target
#print axioms W4W1.CenterRegularCompactBallZero.compactBall_subset_target
#check W4W1.CenterRegularCompactBallZero.CompactBall
#print axioms W4W1.CenterRegularCompactBallZero.CompactBall
#check W4W1.CenterRegularCompactBallZero.compactBallContractible
#print axioms W4W1.CenterRegularCompactBallZero.compactBallContractible
#check W4W1.CenterRegularCompactBallZero.compactBallCompact
#print axioms W4W1.CenterRegularCompactBallZero.compactBallCompact
#check W4W1.CenterRegularCompactBallZero.compactBallToPlane
#print axioms W4W1.CenterRegularCompactBallZero.compactBallToPlane
#check W4W1.CenterRegularCompactBallZero.compactBallToPlane_val
#print axioms W4W1.CenterRegularCompactBallZero.compactBallToPlane_val
#check W4W1.CenterRegularCompactBallZero.compactBallToPlane_mem_target
#print axioms W4W1.CenterRegularCompactBallZero.compactBallToPlane_mem_target
#check W4W1.CenterRegularCompactBallZero.compactBallToPlane_continuous
#print axioms W4W1.CenterRegularCompactBallZero.compactBallToPlane_continuous
#check W4W1.CenterRegularCompactBallZero.compactBallToPlane_injective
#print axioms W4W1.CenterRegularCompactBallZero.compactBallToPlane_injective
#check W4W1.CenterRegularCompactBallZero.compactBallToRegular
#print axioms W4W1.CenterRegularCompactBallZero.compactBallToRegular
#check W4W1.CenterRegularCompactBallZero.compactBallToBase
#print axioms W4W1.CenterRegularCompactBallZero.compactBallToBase
#check W4W1.CenterRegularCompactBallZero.compactBallToBase_mem
#print axioms W4W1.CenterRegularCompactBallZero.compactBallToBase_mem
#check W4W1.CenterRegularCompactBallZero.compactBallToBase_continuous
#print axioms W4W1.CenterRegularCompactBallZero.compactBallToBase_continuous
#check W4W1.CenterRegularCompactBallZero.compactBallToBase_injective
#print axioms W4W1.CenterRegularCompactBallZero.compactBallToBase_injective
#check W4W1.CenterRegularCompactBallZero.compactBallCenter
#print axioms W4W1.CenterRegularCompactBallZero.compactBallCenter
#check W4W1.CenterRegularCompactBallZero.compactBallToBase_center
#print axioms W4W1.CenterRegularCompactBallZero.compactBallToBase_center
#check W4W1.CenterRegularCompactBallZero.compactBallMap
#print axioms W4W1.CenterRegularCompactBallZero.compactBallMap
#check W4W1.CenterRegularCompactBallZero.zeroFibreHomeomorph
#print axioms W4W1.CenterRegularCompactBallZero.zeroFibreHomeomorph
#check W4W1.CenterRegularCompactBallZero.compactBallPatchPoint
#print axioms W4W1.CenterRegularCompactBallZero.compactBallPatchPoint
#check W4W1.CenterRegularCompactBallZero.compactBallPatchPoint_continuous
#print axioms W4W1.CenterRegularCompactBallZero.compactBallPatchPoint_continuous
#check W4W1.CenterRegularCompactBallZero.compactProductToZeroPatch
#print axioms W4W1.CenterRegularCompactBallZero.compactProductToZeroPatch
#check W4W1.CenterRegularCompactBallZero.compactProductToZeroPatch_continuous
#print axioms W4W1.CenterRegularCompactBallZero.compactProductToZeroPatch_continuous
#check W4W1.CenterRegularCompactBallZero.compactProductToZeroPatch_injective
#print axioms W4W1.CenterRegularCompactBallZero.compactProductToZeroPatch_injective
#check W4W1.CenterRegularCompactBallZero.compactProductToZero
#print axioms W4W1.CenterRegularCompactBallZero.compactProductToZero
#check W4W1.CenterRegularCompactBallZero.compactProductToZero_continuous
#print axioms W4W1.CenterRegularCompactBallZero.compactProductToZero_continuous
#check W4W1.CenterRegularCompactBallZero.compactProductToZero_injective
#print axioms W4W1.CenterRegularCompactBallZero.compactProductToZero_injective
#check W4W1.CenterRegularCompactBallZero.compactProductToZero_projection
#print axioms W4W1.CenterRegularCompactBallZero.compactProductToZero_projection
#check W4W1.CenterRegularCompactBallZero.compactProductMap
#print axioms W4W1.CenterRegularCompactBallZero.compactProductMap
#check W4W1.CenterRegularCompactBallZero.compactProductMap_isClosedMap
#print axioms W4W1.CenterRegularCompactBallZero.compactProductMap_isClosedMap
#check W4W1.CenterRegularCompactBallZero.compactProductMap_finite_fibres
#print axioms W4W1.CenterRegularCompactBallZero.compactProductMap_finite_fibres

/-! ## `W4W1.CenterRegularOpenBallZero` -/

#check W4W1.CenterRegularOpenBallZero.OpenBall
#print axioms W4W1.CenterRegularOpenBallZero.OpenBall
#check W4W1.CenterRegularOpenBallZero.openBallToPlane
#print axioms W4W1.CenterRegularOpenBallZero.openBallToPlane
#check W4W1.CenterRegularOpenBallZero.openBallToPlane_val
#print axioms W4W1.CenterRegularOpenBallZero.openBallToPlane_val
#check W4W1.CenterRegularOpenBallZero.openBallToPlane_isOpenEmbedding
#print axioms W4W1.CenterRegularOpenBallZero.openBallToPlane_isOpenEmbedding
#check W4W1.CenterRegularOpenBallZero.openBallToRegular
#print axioms W4W1.CenterRegularOpenBallZero.openBallToRegular
#check W4W1.CenterRegularOpenBallZero.openBallToBase
#print axioms W4W1.CenterRegularOpenBallZero.openBallToBase
#check W4W1.CenterRegularOpenBallZero.openBallToBase_isOpenEmbedding
#print axioms W4W1.CenterRegularOpenBallZero.openBallToBase_isOpenEmbedding
#check W4W1.CenterRegularOpenBallZero.openBallBase
#print axioms W4W1.CenterRegularOpenBallZero.openBallBase
#check W4W1.CenterRegularOpenBallZero.openBallCenter
#print axioms W4W1.CenterRegularOpenBallZero.openBallCenter
#check W4W1.CenterRegularOpenBallZero.openBallToBase_center
#print axioms W4W1.CenterRegularOpenBallZero.openBallToBase_center
#check W4W1.CenterRegularOpenBallZero.center_mem_openBallBase
#print axioms W4W1.CenterRegularOpenBallZero.center_mem_openBallBase
#check W4W1.CenterRegularOpenBallZero.openBallToCompactBall
#print axioms W4W1.CenterRegularOpenBallZero.openBallToCompactBall
#check W4W1.CenterRegularOpenBallZero.openBallToCompactBall_val
#print axioms W4W1.CenterRegularOpenBallZero.openBallToCompactBall_val
#check W4W1.CenterRegularOpenBallZero.openBallToCompactBall_isOpenEmbedding
#print axioms W4W1.CenterRegularOpenBallZero.openBallToCompactBall_isOpenEmbedding
#check W4W1.CenterRegularOpenBallZero.openBallToBase_eq_compactBallToBase
#print axioms W4W1.CenterRegularOpenBallZero.openBallToBase_eq_compactBallToBase
#check W4W1.CenterRegularOpenBallZero.openBallBase_le_target
#print axioms W4W1.CenterRegularOpenBallZero.openBallBase_le_target
#check W4W1.CenterRegularOpenBallZero.openBallBase_le_U
#print axioms W4W1.CenterRegularOpenBallZero.openBallBase_le_U
#check W4W1.CenterRegularOpenBallZero.openBallBase_le_patch
#print axioms W4W1.CenterRegularOpenBallZero.openBallBase_le_patch
#check W4W1.CenterRegularOpenBallZero.openBallBaseHomeomorph
#print axioms W4W1.CenterRegularOpenBallZero.openBallBaseHomeomorph
#check W4W1.CenterRegularOpenBallZero.openBallBaseHomeomorph_apply_val
#print axioms W4W1.CenterRegularOpenBallZero.openBallBaseHomeomorph_apply_val

/-! ## Core-B legacy CHARGED closure

The following 423 declarations are audited in dependency-module order and
physical declaration-range source order. This is an explicitly temporary
legacy `backward.privateInPublic` compatibility surface; it is not the strict
FirstHurewicz owner and must not be co-imported with that package.
-/
#check W4W1.CenterCuspGamma.Circle
#print axioms W4W1.CenterCuspGamma.Circle
#check W4W1.CenterCuspGamma.gammaTorusCoordinate
#print axioms W4W1.CenterCuspGamma.gammaTorusCoordinate
#check W4W1.CenterCuspGamma.gammaTorusCoordinate_zero
#print axioms W4W1.CenterCuspGamma.gammaTorusCoordinate_zero
#check W4W1.CenterCuspGamma.gammaTorusCoordinate_add
#print axioms W4W1.CenterCuspGamma.gammaTorusCoordinate_add
#check W4W1.CenterCuspGamma.gammaTorusCoordinateAddHom
#print axioms W4W1.CenterCuspGamma.gammaTorusCoordinateAddHom
#check W4W1.CenterCuspGamma.gammaTorusCoordinate_zsmul
#print axioms W4W1.CenterCuspGamma.gammaTorusCoordinate_zsmul
#check W4W1.CenterCuspGamma.gammaTorusCoordinate_mkQ
#print axioms W4W1.CenterCuspGamma.gammaTorusCoordinate_mkQ
#check W4W1.CenterCuspGamma.gammaTorusCoordinate_monodromy
#print axioms W4W1.CenterCuspGamma.gammaTorusCoordinate_monodromy
#check W4W1.CenterCuspGamma.gammaTorusCoordinate_monodromy_symm
#print axioms W4W1.CenterCuspGamma.gammaTorusCoordinate_monodromy_symm
#check W4W1.CenterCuspGamma.gammaTorusCoordinate_monodromy_zpow
#print axioms W4W1.CenterCuspGamma.gammaTorusCoordinate_monodromy_zpow
#check W4W1.CenterCuspGamma.cuspGammaCoordinate
#print axioms W4W1.CenterCuspGamma.cuspGammaCoordinate
#check W4W1.CenterCuspGamma.cuspGammaCoordinate_mk
#print axioms W4W1.CenterCuspGamma.cuspGammaCoordinate_mk
#check W4W1.CenterCuspGamma.gammaTorusCoordinate_windingShift
#print axioms W4W1.CenterCuspGamma.gammaTorusCoordinate_windingShift
#check W4W1.CenterCuspGamma.cuspGammaCoordinate_gammaShear
#print axioms W4W1.CenterCuspGamma.cuspGammaCoordinate_gammaShear
#check W4W1.CenterCuspGamma.gammaShearMap
#print axioms W4W1.CenterCuspGamma.gammaShearMap
#check W4W1.CenterCuspGamma.cuspGammaCoordinate_comp_gammaShear
#print axioms W4W1.CenterCuspGamma.cuspGammaCoordinate_comp_gammaShear
#check W4W1.CenterCuspBase.monodromy
#print axioms W4W1.CenterCuspBase.monodromy
#check W4W1.CenterCuspBase.Boundary
#print axioms W4W1.CenterCuspBase.Boundary
#check W4W1.CenterCuspBase.basepoint
#print axioms W4W1.CenterCuspBase.basepoint
#check W4W1.CenterCuspBase.baseLoop
#print axioms W4W1.CenterCuspBase.baseLoop
#check W4W1.CenterCuspBase.baseLoop_apply
#print axioms W4W1.CenterCuspBase.baseLoop_apply
#check W4W1.CenterCuspBase.exponentialDisc
#print axioms W4W1.CenterCuspBase.exponentialDisc
#check W4W1.CenterCuspBase.exponentialDisc_continuous
#print axioms W4W1.CenterCuspBase.exponentialDisc_continuous
#check W4W1.CenterCuspBase.baseDiscPoint
#print axioms W4W1.CenterCuspBase.baseDiscPoint
#check W4W1.CenterCuspBase.baseDiscLoop
#print axioms W4W1.CenterCuspBase.baseDiscLoop
#check W4W1.CenterCuspBase.boundaryToFilling_baseLoop_apply
#print axioms W4W1.CenterCuspBase.boundaryToFilling_baseLoop_apply
#check W4W1.CenterCuspBase.fillingBaseLoopContraction
#print axioms W4W1.CenterCuspBase.fillingBaseLoopContraction
#check W4W1.CenterCuspBase.boundaryFillingHomologyMap_baseLoop_eq_zero
#print axioms W4W1.CenterCuspBase.boundaryFillingHomologyMap_baseLoop_eq_zero
#check W4W1.CenterCuspBase.monodromy_zero
#print axioms W4W1.CenterCuspBase.monodromy_zero
#check W4W1.CenterCuspBase.reflUnit_pow_one
#print axioms W4W1.CenterCuspBase.reflUnit_pow_one
#check W4W1.CenterCuspBase.unitProductCover
#print axioms W4W1.CenterCuspBase.unitProductCover
#check W4W1.CenterCuspBase.zeroFibreMap
#print axioms W4W1.CenterCuspBase.zeroFibreMap
#check W4W1.CenterCuspBase.zeroFibreMap_equivariant
#print axioms W4W1.CenterCuspBase.zeroFibreMap_equivariant
#check W4W1.CenterCuspBase.zeroBoundaryMap
#print axioms W4W1.CenterCuspBase.zeroBoundaryMap
#check W4W1.CenterCuspBase.unitBaseClass
#print axioms W4W1.CenterCuspBase.unitBaseClass
#check W4W1.CenterCuspBase.circleToUnitProduct
#print axioms W4W1.CenterCuspBase.circleToUnitProduct
#check W4W1.CenterCuspBase.loopHomologyClass_eq_of_apply_eq
#print axioms W4W1.CenterCuspBase.loopHomologyClass_eq_of_apply_eq
#check W4W1.CenterCuspBase.zeroBoundary_productCover_positiveLoop_apply
#print axioms W4W1.CenterCuspBase.zeroBoundary_productCover_positiveLoop_apply
#check W4W1.CenterCuspBase.zeroBoundaryMap_unitBaseClass
#print axioms W4W1.CenterCuspBase.zeroBoundaryMap_unitBaseClass
#check W4W1.CenterCuspBase.unitBaseClass_wang
#print axioms W4W1.CenterCuspBase.unitBaseClass_wang
#check W4W1.CenterCuspBase.baseLoop_wang
#print axioms W4W1.CenterCuspBase.baseLoop_wang
#check W4W1.CenterCuspBase.cuspCapGeneratorKernel
#print axioms W4W1.CenterCuspBase.cuspCapGeneratorKernel
#check W4W1.CenterCuspBase.cuspCapGenerator
#print axioms W4W1.CenterCuspBase.cuspCapGenerator
#check W4W1.CenterCuspBase.boundaryKernelZeroGenerator_val
#print axioms W4W1.CenterCuspBase.boundaryKernelZeroGenerator_val
#check W4W1.CenterCuspBase.cuspCapGenerator_wang
#print axioms W4W1.CenterCuspBase.cuspCapGenerator_wang
#check W4W1.CenterCuspBase.baseLoop_class_eq_cuspCapGenerator
#print axioms W4W1.CenterCuspBase.baseLoop_class_eq_cuspCapGenerator
#check W4W1.CenterResidualCharacter.ResidualBoundaryCokernel
#print axioms W4W1.CenterResidualCharacter.ResidualBoundaryCokernel
#check W4W1.CenterResidualCharacter.ResidualGroup
#print axioms W4W1.CenterResidualCharacter.ResidualGroup
#check W4W1.CenterResidualCharacter.residualQuotient
#print axioms W4W1.CenterResidualCharacter.residualQuotient
#check W4W1.CenterResidualCharacter.residualLatticeAddHom
#print axioms W4W1.CenterResidualCharacter.residualLatticeAddHom
#check W4W1.CenterResidualCharacter.residualLatticeHom
#print axioms W4W1.CenterResidualCharacter.residualLatticeHom
#check W4W1.CenterResidualCharacter.residualX
#print axioms W4W1.CenterResidualCharacter.residualX
#check W4W1.CenterResidualCharacter.residualY
#print axioms W4W1.CenterResidualCharacter.residualY
#check W4W1.CenterResidualCharacter.residualC
#print axioms W4W1.CenterResidualCharacter.residualC
#check W4W1.CenterResidualCharacter.residualQuotient_relationMap
#print axioms W4W1.CenterResidualCharacter.residualQuotient_relationMap
#check W4W1.CenterResidualCharacter.residualX_cube
#print axioms W4W1.CenterResidualCharacter.residualX_cube
#check W4W1.CenterResidualCharacter.residualY_fourth
#print axioms W4W1.CenterResidualCharacter.residualY_fourth
#check W4W1.CenterResidualCharacter.residualX_mul_residualY
#print axioms W4W1.CenterResidualCharacter.residualX_mul_residualY
#check W4W1.CenterResidualCharacter.residualFreeHom
#print axioms W4W1.CenterResidualCharacter.residualFreeHom
#check W4W1.CenterResidualCharacter.residualFreeHom_false
#print axioms W4W1.CenterResidualCharacter.residualFreeHom_false
#check W4W1.CenterResidualCharacter.residualFreeHom_true
#print axioms W4W1.CenterResidualCharacter.residualFreeHom_true
#check W4W1.CenterResidualCharacter.residualLatticeHom_apply
#print axioms W4W1.CenterResidualCharacter.residualLatticeHom_apply
#check W4W1.CenterResidualCharacter.residualLatticeHom_eq_residualC_zpow
#print axioms W4W1.CenterResidualCharacter.residualLatticeHom_eq_residualC_zpow
#check W4W1.CenterResidualCharacter.gamma_sourceFreeLatticeAction
#print axioms W4W1.CenterResidualCharacter.gamma_sourceFreeLatticeAction
#check W4W1.CenterResidualCharacter.residualLatticeHom_action
#print axioms W4W1.CenterResidualCharacter.residualLatticeHom_action
#check W4W1.CenterResidualCharacter.residualSemidirect_compatible
#print axioms W4W1.CenterResidualCharacter.residualSemidirect_compatible
#check W4W1.CenterResidualCharacter.residualSemidirectHom
#print axioms W4W1.CenterResidualCharacter.residualSemidirectHom
#check W4W1.CenterResidualCharacter.residualSemidirectHom_apply
#print axioms W4W1.CenterResidualCharacter.residualSemidirectHom_apply
#check W4W1.CenterResidualCharacter.residualSemidirectHom_inl
#print axioms W4W1.CenterResidualCharacter.residualSemidirectHom_inl
#check W4W1.CenterResidualCharacter.residualSemidirectHom_inr
#print axioms W4W1.CenterResidualCharacter.residualSemidirectHom_inr
#check W4W1.CenterResidualCharacter.residualSemidirectHom_surjective
#print axioms W4W1.CenterResidualCharacter.residualSemidirectHom_surjective
#check W4W1.CenterResidualCharacter.specialRegularResidualCharacter
#print axioms W4W1.CenterResidualCharacter.specialRegularResidualCharacter
#check W4W1.CenterResidualCharacter.specialRegularResidualCharacter_surjective
#print axioms W4W1.CenterResidualCharacter.specialRegularResidualCharacter_surjective
#check W4W1.CenterResidualCharacter.h1CharacterOfPi1
#print axioms W4W1.CenterResidualCharacter.h1CharacterOfPi1
#check W4W1.CenterResidualCharacter.h1CharacterOfPi1_loop
#print axioms W4W1.CenterResidualCharacter.h1CharacterOfPi1_loop
#check W4W1.CenterResidualCharacter.pi1_ker_le_of_h1_ker_le
#print axioms W4W1.CenterResidualCharacter.pi1_ker_le_of_h1_ker_le
#check W4W1.CenterResidualCharacter.specialRegularFamilyPathConnectedSpace
#print axioms W4W1.CenterResidualCharacter.specialRegularFamilyPathConnectedSpace
#check W4W1.CenterResidualCharacter.regularResidualH1
#print axioms W4W1.CenterResidualCharacter.regularResidualH1
#check W4W1.CenterResidualCharacter.boundaryResidualH1
#print axioms W4W1.CenterResidualCharacter.boundaryResidualH1
#check W4W1.CenterResidualCharacter.chargedCuspBoundaryResidualH1
#print axioms W4W1.CenterResidualCharacter.chargedCuspBoundaryResidualH1
#check W4W1.CenterResidualCharacter.cuspCapKernelEquivZ
#print axioms W4W1.CenterResidualCharacter.cuspCapKernelEquivZ
#check W4W1.CenterResidualCharacter.cuspCapGenerator
#print axioms W4W1.CenterResidualCharacter.cuspCapGenerator
#check W4W1.CenterResidualCharacter.ellipticCapKernelEquivZ
#print axioms W4W1.CenterResidualCharacter.ellipticCapKernelEquivZ
#check W4W1.CenterResidualCharacter.ellipticCapGenerator
#print axioms W4W1.CenterResidualCharacter.ellipticCapGenerator
#check W4W1.CenterResidualCharacter.eq_equiv_smul_generator
#print axioms W4W1.CenterResidualCharacter.eq_equiv_smul_generator
#check W4W1.CenterResidualCharacter.ker_le_of_cyclic_generator_zero
#print axioms W4W1.CenterResidualCharacter.ker_le_of_cyclic_generator_zero
#check W4W1.CenterResidualCharacter.cuspFillingH1_kernel_le_chargedResidual_kernel_of_generator
#print axioms W4W1.CenterResidualCharacter.cuspFillingH1_kernel_le_chargedResidual_kernel_of_generator
#check W4W1.CenterResidualCharacter.ellipticFillingH1_kernel_le_residual_kernel_of_generator
#print axioms W4W1.CenterResidualCharacter.ellipticFillingH1_kernel_le_residual_kernel_of_generator
#check W4W1.CenterResidualCharacter.specialRegularResidualCharacterAt
#print axioms W4W1.CenterResidualCharacter.specialRegularResidualCharacterAt
#check W4W1.CenterResidualCharacter.specialRegularResidualCharacter_lattice
#print axioms W4W1.CenterResidualCharacter.specialRegularResidualCharacter_lattice
#check W4W1.CenterResidualCharacter.specialRegularResidualCharacter_epsilon
#print axioms W4W1.CenterResidualCharacter.specialRegularResidualCharacter_epsilon
#check W4W1.CenterResidualCharacter.specialRegularResidualCharacter_meridian
#print axioms W4W1.CenterResidualCharacter.specialRegularResidualCharacter_meridian
#check W4W1.CenterResidualCharacter.LocalOverlap
#print axioms W4W1.CenterResidualCharacter.LocalOverlap
#check W4W1.CenterResidualCharacter.localOverlap_source_eq_original
#print axioms W4W1.CenterResidualCharacter.localOverlap_source_eq_original
#check W4W1.CenterResidualCharacter.originalOverlapSource_iff_patchHomeomorph_mem_regular
#print axioms W4W1.CenterResidualCharacter.originalOverlapSource_iff_patchHomeomorph_mem_regular
#check W4W1.CenterResidualCharacter.originalOverlapSourceHomeomorph
#print axioms W4W1.CenterResidualCharacter.originalOverlapSourceHomeomorph
#check W4W1.CenterResidualCharacter.localOverlapHomeomorph
#print axioms W4W1.CenterResidualCharacter.localOverlapHomeomorph
#check W4W1.CenterResidualCharacter.localOverlapHomeomorph_filling
#print axioms W4W1.CenterResidualCharacter.localOverlapHomeomorph_filling
#check W4W1.CenterResidualCharacter.localOverlapToFilling
#print axioms W4W1.CenterResidualCharacter.localOverlapToFilling
#check W4W1.CenterResidualCharacter.localOverlapToRegular
#print axioms W4W1.CenterResidualCharacter.localOverlapToRegular
#check W4W1.CenterResidualCharacter.localOverlapFillingHom
#print axioms W4W1.CenterResidualCharacter.localOverlapFillingHom
#check W4W1.CenterResidualCharacter.originalOverlapFillingHomAt
#print axioms W4W1.CenterResidualCharacter.originalOverlapFillingHomAt
#check W4W1.CenterResidualCharacter.originalOverlapFillingHomAt_surjective
#print axioms W4W1.CenterResidualCharacter.originalOverlapFillingHomAt_surjective
#check W4W1.CenterResidualCharacter.localOverlapFillingHom_naturality
#print axioms W4W1.CenterResidualCharacter.localOverlapFillingHom_naturality
#check W4W1.CenterResidualCharacter.localOverlapFillingHom_surjective
#print axioms W4W1.CenterResidualCharacter.localOverlapFillingHom_surjective
#check W4W1.CenterResidualCharacter.localOverlapRegularHom
#print axioms W4W1.CenterResidualCharacter.localOverlapRegularHom
#check W4W1.CenterResidualCharacter.overlapResidualCharacter
#print axioms W4W1.CenterResidualCharacter.overlapResidualCharacter
#check W4W1.CenterResidualCharacter.FillingKernelCompatibility
#print axioms W4W1.CenterResidualCharacter.FillingKernelCompatibility
#check W4W1.CenterResidualCharacter.descendHomOfSurjective
#print axioms W4W1.CenterResidualCharacter.descendHomOfSurjective
#check W4W1.CenterResidualCharacter.fibre_constant_of_ker_le
#print axioms W4W1.CenterResidualCharacter.fibre_constant_of_ker_le
#check W4W1.CenterResidualCharacter.descendHomOfSurjective_comp
#print axioms W4W1.CenterResidualCharacter.descendHomOfSurjective_comp
#check W4W1.CenterResidualCharacter.fillingResidualCharacter
#print axioms W4W1.CenterResidualCharacter.fillingResidualCharacter
#check W4W1.CenterResidualCharacter.fillingResidualCharacter_comp_overlap
#print axioms W4W1.CenterResidualCharacter.fillingResidualCharacter_comp_overlap
#check W4W1.CenterResidualCharacter.residualBoundaryCokernelEquivZMod
#print axioms W4W1.CenterResidualCharacter.residualBoundaryCokernelEquivZMod
#check W4W1.CenterResidualCharacter.residualBoundaryCokernel_subsingleton_iff
#print axioms W4W1.CenterResidualCharacter.residualBoundaryCokernel_subsingleton_iff
#check W4W1.CenterResidualCharacter.residualBoundaryCokernel_subsingleton_of_simplyConnected_of_character
#print axioms W4W1.CenterResidualCharacter.residualBoundaryCokernel_subsingleton_of_simplyConnected_of_character
#check W4W1.CenterResidualCharacter.ell_eq_zero_of_simplyConnected_of_character
#print axioms W4W1.CenterResidualCharacter.ell_eq_zero_of_simplyConnected_of_character
#check W4W1.CenterResidualCharacter.w3_of_simplyConnected_of_character
#print axioms W4W1.CenterResidualCharacter.w3_of_simplyConnected_of_character
#check W4W1.CenterResidualCharacter.w2_to_w3_of_character
#print axioms W4W1.CenterResidualCharacter.w2_to_w3_of_character
#check W4W1.CenterCuspResidual.D
#print axioms W4W1.CenterCuspResidual.D
#check W4W1.CenterCuspResidual.regularMarkedBase
#print axioms W4W1.CenterCuspResidual.regularMarkedBase
#check W4W1.CenterCuspResidual.regularMarkedBase_eq_planeInverse
#print axioms W4W1.CenterCuspResidual.regularMarkedBase_eq_planeInverse
#check W4W1.CenterCuspResidual.regularOuterTail
#print axioms W4W1.CenterCuspResidual.regularOuterTail
#check W4W1.CenterCuspResidual.regularOuterToMarked
#print axioms W4W1.CenterCuspResidual.regularOuterToMarked
#check W4W1.CenterCuspResidual.planeRegularSectionMap
#print axioms W4W1.CenterCuspResidual.planeRegularSectionMap
#check W4W1.CenterCuspResidual.planeRegularSectionMap_basepoint
#print axioms W4W1.CenterCuspResidual.planeRegularSectionMap_basepoint
#check W4W1.CenterCuspResidual.planeRegularSectionHom
#print axioms W4W1.CenterCuspResidual.planeRegularSectionHom
#check W4W1.CenterCuspResidual.planeRegularSectionHom_meridian
#print axioms W4W1.CenterCuspResidual.planeRegularSectionHom_meridian
#check W4W1.CenterCuspResidual.planeRegularSectionHom_positiveOuter
#print axioms W4W1.CenterCuspResidual.planeRegularSectionHom_positiveOuter
#check W4W1.CenterCuspResidual.specialRegularResidualCharacter_planePositiveOuter
#print axioms W4W1.CenterCuspResidual.specialRegularResidualCharacter_planePositiveOuter
#check W4W1.CenterCuspResidual.planeClockwiseOuterFamilyLoop
#print axioms W4W1.CenterCuspResidual.planeClockwiseOuterFamilyLoop
#check W4W1.CenterCuspResidual.planeClockwiseOuterFamilyLoop_class
#print axioms W4W1.CenterCuspResidual.planeClockwiseOuterFamilyLoop_class
#check W4W1.CenterCuspResidual.regularResidualH1_planeClockwiseOuter
#print axioms W4W1.CenterCuspResidual.regularResidualH1_planeClockwiseOuter
#check W4W1.CenterCuspResidual.zeroSectionOuterClockwiseLoop
#print axioms W4W1.CenterCuspResidual.zeroSectionOuterClockwiseLoop
#check W4W1.CenterCuspResidual.planeSection_outerClockwise_path
#print axioms W4W1.CenterCuspResidual.planeSection_outerClockwise_path
#check W4W1.CenterCuspResidual.loopHomologyClass_cast
#print axioms W4W1.CenterCuspResidual.loopHomologyClass_cast
#check W4W1.CenterCuspResidual.plane_positiveOuter_symm_homology_eq_outerClockwise
#print axioms W4W1.CenterCuspResidual.plane_positiveOuter_symm_homology_eq_outerClockwise
#check W4W1.CenterCuspResidual.planeClockwiseOuter_homology_eq_zeroSection
#print axioms W4W1.CenterCuspResidual.planeClockwiseOuter_homology_eq_zeroSection
#check W4W1.CenterCuspResidual.regularResidualH1_zeroSectionOuterClockwise
#print axioms W4W1.CenterCuspResidual.regularResidualH1_zeroSectionOuterClockwise
#check W4W1.CenterCuspResidual.normalizedBoundaryMap_baseLoop_apply
#print axioms W4W1.CenterCuspResidual.normalizedBoundaryMap_baseLoop_apply
#check W4W1.CenterCuspResidual.centerReverse_cuspCapGenerator_val
#print axioms W4W1.CenterCuspResidual.centerReverse_cuspCapGenerator_val
#check W4W1.CenterCuspResidual.normalizedBoundaryMap_baseLoop_endpoint
#print axioms W4W1.CenterCuspResidual.normalizedBoundaryMap_baseLoop_endpoint
#check W4W1.CenterCuspResidual.normalizedBoundaryBaseLoop
#print axioms W4W1.CenterCuspResidual.normalizedBoundaryBaseLoop
#check W4W1.CenterCuspResidual.normalizedBoundaryBaseLoop_eq_zeroSectionOuterClockwise
#print axioms W4W1.CenterCuspResidual.normalizedBoundaryBaseLoop_eq_zeroSectionOuterClockwise
#check W4W1.CenterCuspResidual.boundaryResidualH1_cuspCapGenerator_unsheared
#print axioms W4W1.CenterCuspResidual.boundaryResidualH1_cuspCapGenerator_unsheared
#check W4W1.CenterCuspResidual.loopHomologyClass_conjugate
#print axioms W4W1.CenterCuspResidual.loopHomologyClass_conjugate
#check W4W1.CenterCuspResidual.h1CharacterOfPi1_loop_at
#print axioms W4W1.CenterCuspResidual.h1CharacterOfPi1_loop_at
#check W4W1.CenterCuspResidual.gammaWindingRealPath
#print axioms W4W1.CenterCuspResidual.gammaWindingRealPath
#check W4W1.CenterCuspResidual.gammaWindingTorusLoop
#print axioms W4W1.CenterCuspResidual.gammaWindingTorusLoop
#check W4W1.CenterCuspResidual.gammaWindingTorusLoop_monodromy
#print axioms W4W1.CenterCuspResidual.gammaWindingTorusLoop_monodromy
#check W4W1.CenterCuspResidual.gammaWindingTorusLoop_class
#print axioms W4W1.CenterCuspResidual.gammaWindingTorusLoop_class
#check W4W1.CenterCuspResidual.cuspGammaFibreLoop
#print axioms W4W1.CenterCuspResidual.cuspGammaFibreLoop
#check W4W1.CenterCuspResidual.cuspRegularLift
#print axioms W4W1.CenterCuspResidual.cuspRegularLift
#check W4W1.CenterCuspResidual.regularFibreInclusionAtCuspLift
#print axioms W4W1.CenterCuspResidual.regularFibreInclusionAtCuspLift
#check W4W1.CenterCuspResidual.normalizedGammaFibreLoop
#print axioms W4W1.CenterCuspResidual.normalizedGammaFibreLoop
#check W4W1.CenterCuspResidual.normalizedBoundaryMap_cuspGammaFibreLoop_apply
#print axioms W4W1.CenterCuspResidual.normalizedBoundaryMap_cuspGammaFibreLoop_apply
#check W4W1.CenterCuspResidual.cuspLiftToMarkedLift
#print axioms W4W1.CenterCuspResidual.cuspLiftToMarkedLift
#check W4W1.CenterCuspResidual.cuspFibreToMarkedPath
#print axioms W4W1.CenterCuspResidual.cuspFibreToMarkedPath
#check W4W1.CenterCuspResidual.normalizedGammaFibreLoop_class
#print axioms W4W1.CenterCuspResidual.normalizedGammaFibreLoop_class
#check W4W1.CenterCuspResidual.normalizedGammaFibreLoop_rebased_class
#print axioms W4W1.CenterCuspResidual.normalizedGammaFibreLoop_rebased_class
#check W4W1.CenterCuspResidual.regularResidualH1_normalizedGammaFibreLoop
#print axioms W4W1.CenterCuspResidual.regularResidualH1_normalizedGammaFibreLoop
#check W4W1.CenterCuspResidual.gammaShear_basepoint
#print axioms W4W1.CenterCuspResidual.gammaShear_basepoint
#check W4W1.CenterCuspResidual.shearedBaseLoop
#print axioms W4W1.CenterCuspResidual.shearedBaseLoop
#check W4W1.CenterCuspResidual.cuspShearSquare
#print axioms W4W1.CenterCuspResidual.cuspShearSquare
#check W4W1.CenterCuspResidual.squareDiagonalPath
#print axioms W4W1.CenterCuspResidual.squareDiagonalPath
#check W4W1.CenterCuspResidual.squareLeftTopPath
#print axioms W4W1.CenterCuspResidual.squareLeftTopPath
#check W4W1.CenterCuspResidual.basepoint_eq_cuspShearSquare_zero_zero
#print axioms W4W1.CenterCuspResidual.basepoint_eq_cuspShearSquare_zero_zero
#check W4W1.CenterCuspResidual.basepoint_eq_cuspShearSquare_zero_one
#print axioms W4W1.CenterCuspResidual.basepoint_eq_cuspShearSquare_zero_one
#check W4W1.CenterCuspResidual.basepoint_eq_cuspShearSquare_one_one
#print axioms W4W1.CenterCuspResidual.basepoint_eq_cuspShearSquare_one_one
#check W4W1.CenterCuspResidual.squareDiagonalBoundaryLoop
#print axioms W4W1.CenterCuspResidual.squareDiagonalBoundaryLoop
#check W4W1.CenterCuspResidual.squareLeftBoundaryLoop
#print axioms W4W1.CenterCuspResidual.squareLeftBoundaryLoop
#check W4W1.CenterCuspResidual.squareTopBoundaryLoop
#print axioms W4W1.CenterCuspResidual.squareTopBoundaryLoop
#check W4W1.CenterCuspResidual.squareLeftTopBoundaryLoop
#print axioms W4W1.CenterCuspResidual.squareLeftTopBoundaryLoop
#check W4W1.CenterCuspResidual.cuspShearSquare_diagonal
#print axioms W4W1.CenterCuspResidual.cuspShearSquare_diagonal
#check W4W1.CenterCuspResidual.cuspShearSquare_left
#print axioms W4W1.CenterCuspResidual.cuspShearSquare_left
#check W4W1.CenterCuspResidual.cuspShearSquare_top
#print axioms W4W1.CenterCuspResidual.cuspShearSquare_top
#check W4W1.CenterCuspResidual.cuspShearSquare_leftTop
#print axioms W4W1.CenterCuspResidual.cuspShearSquare_leftTop
#check W4W1.CenterCuspResidual.shearedBaseLoop_homotopic_fibre_trans_base
#print axioms W4W1.CenterCuspResidual.shearedBaseLoop_homotopic_fibre_trans_base
#check W4W1.CenterCuspResidual.shearedBaseLoop_homology
#print axioms W4W1.CenterCuspResidual.shearedBaseLoop_homology
#check W4W1.CenterCuspResidual.normalizedBoundaryMap_cuspGammaFibreLoop_endpoint
#print axioms W4W1.CenterCuspResidual.normalizedBoundaryMap_cuspGammaFibreLoop_endpoint
#check W4W1.CenterCuspResidual.normalizedBoundaryGammaFibreLoop
#print axioms W4W1.CenterCuspResidual.normalizedBoundaryGammaFibreLoop
#check W4W1.CenterCuspResidual.normalizedBoundaryGammaFibreLoop_eq
#print axioms W4W1.CenterCuspResidual.normalizedBoundaryGammaFibreLoop_eq
#check W4W1.CenterCuspResidual.boundaryResidualH1_cuspGammaFibreLoop
#print axioms W4W1.CenterCuspResidual.boundaryResidualH1_cuspGammaFibreLoop
#check W4W1.CenterCuspResidual.chargedCuspBoundaryResidualH1_cuspCapGenerator
#print axioms W4W1.CenterCuspResidual.chargedCuspBoundaryResidualH1_cuspCapGenerator
#check W4W1.CenterCuspResidual.cuspFillingH1_kernel_le_chargedResidual_kernel
#print axioms W4W1.CenterCuspResidual.cuspFillingH1_kernel_le_chargedResidual_kernel
#check W4W1.CenterPeriodicLoop.periodicScaledLoop
#print axioms W4W1.CenterPeriodicLoop.periodicScaledLoop
#check W4W1.CenterPeriodicLoop.periodicScaledLoop_apply
#print axioms W4W1.CenterPeriodicLoop.periodicScaledLoop_apply
#check W4W1.CenterPeriodicLoop.periodicScaledLoop_zero
#print axioms W4W1.CenterPeriodicLoop.periodicScaledLoop_zero
#check W4W1.CenterPeriodicLoop.periodicScaledLoop_one
#print axioms W4W1.CenterPeriodicLoop.periodicScaledLoop_one
#check W4W1.CenterPeriodicLoop.periodicScaledLoop_succ_homotopic
#print axioms W4W1.CenterPeriodicLoop.periodicScaledLoop_succ_homotopic
#check W4W1.CenterPeriodicLoop.loopHomologyClass_periodicScaledLoop
#print axioms W4W1.CenterPeriodicLoop.loopHomologyClass_periodicScaledLoop
#check W4W1.CenterEllipticResidual.RegularData
#print axioms W4W1.CenterEllipticResidual.RegularData
#check W4W1.CenterEllipticResidual.ellipticCapBasepoint
#print axioms W4W1.CenterEllipticResidual.ellipticCapBasepoint
#check W4W1.CenterEllipticResidual.ellipticCapLoop
#print axioms W4W1.CenterEllipticResidual.ellipticCapLoop
#check W4W1.CenterEllipticResidual.ellipticCapLoop_apply
#print axioms W4W1.CenterEllipticResidual.ellipticCapLoop_apply
#check W4W1.CenterEllipticResidual.nativeProductCover_crossInsert_zero
#print axioms W4W1.CenterEllipticResidual.nativeProductCover_crossInsert_zero
#check W4W1.CenterEllipticResidual.ellipticCapGenerator_val_eq_loop
#print axioms W4W1.CenterEllipticResidual.ellipticCapGenerator_val_eq_loop
#check W4W1.CenterEllipticResidual.nativePositiveBaseSection
#print axioms W4W1.CenterEllipticResidual.nativePositiveBaseSection
#check W4W1.CenterEllipticResidual.nativePositiveBaseSection_apply
#print axioms W4W1.CenterEllipticResidual.nativePositiveBaseSection_apply
#check W4W1.CenterEllipticResidual.nativePositiveBaseSection_periodic
#print axioms W4W1.CenterEllipticResidual.nativePositiveBaseSection_periodic
#check W4W1.CenterEllipticResidual.nativePositiveBaseUnitLoop
#print axioms W4W1.CenterEllipticResidual.nativePositiveBaseUnitLoop
#check W4W1.CenterEllipticResidual.nativePositiveBaseSectionSquareMap
#print axioms W4W1.CenterEllipticResidual.nativePositiveBaseSectionSquareMap
#check W4W1.CenterEllipticResidual.nativePositiveBaseSectionSquareMap_apply
#print axioms W4W1.CenterEllipticResidual.nativePositiveBaseSectionSquareMap_apply
#check W4W1.CenterEllipticResidual.nativePositiveBaseSectionSquare
#print axioms W4W1.CenterEllipticResidual.nativePositiveBaseSectionSquare
#check W4W1.CenterEllipticResidual.loopHomologyClass_loopSquare
#print axioms W4W1.CenterEllipticResidual.loopHomologyClass_loopSquare
#check W4W1.CenterEllipticResidual.nativePositiveBaseUnitLoop_homology
#print axioms W4W1.CenterEllipticResidual.nativePositiveBaseUnitLoop_homology
#check W4W1.CenterEllipticResidual.ellipticRegularLift
#print axioms W4W1.CenterEllipticResidual.ellipticRegularLift
#check W4W1.CenterEllipticResidual.ellipticRegularFibreLoop
#print axioms W4W1.CenterEllipticResidual.ellipticRegularFibreLoop
#check W4W1.CenterEllipticResidual.ellipticLiftToMarkedLift
#print axioms W4W1.CenterEllipticResidual.ellipticLiftToMarkedLift
#check W4W1.CenterEllipticResidual.ellipticFibreToMarkedPath
#print axioms W4W1.CenterEllipticResidual.ellipticFibreToMarkedPath
#check W4W1.CenterEllipticResidual.ellipticRegularFibreLoop_class
#print axioms W4W1.CenterEllipticResidual.ellipticRegularFibreLoop_class
#check W4W1.CenterEllipticResidual.ellipticRegularFibreLoop_rebased_class
#print axioms W4W1.CenterEllipticResidual.ellipticRegularFibreLoop_rebased_class
#check W4W1.CenterEllipticResidual.regularResidualH1_ellipticRegularFibreLoop
#print axioms W4W1.CenterEllipticResidual.regularResidualH1_ellipticRegularFibreLoop
#check W4W1.CenterEllipticResidual.regularResidualH1_ellipticThreeFibreLoop
#print axioms W4W1.CenterEllipticResidual.regularResidualH1_ellipticThreeFibreLoop
#check W4W1.CenterEllipticResidual.regularResidualH1_ellipticFourFibreLoop
#print axioms W4W1.CenterEllipticResidual.regularResidualH1_ellipticFourFibreLoop
#check W4W1.CenterEllipticResidual.ellipticRegularBasepoint_eq_linearCapBasepoint
#print axioms W4W1.CenterEllipticResidual.ellipticRegularBasepoint_eq_linearCapBasepoint
#check W4W1.CenterEllipticResidual.linearEllipticCapLoop
#print axioms W4W1.CenterEllipticResidual.linearEllipticCapLoop
#check W4W1.CenterEllipticResidual.linearEllipticCapLoop_apply
#print axioms W4W1.CenterEllipticResidual.linearEllipticCapLoop_apply
#check W4W1.CenterEllipticResidual.nativePositiveBaseSection_zero_eq
#print axioms W4W1.CenterEllipticResidual.nativePositiveBaseSection_zero_eq
#check W4W1.CenterEllipticResidual.ellipticBaseScaledLoop
#print axioms W4W1.CenterEllipticResidual.ellipticBaseScaledLoop
#check W4W1.CenterEllipticResidual.ellipticBaseScaledLoop_homology
#print axioms W4W1.CenterEllipticResidual.ellipticBaseScaledLoop_homology
#check W4W1.CenterEllipticResidual.ellipticBaseScaledLoop_apply
#print axioms W4W1.CenterEllipticResidual.ellipticBaseScaledLoop_apply
#check W4W1.CenterEllipticResidual.ellipticCapSplitSquareMap
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplitSquareMap
#check W4W1.CenterEllipticResidual.ellipticCapSplitSquareMap_apply
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplitSquareMap_apply
#check W4W1.CenterEllipticResidual.ellipticCapSplit_basepoint_zero_zero
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplit_basepoint_zero_zero
#check W4W1.CenterEllipticResidual.ellipticCapSplit_basepoint_zero_one
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplit_basepoint_zero_one
#check W4W1.CenterEllipticResidual.ellipticCapSplit_basepoint_one_one
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplit_basepoint_one_one
#check W4W1.CenterEllipticResidual.ellipticCapSplitDiagonalLoop
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplitDiagonalLoop
#check W4W1.CenterEllipticResidual.ellipticCapSplitLeftLoop
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplitLeftLoop
#check W4W1.CenterEllipticResidual.ellipticCapSplitTopLoop
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplitTopLoop
#check W4W1.CenterEllipticResidual.ellipticCapSplitLeftTopLoop
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplitLeftTopLoop
#check W4W1.CenterEllipticResidual.ellipticCapSplit_diagonal
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplit_diagonal
#check W4W1.CenterEllipticResidual.ellipticCapSplit_left
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplit_left
#check W4W1.CenterEllipticResidual.ellipticCapSplit_top
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplit_top
#check W4W1.CenterEllipticResidual.ellipticCapSplit_leftTop
#print axioms W4W1.CenterEllipticResidual.ellipticCapSplit_leftTop
#check W4W1.CenterEllipticResidual.linearEllipticCapLoop_homotopic_split
#print axioms W4W1.CenterEllipticResidual.linearEllipticCapLoop_homotopic_split
#check W4W1.CenterEllipticResidual.linearEllipticCapLoop_homology
#print axioms W4W1.CenterEllipticResidual.linearEllipticCapLoop_homology
#check W4W1.CenterEllipticResidual.regularResidualH1_markedMeridian
#print axioms W4W1.CenterEllipticResidual.regularResidualH1_markedMeridian
#check W4W1.CenterEllipticResidual.regularResidualH1_ellipticBaseScaledLoop
#print axioms W4W1.CenterEllipticResidual.regularResidualH1_ellipticBaseScaledLoop
#check W4W1.CenterEllipticResidual.regularResidualH1_ellipticThreeBaseScaledLoop
#print axioms W4W1.CenterEllipticResidual.regularResidualH1_ellipticThreeBaseScaledLoop
#check W4W1.CenterEllipticResidual.regularResidualH1_ellipticFourBaseScaledLoop
#print axioms W4W1.CenterEllipticResidual.regularResidualH1_ellipticFourBaseScaledLoop
#check W4W1.CenterEllipticResidual.regularResidualH1_linearEllipticThreeCapLoop
#print axioms W4W1.CenterEllipticResidual.regularResidualH1_linearEllipticThreeCapLoop
#check W4W1.CenterEllipticResidual.regularResidualH1_linearEllipticFourCapLoop
#print axioms W4W1.CenterEllipticResidual.regularResidualH1_linearEllipticFourCapLoop
#check W4W1.CenterEllipticResidual.regularResidualH1_linearEllipticThreeCapLoop_eq_zero
#print axioms W4W1.CenterEllipticResidual.regularResidualH1_linearEllipticThreeCapLoop_eq_zero
#check W4W1.CenterEllipticResidual.regularResidualH1_linearEllipticFourCapLoop_eq_zero
#print axioms W4W1.CenterEllipticResidual.regularResidualH1_linearEllipticFourCapLoop_eq_zero
#check W4W1.CenterEllipticResidual.boundaryResidualH1_ellipticCapGenerator_eq_linearLoop
#print axioms W4W1.CenterEllipticResidual.boundaryResidualH1_ellipticCapGenerator_eq_linearLoop
#check W4W1.CenterEllipticResidual.boundaryResidualH1_ellipticThreeCapGenerator_eq_zero
#print axioms W4W1.CenterEllipticResidual.boundaryResidualH1_ellipticThreeCapGenerator_eq_zero
#check W4W1.CenterEllipticResidual.boundaryResidualH1_ellipticFourCapGenerator_eq_zero
#print axioms W4W1.CenterEllipticResidual.boundaryResidualH1_ellipticFourCapGenerator_eq_zero
#check W4W1.CenterEllipticResidual.ellipticFillingH1_kernel_le_residual_kernel
#print axioms W4W1.CenterEllipticResidual.ellipticFillingH1_kernel_le_residual_kernel
#check W4W1.CenterChargedAssembly.D
#print axioms W4W1.CenterChargedAssembly.D
#check W4W1.CenterChargedAssembly.Space
#print axioms W4W1.CenterChargedAssembly.Space
#check W4W1.CenterChargedAssembly.Puncture
#print axioms W4W1.CenterChargedAssembly.Puncture
#check W4W1.CenterChargedAssembly.Index
#print axioms W4W1.CenterChargedAssembly.Index
#check W4W1.CenterChargedAssembly.liftedPatch
#print axioms W4W1.CenterChargedAssembly.liftedPatch
#check W4W1.CenterChargedAssembly.liftedPatch_isPathConnected
#print axioms W4W1.CenterChargedAssembly.liftedPatch_isPathConnected
#check W4W1.CenterChargedAssembly.liftedPatch_regular_inter_isPathConnected
#print axioms W4W1.CenterChargedAssembly.liftedPatch_regular_inter_isPathConnected
#check W4W1.CenterChargedAssembly.liftedPatch_regular_inter_nonempty
#print axioms W4W1.CenterChargedAssembly.liftedPatch_regular_inter_nonempty
#check W4W1.CenterChargedAssembly.liftedFilling_disjoint
#print axioms W4W1.CenterChargedAssembly.liftedFilling_disjoint
#check W4W1.CenterChargedAssembly.partialPatch
#print axioms W4W1.CenterChargedAssembly.partialPatch
#check W4W1.CenterChargedAssembly.mem_partialPatch
#print axioms W4W1.CenterChargedAssembly.mem_partialPatch
#check W4W1.CenterChargedAssembly.partialPatch_empty
#print axioms W4W1.CenterChargedAssembly.partialPatch_empty
#check W4W1.CenterChargedAssembly.regular_le_partialPatch
#print axioms W4W1.CenterChargedAssembly.regular_le_partialPatch
#check W4W1.CenterChargedAssembly.filling_le_partialPatch
#print axioms W4W1.CenterChargedAssembly.filling_le_partialPatch
#check W4W1.CenterChargedAssembly.partialPatch_mono
#print axioms W4W1.CenterChargedAssembly.partialPatch_mono
#check W4W1.CenterChargedAssembly.partialPatch_insert
#print axioms W4W1.CenterChargedAssembly.partialPatch_insert
#check W4W1.CenterChargedAssembly.partialPatch_le_insert
#print axioms W4W1.CenterChargedAssembly.partialPatch_le_insert
#check W4W1.CenterChargedAssembly.filling_le_partialPatch_insert
#print axioms W4W1.CenterChargedAssembly.filling_le_partialPatch_insert
#check W4W1.CenterChargedAssembly.partialPatch_univ
#print axioms W4W1.CenterChargedAssembly.partialPatch_univ
#check W4W1.CenterChargedAssembly.partialPatch_inter_filling_eq
#print axioms W4W1.CenterChargedAssembly.partialPatch_inter_filling_eq
#check W4W1.CenterChargedAssembly.partialPatch_isPathConnected
#print axioms W4W1.CenterChargedAssembly.partialPatch_isPathConnected
#check W4W1.CenterChargedAssembly.partialPatch_pathConnectedSpace
#print axioms W4W1.CenterChargedAssembly.partialPatch_pathConnectedSpace
#check W4W1.CenterChargedAssembly.attachmentPoint
#print axioms W4W1.CenterChargedAssembly.attachmentPoint
#check W4W1.CenterChargedAssembly.attachmentPoint_mem_regular
#print axioms W4W1.CenterChargedAssembly.attachmentPoint_mem_regular
#check W4W1.CenterChargedAssembly.attachmentPoint_mem_filling
#print axioms W4W1.CenterChargedAssembly.attachmentPoint_mem_filling
#check W4W1.CenterChargedAssembly.attachmentPoint_mem_partialPatch
#print axioms W4W1.CenterChargedAssembly.attachmentPoint_mem_partialPatch
#check W4W1.CenterChargedAssembly.subspacePreimageHomeomorph
#print axioms W4W1.CenterChargedAssembly.subspacePreimageHomeomorph
#check W4W1.CenterChargedAssembly.subspacePreimageInterHomeomorph
#print axioms W4W1.CenterChargedAssembly.subspacePreimageInterHomeomorph
#check W4W1.CenterChargedAssembly.attachmentLeft
#print axioms W4W1.CenterChargedAssembly.attachmentLeft
#check W4W1.CenterChargedAssembly.attachmentRight
#print axioms W4W1.CenterChargedAssembly.attachmentRight
#check W4W1.CenterChargedAssembly.attachmentBase
#print axioms W4W1.CenterChargedAssembly.attachmentBase
#check W4W1.CenterChargedAssembly.attachmentLeft_union_right
#print axioms W4W1.CenterChargedAssembly.attachmentLeft_union_right
#check W4W1.CenterChargedAssembly.attachmentLeft_isPathConnected
#print axioms W4W1.CenterChargedAssembly.attachmentLeft_isPathConnected
#check W4W1.CenterChargedAssembly.attachmentRight_isPathConnected
#print axioms W4W1.CenterChargedAssembly.attachmentRight_isPathConnected
#check W4W1.CenterChargedAssembly.attachment_intersection_eq
#print axioms W4W1.CenterChargedAssembly.attachment_intersection_eq
#check W4W1.CenterChargedAssembly.attachmentIntersection_isPathConnected
#print axioms W4W1.CenterChargedAssembly.attachmentIntersection_isPathConnected
#check W4W1.CenterChargedAssembly.attachmentCover
#print axioms W4W1.CenterChargedAssembly.attachmentCover
#check W4W1.CenterChargedAssembly.attachmentLeftHomeomorph
#print axioms W4W1.CenterChargedAssembly.attachmentLeftHomeomorph
#check W4W1.CenterChargedAssembly.attachmentRightHomeomorph
#print axioms W4W1.CenterChargedAssembly.attachmentRightHomeomorph
#check W4W1.CenterChargedAssembly.attachmentOverlapHomeomorph
#print axioms W4W1.CenterChargedAssembly.attachmentOverlapHomeomorph
#check W4W1.CenterChargedAssembly.fullStageHomeomorph
#print axioms W4W1.CenterChargedAssembly.fullStageHomeomorph
#check W4W1.CenterChargedAssembly.AttachmentGroup
#print axioms W4W1.CenterChargedAssembly.AttachmentGroup
#check W4W1.CenterChargedAssembly.PreviousStageGroup
#print axioms W4W1.CenterChargedAssembly.PreviousStageGroup
#check W4W1.CenterChargedAssembly.FillingLiftedGroup
#print axioms W4W1.CenterChargedAssembly.FillingLiftedGroup
#check W4W1.CenterChargedAssembly.RegularOverlapLifted
#print axioms W4W1.CenterChargedAssembly.RegularOverlapLifted
#check W4W1.CenterChargedAssembly.regularOverlapLiftedPoint
#print axioms W4W1.CenterChargedAssembly.regularOverlapLiftedPoint
#check W4W1.CenterChargedAssembly.RegularOverlapLiftedGroup
#print axioms W4W1.CenterChargedAssembly.RegularOverlapLiftedGroup
#check W4W1.CenterChargedAssembly.previousStageInclusion
#print axioms W4W1.CenterChargedAssembly.previousStageInclusion
#check W4W1.CenterChargedAssembly.overlapFillingLiftedInclusion
#print axioms W4W1.CenterChargedAssembly.overlapFillingLiftedInclusion
#check W4W1.CenterChargedAssembly.previousStageHom
#print axioms W4W1.CenterChargedAssembly.previousStageHom
#check W4W1.CenterChargedAssembly.overlapFillingLiftedHom
#print axioms W4W1.CenterChargedAssembly.overlapFillingLiftedHom
#check W4W1.CenterChargedAssembly.attachmentLeftGroupEquiv
#print axioms W4W1.CenterChargedAssembly.attachmentLeftGroupEquiv
#check W4W1.CenterChargedAssembly.attachmentRightGroupEquiv
#print axioms W4W1.CenterChargedAssembly.attachmentRightGroupEquiv
#check W4W1.CenterChargedAssembly.attachmentOverlapGroupEquiv
#print axioms W4W1.CenterChargedAssembly.attachmentOverlapGroupEquiv
#check W4W1.CenterChargedAssembly.attachmentLeftGroupEquiv_inclusion
#print axioms W4W1.CenterChargedAssembly.attachmentLeftGroupEquiv_inclusion
#check W4W1.CenterChargedAssembly.attachmentRightGroupEquiv_overlap
#print axioms W4W1.CenterChargedAssembly.attachmentRightGroupEquiv_overlap
#check W4W1.CenterChargedAssembly.LocalOverlap
#print axioms W4W1.CenterChargedAssembly.LocalOverlap
#check W4W1.CenterChargedAssembly.localOverlap_source_iff_patchHomeomorph_mem_regular
#print axioms W4W1.CenterChargedAssembly.localOverlap_source_iff_patchHomeomorph_mem_regular
#check W4W1.CenterChargedAssembly.overlapAsFillingSubsetHomeomorph
#print axioms W4W1.CenterChargedAssembly.overlapAsFillingSubsetHomeomorph
#check W4W1.CenterChargedAssembly.localOverlapToLiftedHomeomorph
#print axioms W4W1.CenterChargedAssembly.localOverlapToLiftedHomeomorph
#check W4W1.CenterChargedAssembly.localOverlapToLiftedHomeomorph_val
#print axioms W4W1.CenterChargedAssembly.localOverlapToLiftedHomeomorph_val
#check W4W1.CenterChargedAssembly.localOverlapToFillingPiece
#print axioms W4W1.CenterChargedAssembly.localOverlapToFillingPiece
#check W4W1.CenterChargedAssembly.localOverlap_filling_chart_square
#print axioms W4W1.CenterChargedAssembly.localOverlap_filling_chart_square
#check W4W1.CenterChargedAssembly.localOverlapToRegularPiece
#print axioms W4W1.CenterChargedAssembly.localOverlapToRegularPiece
#check W4W1.CenterChargedAssembly.localOverlap_regular_chart_square
#print axioms W4W1.CenterChargedAssembly.localOverlap_regular_chart_square
#check W4W1.CenterChargedAssembly.native_leftHomologyMap_in_coordinates
#print axioms W4W1.CenterChargedAssembly.native_leftHomologyMap_in_coordinates
#check W4W1.CenterChargedAssembly.zeroLocalOverlapHomeomorph
#print axioms W4W1.CenterChargedAssembly.zeroLocalOverlapHomeomorph
#check W4W1.CenterChargedAssembly.zeroLocalOverlap_filling_square
#print axioms W4W1.CenterChargedAssembly.zeroLocalOverlap_filling_square
#check W4W1.CenterChargedAssembly.zeroLocalOverlap_regular_square
#print axioms W4W1.CenterChargedAssembly.zeroLocalOverlap_regular_square
#check W4W1.CenterChargedAssembly.zeroLocalOverlap_homology_squares
#print axioms W4W1.CenterChargedAssembly.zeroLocalOverlap_homology_squares

#check W4W1.CenterChargedAssembly.nativeZeroRegularInclusion_two_kernel
#print axioms W4W1.CenterChargedAssembly.nativeZeroRegularInclusion_two_kernel

#check W4W1.CenterChargedAssembly.nativeZeroConnectingHomomorphism_four_injective
#print axioms W4W1.CenterChargedAssembly.nativeZeroConnectingHomomorphism_four_injective
#check W4W1.CenterChargedAssembly.nativeZeroFifthBoundary
#print axioms W4W1.CenterChargedAssembly.nativeZeroFifthBoundary
#check W4W1.CenterChargedAssembly.nativeZeroFifthWangCoordinate
#print axioms W4W1.CenterChargedAssembly.nativeZeroFifthWangCoordinate
#check W4W1.CenterChargedAssembly.nativeZeroFifthBoundary_attachment_zero
#print axioms W4W1.CenterChargedAssembly.nativeZeroFifthBoundary_attachment_zero
#check W4W1.CenterChargedAssembly.nativeZeroFifthWangCoordinate_eq_zero
#print axioms W4W1.CenterChargedAssembly.nativeZeroFifthWangCoordinate_eq_zero
#check W4W1.CenterChargedAssembly.nativeZeroFifthWangCoordinate_vanishes
#print axioms W4W1.CenterChargedAssembly.nativeZeroFifthWangCoordinate_vanishes
#check W4W1.CenterChargedAssembly.nativeZeroHomologyFive_subsingleton
#print axioms W4W1.CenterChargedAssembly.nativeZeroHomologyFive_subsingleton
#check W4W1.CenterChargedAssembly.nativeZeroHomologyFourKernelEquiv
#print axioms W4W1.CenterChargedAssembly.nativeZeroHomologyFourKernelEquiv
#check W4W1.CenterChargedAssembly.nativeZeroHomologyFourKernelEquiv_apply
#print axioms W4W1.CenterChargedAssembly.nativeZeroHomologyFourKernelEquiv_apply
#check W4W1.CenterChargedAssembly.nativeZeroHomologyFour_subsingleton
#print axioms W4W1.CenterChargedAssembly.nativeZeroHomologyFour_subsingleton
#check W4W1.CenterChargedAssembly.nativeZeroConnectingRegularKernelEquiv
#print axioms W4W1.CenterChargedAssembly.nativeZeroConnectingRegularKernelEquiv
#check W4W1.CenterChargedAssembly.nativeZeroConnectingRegularKernelEquiv_apply
#print axioms W4W1.CenterChargedAssembly.nativeZeroConnectingRegularKernelEquiv_apply
#check W4W1.CenterChargedAssembly.nativeZeroRegularKernelOldCoordinatesEquiv
#print axioms W4W1.CenterChargedAssembly.nativeZeroRegularKernelOldCoordinatesEquiv
#check W4W1.CenterChargedAssembly.nativeZeroRegularKernelOldCoordinatesEquiv_apply
#print axioms W4W1.CenterChargedAssembly.nativeZeroRegularKernelOldCoordinatesEquiv_apply
#check W4W1.CenterChargedAssembly.nativeZeroRegularKernelOldCoordinatesEquiv_symm_apply
#print axioms W4W1.CenterChargedAssembly.nativeZeroRegularKernelOldCoordinatesEquiv_symm_apply
#check W4W1.CenterChargedAssembly.rebaseCharacter
#print axioms W4W1.CenterChargedAssembly.rebaseCharacter
#check W4W1.CenterChargedAssembly.attachmentLift
#print axioms W4W1.CenterChargedAssembly.attachmentLift
#check W4W1.CenterChargedAssembly.attachmentLift_comp_left
#print axioms W4W1.CenterChargedAssembly.attachmentLift_comp_left
#check W4W1.CenterChargedAssembly.attachmentLift_comp_right
#print axioms W4W1.CenterChargedAssembly.attachmentLift_comp_right
#check W4W1.CenterChargedAssembly.attachmentLift_surjective_of_left
#print axioms W4W1.CenterChargedAssembly.attachmentLift_surjective_of_left
#check W4W1.CenterResidualDescent.inducedH1_comp_apply
#print axioms W4W1.CenterResidualDescent.inducedH1_comp_apply
#check W4W1.CenterResidualDescent.h1CharacterOfPi1_rebased_map
#print axioms W4W1.CenterResidualDescent.h1CharacterOfPi1_rebased_map
#check W4W1.CenterResidualDescent.overlapResidualH1
#print axioms W4W1.CenterResidualDescent.overlapResidualH1
#check W4W1.CenterResidualDescent.overlapFillingH1_kernel_le_residual_kernel
#print axioms W4W1.CenterResidualDescent.overlapFillingH1_kernel_le_residual_kernel
#check W4W1.CenterResidualDescent.localOverlapToBoundary
#print axioms W4W1.CenterResidualDescent.localOverlapToBoundary
#check W4W1.CenterResidualDescent.localOverlapToFilling_eq_overlap_comp
#print axioms W4W1.CenterResidualDescent.localOverlapToFilling_eq_overlap_comp
#check W4W1.CenterResidualDescent.localOverlapToRegular_elliptic_eq_overlap_comp
#print axioms W4W1.CenterResidualDescent.localOverlapToRegular_elliptic_eq_overlap_comp
#check W4W1.CenterResidualDescent.localOverlapPathConnectedSpace
#print axioms W4W1.CenterResidualDescent.localOverlapPathConnectedSpace
#check W4W1.CenterResidualDescent.localResidualH1
#print axioms W4W1.CenterResidualDescent.localResidualH1
#check W4W1.CenterResidualDescent.ellipticLocalFillingH1_kernel_le_residual_kernel
#print axioms W4W1.CenterResidualDescent.ellipticLocalFillingH1_kernel_le_residual_kernel
#check W4W1.CenterResidualDescent.regularResidualH1_localRegular_elliptic
#print axioms W4W1.CenterResidualDescent.regularResidualH1_localRegular_elliptic
#check W4W1.CenterResidualDescent.ellipticFillingKernelCompatibility
#print axioms W4W1.CenterResidualDescent.ellipticFillingKernelCompatibility
#check W4W1.CenterResidualDescent.cuspSpecialRetraction_puncturedPieceShear
#print axioms W4W1.CenterResidualDescent.cuspSpecialRetraction_puncturedPieceShear
#check W4W1.CenterResidualDescent.localCuspShearMap
#print axioms W4W1.CenterResidualDescent.localCuspShearMap
#check W4W1.CenterResidualDescent.localOverlapToRegular_cusp_eq_overlap_comp_shear
#print axioms W4W1.CenterResidualDescent.localOverlapToRegular_cusp_eq_overlap_comp_shear
#check W4W1.CenterResidualDescent.localCuspPuncturedPiece
#print axioms W4W1.CenterResidualDescent.localCuspPuncturedPiece
#check W4W1.CenterResidualDescent.overlapRetraction_localHomeomorph_cusp
#print axioms W4W1.CenterResidualDescent.overlapRetraction_localHomeomorph_cusp
#check W4W1.CenterResidualDescent.localCuspPuncturedPiece_shear
#print axioms W4W1.CenterResidualDescent.localCuspPuncturedPiece_shear
#check W4W1.CenterResidualDescent.overlapRetraction_localCuspShear
#print axioms W4W1.CenterResidualDescent.overlapRetraction_localCuspShear
#check W4W1.CenterResidualDescent.overlapRetraction_comp_localCuspShear
#print axioms W4W1.CenterResidualDescent.overlapRetraction_comp_localCuspShear
#check W4W1.CenterResidualDescent.chargedLocalCuspResidualH1
#print axioms W4W1.CenterResidualDescent.chargedLocalCuspResidualH1
#check W4W1.CenterResidualDescent.cuspLocalFillingH1_kernel_le_chargedResidual_kernel
#print axioms W4W1.CenterResidualDescent.cuspLocalFillingH1_kernel_le_chargedResidual_kernel
#check W4W1.CenterResidualDescent.regularResidualH1_localRegular_cusp
#print axioms W4W1.CenterResidualDescent.regularResidualH1_localRegular_cusp
#check W4W1.CenterResidualDescent.cuspFillingKernelCompatibility
#print axioms W4W1.CenterResidualDescent.cuspFillingKernelCompatibility
#check W4W1.CenterResidualDescent.fillingKernelCompatibility
#print axioms W4W1.CenterResidualDescent.fillingKernelCompatibility
#check W4W1.CenterResidualAssembly.CData
#print axioms W4W1.CenterResidualAssembly.CData
#check W4W1.CenterResidualAssembly.Puncture
#print axioms W4W1.CenterResidualAssembly.Puncture
#check W4W1.CenterResidualAssembly.RawLiftedPatch
#print axioms W4W1.CenterResidualAssembly.RawLiftedPatch
#check W4W1.CenterResidualAssembly.fillingLiftedPoint
#print axioms W4W1.CenterResidualAssembly.fillingLiftedPoint
#check W4W1.CenterResidualAssembly.regularLiftedPoint
#print axioms W4W1.CenterResidualAssembly.regularLiftedPoint
#check W4W1.CenterResidualAssembly.attachmentLocalPoint
#print axioms W4W1.CenterResidualAssembly.attachmentLocalPoint
#check W4W1.CenterResidualAssembly.attachmentLocalPoint_toLifted
#print axioms W4W1.CenterResidualAssembly.attachmentLocalPoint_toLifted
#check W4W1.CenterResidualAssembly.attachmentLocalPoint_filling_chart
#print axioms W4W1.CenterResidualAssembly.attachmentLocalPoint_filling_chart
#check W4W1.CenterResidualAssembly.attachmentRegularPoint
#print axioms W4W1.CenterResidualAssembly.attachmentRegularPoint
#check W4W1.CenterResidualAssembly.attachmentRegularPoint_chart
#print axioms W4W1.CenterResidualAssembly.attachmentRegularPoint_chart
#check W4W1.CenterResidualAssembly.regularPatchInverse_eq_attachmentRegularPoint
#print axioms W4W1.CenterResidualAssembly.regularPatchInverse_eq_attachmentRegularPoint
#check W4W1.CenterResidualAssembly.attachmentTau
#print axioms W4W1.CenterResidualAssembly.attachmentTau
#check W4W1.CenterResidualAssembly.regularPatchToMarkedPath
#print axioms W4W1.CenterResidualAssembly.regularPatchToMarkedPath
#check W4W1.CenterResidualAssembly.regularLiftedResidualCharacter
#print axioms W4W1.CenterResidualAssembly.regularLiftedResidualCharacter
#check W4W1.CenterResidualAssembly.localFillingResidualCharacter
#print axioms W4W1.CenterResidualAssembly.localFillingResidualCharacter
#check W4W1.CenterResidualAssembly.fillingLiftedResidualCharacter
#print axioms W4W1.CenterResidualAssembly.fillingLiftedResidualCharacter
#check W4W1.CenterResidualAssembly.overlapRegularLiftedInclusion
#print axioms W4W1.CenterResidualAssembly.overlapRegularLiftedInclusion
#check W4W1.CenterResidualAssembly.regularPatchInverseMap
#print axioms W4W1.CenterResidualAssembly.regularPatchInverseMap
#check W4W1.CenterResidualAssembly.localOverlapFromLiftedMap
#print axioms W4W1.CenterResidualAssembly.localOverlapFromLiftedMap
#check W4W1.CenterResidualAssembly.regularInclusion
#print axioms W4W1.CenterResidualAssembly.regularInclusion
#check W4W1.CenterResidualAssembly.regularInclusion_injective
#print axioms W4W1.CenterResidualAssembly.regularInclusion_injective
#check W4W1.CenterResidualAssembly.overlapRegularLiftedHom
#print axioms W4W1.CenterResidualAssembly.overlapRegularLiftedHom
#check W4W1.CenterResidualAssembly.overlapToLocalGroupEquiv
#print axioms W4W1.CenterResidualAssembly.overlapToLocalGroupEquiv
#check W4W1.CenterResidualAssembly.fillingLiftedChart_naturality
#print axioms W4W1.CenterResidualAssembly.fillingLiftedChart_naturality
#check W4W1.CenterResidualAssembly.regularLifted_chart_square
#print axioms W4W1.CenterResidualAssembly.regularLifted_chart_square
#check W4W1.CenterResidualAssembly.regularLiftedCharacter_comp_overlap
#print axioms W4W1.CenterResidualAssembly.regularLiftedCharacter_comp_overlap
#check W4W1.CenterResidualAssembly.fillingLiftedCharacter_comp_overlap
#print axioms W4W1.CenterResidualAssembly.fillingLiftedCharacter_comp_overlap
#check W4W1.CenterResidualAssembly.rawLiftedRegularPathConnectedSpace
#print axioms W4W1.CenterResidualAssembly.rawLiftedRegularPathConnectedSpace
#check W4W1.CenterResidualAssembly.regularOverlapLiftedPathConnectedSpace
#print axioms W4W1.CenterResidualAssembly.regularOverlapLiftedPathConnectedSpace
#check W4W1.CenterResidualAssembly.regularLiftedResidualCharacterAt
#print axioms W4W1.CenterResidualAssembly.regularLiftedResidualCharacterAt
#check W4W1.CenterResidualAssembly.regularLiftedResidualH1
#print axioms W4W1.CenterResidualAssembly.regularLiftedResidualH1
#check W4W1.CenterResidualAssembly.regularLiftedResidualCharacterAt_h1
#print axioms W4W1.CenterResidualAssembly.regularLiftedResidualCharacterAt_h1
#check W4W1.CenterResidualAssembly.regularLiftedResidualCharacterAt_surjective
#print axioms W4W1.CenterResidualAssembly.regularLiftedResidualCharacterAt_surjective
#check W4W1.CenterResidualAssembly.monoidHom_eq_of_h1Character_eq
#print axioms W4W1.CenterResidualAssembly.monoidHom_eq_of_h1Character_eq
#check W4W1.CenterResidualAssembly.h1CharacterOfPi1_rebaseCharacter
#print axioms W4W1.CenterResidualAssembly.h1CharacterOfPi1_rebaseCharacter
#check W4W1.CenterResidualAssembly.h1CharacterOfPi1_comp_map
#print axioms W4W1.CenterResidualAssembly.h1CharacterOfPi1_comp_map
#check W4W1.CenterResidualAssembly.stageRegularInclusion
#print axioms W4W1.CenterResidualAssembly.stageRegularInclusion
#check W4W1.CenterResidualAssembly.overlapPreviousStageLiftedInclusion
#print axioms W4W1.CenterResidualAssembly.overlapPreviousStageLiftedInclusion
#check W4W1.CenterResidualAssembly.overlapPreviousStageLiftedHom
#print axioms W4W1.CenterResidualAssembly.overlapPreviousStageLiftedHom
#check W4W1.CenterResidualAssembly.overlapPreviousStageLiftedInclusion_factor
#print axioms W4W1.CenterResidualAssembly.overlapPreviousStageLiftedInclusion_factor
#check W4W1.CenterResidualAssembly.overlapPreviousStageLiftedHom_factor
#print axioms W4W1.CenterResidualAssembly.overlapPreviousStageLiftedHom_factor
#check W4W1.CenterResidualAssembly.attachmentLeftGroupEquiv_overlap
#print axioms W4W1.CenterResidualAssembly.attachmentLeftGroupEquiv_overlap
#check W4W1.CenterResidualAssembly.ExtendsRegular
#print axioms W4W1.CenterResidualAssembly.ExtendsRegular
#check W4W1.CenterResidualAssembly.regularLiftedResidualCharacter_h1
#print axioms W4W1.CenterResidualAssembly.regularLiftedResidualCharacter_h1
#check W4W1.CenterResidualAssembly.stageCharacter_comp_overlap
#print axioms W4W1.CenterResidualAssembly.stageCharacter_comp_overlap
#check W4W1.CenterResidualAssembly.attachmentLeftCharacter
#print axioms W4W1.CenterResidualAssembly.attachmentLeftCharacter
#check W4W1.CenterResidualAssembly.attachmentRightCharacter
#print axioms W4W1.CenterResidualAssembly.attachmentRightCharacter
#check W4W1.CenterResidualAssembly.attachmentCharacters_compatible
#print axioms W4W1.CenterResidualAssembly.attachmentCharacters_compatible
#check W4W1.CenterResidualAssembly.attachResidualCharacter
#print axioms W4W1.CenterResidualAssembly.attachResidualCharacter
#check W4W1.CenterResidualAssembly.attachResidualCharacter_surjective
#print axioms W4W1.CenterResidualAssembly.attachResidualCharacter_surjective
#check W4W1.CenterResidualAssembly.attachResidualCharacter_comp_previousStage
#print axioms W4W1.CenterResidualAssembly.attachResidualCharacter_comp_previousStage
#check W4W1.CenterResidualAssembly.stageRegularInclusion_insert_fundamentalGroup_map
#print axioms W4W1.CenterResidualAssembly.stageRegularInclusion_insert_fundamentalGroup_map
#check W4W1.CenterResidualAssembly.regularToAttachmentLeft
#print axioms W4W1.CenterResidualAssembly.regularToAttachmentLeft
#check W4W1.CenterResidualAssembly.regularToAttachmentLeftHom
#print axioms W4W1.CenterResidualAssembly.regularToAttachmentLeftHom
#check W4W1.CenterResidualAssembly.attachmentLeftGroupEquiv_regular
#print axioms W4W1.CenterResidualAssembly.attachmentLeftGroupEquiv_regular
#check W4W1.CenterResidualAssembly.attachmentInclusionU_regular
#print axioms W4W1.CenterResidualAssembly.attachmentInclusionU_regular
#check W4W1.CenterResidualAssembly.attachResidualCharacter_comp_stageRegular
#print axioms W4W1.CenterResidualAssembly.attachResidualCharacter_comp_stageRegular
#check W4W1.CenterResidualAssembly.attachResidualCharacter_extendsRegular
#print axioms W4W1.CenterResidualAssembly.attachResidualCharacter_extendsRegular
#check W4W1.CenterResidualAssembly.stagePathToAttachment
#print axioms W4W1.CenterResidualAssembly.stagePathToAttachment
#check W4W1.CenterResidualAssembly.rebasedAttachResidualCharacter
#print axioms W4W1.CenterResidualAssembly.rebasedAttachResidualCharacter
#check W4W1.CenterResidualAssembly.rebasedAttachResidualCharacter_surjective
#print axioms W4W1.CenterResidualAssembly.rebasedAttachResidualCharacter_surjective
#check W4W1.CenterResidualAssembly.rebasedAttachResidualCharacter_extendsRegular
#print axioms W4W1.CenterResidualAssembly.rebasedAttachResidualCharacter_extendsRegular
#check W4W1.CenterResidualAssembly.emptyStageHomeomorph
#print axioms W4W1.CenterResidualAssembly.emptyStageHomeomorph
#check W4W1.CenterResidualAssembly.emptyStageTau
#print axioms W4W1.CenterResidualAssembly.emptyStageTau
#check W4W1.CenterResidualAssembly.emptyStageResidualCharacter
#print axioms W4W1.CenterResidualAssembly.emptyStageResidualCharacter
#check W4W1.CenterResidualAssembly.emptyStageResidualCharacter_comp_stageRegular
#print axioms W4W1.CenterResidualAssembly.emptyStageResidualCharacter_comp_stageRegular
#check W4W1.CenterResidualAssembly.emptyStageResidualCharacter_surjective
#print axioms W4W1.CenterResidualAssembly.emptyStageResidualCharacter_surjective
#check W4W1.CenterResidualAssembly.emptyStageResidualCharacter_extendsRegular
#print axioms W4W1.CenterResidualAssembly.emptyStageResidualCharacter_extendsRegular
#check W4W1.CenterResidualAssembly.exists_stageResidualCharacter
#print axioms W4W1.CenterResidualAssembly.exists_stageResidualCharacter
#check W4W1.CenterResidualAssembly.globalRegularBase
#print axioms W4W1.CenterResidualAssembly.globalRegularBase
#check W4W1.CenterResidualAssembly.fullStageBase
#print axioms W4W1.CenterResidualAssembly.fullStageBase
#check W4W1.CenterResidualAssembly.twistedResidualBase
#print axioms W4W1.CenterResidualAssembly.twistedResidualBase
#check W4W1.CenterResidualAssembly.fullStageResidualCharacter
#print axioms W4W1.CenterResidualAssembly.fullStageResidualCharacter
#check W4W1.CenterResidualAssembly.fullStageResidualCharacter_surjective
#print axioms W4W1.CenterResidualAssembly.fullStageResidualCharacter_surjective
#check W4W1.CenterResidualAssembly.twistedResidualCharacter
#print axioms W4W1.CenterResidualAssembly.twistedResidualCharacter
#check W4W1.CenterResidualAssembly.twistedResidualCharacter_surjective
#print axioms W4W1.CenterResidualAssembly.twistedResidualCharacter_surjective
#check W4W1.CenterResidualAssembly.residualBoundaryCokernel_subsingleton_of_twisted_simplyConnected
#print axioms W4W1.CenterResidualAssembly.residualBoundaryCokernel_subsingleton_of_twisted_simplyConnected
#check W4W1.CenterResidualAssembly.ell_eq_zero_of_twisted_simplyConnected
#print axioms W4W1.CenterResidualAssembly.ell_eq_zero_of_twisted_simplyConnected
#check W4W1.CenterResidualAssembly.ell_eq_zero_of_centerSpace_simplyConnected
#print axioms W4W1.CenterResidualAssembly.ell_eq_zero_of_centerSpace_simplyConnected
#check W4W1.CenterResidualAssembly.w3_of_centerSpace_simplyConnected
#print axioms W4W1.CenterResidualAssembly.w3_of_centerSpace_simplyConnected
#check W4W1.CenterResidualAssembly.w2_to_w3
#print axioms W4W1.CenterResidualAssembly.w2_to_w3

/-! ## `W4W1.WorldCircuitCoreB` -/

#check W4W1.WorldCircuit.exists_nativeSphereMap_with_relativeDiskLifting
#print axioms W4W1.WorldCircuit.exists_nativeSphereMap_with_relativeDiskLifting
#check W4W1.WorldCircuit.centerSpace_zero_w1_of_simplyConnected
#print axioms W4W1.WorldCircuit.centerSpace_zero_w1_of_simplyConnected
#check W4W1.WorldCircuit.w2_to_w1
#print axioms W4W1.WorldCircuit.w2_to_w1

/-! ## `W4W1.CenterZeroCompactProductH1` -/

#check W4W1.CenterZeroCompactProductH1.FibreAt
#print axioms W4W1.CenterZeroCompactProductH1.FibreAt
#check W4W1.CenterZeroCompactProductH1.fibreAtCompact
#print axioms W4W1.CenterZeroCompactProductH1.fibreAtCompact
#check W4W1.CenterZeroCompactProductH1.realTorusStronglyLocallyContractible
#print axioms W4W1.CenterZeroCompactProductH1.realTorusStronglyLocallyContractible
#check W4W1.CenterZeroCompactProductH1.fibreAtStronglyLocallyContractible
#print axioms W4W1.CenterZeroCompactProductH1.fibreAtStronglyLocallyContractible
#check W4W1.CenterZeroCompactProductH1.A
#print axioms W4W1.CenterZeroCompactProductH1.A
#check W4W1.CenterZeroCompactProductH1.torusToCompactProductMap
#print axioms W4W1.CenterZeroCompactProductH1.torusToCompactProductMap
#check W4W1.CenterZeroCompactProductH1.torusToCompactProduct_H1_isIso
#print axioms W4W1.CenterZeroCompactProductH1.torusToCompactProduct_H1_isIso
#check W4W1.CenterZeroCompactProductH1.fibreToCompactProduct
#print axioms W4W1.CenterZeroCompactProductH1.fibreToCompactProduct
#check W4W1.CenterZeroCompactProductH1.fibreToCompactProduct_continuous
#print axioms W4W1.CenterZeroCompactProductH1.fibreToCompactProduct_continuous
#check W4W1.CenterZeroCompactProductH1.fibreToCompactProduct_injective
#print axioms W4W1.CenterZeroCompactProductH1.fibreToCompactProduct_injective
#check W4W1.CenterZeroCompactProductH1.fibreToCompactProductMap
#print axioms W4W1.CenterZeroCompactProductH1.fibreToCompactProductMap
#check W4W1.CenterZeroCompactProductH1.fibreToCompactProductMap_isClosedMap
#print axioms W4W1.CenterZeroCompactProductH1.fibreToCompactProductMap_isClosedMap
#check W4W1.CenterZeroCompactProductH1.fibreToCompactProductMap_finite_fibres
#print axioms W4W1.CenterZeroCompactProductH1.fibreToCompactProductMap_finite_fibres
#check W4W1.CenterZeroCompactProductH1.compactProductFibreHomotopyEquiv
#print axioms W4W1.CenterZeroCompactProductH1.compactProductFibreHomotopyEquiv
#check W4W1.CenterZeroCompactProductH1.compactProductFibreHomotopyEquiv_symm_toFun
#print axioms W4W1.CenterZeroCompactProductH1.compactProductFibreHomotopyEquiv_symm_toFun
#check W4W1.CenterZeroCompactProductH1.fibreToCompactProduct_H1_isIso
#print axioms W4W1.CenterZeroCompactProductH1.fibreToCompactProduct_H1_isIso
#check W4W1.CenterZeroCompactProductH1.fibrePointInZeroPatch
#print axioms W4W1.CenterZeroCompactProductH1.fibrePointInZeroPatch
#check W4W1.CenterZeroCompactProductH1.fibrePointInZeroPatch_val
#print axioms W4W1.CenterZeroCompactProductH1.fibrePointInZeroPatch_val
#check W4W1.CenterZeroCompactProductH1.zeroPatchHomeomorph_fibrePoint
#print axioms W4W1.CenterZeroCompactProductH1.zeroPatchHomeomorph_fibrePoint
#check W4W1.CenterZeroCompactProductH1.compactBallPatchPoint_center
#print axioms W4W1.CenterZeroCompactProductH1.compactBallPatchPoint_center
#check W4W1.CenterZeroCompactProductH1.compactProductToZero_fibreToCompactProduct
#print axioms W4W1.CenterZeroCompactProductH1.compactProductToZero_fibreToCompactProduct
#check W4W1.CenterZeroCompactProductH1.fibreToCompactProductMap_comp_compactProductMap
#print axioms W4W1.CenterZeroCompactProductH1.fibreToCompactProductMap_comp_compactProductMap

/-! ## `W4W1.CenterZeroOpenProductChart` -/

#check W4W1.CenterZeroOpenProductChart.ZeroOpenBallPreimage
#print axioms W4W1.CenterZeroOpenProductChart.ZeroOpenBallPreimage
#check W4W1.CenterZeroOpenProductChart.zeroOpenBallToPatch
#print axioms W4W1.CenterZeroOpenProductChart.zeroOpenBallToPatch
#check W4W1.CenterZeroOpenProductChart.zeroOpenBallToPatch_continuous
#print axioms W4W1.CenterZeroOpenProductChart.zeroOpenBallToPatch_continuous
#check W4W1.CenterZeroOpenProductChart.openBallBaseToPatch
#print axioms W4W1.CenterZeroOpenProductChart.openBallBaseToPatch
#check W4W1.CenterZeroOpenProductChart.openBallBaseToPatch_continuous
#print axioms W4W1.CenterZeroOpenProductChart.openBallBaseToPatch_continuous
#check W4W1.CenterZeroOpenProductChart.zeroOpenBallBaseProductHomeomorph
#print axioms W4W1.CenterZeroOpenProductChart.zeroOpenBallBaseProductHomeomorph
#check W4W1.CenterZeroOpenProductChart.zeroOpenBallProductHomeomorph
#print axioms W4W1.CenterZeroOpenProductChart.zeroOpenBallProductHomeomorph
#check W4W1.CenterZeroOpenProductChart.zeroOpenBallStronglyLocallyContractible
#print axioms W4W1.CenterZeroOpenProductChart.zeroOpenBallStronglyLocallyContractible
#check W4W1.CenterZeroOpenProductChart.openProductToCompactProduct
#print axioms W4W1.CenterZeroOpenProductChart.openProductToCompactProduct
#check W4W1.CenterZeroOpenProductChart.openProductToCompactProduct_isOpenEmbedding
#print axioms W4W1.CenterZeroOpenProductChart.openProductToCompactProduct_isOpenEmbedding
#check W4W1.CenterZeroOpenProductChart.zeroOpenBallToCompactProduct
#print axioms W4W1.CenterZeroOpenProductChart.zeroOpenBallToCompactProduct
#check W4W1.CenterZeroOpenProductChart.zeroOpenBallToCompactProduct_isOpenEmbedding
#print axioms W4W1.CenterZeroOpenProductChart.zeroOpenBallToCompactProduct_isOpenEmbedding
#check W4W1.CenterZeroOpenProductChart.zeroOpenBallToCompactProductMap
#print axioms W4W1.CenterZeroOpenProductChart.zeroOpenBallToCompactProductMap

/-! ## `W4W1.CenterZeroCompactSandwichMaps` -/

#check W4W1.CenterZeroCompactSandwichMaps.ZeroPreimageOpen
#print axioms W4W1.CenterZeroCompactSandwichMaps.ZeroPreimageOpen
#check W4W1.CenterZeroCompactSandwichMaps.ZeroPreimage
#print axioms W4W1.CenterZeroCompactSandwichMaps.ZeroPreimage
#check W4W1.CenterZeroCompactSandwichMaps.compactProductToZeroPreimage
#print axioms W4W1.CenterZeroCompactSandwichMaps.compactProductToZeroPreimage
#check W4W1.CenterZeroCompactSandwichMaps.compactProductToZeroPreimage_continuous
#print axioms W4W1.CenterZeroCompactSandwichMaps.compactProductToZeroPreimage_continuous
#check W4W1.CenterZeroCompactSandwichMaps.compactProductToZeroPreimage_injective
#print axioms W4W1.CenterZeroCompactSandwichMaps.compactProductToZeroPreimage_injective
#check W4W1.CenterZeroCompactSandwichMaps.compactProductPreimageMap
#print axioms W4W1.CenterZeroCompactSandwichMaps.compactProductPreimageMap
#check W4W1.CenterZeroCompactSandwichMaps.compactProductPreimageMap_isClosedMap
#print axioms W4W1.CenterZeroCompactSandwichMaps.compactProductPreimageMap_isClosedMap
#check W4W1.CenterZeroCompactSandwichMaps.compactProductPreimageMap_finite_fibres
#print axioms W4W1.CenterZeroCompactSandwichMaps.compactProductPreimageMap_finite_fibres
#check W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallToZeroPreimage
#print axioms W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallToZeroPreimage
#check W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallToZeroPreimage_isOpenEmbedding
#print axioms W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallToZeroPreimage_isOpenEmbedding
#check W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallPreimageMap
#print axioms W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallPreimageMap
#check W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallProductHomeomorph_fst_base
#print axioms W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallProductHomeomorph_fst_base
#check W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallProductHomeomorph_snd
#print axioms W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallProductHomeomorph_snd
#check W4W1.CenterZeroCompactSandwichMaps.compactProductToZeroPreimage_openProduct
#print axioms W4W1.CenterZeroCompactSandwichMaps.compactProductToZeroPreimage_openProduct
#check W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallToCompactProductMap_comp_compactProductPreimageMap
#print axioms W4W1.CenterZeroCompactSandwichMaps.zeroOpenBallToCompactProductMap_comp_compactProductPreimageMap
#check W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimage
#print axioms W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimage
#check W4W1.CenterZeroCompactSandwichMaps.fibreInclusion_mem_zeroPreimage
#print axioms W4W1.CenterZeroCompactSandwichMaps.fibreInclusion_mem_zeroPreimage
#check W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimage_continuous
#print axioms W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimage_continuous
#check W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimageMap
#print axioms W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimageMap
#check W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimage_injective
#print axioms W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimage_injective
#check W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimageMap_isClosedMap
#print axioms W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimageMap_isClosedMap
#check W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimageMap_finite_fibres
#print axioms W4W1.CenterZeroCompactSandwichMaps.fibreToZeroPreimageMap_finite_fibres
#check W4W1.CenterZeroCompactSandwichMaps.fibreToCompactProductMap_comp_compactProductPreimageMap
#print axioms W4W1.CenterZeroCompactSandwichMaps.fibreToCompactProductMap_comp_compactProductPreimageMap
#check W4W1.CenterZeroCompactSandwichMaps.openPullback_compactSandwich
#print axioms W4W1.CenterZeroCompactSandwichMaps.openPullback_compactSandwich

/-! ## `W4W1.CenterZeroOpenFibreH1` -/

#check W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBall
#print axioms W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBall
#check W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBall_continuous
#print axioms W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBall_continuous
#check W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBall_injective
#print axioms W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBall_injective
#check W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBallMap
#print axioms W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBallMap
#check W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBallMap_isClosedMap
#print axioms W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBallMap_isClosedMap
#check W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBallMap_finite_fibres
#print axioms W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBallMap_finite_fibres
#check W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBallMap_comp_zeroOpenBallToCompactProductMap
#print axioms W4W1.CenterZeroOpenFibreH1.fibreToZeroOpenBallMap_comp_zeroOpenBallToCompactProductMap

/-! ## `W4W1.CenterZeroOpenBallHomotopyEquiv` -/

#check W4W1.CenterZeroOpenBallHomotopyEquiv.openBallContractible
#print axioms W4W1.CenterZeroOpenBallHomotopyEquiv.openBallContractible
#check W4W1.CenterZeroOpenBallHomotopyEquiv.zeroOpenBallFibreHomotopyEquiv
#print axioms W4W1.CenterZeroOpenBallHomotopyEquiv.zeroOpenBallFibreHomotopyEquiv
#check W4W1.CenterZeroOpenBallHomotopyEquiv.zeroOpenBallFibreHomotopyEquiv_symm_toFun
#print axioms W4W1.CenterZeroOpenBallHomotopyEquiv.zeroOpenBallFibreHomotopyEquiv_symm_toFun

/-! ## `W4W1.CenterR1ZeroCompactKill` -/

#check W4W1.CenterR1ZeroCompactKill.centerConstant
#print axioms W4W1.CenterR1ZeroCompactKill.centerConstant
#check W4W1.CenterR1ZeroCompactKill.zeroPreimageStronglyLocallyContractible
#print axioms W4W1.CenterR1ZeroCompactKill.zeroPreimageStronglyLocallyContractible
#check W4W1.CenterR1ZeroCompactKill.SmallZeroPreimageOpen
#print axioms W4W1.CenterR1ZeroCompactKill.SmallZeroPreimageOpen
#check W4W1.CenterR1ZeroCompactKill.smallZeroPreimage_le
#print axioms W4W1.CenterR1ZeroCompactKill.smallZeroPreimage_le
#check W4W1.CenterR1ZeroCompactKill.fibreToZeroPreimageMap_eq_induced
#print axioms W4W1.CenterR1ZeroCompactKill.fibreToZeroPreimageMap_eq_induced
#check W4W1.CenterR1ZeroCompactKill.zeroOpenBallPreimageMap_eq_nestedInclusion
#print axioms W4W1.CenterR1ZeroCompactKill.zeroOpenBallPreimageMap_eq_nestedInclusion
#check W4W1.CenterR1ZeroCompactKill.evaluation_zero_implies_fibrePullback_zero
#print axioms W4W1.CenterR1ZeroCompactKill.evaluation_zero_implies_fibrePullback_zero
#check W4W1.CenterR1ZeroCompactKill.evaluation_zero_implies_compactPullback_zero
#print axioms W4W1.CenterR1ZeroCompactKill.evaluation_zero_implies_compactPullback_zero
#check W4W1.CenterR1ZeroCompactKill.evaluation_zero_implies_openBallPullback_zero
#print axioms W4W1.CenterR1ZeroCompactKill.evaluation_zero_implies_openBallPullback_zero
#check W4W1.CenterR1ZeroCompactKill.evaluation_zero_implies_sourceRestriction_zero
#print axioms W4W1.CenterR1ZeroCompactKill.evaluation_zero_implies_sourceRestriction_zero

/-! ## `W4W1.CenterR1ZeroCompactLift` -/

#check W4W1.CenterR1ZeroCompactLift.centerConstant
#print axioms W4W1.CenterR1ZeroCompactLift.centerConstant
#check W4W1.CenterR1ZeroCompactLift.fibreConstant
#print axioms W4W1.CenterR1ZeroCompactLift.fibreConstant
#check W4W1.CenterR1ZeroCompactLift.fibreToZeroOpenBallMap_eq_induced
#print axioms W4W1.CenterR1ZeroCompactLift.fibreToZeroOpenBallMap_eq_induced
#check W4W1.CenterR1ZeroCompactLift.productChartPreimageStronglyLocallyContractible
#print axioms W4W1.CenterR1ZeroCompactLift.productChartPreimageStronglyLocallyContractible
#check W4W1.CenterR1ZeroCompactLift.ProductChartLiftData
#print axioms W4W1.CenterR1ZeroCompactLift.ProductChartLiftData
#check W4W1.CenterR1ZeroCompactLift.productChartLiftData
#print axioms W4W1.CenterR1ZeroCompactLift.productChartLiftData
#check W4W1.CenterR1ZeroCompactLift.exists_productChart_lift
#print axioms W4W1.CenterR1ZeroCompactLift.exists_productChart_lift
#check W4W1.CenterR1ZeroCompactLift.exists_ambientClass_of_productChartClass
#print axioms W4W1.CenterR1ZeroCompactLift.exists_ambientClass_of_productChartClass
#check W4W1.CenterR1ZeroCompactLift.canonicalEvaluation_eq_productChartPullback
#print axioms W4W1.CenterR1ZeroCompactLift.canonicalEvaluation_eq_productChartPullback
#check W4W1.CenterR1ZeroCompactLift.canonicalEvaluation_eq_of_productChartClass
#print axioms W4W1.CenterR1ZeroCompactLift.canonicalEvaluation_eq_of_productChartClass
#check W4W1.CenterR1ZeroCompactLift.exists_local_lift
#print axioms W4W1.CenterR1ZeroCompactLift.exists_local_lift

/-! ## `W4W1.CenterR1ZeroStalkIso` -/

#check W4W1.CenterR1ZeroStalkIso.r1StalkToFibreExtH1_isIso_actual
#print axioms W4W1.CenterR1ZeroStalkIso.r1StalkToFibreExtH1_isIso_actual

/-! ## `W4W1.CenterH1DualEvaluation` -/

#check W4W1.CenterH1DualEvaluation.realTorusH1ToDualLattice
#print axioms W4W1.CenterH1DualEvaluation.realTorusH1ToDualLattice
#check W4W1.CenterH1DualEvaluation.realTorusH1ToDualLattice_apply
#print axioms W4W1.CenterH1DualEvaluation.realTorusH1ToDualLattice_apply
#check W4W1.CenterH1DualEvaluation.realTorusH1ToDualLattice_isIso
#print axioms W4W1.CenterH1DualEvaluation.realTorusH1ToDualLattice_isIso
#check W4W1.CenterH1DualEvaluation.ZeroFibre.h1Coordinates
#print axioms W4W1.CenterH1DualEvaluation.ZeroFibre.h1Coordinates
#check W4W1.CenterH1DualEvaluation.ZeroFibre.h1ToDualLattice
#print axioms W4W1.CenterH1DualEvaluation.ZeroFibre.h1ToDualLattice
#check W4W1.CenterH1DualEvaluation.ZeroFibre.h1ToDualLattice_apply
#print axioms W4W1.CenterH1DualEvaluation.ZeroFibre.h1ToDualLattice_apply
#check W4W1.CenterH1DualEvaluation.ZeroFibre.h1ToDualLattice_isIso
#print axioms W4W1.CenterH1DualEvaluation.ZeroFibre.h1ToDualLattice_isIso

/-! ## `W4W1.CenterH1CuspSpecialization` -/

#check W4W1.CenterH1CuspSpecialization.A
#print axioms W4W1.CenterH1CuspSpecialization.A
#check W4W1.CenterH1CuspSpecialization.CuspFilling
#print axioms W4W1.CenterH1CuspSpecialization.CuspFilling
#check W4W1.CenterH1CuspSpecialization.NearbyH1
#print axioms W4W1.CenterH1CuspSpecialization.NearbyH1
#check W4W1.CenterH1CuspSpecialization.CuspFillingH1
#print axioms W4W1.CenterH1CuspSpecialization.CuspFillingH1
#check W4W1.CenterH1CuspSpecialization.NearbyCohomologyOne
#print axioms W4W1.CenterH1CuspSpecialization.NearbyCohomologyOne
#check W4W1.CenterH1CuspSpecialization.CuspCohomologyOne
#print axioms W4W1.CenterH1CuspSpecialization.CuspCohomologyOne
#check W4W1.CenterH1CuspSpecialization.cuspSpecializationOne
#print axioms W4W1.CenterH1CuspSpecialization.cuspSpecializationOne
#check W4W1.CenterH1CuspSpecialization.cuspMonodromyOne
#print axioms W4W1.CenterH1CuspSpecialization.cuspMonodromyOne
#check W4W1.CenterH1CuspSpecialization.cuspSpecializationOne_surjective
#print axioms W4W1.CenterH1CuspSpecialization.cuspSpecializationOne_surjective
#check W4W1.CenterH1CuspSpecialization.cuspSpecializationOne_ker
#print axioms W4W1.CenterH1CuspSpecialization.cuspSpecializationOne_ker
#check W4W1.CenterH1CuspSpecialization.cuspSpecializationOne_dualMap_injective
#print axioms W4W1.CenterH1CuspSpecialization.cuspSpecializationOne_dualMap_injective
#check W4W1.CenterH1CuspSpecialization.cuspDualEquivInvariants
#print axioms W4W1.CenterH1CuspSpecialization.cuspDualEquivInvariants
#check W4W1.CenterH1CuspSpecialization.cuspDualEquivInvariants_coe
#print axioms W4W1.CenterH1CuspSpecialization.cuspDualEquivInvariants_coe
#check W4W1.CenterH1CuspSpecialization.cuspPullbackOne
#print axioms W4W1.CenterH1CuspSpecialization.cuspPullbackOne
#check W4W1.CenterH1CuspSpecialization.cuspPullbackOne_eq_actual_pullback
#print axioms W4W1.CenterH1CuspSpecialization.cuspPullbackOne_eq_actual_pullback
#check W4W1.CenterH1CuspSpecialization.nearbyEvaluationOne
#print axioms W4W1.CenterH1CuspSpecialization.nearbyEvaluationOne
#check W4W1.CenterH1CuspSpecialization.cuspEvaluationOne
#print axioms W4W1.CenterH1CuspSpecialization.cuspEvaluationOne
#check W4W1.CenterH1CuspSpecialization.nearbyEvaluationOne_isIso
#print axioms W4W1.CenterH1CuspSpecialization.nearbyEvaluationOne_isIso
#check W4W1.CenterH1CuspSpecialization.cuspEvaluationOne_isIso
#print axioms W4W1.CenterH1CuspSpecialization.cuspEvaluationOne_isIso
#check W4W1.CenterH1CuspSpecialization.cuspCohomologyIsoInvariants
#print axioms W4W1.CenterH1CuspSpecialization.cuspCohomologyIsoInvariants
#check W4W1.CenterH1CuspSpecialization.cuspInvariantInclusion
#print axioms W4W1.CenterH1CuspSpecialization.cuspInvariantInclusion
#check W4W1.CenterH1CuspSpecialization.cuspPullbackOne_evaluation
#print axioms W4W1.CenterH1CuspSpecialization.cuspPullbackOne_evaluation
#check W4W1.CenterH1CuspSpecialization.cuspCohomologyIsoInvariants_hom_comp_inclusion
#print axioms W4W1.CenterH1CuspSpecialization.cuspCohomologyIsoInvariants_hom_comp_inclusion
#check W4W1.CenterH1CuspSpecialization.cuspPullbackOne_injective
#print axioms W4W1.CenterH1CuspSpecialization.cuspPullbackOne_injective
#check W4W1.CenterH1CuspSpecialization.cuspPullbackOne_mono
#print axioms W4W1.CenterH1CuspSpecialization.cuspPullbackOne_mono
#check W4W1.CenterH1CuspSpecialization.evaluatedCuspPullbackOne
#print axioms W4W1.CenterH1CuspSpecialization.evaluatedCuspPullbackOne
#check W4W1.CenterH1CuspSpecialization.cuspEvaluationOneLinear
#print axioms W4W1.CenterH1CuspSpecialization.cuspEvaluationOneLinear
#check W4W1.CenterH1CuspSpecialization.evaluatedCuspPullbackOne_eq
#print axioms W4W1.CenterH1CuspSpecialization.evaluatedCuspPullbackOne_eq
#check W4W1.CenterH1CuspSpecialization.evaluatedCuspPullbackOne_range
#print axioms W4W1.CenterH1CuspSpecialization.evaluatedCuspPullbackOne_range

/-! ## `W4W1.FreeGroupCoverSimplyConnected` -/

#check SpecialPeriods.Triangle.freeGroupCover_totalSpace_simplyConnectedSpace
#print axioms SpecialPeriods.Triangle.freeGroupCover_totalSpace_simplyConnectedSpace

/-! ## `W4W1.FreeCoverLift` -/

#check SpecialPeriods.Triangle.freeCoverLiftSourceBasepoint
#print axioms SpecialPeriods.Triangle.freeCoverLiftSourceBasepoint
#check SpecialPeriods.Triangle.freeCoverLiftSourceBasepoint_project
#print axioms SpecialPeriods.Triangle.freeCoverLiftSourceBasepoint_project
#check SpecialPeriods.Triangle.freeCoverLiftConstruction
#print axioms SpecialPeriods.Triangle.freeCoverLiftConstruction
#check SpecialPeriods.Triangle.freeCoverLift
#print axioms SpecialPeriods.Triangle.freeCoverLift
#check SpecialPeriods.Triangle.freeCoverLift_basepoint
#print axioms SpecialPeriods.Triangle.freeCoverLift_basepoint
#check SpecialPeriods.Triangle.freeCoverLift_project
#print axioms SpecialPeriods.Triangle.freeCoverLift_project
#check SpecialPeriods.Triangle.freeCoverLift_equivariant
#print axioms SpecialPeriods.Triangle.freeCoverLift_equivariant

/-! ## `W4W1.CoreAH1LocalSystem.DiagonalQuotientFibreMarking` -/

#check DiagonalQuotient.markedFibrePoint
#print axioms DiagonalQuotient.markedFibrePoint
#check DiagonalQuotient.rebaseFibrePoint
#print axioms DiagonalQuotient.rebaseFibrePoint
#check DiagonalQuotient.rebaseFibrePoint_markedFibrePoint
#print axioms DiagonalQuotient.rebaseFibrePoint_markedFibrePoint
#check DiagonalQuotient.fibreHomeomorphOver_markedFibrePoint
#print axioms DiagonalQuotient.fibreHomeomorphOver_markedFibrePoint
#check DiagonalQuotient.fibreHomeomorphOver_rebaseFibrePoint
#print axioms DiagonalQuotient.fibreHomeomorphOver_rebaseFibrePoint

/-! ## `W4W1.CoreAH1LocalSystem.DiagonalQuotientPatchFibreMarking` -/

#check DiagonalQuotient.localLiftInPatch
#print axioms DiagonalQuotient.localLiftInPatch
#check DiagonalQuotient.localLiftInPatch_baseQuotient
#print axioms DiagonalQuotient.localLiftInPatch_baseQuotient
#check DiagonalQuotient.fibrePointInPatch
#print axioms DiagonalQuotient.fibrePointInPatch
#check DiagonalQuotient.fibrePointAtLocalLift
#print axioms DiagonalQuotient.fibrePointAtLocalLift
#check DiagonalQuotient.patchHomeomorph_fibre_coordinate
#print axioms DiagonalQuotient.patchHomeomorph_fibre_coordinate

/-! ## `W4W1.CoreAH1LocalSystem.PointwiseComparison` -/

#check W4W1.CoreAH1LocalSystem.PointwiseComparison.A
#print axioms W4W1.CoreAH1LocalSystem.PointwiseComparison.A
#check W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreH1AddCommGroup
#print axioms W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreH1AddCommGroup
#check W4W1.CoreAH1LocalSystem.PointwiseComparison.uliftDownHomEquiv
#print axioms W4W1.CoreAH1LocalSystem.PointwiseComparison.uliftDownHomEquiv
#check W4W1.CoreAH1LocalSystem.PointwiseComparison.evaluationTargetEquiv
#print axioms W4W1.CoreAH1LocalSystem.PointwiseComparison.evaluationTargetEquiv
#check W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreNativeH1ToDualLattice
#print axioms W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreNativeH1ToDualLattice
#check W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreNativeH1ToDualLattice_isIso
#print axioms W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreNativeH1ToDualLattice_isIso
#check W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison
#print axioms W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison
#check W4W1.CoreAH1LocalSystem.PointwiseComparison.r1StalkToDualLattice
#print axioms W4W1.CoreAH1LocalSystem.PointwiseComparison.r1StalkToDualLattice
#check W4W1.CoreAH1LocalSystem.PointwiseComparison.r1StalkToDualLattice_isIso
#print axioms W4W1.CoreAH1LocalSystem.PointwiseComparison.r1StalkToDualLattice_isIso

/-! ## `W4W1.CoreAH1LocalSystem.ZeroFibreMarking` -/

#check W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibre
#print axioms W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibre
#check W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreToRegularPreimage
#print axioms W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreToRegularPreimage
#check W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreToRegularPreimage_val
#print axioms W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreToRegularPreimage_val
#check W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreToRegularFamily
#print axioms W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreToRegularFamily
#check W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreToRegularFamily_projection
#print axioms W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreToRegularFamily_projection
#check W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreRegularFamilyHomeomorph
#print axioms W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreRegularFamilyHomeomorph
#check W4W1.CoreAH1LocalSystem.ZeroFibreMarking.regularFamilyFibreCongr
#print axioms W4W1.CoreAH1LocalSystem.ZeroFibreMarking.regularFamilyFibreCongr
#check W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph
#print axioms W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph
#check W4W1.CoreAH1LocalSystem.ZeroFibreMarking.deckTranslatedLift_eq
#print axioms W4W1.CoreAH1LocalSystem.ZeroFibreMarking.deckTranslatedLift_eq
#check W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph_deck_apply
#print axioms W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph_deck_apply

/-! ## `W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison` -/

#check W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.A
#print axioms W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.A
#check W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.fibreH1AddCommGroup
#print axioms W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.fibreH1AddCommGroup
#check W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.h1Coordinates
#print axioms W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.h1Coordinates
#check W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.evaluationTargetEquiv
#print axioms W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.evaluationTargetEquiv
#check W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.fibreNativeH1ToDualLattice
#print axioms W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.fibreNativeH1ToDualLattice
#check W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.fibreNativeH1ToDualLattice_isIso
#print axioms W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.fibreNativeH1ToDualLattice_isIso
#check W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.r1StalkToDualLattice
#print axioms W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.r1StalkToDualLattice
#check W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.r1StalkToDualLattice_isIso
#print axioms W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.r1StalkToDualLattice_isIso

/-! ## `W4W1.CoreAH1LocalSystem.CoverPointwiseComparison` -/

#check W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.sourceLift
#print axioms W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.sourceLift
#check W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.sourceLift_baseQuotient
#print axioms W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.sourceLift_baseQuotient
#check W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.restrictedR1
#print axioms W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.restrictedR1
#check W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.stalkMap
#print axioms W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.stalkMap
#check W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.stalkMap_isIso
#print axioms W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.stalkMap_isIso

/-! ## `W4W1.CoreAH1LocalSystem.DeckVariance` -/

#check W4W1.CoreAH1LocalSystem.DeckVariance.nativeTorusH1Coordinates
#print axioms W4W1.CoreAH1LocalSystem.DeckVariance.nativeTorusH1Coordinates
#check W4W1.CoreAH1LocalSystem.DeckVariance.singularH1Coordinates_sourceFree_deck
#print axioms W4W1.CoreAH1LocalSystem.DeckVariance.singularH1Coordinates_sourceFree_deck
#check W4W1.CoreAH1LocalSystem.DeckVariance.regularCohomologyRepresentation_apply
#print axioms W4W1.CoreAH1LocalSystem.DeckVariance.regularCohomologyRepresentation_apply
#check W4W1.CoreAH1LocalSystem.DeckVariance.dualCoordinate_deck
#print axioms W4W1.CoreAH1LocalSystem.DeckVariance.dualCoordinate_deck
#check W4W1.CoreAH1LocalSystem.DeckVariance.torusKroneckerCoordinates_deck
#print axioms W4W1.CoreAH1LocalSystem.DeckVariance.torusKroneckerCoordinates_deck

/-! ## `W4W1.CoreAH1LocalSystem.DeckComparison` -/

#check W4W1.CoreAH1LocalSystem.DeckComparison.coherentZeroFibreHomeomorph_sourceFree_deck
#print axioms W4W1.CoreAH1LocalSystem.DeckComparison.coherentZeroFibreHomeomorph_sourceFree_deck
#check W4W1.CoreAH1LocalSystem.DeckComparison.h1Coordinates_sourceFree_deck
#print axioms W4W1.CoreAH1LocalSystem.DeckComparison.h1Coordinates_sourceFree_deck
#check W4W1.CoreAH1LocalSystem.DeckComparison.fibreNativeH1ToDualLattice_sourceFree_deck_apply
#print axioms W4W1.CoreAH1LocalSystem.DeckComparison.fibreNativeH1ToDualLattice_sourceFree_deck_apply
#check W4W1.CoreAH1LocalSystem.DeckComparison.r1StalkToDualLattice_sourceFree_deck_apply
#print axioms W4W1.CoreAH1LocalSystem.DeckComparison.r1StalkToDualLattice_sourceFree_deck_apply
#check W4W1.CoreAH1LocalSystem.DeckComparison.stalkMap_section_equivariant
#print axioms W4W1.CoreAH1LocalSystem.DeckComparison.stalkMap_section_equivariant

/-! ## `W4W1.CoreAH1LocalSystem.LocalProductChart` -/

#check W4W1.CoreAH1LocalSystem.LocalProductChart.quotientPatchAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.quotientPatchAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.regularPatchAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.regularPatchAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.ambientPatchAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.ambientPatchAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.mem_regularPatchAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.mem_regularPatchAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.mem_ambientPatchAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.mem_ambientPatchAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.ambientPatchAtLift_le_regular
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.ambientPatchAtLift_le_regular
#check W4W1.CoreAH1LocalSystem.LocalProductChart.regularPatchToAmbientPatchAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.regularPatchToAmbientPatchAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.regularPatchToAmbientPatchAtLift_apply
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.regularPatchToAmbientPatchAtLift_apply
#check W4W1.CoreAH1LocalSystem.LocalProductChart.quotientPatchToRegularPatchAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.quotientPatchToRegularPatchAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.specialProjection_preimage_patchAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.specialProjection_preimage_patchAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.specialPatchHomeomorphAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.specialPatchHomeomorphAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.specialPatchHomeomorphAtLift_projection
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.specialPatchHomeomorphAtLift_projection
#check W4W1.CoreAH1LocalSystem.LocalProductChart.specialProjectionToBase_preimage_ambientPatchAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.specialProjectionToBase_preimage_ambientPatchAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.specialAmbientPatchHomeomorphAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.specialAmbientPatchHomeomorphAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.specialAmbientPatchHomeomorphAtLift_projection
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.specialAmbientPatchHomeomorphAtLift_projection
#check W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchPreimageAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchPreimageAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchPreimageAtLift_le_regular
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchPreimageAtLift_le_regular
#check W4W1.CoreAH1LocalSystem.LocalProductChart.specialToZeroPatchHomeomorphAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.specialToZeroPatchHomeomorphAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.specialToZeroPatchHomeomorphAtLift_apply_val
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.specialToZeroPatchHomeomorphAtLift_apply_val
#check W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift_projection
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift_projection
#check W4W1.CoreAH1LocalSystem.LocalProductChart.zeroFibreToPatchAtLift
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.zeroFibreToPatchAtLift
#check W4W1.CoreAH1LocalSystem.LocalProductChart.zeroFibreToPatchAtLift_val
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.zeroFibreToPatchAtLift_val
#check W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift_fibre_coordinate
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift_fibre_coordinate
#check W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift_fibre
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift_fibre
#check W4W1.CoreAH1LocalSystem.LocalProductChart.localLiftAtRegularPoint
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.localLiftAtRegularPoint
#check W4W1.CoreAH1LocalSystem.LocalProductChart.localLiftAtRegularPoint_baseQuotient
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.localLiftAtRegularPoint_baseQuotient
#check W4W1.CoreAH1LocalSystem.LocalProductChart.zeroFibreToPatchOfMem
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.zeroFibreToPatchOfMem
#check W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift_fibre_coordinate_of_mem
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift_fibre_coordinate_of_mem
#check W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift_fibre_of_mem
#print axioms W4W1.CoreAH1LocalSystem.LocalProductChart.zeroPatchHomeomorphAtLift_fibre_of_mem

/-! ## `W4W1.CoreAH1LocalSystem.CompactProduct` -/

#check W4W1.CoreAH1LocalSystem.CompactProduct.compactTargetAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactTargetAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.mem_compactTargetAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.mem_compactTargetAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.CompactBallAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.CompactBallAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactBallCenterAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactBallCenterAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactBallToRegularAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactBallToRegularAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactBallToBaseAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactBallToBaseAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactBallToBaseAtLift_mem
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactBallToBaseAtLift_mem
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactBallToRegularAtLift_mem_patch
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactBallToRegularAtLift_mem_patch
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactBallLocalLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactBallLocalLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactBallLocalLift_baseQuotient
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactBallLocalLift_baseQuotient
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactBallPatchPointAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactBallPatchPointAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactBallPatchPointAtLift_continuous
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactBallPatchPointAtLift_continuous
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPatchAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPatchAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPatchAtLift_continuous
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPatchAtLift_continuous
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPatchAtLift_injective
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPatchAtLift_injective
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroAtLift_continuous
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroAtLift_continuous
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroAtLift_injective
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroAtLift_injective
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroAtLift_projection
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroAtLift_projection
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPreimageAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPreimageAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPreimageAtLift_continuous
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPreimageAtLift_continuous
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPreimageAtLift_injective
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroPreimageAtLift_injective
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductPreimageMapAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductPreimageMapAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductPreimageMapAtLift_isClosedMap
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductPreimageMapAtLift_isClosedMap
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductPreimageMapAtLift_finite_fibres
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductPreimageMapAtLift_finite_fibres
#check W4W1.CoreAH1LocalSystem.CompactProduct.FibreAtBall
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.FibreAtBall
#check W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductAtLift_continuous
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductAtLift_continuous
#check W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductMapAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductMapAtLift
#check W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductMapAtLift_isClosedMap
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductMapAtLift_isClosedMap
#check W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductAtLift_injective
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductAtLift_injective
#check W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductMapAtLift_finite_fibres
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductMapAtLift_finite_fibres
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactBallPatchPointAtLift_eq
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactBallPatchPointAtLift_eq
#check W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroAtLift_fibreToCompactProduct
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.compactProductToZeroAtLift_fibreToCompactProduct
#check W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductMapAtLift_comp_compactProductPreimageMapAtLift
#print axioms W4W1.CoreAH1LocalSystem.CompactProduct.fibreToCompactProductMapAtLift_comp_compactProductPreimageMapAtLift

/-! ## `W4W1.CoreAH1LocalSystem.ProductH1Constancy` -/

#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.A
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.A
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.torusExtH1AddCommGroup
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.torusExtH1AddCommGroup
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.fibreExtH1AddCommGroup
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.fibreExtH1AddCommGroup
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.compactProductExtH1AddCommGroup
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.compactProductExtH1AddCommGroup
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.torusNativeH1ToDualLattice
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.torusNativeH1ToDualLattice
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.fibreNativeH1ToDualLattice_eq_coordinateEvaluation
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.fibreNativeH1ToDualLattice_eq_coordinateEvaluation
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentMarking_h1Coordinates
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentMarking_h1Coordinates
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.nativePullback_coherentMarking_comp_fibreEvaluation
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.nativePullback_coherentMarking_comp_fibreEvaluation
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.torusExtH1Comparison
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.torusExtH1Comparison
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentMarkingMap
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentMarkingMap
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentMarkingMap_isClosedMap
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentMarkingMap_isClosedMap
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentMarkingMap_finite_fibres
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentMarkingMap_finite_fibres
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.extPullback_coherentMarking_comp_fibreEvaluation
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.extPullback_coherentMarking_comp_fibreEvaluation
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.fibreToCompactProductMapAtLift_eq_marking_comp_basedFibre
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.fibreToCompactProductMapAtLift_eq_marking_comp_basedFibre
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentFibreExtEvaluation
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentFibreExtEvaluation
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentFibreExtEvaluation_eq_basedFibre
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentFibreExtEvaluation_eq_basedFibre
#check W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentFibreExtEvaluation_eq
#print axioms W4W1.CoreAH1LocalSystem.ProductH1Constancy.coherentFibreExtEvaluation_eq

/-! ## `W4W1.CoreAH1LocalSystem.CoverLocalPatch` -/

#check W4W1.CoreAH1LocalSystem.CoverLocalPatch.Source
#print axioms W4W1.CoreAH1LocalSystem.CoverLocalPatch.Source
#check W4W1.CoreAH1LocalSystem.CoverLocalPatch.liftTargetPatch
#print axioms W4W1.CoreAH1LocalSystem.CoverLocalPatch.liftTargetPatch
#check W4W1.CoreAH1LocalSystem.CoverLocalPatch.mem_liftTargetPatch
#print axioms W4W1.CoreAH1LocalSystem.CoverLocalPatch.mem_liftTargetPatch
#check W4W1.CoreAH1LocalSystem.CoverLocalPatch.sourceLift_baseQuotient_mem_patch
#print axioms W4W1.CoreAH1LocalSystem.CoverLocalPatch.sourceLift_baseQuotient_mem_patch
#check W4W1.CoreAH1LocalSystem.CoverLocalPatch.regularCoverProjection_mem_regularPatchAtLift
#print axioms W4W1.CoreAH1LocalSystem.CoverLocalPatch.regularCoverProjection_mem_regularPatchAtLift
#check W4W1.CoreAH1LocalSystem.CoverLocalPatch.localLiftAtRegularPoint_eq_sourceLift
#print axioms W4W1.CoreAH1LocalSystem.CoverLocalPatch.localLiftAtRegularPoint_eq_sourceLift

/-! ## `W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation` -/

#check W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.A
#print axioms W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.A
#check W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.centerConstant
#print axioms W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.centerConstant
#check W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.fibreExtH1AddCommGroup
#print axioms W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.fibreExtH1AddCommGroup
#check W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.compactProductExtH1AddCommGroup
#print axioms W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.compactProductExtH1AddCommGroup
#check W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.canonicalEvaluation_eq_coherentFibreExtEvaluation
#print axioms W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.canonicalEvaluation_eq_coherentFibreExtEvaluation
#check W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.canonicalEvaluation_eq_coherentFibreExtEvaluation_of_eq
#print axioms W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.canonicalEvaluation_eq_coherentFibreExtEvaluation_of_eq

/-! ## `W4W1.CoreAH1LocalSystem.LocalConstancy` -/

#check W4W1.CoreAH1LocalSystem.LocalConstancy.Source
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.Source
#check W4W1.CoreAH1LocalSystem.LocalConstancy.A
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.A
#check W4W1.CoreAH1LocalSystem.LocalConstancy.LiftedOpen
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.LiftedOpen
#check W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase
#check W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase_eq
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase_eq
#check W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase_continuous
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase_continuous
#check W4W1.CoreAH1LocalSystem.LocalConstancy.localTarget
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.localTarget
#check W4W1.CoreAH1LocalSystem.LocalConstancy.mem_localTarget
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.mem_localTarget
#check W4W1.CoreAH1LocalSystem.LocalConstancy.localOpenBall
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.localOpenBall
#check W4W1.CoreAH1LocalSystem.LocalConstancy.localNeighborhood
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.localNeighborhood
#check W4W1.CoreAH1LocalSystem.LocalConstancy.localNeighborhood_isOpen
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.localNeighborhood_isOpen
#check W4W1.CoreAH1LocalSystem.LocalConstancy.mem_localNeighborhood
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.mem_localNeighborhood
#check W4W1.CoreAH1LocalSystem.LocalConstancy.ballWitness
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.ballWitness
#check W4W1.CoreAH1LocalSystem.LocalConstancy.ballWitness_base
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.ballWitness_base
#check W4W1.CoreAH1LocalSystem.LocalConstancy.ballPoint
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.ballPoint
#check W4W1.CoreAH1LocalSystem.LocalConstancy.ballPoint_base
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.ballPoint_base
#check W4W1.CoreAH1LocalSystem.LocalConstancy.ballPoint_regular
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.ballPoint_regular
#check W4W1.CoreAH1LocalSystem.LocalConstancy.ballPoint_localLift
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.ballPoint_localLift
#check W4W1.CoreAH1LocalSystem.LocalConstancy.section_isLocallyConstant
#print axioms W4W1.CoreAH1LocalSystem.LocalConstancy.section_isLocallyConstant

/-! ## `W4W1.CoreAH1LocalSystem.SheafComparison` -/

#check W4W1.CoreAH1LocalSystem.SheafComparison.comparisonData
#print axioms W4W1.CoreAH1LocalSystem.SheafComparison.comparisonData
#check W4W1.CoreAH1LocalSystem.SheafComparison.comparisonHom
#print axioms W4W1.CoreAH1LocalSystem.SheafComparison.comparisonHom
#check W4W1.CoreAH1LocalSystem.SheafComparison.comparisonHom_isIso
#print axioms W4W1.CoreAH1LocalSystem.SheafComparison.comparisonHom_isIso

/-! ## `W4W1.CenterRegularH1ChartTrivialization` -/

/-! ## `W4W1.CenterFiniteH1NearbyComparison` -/

#check W4W1.CenterFiniteH1NearbyComparison.Coeff
#print axioms W4W1.CenterFiniteH1NearbyComparison.Coeff
#check W4W1.CenterFiniteH1NearbyComparison.NearbyH1
#print axioms W4W1.CenterFiniteH1NearbyComparison.NearbyH1
#check W4W1.CenterFiniteH1NearbyComparison.FiniteFillingH1
#print axioms W4W1.CenterFiniteH1NearbyComparison.FiniteFillingH1
#check W4W1.CenterFiniteH1NearbyComparison.finiteSpecializationOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteSpecializationOne
#check W4W1.CenterFiniteH1NearbyComparison.finiteTargetCoordinatesOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteTargetCoordinatesOne
#check W4W1.CenterFiniteH1NearbyComparison.finiteActualSpecializationCoordinatesOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteActualSpecializationCoordinatesOne
#check W4W1.CenterFiniteH1NearbyComparison.finiteSourceCoordinatesOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteSourceCoordinatesOne
#check W4W1.CenterFiniteH1NearbyComparison.finiteSourceCoordinatesOne_surjective
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteSourceCoordinatesOne_surjective
#check W4W1.CenterFiniteH1NearbyComparison.finiteActualSpecializationCoordinatesOne_factor
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteActualSpecializationCoordinatesOne_factor
#check W4W1.CenterFiniteH1NearbyComparison.finiteSpecializationOne_dualMap_injective
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteSpecializationOne_dualMap_injective
#check W4W1.CenterFiniteH1NearbyComparison.FiniteCohomologyOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.FiniteCohomologyOne
#check W4W1.CenterFiniteH1NearbyComparison.finitePullbackOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.finitePullbackOne
#check W4W1.CenterFiniteH1NearbyComparison.finitePullbackOne_eq_actual_pullback
#print axioms W4W1.CenterFiniteH1NearbyComparison.finitePullbackOne_eq_actual_pullback
#check W4W1.CenterFiniteH1NearbyComparison.nearbyUCTEvaluationOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.nearbyUCTEvaluationOne
#check W4W1.CenterFiniteH1NearbyComparison.finiteEvaluationOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteEvaluationOne
#check W4W1.CenterFiniteH1NearbyComparison.finiteTargetCoordinatesZero
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteTargetCoordinatesZero
#check W4W1.CenterFiniteH1NearbyComparison.finiteEvaluationOne_isIso
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteEvaluationOne_isIso
#check W4W1.CenterFiniteH1NearbyComparison.finitePullbackOne_evaluation
#print axioms W4W1.CenterFiniteH1NearbyComparison.finitePullbackOne_evaluation
#check W4W1.CenterFiniteH1NearbyComparison.finitePullbackOne_injective
#print axioms W4W1.CenterFiniteH1NearbyComparison.finitePullbackOne_injective
#check W4W1.CenterFiniteH1NearbyComparison.finitePullbackOne_mono
#print axioms W4W1.CenterFiniteH1NearbyComparison.finitePullbackOne_mono
#check W4W1.CenterFiniteH1NearbyComparison.NearbyCohomologyOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.NearbyCohomologyOne
#check W4W1.CenterFiniteH1NearbyComparison.nearbyEvaluationOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.nearbyEvaluationOne
#check W4W1.CenterFiniteH1NearbyComparison.nearbyEvaluationOne_isIso
#print axioms W4W1.CenterFiniteH1NearbyComparison.nearbyEvaluationOne_isIso
#check W4W1.CenterFiniteH1NearbyComparison.localInvariantOneCoordinate
#print axioms W4W1.CenterFiniteH1NearbyComparison.localInvariantOneCoordinate
#check W4W1.CenterFiniteH1NearbyComparison.localInvariantOneCoordinate_mono
#print axioms W4W1.CenterFiniteH1NearbyComparison.localInvariantOneCoordinate_mono
#check W4W1.CenterFiniteH1NearbyComparison.localInvariantOneToNearby
#print axioms W4W1.CenterFiniteH1NearbyComparison.localInvariantOneToNearby
#check W4W1.CenterFiniteH1NearbyComparison.localInvariantOneToNearby_evaluation
#print axioms W4W1.CenterFiniteH1NearbyComparison.localInvariantOneToNearby_evaluation
#check W4W1.CenterFiniteH1NearbyComparison.localInvariantOneToNearby_mono
#print axioms W4W1.CenterFiniteH1NearbyComparison.localInvariantOneToNearby_mono
#check W4W1.CenterFiniteH1NearbyComparison.regularNearbyIsoOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.regularNearbyIsoOne
#check W4W1.CenterFiniteH1NearbyComparison.regularNearbyControlOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.regularNearbyControlOne
#check W4W1.CenterFiniteH1NearbyComparison.characterizedRegularNearbyEvaluationOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.characterizedRegularNearbyEvaluationOne
#check W4W1.CenterFiniteH1NearbyComparison.degreeOne_native_of_radiusNativeCoordinateIdentity
#print axioms W4W1.CenterFiniteH1NearbyComparison.degreeOne_native_of_radiusNativeCoordinateIdentity
#check W4W1.CenterFiniteH1NearbyComparison.normalizedSectionNativeCoordinateCompatibilityOne
#print axioms W4W1.CenterFiniteH1NearbyComparison.normalizedSectionNativeCoordinateCompatibilityOne
#check W4W1.CenterFiniteH1NearbyComparison.finiteH1NearbyComparison
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteH1NearbyComparison
#check W4W1.CenterFiniteH1NearbyComparison.finiteNearbyUnitOne_mono
#print axioms W4W1.CenterFiniteH1NearbyComparison.finiteNearbyUnitOne_mono

/-! ## `W4W1.CenterRegularH1GlobalSectionsActual` -/

#check W4W1.CenterRegularH1GlobalSectionsActual.commonCharacterOne
#print axioms W4W1.CenterRegularH1GlobalSectionsActual.commonCharacterOne
#check W4W1.CenterRegularH1GlobalSectionsActual.commonCharacterOne_sourceDifference
#print axioms W4W1.CenterRegularH1GlobalSectionsActual.commonCharacterOne_sourceDifference
#check W4W1.CenterRegularH1GlobalSectionsActual.cokernelOneEquiv_mk
#print axioms W4W1.CenterRegularH1GlobalSectionsActual.cokernelOneEquiv_mk
#check W4W1.CenterRegularH1GlobalSectionsActual.regularCohomologyOne_invariant_iff
#print axioms W4W1.CenterRegularH1GlobalSectionsActual.regularCohomologyOne_invariant_iff
#check W4W1.CenterRegularH1GlobalSectionsActual.commonCharacterOneWitness
#print axioms W4W1.CenterRegularH1GlobalSectionsActual.commonCharacterOneWitness
#check W4W1.CenterRegularH1GlobalSectionsActual.commonCharacterOne_witness
#print axioms W4W1.CenterRegularH1GlobalSectionsActual.commonCharacterOne_witness
#check W4W1.CenterRegularH1GlobalSectionsActual.regularGeometricH1InvariantCoefficientsEquivInt
#print axioms W4W1.CenterRegularH1GlobalSectionsActual.regularGeometricH1InvariantCoefficientsEquivInt
#check W4W1.CenterRegularH1GlobalSectionsActual.regularGeometricH1GlobalSectionsEquivInt
#print axioms W4W1.CenterRegularH1GlobalSectionsActual.regularGeometricH1GlobalSectionsEquivInt
#check W4W1.CenterRegularH1GlobalSectionsActual.ActualRegularH1Sections
#print axioms W4W1.CenterRegularH1GlobalSectionsActual.ActualRegularH1Sections
#check W4W1.CenterRegularH1GlobalSectionsActual.comparisonOnGlobalSections
#print axioms W4W1.CenterRegularH1GlobalSectionsActual.comparisonOnGlobalSections
#check W4W1.CenterRegularH1GlobalSectionsActual.actualRegularH1GlobalSectionsEquivInt
#print axioms W4W1.CenterRegularH1GlobalSectionsActual.actualRegularH1GlobalSectionsEquivInt

/-! ## `W4W1.CenterLerayAbutment` -/

#check W4W1.CenterLerayAbutment.Coefficients
#print axioms W4W1.CenterLerayAbutment.Coefficients
#check W4W1.CenterLerayAbutment.Resolution
#print axioms W4W1.CenterLerayAbutment.Resolution
#check W4W1.CenterLerayAbutment.spectralObject
#print axioms W4W1.CenterLerayAbutment.spectralObject
#check W4W1.CenterLerayAbutment.spectralSequence
#print axioms W4W1.CenterLerayAbutment.spectralSequence
#check W4W1.CenterLerayAbutment.pageTwoEquiv
#print axioms W4W1.CenterLerayAbutment.pageTwoEquiv
#check W4W1.CenterLerayAbutment.Total
#print axioms W4W1.CenterLerayAbutment.Total
#check W4W1.CenterLerayAbutment.totalCohomologyEquiv
#print axioms W4W1.CenterLerayAbutment.totalCohomologyEquiv
#check W4W1.CenterLerayAbutment.filtration
#print axioms W4W1.CenterLerayAbutment.filtration
#check W4W1.CenterLerayAbutment.filtration_mono
#print axioms W4W1.CenterLerayAbutment.filtration_mono
#check W4W1.CenterLerayAbutment.filtration_bot_top
#print axioms W4W1.CenterLerayAbutment.filtration_bot_top
#check W4W1.CenterLerayAbutment.total_subsingleton_of_centerCohomology
#print axioms W4W1.CenterLerayAbutment.total_subsingleton_of_centerCohomology
#check W4W1.CenterLerayAbutment.totalOne_subsingleton
#print axioms W4W1.CenterLerayAbutment.totalOne_subsingleton
#check W4W1.CenterLerayAbutment.totalTwo_subsingleton
#print axioms W4W1.CenterLerayAbutment.totalTwo_subsingleton
#check W4W1.CenterLerayAbutment.totalThree_subsingleton
#print axioms W4W1.CenterLerayAbutment.totalThree_subsingleton
#check W4W1.CenterLerayAbutment.totalFour_subsingleton
#print axioms W4W1.CenterLerayAbutment.totalFour_subsingleton
#check W4W1.CenterLerayAbutment.totalOneThroughFour_subsingleton
#print axioms W4W1.CenterLerayAbutment.totalOneThroughFour_subsingleton

/-! ## `W4W1.CenterFiniteH1ExtensionRange` -/

#check W4W1.CenterFiniteH1ExtensionRange.productSuccHomology_head
#print axioms W4W1.CenterFiniteH1ExtensionRange.productSuccHomology_head
#check W4W1.CenterFiniteH1ExtensionRange.productSuccHomology_tail
#print axioms W4W1.CenterFiniteH1ExtensionRange.productSuccHomology_tail
#check W4W1.CenterFiniteH1ExtensionRange.productSuccH1_secondCoordinate
#print axioms W4W1.CenterFiniteH1ExtensionRange.productSuccH1_secondCoordinate
#check W4W1.CenterFiniteH1ExtensionRange.splitFlatTorusHomeomorph_h1_secondCoordinate
#print axioms W4W1.CenterFiniteH1ExtensionRange.splitFlatTorusHomeomorph_h1_secondCoordinate
#check W4W1.CenterFiniteH1ExtensionRange.periodCircleHomologyEquiv_centralPeriodOne
#print axioms W4W1.CenterFiniteH1ExtensionRange.periodCircleHomologyEquiv_centralPeriodOne
#check W4W1.CenterFiniteH1ExtensionRange.finiteSourceCoordinatesOne_second_formula
#print axioms W4W1.CenterFiniteH1ExtensionRange.finiteSourceCoordinatesOne_second_formula
#check W4W1.CenterFiniteH1ExtensionRange.finiteActualSpecializationCoordinatesOne_dualRange
#print axioms W4W1.CenterFiniteH1ExtensionRange.finiteActualSpecializationCoordinatesOne_dualRange
#check W4W1.CenterFiniteH1ExtensionRange.finiteInvariantCharacterOne
#print axioms W4W1.CenterFiniteH1ExtensionRange.finiteInvariantCharacterOne
#check W4W1.CenterFiniteH1ExtensionRange.finiteInvariantCharacterOne_eq
#print axioms W4W1.CenterFiniteH1ExtensionRange.finiteInvariantCharacterOne_eq
#check W4W1.CenterFiniteH1ExtensionRange.smul_finiteInvariantCharacterOne_mem_actual_dualRange_iff
#print axioms W4W1.CenterFiniteH1ExtensionRange.smul_finiteInvariantCharacterOne_mem_actual_dualRange_iff
#check W4W1.CenterFiniteH1ExtensionRange.smul_commonCharacterOne_mem_actual_dualRange_iff
#print axioms W4W1.CenterFiniteH1ExtensionRange.smul_commonCharacterOne_mem_actual_dualRange_iff
#check W4W1.CenterFiniteH1ExtensionRange.orderThree_commonCharacterOne_extend_iff
#print axioms W4W1.CenterFiniteH1ExtensionRange.orderThree_commonCharacterOne_extend_iff
#check W4W1.CenterFiniteH1ExtensionRange.orderFour_commonCharacterOne_extend_iff
#print axioms W4W1.CenterFiniteH1ExtensionRange.orderFour_commonCharacterOne_extend_iff
#check W4W1.CenterFiniteH1ExtensionRange.commonCharacterOne_joint_finite_extend_iff
#print axioms W4W1.CenterFiniteH1ExtensionRange.commonCharacterOne_joint_finite_extend_iff
#check W4W1.CenterFiniteH1ExtensionRange.evaluatedFinitePullbackOne
#print axioms W4W1.CenterFiniteH1ExtensionRange.evaluatedFinitePullbackOne
#check W4W1.CenterFiniteH1ExtensionRange.finiteEvaluationOneLinear
#print axioms W4W1.CenterFiniteH1ExtensionRange.finiteEvaluationOneLinear
#check W4W1.CenterFiniteH1ExtensionRange.evaluatedFinitePullbackOne_eq
#print axioms W4W1.CenterFiniteH1ExtensionRange.evaluatedFinitePullbackOne_eq
#check W4W1.CenterFiniteH1ExtensionRange.evaluatedFinitePullbackOne_range
#print axioms W4W1.CenterFiniteH1ExtensionRange.evaluatedFinitePullbackOne_range
#check W4W1.CenterFiniteH1ExtensionRange.smul_commonCharacterOne_mem_evaluatedFinitePullback_range_iff
#print axioms W4W1.CenterFiniteH1ExtensionRange.smul_commonCharacterOne_mem_evaluatedFinitePullback_range_iff
#check W4W1.CenterFiniteH1ExtensionRange.commonCharacterOne_joint_evaluatedFinitePullback_iff
#print axioms W4W1.CenterFiniteH1ExtensionRange.commonCharacterOne_joint_evaluatedFinitePullback_iff

/-! ## `W4W1.CenterPostnikovD2Comparison` -/

#check W4W1.CenterPostnikovD2Comparison.pageTwo_d₂_eq_resolutionDifferential
#print axioms W4W1.CenterPostnikovD2Comparison.pageTwo_d₂_eq_resolutionDifferential

/-! ## `W4W1.CenterThirdResolutionTransgression` -/

/-! ## `W4W1.CenterCuspH1ExtensionRange` -/

#check W4W1.CenterCuspH1ExtensionRange.commonCharacterOne_cusp_fixed
#print axioms W4W1.CenterCuspH1ExtensionRange.commonCharacterOne_cusp_fixed
#check W4W1.CenterCuspH1ExtensionRange.smul_commonCharacterOne_mem_cusp_fixedSubmodule
#print axioms W4W1.CenterCuspH1ExtensionRange.smul_commonCharacterOne_mem_cusp_fixedSubmodule
#check W4W1.CenterCuspH1ExtensionRange.smul_commonCharacterOne_mem_evaluatedCuspPullback_range
#print axioms W4W1.CenterCuspH1ExtensionRange.smul_commonCharacterOne_mem_evaluatedCuspPullback_range

/-! ## `W4W1.CenterR1OpenRestriction` -/

#check W4W1.CenterR1OpenRestriction.Base
#print axioms W4W1.CenterR1OpenRestriction.Base
#check W4W1.CenterR1OpenRestriction.R1
#print axioms W4W1.CenterR1OpenRestriction.R1
#check W4W1.CenterR1OpenRestriction.RestrictedR1
#print axioms W4W1.CenterR1OpenRestriction.RestrictedR1
#check W4W1.CenterR1OpenRestriction.JStarR1
#print axioms W4W1.CenterR1OpenRestriction.JStarR1
#check W4W1.CenterR1OpenRestriction.restrictionUnit
#print axioms W4W1.CenterR1OpenRestriction.restrictionUnit
#check W4W1.CenterR1OpenRestriction.restrictionUnit_stalk_eq_nearbyStalkUnit
#print axioms W4W1.CenterR1OpenRestriction.restrictionUnit_stalk_eq_nearbyStalkUnit
#check W4W1.CenterR1OpenRestriction.restrictionUnit_regular_stalk_isIso
#print axioms W4W1.CenterR1OpenRestriction.restrictionUnit_regular_stalk_isIso
#check W4W1.CenterR1OpenRestriction.restrictionUnit_mono_of_puncture_stalk_mono
#print axioms W4W1.CenterR1OpenRestriction.restrictionUnit_mono_of_puncture_stalk_mono
#check W4W1.CenterR1OpenRestriction.restrictionUnit_finite_stalk_eq
#print axioms W4W1.CenterR1OpenRestriction.restrictionUnit_finite_stalk_eq
#check W4W1.CenterR1OpenRestriction.restrictionUnit_finite_stalk_mono
#print axioms W4W1.CenterR1OpenRestriction.restrictionUnit_finite_stalk_mono
#check W4W1.CenterR1OpenRestriction.restrictionUnit_mono_of_cusp
#print axioms W4W1.CenterR1OpenRestriction.restrictionUnit_mono_of_cusp
#check W4W1.CenterR1OpenRestriction.WholeBaseSections
#print axioms W4W1.CenterR1OpenRestriction.WholeBaseSections
#check W4W1.CenterR1OpenRestriction.JStarGlobalSections
#print axioms W4W1.CenterR1OpenRestriction.JStarGlobalSections
#check W4W1.CenterR1OpenRestriction.jStarGlobalSectionsEquivActual
#print axioms W4W1.CenterR1OpenRestriction.jStarGlobalSectionsEquivActual
#check W4W1.CenterR1OpenRestriction.jStarGlobalSectionsEquivInt
#print axioms W4W1.CenterR1OpenRestriction.jStarGlobalSectionsEquivInt
#check W4W1.CenterR1OpenRestriction.restrictionOnGlobalSections
#print axioms W4W1.CenterR1OpenRestriction.restrictionOnGlobalSections
#check W4W1.CenterR1OpenRestriction.wholeBaseCoordinate
#print axioms W4W1.CenterR1OpenRestriction.wholeBaseCoordinate
#check W4W1.CenterR1OpenRestriction.wholeBaseCoordinate_injective_of_cusp
#print axioms W4W1.CenterR1OpenRestriction.wholeBaseCoordinate_injective_of_cusp
#check W4W1.CenterR1OpenRestriction.exists_global_preimage_iff_stalkwise_of_cusp
#print axioms W4W1.CenterR1OpenRestriction.exists_global_preimage_iff_stalkwise_of_cusp

/-! ## `W4W1.CenterHigherCuspSpecialization` -/

#check W4W1.CenterHigherCuspSpecialization.NearbyHomology
#print axioms W4W1.CenterHigherCuspSpecialization.NearbyHomology
#check W4W1.CenterHigherCuspSpecialization.CuspFillingHomology
#print axioms W4W1.CenterHigherCuspSpecialization.CuspFillingHomology
#check W4W1.CenterHigherCuspSpecialization.cuspSpecialization
#print axioms W4W1.CenterHigherCuspSpecialization.cuspSpecialization
#check W4W1.CenterHigherCuspSpecialization.cuspMonodromy
#print axioms W4W1.CenterHigherCuspSpecialization.cuspMonodromy
#check W4W1.CenterHigherCuspSpecialization.cuspSpecialization_surjective
#print axioms W4W1.CenterHigherCuspSpecialization.cuspSpecialization_surjective
#check W4W1.CenterHigherCuspSpecialization.cuspSpecialization_ker
#print axioms W4W1.CenterHigherCuspSpecialization.cuspSpecialization_ker
#check W4W1.CenterHigherCuspSpecialization.cuspSpecialization_dualMap_injective
#print axioms W4W1.CenterHigherCuspSpecialization.cuspSpecialization_dualMap_injective
#check W4W1.CenterHigherCuspSpecialization.cuspDualEquivInvariants
#print axioms W4W1.CenterHigherCuspSpecialization.cuspDualEquivInvariants
#check W4W1.CenterHigherCuspSpecialization.cuspDualEquivInvariants_coe
#print axioms W4W1.CenterHigherCuspSpecialization.cuspDualEquivInvariants_coe
#check W4W1.CenterHigherCuspSpecialization.NearbyCohomologyPositive
#print axioms W4W1.CenterHigherCuspSpecialization.NearbyCohomologyPositive
#check W4W1.CenterHigherCuspSpecialization.CuspCohomologyPositive
#print axioms W4W1.CenterHigherCuspSpecialization.CuspCohomologyPositive
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive
#check W4W1.CenterHigherCuspSpecialization.nearbyEvaluationPositive
#print axioms W4W1.CenterHigherCuspSpecialization.nearbyEvaluationPositive
#check W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositive
#print axioms W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositive
#check W4W1.CenterHigherCuspSpecialization.nearbyEvaluationPositive_isIso
#print axioms W4W1.CenterHigherCuspSpecialization.nearbyEvaluationPositive_isIso
#check W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositive_isIso
#print axioms W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositive_isIso
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_evaluation
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_evaluation
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_injective
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_injective
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_mono
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_mono
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive
#check W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositiveLinear
#print axioms W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositiveLinear
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive_eq
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive_eq
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive_range
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive_range
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackTwo
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackTwo
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackThree
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackThree
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackTwo
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackTwo
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackThree
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackThree
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackTwo_mono
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackTwo_mono
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackThree_mono
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackThree_mono
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackTwo_range
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackTwo_range
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackThree_range
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackThree_range
#check W4W1.CenterHigherCuspSpecialization.cuspCohomologyFreeWord
#print axioms W4W1.CenterHigherCuspSpecialization.cuspCohomologyFreeWord
#check W4W1.CenterHigherCuspSpecialization.sourceFreeTriangleHom_cuspCohomologyFreeWord_inv
#print axioms W4W1.CenterHigherCuspSpecialization.sourceFreeTriangleHom_cuspCohomologyFreeWord_inv
#check W4W1.CenterHigherCuspSpecialization.cuspMonodromy_dualMap_eq_regularCohomologyRepresentation
#print axioms W4W1.CenterHigherCuspSpecialization.cuspMonodromy_dualMap_eq_regularCohomologyRepresentation
#check W4W1.CenterHigherCuspSpecialization.commonCharacterTwo_cusp_fixed
#print axioms W4W1.CenterHigherCuspSpecialization.commonCharacterTwo_cusp_fixed
#check W4W1.CenterHigherCuspSpecialization.commonCharacterThree_cusp_fixed
#print axioms W4W1.CenterHigherCuspSpecialization.commonCharacterThree_cusp_fixed
#check W4W1.CenterHigherCuspSpecialization.smul_commonCharacterTwo_mem_evaluatedCuspPullbackTwo_range
#print axioms W4W1.CenterHigherCuspSpecialization.smul_commonCharacterTwo_mem_evaluatedCuspPullbackTwo_range
#check W4W1.CenterHigherCuspSpecialization.smul_commonCharacterThree_mem_evaluatedCuspPullbackThree_range
#print axioms W4W1.CenterHigherCuspSpecialization.smul_commonCharacterThree_mem_evaluatedCuspPullbackThree_range

/-! ## `W4W1.CenterRegularH2Coinvariants` -/

/-! ## `W4W1.CenterRegularH2TopCellCokernel` -/

/-! ## `W4W1.CenterFinitePageStabilization` -/

#check W4W1.CenterFinitePageStabilization.Page
#print axioms W4W1.CenterFinitePageStabilization.Page
#check W4W1.CenterFinitePageStabilization.StableEndpoint
#print axioms W4W1.CenterFinitePageStabilization.StableEndpoint
#check W4W1.CenterFinitePageStabilization.AssociatedGraded
#print axioms W4W1.CenterFinitePageStabilization.AssociatedGraded
#check W4W1.CenterFinitePageStabilization.pageEquivStableEndpoint
#print axioms W4W1.CenterFinitePageStabilization.pageEquivStableEndpoint
#check W4W1.CenterFinitePageStabilization.stableEndpointEquivAssociatedGraded
#print axioms W4W1.CenterFinitePageStabilization.stableEndpointEquivAssociatedGraded
#check W4W1.CenterFinitePageStabilization.pageEquivAssociatedGraded
#print axioms W4W1.CenterFinitePageStabilization.pageEquivAssociatedGraded
#check W4W1.CenterFinitePageStabilization.pageFourTwoZeroEquivAssociatedGraded
#print axioms W4W1.CenterFinitePageStabilization.pageFourTwoZeroEquivAssociatedGraded
#check W4W1.CenterFinitePageStabilization.pageFourZeroTwoEquivAssociatedGraded
#print axioms W4W1.CenterFinitePageStabilization.pageFourZeroTwoEquivAssociatedGraded
#check W4W1.CenterFinitePageStabilization.pageFiveZeroThreeEquivAssociatedGraded
#print axioms W4W1.CenterFinitePageStabilization.pageFiveZeroThreeEquivAssociatedGraded
#check W4W1.CenterFinitePageStabilization.associatedGraded_subsingleton_of_total
#print axioms W4W1.CenterFinitePageStabilization.associatedGraded_subsingleton_of_total
#check W4W1.CenterFinitePageStabilization.stableEndpoint_subsingleton_of_total
#print axioms W4W1.CenterFinitePageStabilization.stableEndpoint_subsingleton_of_total
#check W4W1.CenterFinitePageStabilization.page_subsingleton_of_total
#print axioms W4W1.CenterFinitePageStabilization.page_subsingleton_of_total
#check W4W1.CenterFinitePageStabilization.pageFourTwoZero_subsingleton
#print axioms W4W1.CenterFinitePageStabilization.pageFourTwoZero_subsingleton
#check W4W1.CenterFinitePageStabilization.pageFourZeroTwo_subsingleton
#print axioms W4W1.CenterFinitePageStabilization.pageFourZeroTwo_subsingleton
#check W4W1.CenterFinitePageStabilization.pageFiveZeroThree_subsingleton
#print axioms W4W1.CenterFinitePageStabilization.pageFiveZeroThree_subsingleton

/-! ## `W4W1.CenterBottomDifferential` -/

#check W4W1.CenterBottomDifferential.bottomD₂
#print axioms W4W1.CenterBottomDifferential.bottomD₂
#check W4W1.CenterBottomDifferential.pageFourZeroOne_subsingleton
#print axioms W4W1.CenterBottomDifferential.pageFourZeroOne_subsingleton
#check W4W1.CenterBottomDifferential.pageFourZeroOne_isZero
#print axioms W4W1.CenterBottomDifferential.pageFourZeroOne_isZero
#check W4W1.CenterBottomDifferential.pageFourTwoZero_isZero
#print axioms W4W1.CenterBottomDifferential.pageFourTwoZero_isZero
#check W4W1.CenterBottomDifferential.bottomD₂_mono
#print axioms W4W1.CenterBottomDifferential.bottomD₂_mono
#check W4W1.CenterBottomDifferential.bottomD₂_epi
#print axioms W4W1.CenterBottomDifferential.bottomD₂_epi
#check W4W1.CenterBottomDifferential.bottomD₂_injective
#print axioms W4W1.CenterBottomDifferential.bottomD₂_injective
#check W4W1.CenterBottomDifferential.bottomD₂_surjective
#print axioms W4W1.CenterBottomDifferential.bottomD₂_surjective
#check W4W1.CenterBottomDifferential.bottomD₂_bijective
#print axioms W4W1.CenterBottomDifferential.bottomD₂_bijective

/-! ## `W4W1.CenterSecondDifferential` -/

#check W4W1.CenterSecondDifferential.secondD₂
#print axioms W4W1.CenterSecondDifferential.secondD₂
#check W4W1.CenterSecondDifferential.pageFourZeroTwo_isZero
#print axioms W4W1.CenterSecondDifferential.pageFourZeroTwo_isZero
#check W4W1.CenterSecondDifferential.pageFourTwoOne_subsingleton
#print axioms W4W1.CenterSecondDifferential.pageFourTwoOne_subsingleton
#check W4W1.CenterSecondDifferential.pageFourTwoOne_isZero
#print axioms W4W1.CenterSecondDifferential.pageFourTwoOne_isZero
#check W4W1.CenterSecondDifferential.secondD₂_isIso
#print axioms W4W1.CenterSecondDifferential.secondD₂_isIso
#check W4W1.CenterSecondDifferential.secondD₂_mono
#print axioms W4W1.CenterSecondDifferential.secondD₂_mono
#check W4W1.CenterSecondDifferential.secondD₂_epi
#print axioms W4W1.CenterSecondDifferential.secondD₂_epi
#check W4W1.CenterSecondDifferential.secondD₂_injective
#print axioms W4W1.CenterSecondDifferential.secondD₂_injective
#check W4W1.CenterSecondDifferential.secondD₂_surjective
#print axioms W4W1.CenterSecondDifferential.secondD₂_surjective
#check W4W1.CenterSecondDifferential.secondD₂_bijective
#print axioms W4W1.CenterSecondDifferential.secondD₂_bijective

/-! ## `W4W1.CenterThirdDifferential` -/

#check W4W1.CenterThirdDifferential.OffAxisThreeOne
#print axioms W4W1.CenterThirdDifferential.OffAxisThreeOne
#check W4W1.CenterThirdDifferential.OffAxisFourOne
#print axioms W4W1.CenterThirdDifferential.OffAxisFourOne
#check W4W1.CenterThirdDifferential.thirdD₂
#print axioms W4W1.CenterThirdDifferential.thirdD₂
#check W4W1.CenterThirdDifferential.pageTwoThreeOne_isZero_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterThirdDifferential.pageTwoThreeOne_isZero_of_offAxisThreeOne_subsingleton
#check W4W1.CenterThirdDifferential.pageTwoFourOne_isZero_of_offAxisFourOne_subsingleton
#print axioms W4W1.CenterThirdDifferential.pageTwoFourOne_isZero_of_offAxisFourOne_subsingleton
#check W4W1.CenterThirdDifferential.pageFiveZeroThree_isZero
#print axioms W4W1.CenterThirdDifferential.pageFiveZeroThree_isZero
#check W4W1.CenterThirdDifferential.pageFourTwoTwo_subsingleton
#print axioms W4W1.CenterThirdDifferential.pageFourTwoTwo_subsingleton
#check W4W1.CenterThirdDifferential.pageFourTwoTwo_isZero
#print axioms W4W1.CenterThirdDifferential.pageFourTwoTwo_isZero
#check W4W1.CenterThirdDifferential.thirdD₂_mono_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterThirdDifferential.thirdD₂_mono_of_offAxisThreeOne_subsingleton
#check W4W1.CenterThirdDifferential.thirdD₂_epi_of_offAxisFourOne_subsingleton
#print axioms W4W1.CenterThirdDifferential.thirdD₂_epi_of_offAxisFourOne_subsingleton
#check W4W1.CenterThirdDifferential.thirdD₂_isIso_of_offAxisThreeOne_offAxisFourOne_subsingleton
#print axioms W4W1.CenterThirdDifferential.thirdD₂_isIso_of_offAxisThreeOne_offAxisFourOne_subsingleton
#check W4W1.CenterThirdDifferential.thirdD₂_injective_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterThirdDifferential.thirdD₂_injective_of_offAxisThreeOne_subsingleton
#check W4W1.CenterThirdDifferential.thirdD₂_surjective_of_offAxisFourOne_subsingleton
#print axioms W4W1.CenterThirdDifferential.thirdD₂_surjective_of_offAxisFourOne_subsingleton
#check W4W1.CenterThirdDifferential.thirdD₂_bijective_of_offAxisThreeOne_offAxisFourOne_subsingleton
#print axioms W4W1.CenterThirdDifferential.thirdD₂_bijective_of_offAxisThreeOne_offAxisFourOne_subsingleton
#check W4W1.CenterThirdDifferential.sourcePageGenerator
#print axioms W4W1.CenterThirdDifferential.sourcePageGenerator
#check W4W1.CenterThirdDifferential.sourcePageGenerator_ne_zero
#print axioms W4W1.CenterThirdDifferential.sourcePageGenerator_ne_zero
#check W4W1.CenterThirdDifferential.thirdD₂_linear_ne_zero_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterThirdDifferential.thirdD₂_linear_ne_zero_of_offAxisThreeOne_subsingleton

/-! ## `W4W1.CenterFirstMiddleVanishing` -/

#check W4W1.CenterFirstMiddleVanishing.pageThreeOneOne_subsingleton
#print axioms W4W1.CenterFirstMiddleVanishing.pageThreeOneOne_subsingleton
#check W4W1.CenterFirstMiddleVanishing.pageThreeOneOne_isZero
#print axioms W4W1.CenterFirstMiddleVanishing.pageThreeOneOne_isZero
#check W4W1.CenterFirstMiddleVanishing.pageTwoOneOne_subsingleton
#print axioms W4W1.CenterFirstMiddleVanishing.pageTwoOneOne_subsingleton
#check W4W1.CenterFirstMiddleVanishing.pageTwoOneOne_isZero
#print axioms W4W1.CenterFirstMiddleVanishing.pageTwoOneOne_isZero
#check W4W1.CenterFirstMiddleVanishing.actualE₂OneOne_subsingleton
#print axioms W4W1.CenterFirstMiddleVanishing.actualE₂OneOne_subsingleton

/-! ## `W4W1.CenterSecondMiddleVanishing` -/

#check W4W1.CenterSecondMiddleVanishing.pageFourOneTwo_subsingleton
#print axioms W4W1.CenterSecondMiddleVanishing.pageFourOneTwo_subsingleton
#check W4W1.CenterSecondMiddleVanishing.pageFourOneTwo_isZero
#print axioms W4W1.CenterSecondMiddleVanishing.pageFourOneTwo_isZero
#check W4W1.CenterSecondMiddleVanishing.pageTwoOneTwo_isZero_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterSecondMiddleVanishing.pageTwoOneTwo_isZero_of_offAxisThreeOne_subsingleton
#check W4W1.CenterSecondMiddleVanishing.pageTwoOneTwo_subsingleton_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterSecondMiddleVanishing.pageTwoOneTwo_subsingleton_of_offAxisThreeOne_subsingleton
#check W4W1.CenterSecondMiddleVanishing.actualE₂OneTwo_subsingleton_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterSecondMiddleVanishing.actualE₂OneTwo_subsingleton_of_offAxisThreeOne_subsingleton

/-! ## `W4W1.CenterLowerPage` -/

#check W4W1.CenterLowerPage.PageTwoTerm
#print axioms W4W1.CenterLowerPage.PageTwoTerm
#check W4W1.CenterLowerPage.lowerD₂
#print axioms W4W1.CenterLowerPage.lowerD₂
#check W4W1.CenterLowerPage.pageTwoTermEquivLeray
#print axioms W4W1.CenterLowerPage.pageTwoTermEquivLeray
#check W4W1.CenterLowerPage.Packaging
#print axioms W4W1.CenterLowerPage.Packaging
#check W4W1.CenterLowerPage.Packaging.source
#print axioms W4W1.CenterLowerPage.Packaging.source
#check W4W1.CenterLowerPage.Packaging.target
#print axioms W4W1.CenterLowerPage.Packaging.target
#check W4W1.CenterLowerPage.Packaging.middle
#print axioms W4W1.CenterLowerPage.Packaging.middle
#check W4W1.CenterLowerPage.Packaging.ofLeray
#print axioms W4W1.CenterLowerPage.Packaging.ofLeray
#check W4W1.CenterLowerPage.Packaging.page
#print axioms W4W1.CenterLowerPage.Packaging.page
#check W4W1.CenterLowerPage.Packaging.page_E
#print axioms W4W1.CenterLowerPage.Packaging.page_E
#check W4W1.CenterLowerPage.Packaging.page_differential
#print axioms W4W1.CenterLowerPage.Packaging.page_differential
#check W4W1.CenterLowerPage.Packaging.firstDifferential_bijective
#print axioms W4W1.CenterLowerPage.Packaging.firstDifferential_bijective
#check W4W1.CenterLowerPage.Packaging.secondDifferential_bijective
#print axioms W4W1.CenterLowerPage.Packaging.secondDifferential_bijective
#check W4W1.CenterLowerPage.Packaging.lowerTransferCondition_of_thirdD₂_ne_zero
#print axioms W4W1.CenterLowerPage.Packaging.lowerTransferCondition_of_thirdD₂_ne_zero
#check W4W1.CenterLowerPage.Packaging.w3_to_w2_of_thirdD₂_ne_zero
#print axioms W4W1.CenterLowerPage.Packaging.w3_to_w2_of_thirdD₂_ne_zero
#check W4W1.CenterLowerPage.sourceNormalization
#print axioms W4W1.CenterLowerPage.sourceNormalization
#check W4W1.CenterLowerPage.targetZeroNormalization
#print axioms W4W1.CenterLowerPage.targetZeroNormalization
#check W4W1.CenterLowerPage.targetOneNormalization
#print axioms W4W1.CenterLowerPage.targetOneNormalization
#check W4W1.CenterLowerPage.targetTwoNormalization_of_offAxisThreeOne_offAxisFourOne_subsingleton
#print axioms W4W1.CenterLowerPage.targetTwoNormalization_of_offAxisThreeOne_offAxisFourOne_subsingleton
#check W4W1.CenterLowerPage.RemainingPackaging
#print axioms W4W1.CenterLowerPage.RemainingPackaging
#check W4W1.CenterLowerPage.RemainingPackaging.targetTwo
#print axioms W4W1.CenterLowerPage.RemainingPackaging.targetTwo
#check W4W1.CenterLowerPage.RemainingPackaging.middleTwo
#print axioms W4W1.CenterLowerPage.RemainingPackaging.middleTwo
#check W4W1.CenterLowerPage.RemainingPackaging.ofLeray
#print axioms W4W1.CenterLowerPage.RemainingPackaging.ofLeray
#check W4W1.CenterLowerPage.RemainingPackaging.ofTargetTwoAndOffAxisThreeOne
#print axioms W4W1.CenterLowerPage.RemainingPackaging.ofTargetTwoAndOffAxisThreeOne
#check W4W1.CenterLowerPage.RemainingPackaging.ofOffAxisThreeOneAndFourOne
#print axioms W4W1.CenterLowerPage.RemainingPackaging.ofOffAxisThreeOneAndFourOne
#check W4W1.CenterLowerPage.RemainingPackaging.toPackaging
#print axioms W4W1.CenterLowerPage.RemainingPackaging.toPackaging
#check W4W1.CenterLowerPage.RemainingPackaging.page
#print axioms W4W1.CenterLowerPage.RemainingPackaging.page
#check W4W1.CenterLowerPage.RemainingPackaging.lowerTransferCondition_of_thirdD₂_ne_zero
#print axioms W4W1.CenterLowerPage.RemainingPackaging.lowerTransferCondition_of_thirdD₂_ne_zero
#check W4W1.CenterLowerPage.RemainingPackaging.w3_to_w2_of_thirdD₂_ne_zero
#print axioms W4W1.CenterLowerPage.RemainingPackaging.w3_to_w2_of_thirdD₂_ne_zero
#check W4W1.CenterLowerPage.lowerD₂_two_ne_zero_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterLowerPage.lowerD₂_two_ne_zero_of_offAxisThreeOne_subsingleton
#check W4W1.CenterLowerPage.RemainingPackaging.lowerTransferCondition_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterLowerPage.RemainingPackaging.lowerTransferCondition_of_offAxisThreeOne_subsingleton
#check W4W1.CenterLowerPage.RemainingPackaging.w3_to_w2_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterLowerPage.RemainingPackaging.w3_to_w2_of_offAxisThreeOne_subsingleton
#check W4W1.CenterLowerPage.RemainingPackaging.lowerTransferCondition_of_targetTwo_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterLowerPage.RemainingPackaging.lowerTransferCondition_of_targetTwo_of_offAxisThreeOne_subsingleton
#check W4W1.CenterLowerPage.RemainingPackaging.w3_to_w2_of_targetTwo_of_offAxisThreeOne_subsingleton
#print axioms W4W1.CenterLowerPage.RemainingPackaging.w3_to_w2_of_targetTwo_of_offAxisThreeOne_subsingleton
#check W4W1.CenterLowerPage.RemainingPackaging.lowerTransferCondition_of_offAxisThreeOne_offAxisFourOne_subsingleton
#print axioms W4W1.CenterLowerPage.RemainingPackaging.lowerTransferCondition_of_offAxisThreeOne_offAxisFourOne_subsingleton
#check W4W1.CenterLowerPage.RemainingPackaging.w3_to_w2_of_offAxisThreeOne_offAxisFourOne_subsingleton
#print axioms W4W1.CenterLowerPage.RemainingPackaging.w3_to_w2_of_offAxisThreeOne_offAxisFourOne_subsingleton
#check W4W1.CenterLowerPage.lowerD₂_two_ne_zero_of_resolutionDifferential_ne_zero
#print axioms W4W1.CenterLowerPage.lowerD₂_two_ne_zero_of_resolutionDifferential_ne_zero
#check W4W1.CenterLowerPage.RemainingPackaging.lowerTransferCondition_of_thirdResolutionDifferential_ne_zero
#print axioms W4W1.CenterLowerPage.RemainingPackaging.lowerTransferCondition_of_thirdResolutionDifferential_ne_zero
#check W4W1.CenterLowerPage.RemainingPackaging.w3_to_w2_of_thirdResolutionDifferential_ne_zero
#print axioms W4W1.CenterLowerPage.RemainingPackaging.w3_to_w2_of_thirdResolutionDifferential_ne_zero

/-! ## `W4W1.CenterBaseProjectiveDimensionConsumer` -/

#check W4W1.CenterBaseProjectiveDimensionConsumer.Base
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.Base
#check W4W1.CenterBaseProjectiveDimensionConsumer.BaseUnitSheaf
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.BaseUnitSheaf
#check W4W1.CenterBaseProjectiveDimensionConsumer.R1
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.R1
#check W4W1.CenterBaseProjectiveDimensionConsumer.sheafCohomology_subsingleton_of_projectiveDimensionLT
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.sheafCohomology_subsingleton_of_projectiveDimensionLT
#check W4W1.CenterBaseProjectiveDimensionConsumer.offAxisThreeOne_subsingleton_of_projectiveDimensionLT
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.offAxisThreeOne_subsingleton_of_projectiveDimensionLT
#check W4W1.CenterBaseProjectiveDimensionConsumer.offAxisFourOne_subsingleton_of_projectiveDimensionLT
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.offAxisFourOne_subsingleton_of_projectiveDimensionLT
#check W4W1.CenterBaseProjectiveDimensionConsumer.lowerPagePackaging
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.lowerPagePackaging
#check W4W1.CenterBaseProjectiveDimensionConsumer.lowerPage
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.lowerPage
#check W4W1.CenterBaseProjectiveDimensionConsumer.lowerTransferCondition_of_projectiveDimensionLT
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.lowerTransferCondition_of_projectiveDimensionLT
#check W4W1.CenterBaseProjectiveDimensionConsumer.w3_to_w2_of_projectiveDimensionLT
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.w3_to_w2_of_projectiveDimensionLT
#check W4W1.CenterBaseProjectiveDimensionConsumer.w1_to_w2_of_projectiveDimensionLT
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.w1_to_w2_of_projectiveDimensionLT
#check W4W1.CenterBaseProjectiveDimensionConsumer.fullCircuit_of_projectiveDimensionLT
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.fullCircuit_of_projectiveDimensionLT
#check W4W1.CenterBaseProjectiveDimensionConsumer.w4_iff_w3
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.w4_iff_w3
#check W4W1.CenterBaseProjectiveDimensionConsumer.w3_iff_w2_of_projectiveDimensionLT
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.w3_iff_w2_of_projectiveDimensionLT
#check W4W1.CenterBaseProjectiveDimensionConsumer.w2_iff_w1_of_projectiveDimensionLT
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.w2_iff_w1_of_projectiveDimensionLT
#check W4W1.CenterBaseProjectiveDimensionConsumer.allWorldsEquivalent_of_projectiveDimensionLT
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.allWorldsEquivalent_of_projectiveDimensionLT
#check W4W1.CenterBaseProjectiveDimensionConsumer.w4_iff_w1_of_projectiveDimensionLT
#print axioms W4W1.CenterBaseProjectiveDimensionConsumer.w4_iff_w1_of_projectiveDimensionLT

/-! ## `W4W1.CenterSphereProjectiveDimensionConsumer` -/

/-! ## `W4W1.CenterCuspH1RadiusComparison` -/

#check W4W1.CenterCuspH1RadiusComparison.NativeCuspInvariant
#print axioms W4W1.CenterCuspH1RadiusComparison.NativeCuspInvariant
#check W4W1.CenterCuspH1RadiusComparison.peripheralInvariantEquivNative
#print axioms W4W1.CenterCuspH1RadiusComparison.peripheralInvariantEquivNative
#check W4W1.CenterCuspH1RadiusComparison.cuspRadiusNativeEvaluation
#print axioms W4W1.CenterCuspH1RadiusComparison.cuspRadiusNativeEvaluation
#check W4W1.CenterCuspH1RadiusComparison.cuspRadiusNativeEvaluation_bijective
#print axioms W4W1.CenterCuspH1RadiusComparison.cuspRadiusNativeEvaluation_bijective
#check W4W1.CenterCuspH1RadiusComparison.ActualCuspRadiusSections
#print axioms W4W1.CenterCuspH1RadiusComparison.ActualCuspRadiusSections
#check W4W1.CenterCuspH1RadiusComparison.comparisonOnCuspRadius
#print axioms W4W1.CenterCuspH1RadiusComparison.comparisonOnCuspRadius
#check W4W1.CenterCuspH1RadiusComparison.comparisonOnCuspRadius_bijective
#print axioms W4W1.CenterCuspH1RadiusComparison.comparisonOnCuspRadius_bijective
#check W4W1.CenterCuspH1RadiusComparison.actualCuspRadiusEvaluation
#print axioms W4W1.CenterCuspH1RadiusComparison.actualCuspRadiusEvaluation
#check W4W1.CenterCuspH1RadiusComparison.actualCuspRadiusEvaluation_bijective
#print axioms W4W1.CenterCuspH1RadiusComparison.actualCuspRadiusEvaluation_bijective
#check W4W1.CenterCuspH1RadiusComparison.nativeCuspInvariantEquivCuspCohomology
#print axioms W4W1.CenterCuspH1RadiusComparison.nativeCuspInvariantEquivCuspCohomology
#check W4W1.CenterCuspH1RadiusComparison.actualCuspRadiusSectionsEquivCuspCohomology
#print axioms W4W1.CenterCuspH1RadiusComparison.actualCuspRadiusSectionsEquivCuspCohomology
#check W4W1.CenterCuspH1RadiusComparison.CuspTargetRadiusSections
#print axioms W4W1.CenterCuspH1RadiusComparison.CuspTargetRadiusSections
#check W4W1.CenterCuspH1RadiusComparison.cuspTargetRadiusEvaluation
#print axioms W4W1.CenterCuspH1RadiusComparison.cuspTargetRadiusEvaluation
#check W4W1.CenterCuspH1RadiusComparison.cuspTargetRadiusEvaluation_bijective
#print axioms W4W1.CenterCuspH1RadiusComparison.cuspTargetRadiusEvaluation_bijective
#check W4W1.CenterCuspH1RadiusComparison.cuspTargetRadiusSectionsEquivCuspCohomology
#print axioms W4W1.CenterCuspH1RadiusComparison.cuspTargetRadiusSectionsEquivCuspCohomology

/-! ## `W4W1.CenterCuspH1RadiusRestriction` -/

#check W4W1.CenterCuspH1RadiusRestriction.cuspCoordinateDisc_mono
#print axioms W4W1.CenterCuspH1RadiusRestriction.cuspCoordinateDisc_mono
#check W4W1.CenterCuspH1RadiusRestriction.actualCuspRadiusRestriction_bijective
#print axioms W4W1.CenterCuspH1RadiusRestriction.actualCuspRadiusRestriction_bijective
#check W4W1.CenterCuspH1RadiusRestriction.cuspTargetRadiusRestriction_bijective
#print axioms W4W1.CenterCuspH1RadiusRestriction.cuspTargetRadiusRestriction_bijective

/-! ## `W4W1.CenterCuspH1TargetStalk` -/

#check W4W1.CenterCuspH1TargetStalk.cuspTargetRadiusGerm_isIso
#print axioms W4W1.CenterCuspH1TargetStalk.cuspTargetRadiusGerm_isIso
#check W4W1.CenterCuspH1TargetStalk.cuspTargetRadiusGermEquiv
#print axioms W4W1.CenterCuspH1TargetStalk.cuspTargetRadiusGermEquiv
#check W4W1.CenterCuspH1TargetStalk.cuspTargetStalkEquivNativeInvariant
#print axioms W4W1.CenterCuspH1TargetStalk.cuspTargetStalkEquivNativeInvariant
#check W4W1.CenterCuspH1TargetStalk.cuspTargetStalkEquivNativeInvariant_germ
#print axioms W4W1.CenterCuspH1TargetStalk.cuspTargetStalkEquivNativeInvariant_germ
#check W4W1.CenterCuspH1TargetStalk.cuspTargetStalkEquivCuspCohomology
#print axioms W4W1.CenterCuspH1TargetStalk.cuspTargetStalkEquivCuspCohomology

/-! ## `W4W1.CenterCuspH1GlobalGerms` -/

#check W4W1.CenterCuspH1GlobalGerms.actualCuspRadiusPeripheralEvaluation
#print axioms W4W1.CenterCuspH1GlobalGerms.actualCuspRadiusPeripheralEvaluation
#check W4W1.CenterCuspH1GlobalGerms.actualCuspRadiusPeripheralEvaluation_bijective
#print axioms W4W1.CenterCuspH1GlobalGerms.actualCuspRadiusPeripheralEvaluation_bijective
#check W4W1.CenterCuspH1GlobalGerms.cuspTargetStalkEquivPeripheralInvariant
#print axioms W4W1.CenterCuspH1GlobalGerms.cuspTargetStalkEquivPeripheralInvariant
#check W4W1.CenterCuspH1GlobalGerms.cuspTargetPeripheralCoordinateOne
#print axioms W4W1.CenterCuspH1GlobalGerms.cuspTargetPeripheralCoordinateOne
#check W4W1.CenterCuspH1GlobalGerms.cuspTargetPeripheralCoordinateOne_isIso
#print axioms W4W1.CenterCuspH1GlobalGerms.cuspTargetPeripheralCoordinateOne_isIso
#check W4W1.CenterCuspH1GlobalGerms.cuspTargetPeripheralCoordinateOne_germ
#print axioms W4W1.CenterCuspH1GlobalGerms.cuspTargetPeripheralCoordinateOne_germ
#check W4W1.CenterCuspH1GlobalGerms.cuspRadiusSectionEvaluation_globalRestriction
#print axioms W4W1.CenterCuspH1GlobalGerms.cuspRadiusSectionEvaluation_globalRestriction
#check W4W1.CenterCuspH1GlobalGerms.comparisonOnCuspRadius_globalRestriction
#print axioms W4W1.CenterCuspH1GlobalGerms.comparisonOnCuspRadius_globalRestriction
#check W4W1.CenterCuspH1GlobalGerms.actualCuspRadiusPeripheralEvaluation_globalRestriction
#print axioms W4W1.CenterCuspH1GlobalGerms.actualCuspRadiusPeripheralEvaluation_globalRestriction
#check W4W1.CenterCuspH1GlobalGerms.actualCuspRadiusPeripheralEvaluation_globalRestriction_coe
#print axioms W4W1.CenterCuspH1GlobalGerms.actualCuspRadiusPeripheralEvaluation_globalRestriction_coe
#check W4W1.CenterCuspH1GlobalGerms.cuspTargetPeripheralCoordinateOne_globalGerm
#print axioms W4W1.CenterCuspH1GlobalGerms.cuspTargetPeripheralCoordinateOne_globalGerm
#check W4W1.CenterCuspH1GlobalGerms.cuspTargetPeripheralCoordinateOne_globalGerm_mem_specializationRange
#print axioms W4W1.CenterCuspH1GlobalGerms.cuspTargetPeripheralCoordinateOne_globalGerm_mem_specializationRange

/-! ## `W4W1.CenterCuspH1PatchFibre` -/

#check W4W1.CenterCuspH1PatchFibre.CuspData
#print axioms W4W1.CenterCuspH1PatchFibre.CuspData
#check W4W1.CenterCuspH1PatchFibre.cuspRadiusRegularBase
#print axioms W4W1.CenterCuspH1PatchFibre.cuspRadiusRegularBase
#check W4W1.CenterCuspH1PatchFibre.cuspRadiusParameter
#print axioms W4W1.CenterCuspH1PatchFibre.cuspRadiusParameter
#check W4W1.CenterCuspH1PatchFibre.cuspRadiusParameter_norm_lt
#print axioms W4W1.CenterCuspH1PatchFibre.cuspRadiusParameter_norm_lt
#check W4W1.CenterCuspH1PatchFibre.cuspRadiusParameter_ne_zero
#print axioms W4W1.CenterCuspH1PatchFibre.cuspRadiusParameter_ne_zero
#check W4W1.CenterCuspH1PatchFibre.cuspRadiusRegularBase_mem_cuspPatch
#print axioms W4W1.CenterCuspH1PatchFibre.cuspRadiusRegularBase_mem_cuspPatch
#check W4W1.CenterCuspH1PatchFibre.NativeCuspRadiusFibre
#print axioms W4W1.CenterCuspH1PatchFibre.NativeCuspRadiusFibre
#check W4W1.CenterCuspH1PatchFibre.nativeCuspRadiusFibreIntoPatch
#print axioms W4W1.CenterCuspH1PatchFibre.nativeCuspRadiusFibreIntoPatch
#check W4W1.CenterCuspH1PatchFibre.nativeCuspRadiusFibreIntoPatch_homology_surjective
#print axioms W4W1.CenterCuspH1PatchFibre.nativeCuspRadiusFibreIntoPatch_homology_surjective
#check W4W1.CenterCuspH1PatchFibre.exists_uniform_cuspRadiusFibreIntoPatch_homology_surjective
#print axioms W4W1.CenterCuspH1PatchFibre.exists_uniform_cuspRadiusFibreIntoPatch_homology_surjective

/-! ## `W4W1.CenterCuspH1LiteralFibre` -/

#check W4W1.CenterCuspH1LiteralFibre.CuspRadiusFibreInPatch
#print axioms W4W1.CenterCuspH1LiteralFibre.CuspRadiusFibreInPatch
#check W4W1.CenterCuspH1LiteralFibre.nativeCuspRadiusFibreInPatchHomeomorph
#print axioms W4W1.CenterCuspH1LiteralFibre.nativeCuspRadiusFibreInPatchHomeomorph
#check W4W1.CenterCuspH1LiteralFibre.cuspRadiusFibreInPatchHomeomorph
#print axioms W4W1.CenterCuspH1LiteralFibre.cuspRadiusFibreInPatchHomeomorph
#check W4W1.CenterCuspH1LiteralFibre.nativeCuspRadiusFibreHomeomorph
#print axioms W4W1.CenterCuspH1LiteralFibre.nativeCuspRadiusFibreHomeomorph
#check W4W1.CenterCuspH1LiteralFibre.literalCuspRadiusFibreIntoPatch
#print axioms W4W1.CenterCuspH1LiteralFibre.literalCuspRadiusFibreIntoPatch
#check W4W1.CenterCuspH1LiteralFibre.literalCuspRadiusFibreIntoPatch_comp_nativeHomeomorph
#print axioms W4W1.CenterCuspH1LiteralFibre.literalCuspRadiusFibreIntoPatch_comp_nativeHomeomorph
#check W4W1.CenterCuspH1LiteralFibre.literalCuspRadiusFibreIntoPatch_homology_surjective
#print axioms W4W1.CenterCuspH1LiteralFibre.literalCuspRadiusFibreIntoPatch_homology_surjective
#check W4W1.CenterCuspH1LiteralFibre.exists_uniform_literalCuspRadiusFibreIntoPatch_homology_surjective
#print axioms W4W1.CenterCuspH1LiteralFibre.exists_uniform_literalCuspRadiusFibreIntoPatch_homology_surjective
#check W4W1.CenterCuspH1LiteralFibre.literalCuspRadiusPullbackOne
#print axioms W4W1.CenterCuspH1LiteralFibre.literalCuspRadiusPullbackOne
#check W4W1.CenterCuspH1LiteralFibre.literalCuspRadiusPullbackOne_injective
#print axioms W4W1.CenterCuspH1LiteralFibre.literalCuspRadiusPullbackOne_injective
#check W4W1.CenterCuspH1LiteralFibre.exists_uniform_literalCuspRadiusPullbackOne_injective
#print axioms W4W1.CenterCuspH1LiteralFibre.exists_uniform_literalCuspRadiusPullbackOne_injective

/-! ## `W4W1.CenterCuspPositiveLiteralPullback` -/

#check W4W1.CenterCuspPositiveLiteralPullback.literalCuspRadiusPullbackPositive
#print axioms W4W1.CenterCuspPositiveLiteralPullback.literalCuspRadiusPullbackPositive
#check W4W1.CenterCuspPositiveLiteralPullback.literalCuspRadiusPullbackPositive_injective
#print axioms W4W1.CenterCuspPositiveLiteralPullback.literalCuspRadiusPullbackPositive_injective
#check W4W1.CenterCuspPositiveLiteralPullback.exists_uniform_literalCuspRadiusPullbackPositive_injective
#print axioms W4W1.CenterCuspPositiveLiteralPullback.exists_uniform_literalCuspRadiusPullbackPositive_injective

/-! ## `W4W1.CenterCuspH1PatchEvaluation` -/

#check W4W1.CenterCuspH1PatchEvaluation.literalCuspRadiusFibreIntoPatch_eq_induced
#print axioms W4W1.CenterCuspH1PatchEvaluation.literalCuspRadiusFibreIntoPatch_eq_induced
#check W4W1.CenterCuspH1PatchEvaluation.cuspFillingPatchHomeomorph
#print axioms W4W1.CenterCuspH1PatchEvaluation.cuspFillingPatchHomeomorph
#check W4W1.CenterCuspH1PatchEvaluation.specialCuspFibrePatchHomotopyEquiv
#print axioms W4W1.CenterCuspH1PatchEvaluation.specialCuspFibrePatchHomotopyEquiv
#check W4W1.CenterCuspH1PatchEvaluation.specialCuspFibrePatchHomotopyEquiv_toFun
#print axioms W4W1.CenterCuspH1PatchEvaluation.specialCuspFibrePatchHomotopyEquiv_toFun
#check W4W1.CenterCuspH1PatchEvaluation.cuspPatchOpenPreimageHomeomorph
#print axioms W4W1.CenterCuspH1PatchEvaluation.cuspPatchOpenPreimageHomeomorph
#check W4W1.CenterCuspH1PatchEvaluation.specialCuspFibrePatchOpenHomotopyEquiv
#print axioms W4W1.CenterCuspH1PatchEvaluation.specialCuspFibrePatchOpenHomotopyEquiv
#check W4W1.CenterCuspH1PatchEvaluation.specialCuspFibrePatchOpenHomotopyEquiv_toFun
#print axioms W4W1.CenterCuspH1PatchEvaluation.specialCuspFibrePatchOpenHomotopyEquiv_toFun
#check W4W1.CenterCuspH1PatchEvaluation.CuspPatchExt
#print axioms W4W1.CenterCuspH1PatchEvaluation.CuspPatchExt
#check W4W1.CenterCuspH1PatchEvaluation.CuspPatchAmbientExt
#print axioms W4W1.CenterCuspH1PatchEvaluation.CuspPatchAmbientExt
#check W4W1.CenterCuspH1PatchEvaluation.CuspRadiusFibreExt
#print axioms W4W1.CenterCuspH1PatchEvaluation.CuspRadiusFibreExt
#check W4W1.CenterCuspH1PatchEvaluation.cuspPatchExtToNative
#print axioms W4W1.CenterCuspH1PatchEvaluation.cuspPatchExtToNative
#check W4W1.CenterCuspH1PatchEvaluation.literalCuspRadiusExtPullback
#print axioms W4W1.CenterCuspH1PatchEvaluation.literalCuspRadiusExtPullback
#check W4W1.CenterCuspH1PatchEvaluation.literalCuspRadiusExtPullback_naturality
#print axioms W4W1.CenterCuspH1PatchEvaluation.literalCuspRadiusExtPullback_naturality
#check W4W1.CenterCuspH1PatchEvaluation.literalCuspRadiusExtPullback_injective
#print axioms W4W1.CenterCuspH1PatchEvaluation.literalCuspRadiusExtPullback_injective
#check W4W1.CenterCuspH1PatchEvaluation.exists_uniform_literalCuspRadiusExtPullback_injective
#print axioms W4W1.CenterCuspH1PatchEvaluation.exists_uniform_literalCuspRadiusExtPullback_injective
#check W4W1.CenterCuspH1PatchEvaluation.cuspPatchRegularEvaluation
#print axioms W4W1.CenterCuspH1PatchEvaluation.cuspPatchRegularEvaluation
#check W4W1.CenterCuspH1PatchEvaluation.cuspPatchRegularEvaluation_injective
#print axioms W4W1.CenterCuspH1PatchEvaluation.cuspPatchRegularEvaluation_injective
#check W4W1.CenterCuspH1PatchEvaluation.exists_uniform_cuspPatchRegularEvaluation_injective
#print axioms W4W1.CenterCuspH1PatchEvaluation.exists_uniform_cuspPatchRegularEvaluation_injective
#check W4W1.CenterCuspH1PatchEvaluation.cuspPatchCuspEvaluation
#print axioms W4W1.CenterCuspH1PatchEvaluation.cuspPatchCuspEvaluation
#check W4W1.CenterCuspH1PatchEvaluation.cuspPatchCuspEvaluation_bijective
#print axioms W4W1.CenterCuspH1PatchEvaluation.cuspPatchCuspEvaluation_bijective
#check W4W1.CenterCuspH1PatchEvaluation.cuspPatchSourceGerm
#print axioms W4W1.CenterCuspH1PatchEvaluation.cuspPatchSourceGerm
#check W4W1.CenterCuspH1PatchEvaluation.cuspPatchSourceGerm_comp_stalkToFibreExt
#print axioms W4W1.CenterCuspH1PatchEvaluation.cuspPatchSourceGerm_comp_stalkToFibreExt
#check W4W1.CenterCuspH1PatchEvaluation.cuspPatchSourceGerm_isIso
#print axioms W4W1.CenterCuspH1PatchEvaluation.cuspPatchSourceGerm_isIso

/-! ## `W4W1.CenterCuspPositivePatchEvaluation` -/

#check W4W1.CenterCuspPositivePatchEvaluation.CuspPatchExtPositive
#print axioms W4W1.CenterCuspPositivePatchEvaluation.CuspPatchExtPositive
#check W4W1.CenterCuspPositivePatchEvaluation.CuspPatchAmbientExtPositive
#print axioms W4W1.CenterCuspPositivePatchEvaluation.CuspPatchAmbientExtPositive
#check W4W1.CenterCuspPositivePatchEvaluation.CuspRadiusFibreExtPositive
#print axioms W4W1.CenterCuspPositivePatchEvaluation.CuspRadiusFibreExtPositive
#check W4W1.CenterCuspPositivePatchEvaluation.cuspPatchExtToNativePositive
#print axioms W4W1.CenterCuspPositivePatchEvaluation.cuspPatchExtToNativePositive
#check W4W1.CenterCuspPositivePatchEvaluation.literalCuspRadiusExtPullbackPositive
#print axioms W4W1.CenterCuspPositivePatchEvaluation.literalCuspRadiusExtPullbackPositive
#check W4W1.CenterCuspPositivePatchEvaluation.literalCuspRadiusExtPullbackPositive_naturality
#print axioms W4W1.CenterCuspPositivePatchEvaluation.literalCuspRadiusExtPullbackPositive_naturality
#check W4W1.CenterCuspPositivePatchEvaluation.literalCuspRadiusExtPullbackPositive_injective
#print axioms W4W1.CenterCuspPositivePatchEvaluation.literalCuspRadiusExtPullbackPositive_injective
#check W4W1.CenterCuspPositivePatchEvaluation.exists_uniform_literalCuspRadiusExtPullbackPositive_injective
#print axioms W4W1.CenterCuspPositivePatchEvaluation.exists_uniform_literalCuspRadiusExtPullbackPositive_injective
#check W4W1.CenterCuspPositivePatchEvaluation.cuspPatchRegularEvaluationPositive
#print axioms W4W1.CenterCuspPositivePatchEvaluation.cuspPatchRegularEvaluationPositive
#check W4W1.CenterCuspPositivePatchEvaluation.cuspPatchRegularEvaluationPositive_injective
#print axioms W4W1.CenterCuspPositivePatchEvaluation.cuspPatchRegularEvaluationPositive_injective
#check W4W1.CenterCuspPositivePatchEvaluation.exists_uniform_cuspPatchRegularEvaluationPositive_injective
#print axioms W4W1.CenterCuspPositivePatchEvaluation.exists_uniform_cuspPatchRegularEvaluationPositive_injective
#check W4W1.CenterCuspPositivePatchEvaluation.cuspPatchCuspEvaluationPositive
#print axioms W4W1.CenterCuspPositivePatchEvaluation.cuspPatchCuspEvaluationPositive
#check W4W1.CenterCuspPositivePatchEvaluation.cuspPatchCuspEvaluationPositive_bijective
#print axioms W4W1.CenterCuspPositivePatchEvaluation.cuspPatchCuspEvaluationPositive_bijective
#check W4W1.CenterCuspPositivePatchEvaluation.cuspPatchSourceGermPositive
#print axioms W4W1.CenterCuspPositivePatchEvaluation.cuspPatchSourceGermPositive
#check W4W1.CenterCuspPositivePatchEvaluation.cuspPatchSourceGermPositive_comp_stalkToFibreExt
#print axioms W4W1.CenterCuspPositivePatchEvaluation.cuspPatchSourceGermPositive_comp_stalkToFibreExt
#check W4W1.CenterCuspPositivePatchEvaluation.cuspPatchSourceGermPositive_isIso
#print axioms W4W1.CenterCuspPositivePatchEvaluation.cuspPatchSourceGermPositive_isIso

/-! ## `W4W1.CenterCuspPositiveTargetStalk` -/

#check W4W1.CenterCuspPositiveTargetStalk.CuspPeripheralInvariantPositive
#print axioms W4W1.CenterCuspPositiveTargetStalk.CuspPeripheralInvariantPositive
#check W4W1.CenterCuspPositiveTargetStalk.mem_cuspPeripheralInvariantPositive_iff
#print axioms W4W1.CenterCuspPositiveTargetStalk.mem_cuspPeripheralInvariantPositive_iff
#check W4W1.CenterCuspPositiveTargetStalk.cuspRadiusSectionEvaluationPositive
#print axioms W4W1.CenterCuspPositiveTargetStalk.cuspRadiusSectionEvaluationPositive
#check W4W1.CenterCuspPositiveTargetStalk.cuspRadiusSectionEvaluationPositive_bijective
#print axioms W4W1.CenterCuspPositiveTargetStalk.cuspRadiusSectionEvaluationPositive_bijective
#check W4W1.CenterCuspPositiveTargetStalk.cuspRadiusRestrictionPositive_bijective
#print axioms W4W1.CenterCuspPositiveTargetStalk.cuspRadiusRestrictionPositive_bijective
#check W4W1.CenterCuspPositiveTargetStalk.ActualCuspRadiusSectionsPositive
#print axioms W4W1.CenterCuspPositiveTargetStalk.ActualCuspRadiusSectionsPositive
#check W4W1.CenterCuspPositiveTargetStalk.comparisonOnCuspRadiusPositive
#print axioms W4W1.CenterCuspPositiveTargetStalk.comparisonOnCuspRadiusPositive
#check W4W1.CenterCuspPositiveTargetStalk.comparisonOnCuspRadiusPositive_bijective
#print axioms W4W1.CenterCuspPositiveTargetStalk.comparisonOnCuspRadiusPositive_bijective
#check W4W1.CenterCuspPositiveTargetStalk.actualCuspRadiusEvaluationPositive
#print axioms W4W1.CenterCuspPositiveTargetStalk.actualCuspRadiusEvaluationPositive
#check W4W1.CenterCuspPositiveTargetStalk.actualCuspRadiusEvaluationPositive_bijective
#print axioms W4W1.CenterCuspPositiveTargetStalk.actualCuspRadiusEvaluationPositive_bijective
#check W4W1.CenterCuspPositiveTargetStalk.actualCuspRadiusRestrictionPositive_bijective
#print axioms W4W1.CenterCuspPositiveTargetStalk.actualCuspRadiusRestrictionPositive_bijective
#check W4W1.CenterCuspPositiveTargetStalk.JStarRPositive
#print axioms W4W1.CenterCuspPositiveTargetStalk.JStarRPositive
#check W4W1.CenterCuspPositiveTargetStalk.CuspTargetRadiusSectionsPositive
#print axioms W4W1.CenterCuspPositiveTargetStalk.CuspTargetRadiusSectionsPositive
#check W4W1.CenterCuspPositiveTargetStalk.cuspTargetRadiusEvaluationPositive
#print axioms W4W1.CenterCuspPositiveTargetStalk.cuspTargetRadiusEvaluationPositive
#check W4W1.CenterCuspPositiveTargetStalk.cuspTargetRadiusEvaluationPositive_bijective
#print axioms W4W1.CenterCuspPositiveTargetStalk.cuspTargetRadiusEvaluationPositive_bijective
#check W4W1.CenterCuspPositiveTargetStalk.cuspTargetRadiusRestrictionPositive_bijective
#print axioms W4W1.CenterCuspPositiveTargetStalk.cuspTargetRadiusRestrictionPositive_bijective
#check W4W1.CenterCuspPositiveTargetStalk.cuspTargetRadiusGermPositive_isIso
#print axioms W4W1.CenterCuspPositiveTargetStalk.cuspTargetRadiusGermPositive_isIso
#check W4W1.CenterCuspPositiveTargetStalk.cuspTargetRadiusGermEquivPositive
#print axioms W4W1.CenterCuspPositiveTargetStalk.cuspTargetRadiusGermEquivPositive
#check W4W1.CenterCuspPositiveTargetStalk.cuspTargetStalkEquivPeripheralPositive
#print axioms W4W1.CenterCuspPositiveTargetStalk.cuspTargetStalkEquivPeripheralPositive
#check W4W1.CenterCuspPositiveTargetStalk.cuspTargetStalkEquivPeripheralPositive_germ
#print axioms W4W1.CenterCuspPositiveTargetStalk.cuspTargetStalkEquivPeripheralPositive_germ

/-! ## `W4W1.CenterCuspPositiveGlobalGerms` -/

#check W4W1.CenterCuspPositiveGlobalGerms.ActualRegularSectionsTwo
#print axioms W4W1.CenterCuspPositiveGlobalGerms.ActualRegularSectionsTwo
#check W4W1.CenterCuspPositiveGlobalGerms.actualRegularSectionsTwoEquivInt
#print axioms W4W1.CenterCuspPositiveGlobalGerms.actualRegularSectionsTwoEquivInt
#check W4W1.CenterCuspPositiveGlobalGerms.ActualRegularSectionsThree
#print axioms W4W1.CenterCuspPositiveGlobalGerms.ActualRegularSectionsThree
#check W4W1.CenterCuspPositiveGlobalGerms.actualRegularSectionsThreeEquivInt
#print axioms W4W1.CenterCuspPositiveGlobalGerms.actualRegularSectionsThreeEquivInt
#check W4W1.CenterCuspPositiveGlobalGerms.cuspRadiusSectionEvaluationPositive_globalRestriction
#print axioms W4W1.CenterCuspPositiveGlobalGerms.cuspRadiusSectionEvaluationPositive_globalRestriction
#check W4W1.CenterCuspPositiveGlobalGerms.comparisonOnCuspRadiusPositive_globalRestriction
#print axioms W4W1.CenterCuspPositiveGlobalGerms.comparisonOnCuspRadiusPositive_globalRestriction
#check W4W1.CenterCuspPositiveGlobalGerms.actualCuspRadiusEvaluationPositive_globalRestriction
#print axioms W4W1.CenterCuspPositiveGlobalGerms.actualCuspRadiusEvaluationPositive_globalRestriction
#check W4W1.CenterCuspPositiveGlobalGerms.cuspTargetStalkEquivPeripheralPositive_globalGerm
#print axioms W4W1.CenterCuspPositiveGlobalGerms.cuspTargetStalkEquivPeripheralPositive_globalGerm
#check W4W1.CenterCuspPositiveGlobalGerms.cuspTargetStalkEquivPeripheralPositive_globalGerm_two
#print axioms W4W1.CenterCuspPositiveGlobalGerms.cuspTargetStalkEquivPeripheralPositive_globalGerm_two
#check W4W1.CenterCuspPositiveGlobalGerms.cuspTargetStalkEquivPeripheralPositive_globalGerm_three
#print axioms W4W1.CenterCuspPositiveGlobalGerms.cuspTargetStalkEquivPeripheralPositive_globalGerm_three

/-! ## `W4W1.CenterCuspPositiveUnitMonicity` -/

#check W4W1.CenterCuspPositiveUnitMonicity.restrictionUnitPositive
#print axioms W4W1.CenterCuspPositiveUnitMonicity.restrictionUnitPositive
#check W4W1.CenterCuspPositiveUnitMonicity.cuspPatchCanonicalSectionPositive
#print axioms W4W1.CenterCuspPositiveUnitMonicity.cuspPatchCanonicalSectionPositive
#check W4W1.CenterCuspPositiveUnitMonicity.cuspPatchCanonicalSectionPositive_comp_cuspGerm
#print axioms W4W1.CenterCuspPositiveUnitMonicity.cuspPatchCanonicalSectionPositive_comp_cuspGerm
#check W4W1.CenterCuspPositiveUnitMonicity.restrictionUnitPositive_cusp_stalk_injective
#print axioms W4W1.CenterCuspPositiveUnitMonicity.restrictionUnitPositive_cusp_stalk_injective
#check W4W1.CenterCuspPositiveUnitMonicity.restrictionUnitPositive_cusp_stalk_mono
#print axioms W4W1.CenterCuspPositiveUnitMonicity.restrictionUnitPositive_cusp_stalk_mono
#check W4W1.CenterCuspPositiveUnitMonicity.restrictionUnitTwo_cusp_stalk_mono
#print axioms W4W1.CenterCuspPositiveUnitMonicity.restrictionUnitTwo_cusp_stalk_mono
#check W4W1.CenterCuspPositiveUnitMonicity.restrictionUnitThree_cusp_stalk_mono
#print axioms W4W1.CenterCuspPositiveUnitMonicity.restrictionUnitThree_cusp_stalk_mono

/-! ## `W4W1.CenterCuspPositiveGlobalRange` -/

#check W4W1.CenterCuspPositiveGlobalRange.sourceCuspStalkEquivPeripheralPositive
#print axioms W4W1.CenterCuspPositiveGlobalRange.sourceCuspStalkEquivPeripheralPositive
#check W4W1.CenterCuspPositiveGlobalRange.restrictionUnitPositiveCuspLinear
#print axioms W4W1.CenterCuspPositiveGlobalRange.restrictionUnitPositiveCuspLinear
#check W4W1.CenterCuspPositiveGlobalRange.restrictionUnitCuspPeripheralEndomorphismPositive
#print axioms W4W1.CenterCuspPositiveGlobalRange.restrictionUnitCuspPeripheralEndomorphismPositive
#check W4W1.CenterCuspPositiveGlobalRange.restrictionUnitCuspPeripheralEndomorphismPositive_injective
#print axioms W4W1.CenterCuspPositiveGlobalRange.restrictionUnitCuspPeripheralEndomorphismPositive_injective
#check W4W1.CenterCuspPositiveGlobalRange.exists_ne_zero_smul_mem_restrictionUnitCuspPeripheralEndomorphismPositive_range
#print axioms W4W1.CenterCuspPositiveGlobalRange.exists_ne_zero_smul_mem_restrictionUnitCuspPeripheralEndomorphismPositive_range
#check W4W1.CenterCuspPositiveGlobalRange.commonCharacterTwoCuspPeripheral
#print axioms W4W1.CenterCuspPositiveGlobalRange.commonCharacterTwoCuspPeripheral
#check W4W1.CenterCuspPositiveGlobalRange.commonCharacterThreeCuspPeripheral
#print axioms W4W1.CenterCuspPositiveGlobalRange.commonCharacterThreeCuspPeripheral
#check W4W1.CenterCuspPositiveGlobalRange.exists_ne_zero_cusp_global_germ_two_preimage
#print axioms W4W1.CenterCuspPositiveGlobalRange.exists_ne_zero_cusp_global_germ_two_preimage
#check W4W1.CenterCuspPositiveGlobalRange.exists_ne_zero_cusp_global_germ_three_preimage
#print axioms W4W1.CenterCuspPositiveGlobalRange.exists_ne_zero_cusp_global_germ_three_preimage

/-! ## `W4W1.CenterFiniteHigherGlobalGerms` -/

#check W4W1.CenterFiniteHigherGlobalGerms.Base
#print axioms W4W1.CenterFiniteHigherGlobalGerms.Base
#check W4W1.CenterFiniteHigherGlobalGerms.R2
#print axioms W4W1.CenterFiniteHigherGlobalGerms.R2
#check W4W1.CenterFiniteHigherGlobalGerms.NearbyR2
#print axioms W4W1.CenterFiniteHigherGlobalGerms.NearbyR2
#check W4W1.CenterFiniteHigherGlobalGerms.NearbyGlobalSectionsTwo
#print axioms W4W1.CenterFiniteHigherGlobalGerms.NearbyGlobalSectionsTwo
#check W4W1.CenterFiniteHigherGlobalGerms.nearbyGlobalSectionsTwoEquivInt
#print axioms W4W1.CenterFiniteHigherGlobalGerms.nearbyGlobalSectionsTwoEquivInt
#check W4W1.CenterFiniteHigherGlobalGerms.R3
#print axioms W4W1.CenterFiniteHigherGlobalGerms.R3
#check W4W1.CenterFiniteHigherGlobalGerms.NearbyR3
#print axioms W4W1.CenterFiniteHigherGlobalGerms.NearbyR3
#check W4W1.CenterFiniteHigherGlobalGerms.NearbyGlobalSectionsThree
#print axioms W4W1.CenterFiniteHigherGlobalGerms.NearbyGlobalSectionsThree
#check W4W1.CenterFiniteHigherGlobalGerms.nearbyGlobalSectionsThreeEquivInt
#print axioms W4W1.CenterFiniteHigherGlobalGerms.nearbyGlobalSectionsThreeEquivInt
#check W4W1.CenterFiniteHigherGlobalGerms.normalizedNeighborhoodEvaluation_global_two
#print axioms W4W1.CenterFiniteHigherGlobalGerms.normalizedNeighborhoodEvaluation_global_two
#check W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationTwo
#print axioms W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationTwo
#check W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationTwo_injective
#print axioms W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationTwo_injective
#check W4W1.CenterFiniteHigherGlobalGerms.commonCharacterTwo_eq_paperCommonCharacterTwo
#print axioms W4W1.CenterFiniteHigherGlobalGerms.commonCharacterTwo_eq_paperCommonCharacterTwo
#check W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationTwo_globalGerm
#print axioms W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationTwo_globalGerm
#check W4W1.CenterFiniteHigherGlobalGerms.exists_finiteStalkPreimage_globalGerm_two_of_even
#print axioms W4W1.CenterFiniteHigherGlobalGerms.exists_finiteStalkPreimage_globalGerm_two_of_even
#check W4W1.CenterFiniteHigherGlobalGerms.exists_both_finiteStalkPreimages_globalGerm_two_of_even
#print axioms W4W1.CenterFiniteHigherGlobalGerms.exists_both_finiteStalkPreimages_globalGerm_two_of_even
#check W4W1.CenterFiniteHigherGlobalGerms.normalizedNeighborhoodEvaluation_global_three
#print axioms W4W1.CenterFiniteHigherGlobalGerms.normalizedNeighborhoodEvaluation_global_three
#check W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationThree
#print axioms W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationThree
#check W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationThree_injective
#print axioms W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationThree_injective
#check W4W1.CenterFiniteHigherGlobalGerms.commonCharacterThree_eq_paperCommonCharacterThree
#print axioms W4W1.CenterFiniteHigherGlobalGerms.commonCharacterThree_eq_paperCommonCharacterThree
#check W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationThree_globalGerm
#print axioms W4W1.CenterFiniteHigherGlobalGerms.finiteNearbyEvaluationThree_globalGerm
#check W4W1.CenterFiniteHigherGlobalGerms.exists_finiteStalkPreimage_globalGerm_three_of_even
#print axioms W4W1.CenterFiniteHigherGlobalGerms.exists_finiteStalkPreimage_globalGerm_three_of_even
#check W4W1.CenterFiniteHigherGlobalGerms.exists_both_finiteStalkPreimages_globalGerm_three_of_even
#print axioms W4W1.CenterFiniteHigherGlobalGerms.exists_both_finiteStalkPreimages_globalGerm_three_of_even

/-! ## `W4W1.CenterHigherGlobalSections` -/

#check W4W1.CenterHigherGlobalSections.Base
#print axioms W4W1.CenterHigherGlobalSections.Base
#check W4W1.CenterHigherGlobalSections.GlobalSectionsTwo
#print axioms W4W1.CenterHigherGlobalSections.GlobalSectionsTwo
#check W4W1.CenterHigherGlobalSections.restrictionUnitTwo
#print axioms W4W1.CenterHigherGlobalSections.restrictionUnitTwo
#check W4W1.CenterHigherGlobalSections.globalRestrictionTwo
#print axioms W4W1.CenterHigherGlobalSections.globalRestrictionTwo
#check W4W1.CenterHigherGlobalSections.restrictionUnitTwo_mono
#print axioms W4W1.CenterHigherGlobalSections.restrictionUnitTwo_mono
#check W4W1.CenterHigherGlobalSections.globalRestrictionTwo_injective
#print axioms W4W1.CenterHigherGlobalSections.globalRestrictionTwo_injective
#check W4W1.CenterHigherGlobalSections.nearbyGlobalSectionsTwoEquivInt_symm_two_mul
#print axioms W4W1.CenterHigherGlobalSections.nearbyGlobalSectionsTwoEquivInt_symm_two_mul
#check W4W1.CenterHigherGlobalSections.exists_ne_zero_even_cusp_global_germ_two_preimage
#print axioms W4W1.CenterHigherGlobalSections.exists_ne_zero_even_cusp_global_germ_two_preimage
#check W4W1.CenterHigherGlobalSections.exists_globalSectionTwo_coordinate_ne_zero
#print axioms W4W1.CenterHigherGlobalSections.exists_globalSectionTwo_coordinate_ne_zero
#check W4W1.CenterHigherGlobalSections.globalRestrictionTwo_range_ne_bot
#print axioms W4W1.CenterHigherGlobalSections.globalRestrictionTwo_range_ne_bot
#check W4W1.CenterHigherGlobalSections.globalSectionsTwoEquivInt
#print axioms W4W1.CenterHigherGlobalSections.globalSectionsTwoEquivInt
#check W4W1.CenterHigherGlobalSections.centerE₂ZeroTwoEquivInt
#print axioms W4W1.CenterHigherGlobalSections.centerE₂ZeroTwoEquivInt
#check W4W1.CenterHigherGlobalSections.GlobalSectionsThree
#print axioms W4W1.CenterHigherGlobalSections.GlobalSectionsThree
#check W4W1.CenterHigherGlobalSections.restrictionUnitThree
#print axioms W4W1.CenterHigherGlobalSections.restrictionUnitThree
#check W4W1.CenterHigherGlobalSections.globalRestrictionThree
#print axioms W4W1.CenterHigherGlobalSections.globalRestrictionThree
#check W4W1.CenterHigherGlobalSections.restrictionUnitThree_mono
#print axioms W4W1.CenterHigherGlobalSections.restrictionUnitThree_mono
#check W4W1.CenterHigherGlobalSections.globalRestrictionThree_injective
#print axioms W4W1.CenterHigherGlobalSections.globalRestrictionThree_injective
#check W4W1.CenterHigherGlobalSections.nearbyGlobalSectionsThreeEquivInt_symm_two_mul
#print axioms W4W1.CenterHigherGlobalSections.nearbyGlobalSectionsThreeEquivInt_symm_two_mul
#check W4W1.CenterHigherGlobalSections.exists_ne_zero_even_cusp_global_germ_three_preimage
#print axioms W4W1.CenterHigherGlobalSections.exists_ne_zero_even_cusp_global_germ_three_preimage
#check W4W1.CenterHigherGlobalSections.exists_globalSectionThree_coordinate_ne_zero
#print axioms W4W1.CenterHigherGlobalSections.exists_globalSectionThree_coordinate_ne_zero
#check W4W1.CenterHigherGlobalSections.globalRestrictionThree_range_ne_bot
#print axioms W4W1.CenterHigherGlobalSections.globalRestrictionThree_range_ne_bot
#check W4W1.CenterHigherGlobalSections.globalSectionsThreeEquivInt
#print axioms W4W1.CenterHigherGlobalSections.globalSectionsThreeEquivInt
#check W4W1.CenterHigherGlobalSections.centerE₂ZeroThreeEquivInt
#print axioms W4W1.CenterHigherGlobalSections.centerE₂ZeroThreeEquivInt

/-! ## `W4W1.CenterCuspH1UnitMonicity` -/

#check W4W1.CenterCuspH1UnitMonicity.cuspPatchCanonicalSection
#print axioms W4W1.CenterCuspH1UnitMonicity.cuspPatchCanonicalSection
#check W4W1.CenterCuspH1UnitMonicity.cuspPatchCanonicalSection_comp_cuspGerm
#print axioms W4W1.CenterCuspH1UnitMonicity.cuspPatchCanonicalSection_comp_cuspGerm
#check W4W1.CenterCuspH1UnitMonicity.restrictionUnit_cusp_stalk_injective
#print axioms W4W1.CenterCuspH1UnitMonicity.restrictionUnit_cusp_stalk_injective
#check W4W1.CenterCuspH1UnitMonicity.restrictionUnit_cusp_stalk_mono
#print axioms W4W1.CenterCuspH1UnitMonicity.restrictionUnit_cusp_stalk_mono
#check W4W1.CenterCuspH1UnitMonicity.restrictionUnit_mono
#print axioms W4W1.CenterCuspH1UnitMonicity.restrictionUnit_mono
#check W4W1.CenterCuspH1UnitMonicity.wholeBaseCoordinate_injective
#print axioms W4W1.CenterCuspH1UnitMonicity.wholeBaseCoordinate_injective

/-! ## `W4W1.CenterFiniteH1GlobalGerms` -/

#check W4W1.CenterFiniteH1GlobalGerms.nearbyEvaluationOne_eq_uct
#print axioms W4W1.CenterFiniteH1GlobalGerms.nearbyEvaluationOne_eq_uct
#check W4W1.CenterFiniteH1GlobalGerms.coverSourcePathConnectedSpace
#print axioms W4W1.CenterFiniteH1GlobalGerms.coverSourcePathConnectedSpace
#check W4W1.CenterFiniteH1GlobalGerms.comparisonHomActualIsIso
#print axioms W4W1.CenterFiniteH1GlobalGerms.comparisonHomActualIsIso
#check W4W1.CenterFiniteH1GlobalGerms.GeometricGlobalSections
#print axioms W4W1.CenterFiniteH1GlobalGerms.GeometricGlobalSections
#check W4W1.CenterFiniteH1GlobalGerms.geometricGlobalCoefficient_eq_smul
#print axioms W4W1.CenterFiniteH1GlobalGerms.geometricGlobalCoefficient_eq_smul
#check W4W1.CenterFiniteH1GlobalGerms.normalizedStalkEvaluation_globalGerm
#print axioms W4W1.CenterFiniteH1GlobalGerms.normalizedStalkEvaluation_globalGerm
#check W4W1.CenterFiniteH1GlobalGerms.pushedComparisonOne
#print axioms W4W1.CenterFiniteH1GlobalGerms.pushedComparisonOne
#check W4W1.CenterFiniteH1GlobalGerms.finiteTargetCoordinateOne
#print axioms W4W1.CenterFiniteH1GlobalGerms.finiteTargetCoordinateOne
#check W4W1.CenterFiniteH1GlobalGerms.finiteTargetCoordinateOne_mono
#print axioms W4W1.CenterFiniteH1GlobalGerms.finiteTargetCoordinateOne_mono
#check W4W1.CenterFiniteH1GlobalGerms.finiteNearbyUnit_comp_finiteTargetCoordinateOne
#print axioms W4W1.CenterFiniteH1GlobalGerms.finiteNearbyUnit_comp_finiteTargetCoordinateOne
#check W4W1.CenterFiniteH1GlobalGerms.evaluatedFiniteNearbyUnitOne
#print axioms W4W1.CenterFiniteH1GlobalGerms.evaluatedFiniteNearbyUnitOne
#check W4W1.CenterFiniteH1GlobalGerms.evaluatedFiniteNearbyUnitOne_eq
#print axioms W4W1.CenterFiniteH1GlobalGerms.evaluatedFiniteNearbyUnitOne_eq
#check W4W1.CenterFiniteH1GlobalGerms.evaluatedFiniteNearbyUnitOne_range
#print axioms W4W1.CenterFiniteH1GlobalGerms.evaluatedFiniteNearbyUnitOne_range
#check W4W1.CenterFiniteH1GlobalGerms.exists_finiteStalkPreimage_iff_coordinate_mem_range
#print axioms W4W1.CenterFiniteH1GlobalGerms.exists_finiteStalkPreimage_iff_coordinate_mem_range
#check W4W1.CenterFiniteH1GlobalGerms.finiteTargetCoordinateOne_globalGerm
#print axioms W4W1.CenterFiniteH1GlobalGerms.finiteTargetCoordinateOne_globalGerm
#check W4W1.CenterFiniteH1GlobalGerms.exists_finiteStalkPreimage_globalGerm_iff
#print axioms W4W1.CenterFiniteH1GlobalGerms.exists_finiteStalkPreimage_globalGerm_iff
#check W4W1.CenterFiniteH1GlobalGerms.exists_both_finiteStalkPreimages_globalGerm_iff
#print axioms W4W1.CenterFiniteH1GlobalGerms.exists_both_finiteStalkPreimages_globalGerm_iff

/-! ## `W4W1.CenterR1WholeBaseSections` -/

#check W4W1.CenterR1WholeBaseSections.sourceCuspStalkEquivNative
#print axioms W4W1.CenterR1WholeBaseSections.sourceCuspStalkEquivNative
#check W4W1.CenterR1WholeBaseSections.PeripheralCuspInvariant
#print axioms W4W1.CenterR1WholeBaseSections.PeripheralCuspInvariant
#check W4W1.CenterR1WholeBaseSections.sourceCuspStalkEquivPeripheral
#print axioms W4W1.CenterR1WholeBaseSections.sourceCuspStalkEquivPeripheral
#check W4W1.CenterR1WholeBaseSections.targetCuspStalkEquivPeripheral
#print axioms W4W1.CenterR1WholeBaseSections.targetCuspStalkEquivPeripheral
#check W4W1.CenterR1WholeBaseSections.targetCuspStalkEquivPeripheral_apply
#print axioms W4W1.CenterR1WholeBaseSections.targetCuspStalkEquivPeripheral_apply
#check W4W1.CenterR1WholeBaseSections.restrictionUnitCuspLinear
#print axioms W4W1.CenterR1WholeBaseSections.restrictionUnitCuspLinear
#check W4W1.CenterR1WholeBaseSections.restrictionUnitCuspPeripheralEndomorphism
#print axioms W4W1.CenterR1WholeBaseSections.restrictionUnitCuspPeripheralEndomorphism
#check W4W1.CenterR1WholeBaseSections.restrictionUnitCuspPeripheralEndomorphism_injective
#print axioms W4W1.CenterR1WholeBaseSections.restrictionUnitCuspPeripheralEndomorphism_injective
#check W4W1.CenterR1WholeBaseSections.commonCharacterCuspPeripheral
#print axioms W4W1.CenterR1WholeBaseSections.commonCharacterCuspPeripheral
#check W4W1.CenterR1WholeBaseSections.exists_ne_zero_smul_commonCharacter_mem_cuspUnit_range
#print axioms W4W1.CenterR1WholeBaseSections.exists_ne_zero_smul_commonCharacter_mem_cuspUnit_range
#check W4W1.CenterR1WholeBaseSections.targetCuspStalkEquivPeripheral_globalGerm
#print axioms W4W1.CenterR1WholeBaseSections.targetCuspStalkEquivPeripheral_globalGerm
#check W4W1.CenterR1WholeBaseSections.exists_ne_zero_cusp_global_germ_preimage
#print axioms W4W1.CenterR1WholeBaseSections.exists_ne_zero_cusp_global_germ_preimage
#check W4W1.CenterR1WholeBaseSections.exists_ne_zero_twelve_dvd_cusp_global_germ_preimage
#print axioms W4W1.CenterR1WholeBaseSections.exists_ne_zero_twelve_dvd_cusp_global_germ_preimage
#check W4W1.CenterR1WholeBaseSections.exists_wholeBaseSection_coordinate_ne_zero
#print axioms W4W1.CenterR1WholeBaseSections.exists_wholeBaseSection_coordinate_ne_zero
#check W4W1.CenterR1WholeBaseSections.wholeBaseCoordinate_range_ne_bot
#print axioms W4W1.CenterR1WholeBaseSections.wholeBaseCoordinate_range_ne_bot
#check W4W1.CenterR1WholeBaseSections.wholeBaseSectionsEquivInt
#print axioms W4W1.CenterR1WholeBaseSections.wholeBaseSectionsEquivInt
#check W4W1.CenterR1WholeBaseSections.centerE₂ZeroOneEquivInt
#print axioms W4W1.CenterR1WholeBaseSections.centerE₂ZeroOneEquivInt

/-! ## `W4W1.CenterHigherCuspSpecialization` -/

#check W4W1.CenterHigherCuspSpecialization.NearbyHomology
#print axioms W4W1.CenterHigherCuspSpecialization.NearbyHomology
#check W4W1.CenterHigherCuspSpecialization.CuspFillingHomology
#print axioms W4W1.CenterHigherCuspSpecialization.CuspFillingHomology
#check W4W1.CenterHigherCuspSpecialization.cuspSpecialization
#print axioms W4W1.CenterHigherCuspSpecialization.cuspSpecialization
#check W4W1.CenterHigherCuspSpecialization.cuspMonodromy
#print axioms W4W1.CenterHigherCuspSpecialization.cuspMonodromy
#check W4W1.CenterHigherCuspSpecialization.cuspSpecialization_surjective
#print axioms W4W1.CenterHigherCuspSpecialization.cuspSpecialization_surjective
#check W4W1.CenterHigherCuspSpecialization.cuspSpecialization_ker
#print axioms W4W1.CenterHigherCuspSpecialization.cuspSpecialization_ker
#check W4W1.CenterHigherCuspSpecialization.cuspSpecialization_dualMap_injective
#print axioms W4W1.CenterHigherCuspSpecialization.cuspSpecialization_dualMap_injective
#check W4W1.CenterHigherCuspSpecialization.cuspDualEquivInvariants
#print axioms W4W1.CenterHigherCuspSpecialization.cuspDualEquivInvariants
#check W4W1.CenterHigherCuspSpecialization.cuspDualEquivInvariants_coe
#print axioms W4W1.CenterHigherCuspSpecialization.cuspDualEquivInvariants_coe
#check W4W1.CenterHigherCuspSpecialization.NearbyCohomologyPositive
#print axioms W4W1.CenterHigherCuspSpecialization.NearbyCohomologyPositive
#check W4W1.CenterHigherCuspSpecialization.CuspCohomologyPositive
#print axioms W4W1.CenterHigherCuspSpecialization.CuspCohomologyPositive
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive
#check W4W1.CenterHigherCuspSpecialization.nearbyEvaluationPositive
#print axioms W4W1.CenterHigherCuspSpecialization.nearbyEvaluationPositive
#check W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositive
#print axioms W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositive
#check W4W1.CenterHigherCuspSpecialization.nearbyEvaluationPositive_isIso
#print axioms W4W1.CenterHigherCuspSpecialization.nearbyEvaluationPositive_isIso
#check W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositive_isIso
#print axioms W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositive_isIso
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_evaluation
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_evaluation
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_injective
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_injective
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_mono
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackPositive_mono
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive
#check W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositiveLinear
#print axioms W4W1.CenterHigherCuspSpecialization.cuspEvaluationPositiveLinear
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive_eq
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive_eq
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive_range
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackPositive_range
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackTwo
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackTwo
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackThree
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackThree
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackTwo
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackTwo
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackThree
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackThree
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackTwo_mono
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackTwo_mono
#check W4W1.CenterHigherCuspSpecialization.cuspPullbackThree_mono
#print axioms W4W1.CenterHigherCuspSpecialization.cuspPullbackThree_mono
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackTwo_range
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackTwo_range
#check W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackThree_range
#print axioms W4W1.CenterHigherCuspSpecialization.evaluatedCuspPullbackThree_range
#check W4W1.CenterHigherCuspSpecialization.cuspCohomologyFreeWord
#print axioms W4W1.CenterHigherCuspSpecialization.cuspCohomologyFreeWord
#check W4W1.CenterHigherCuspSpecialization.sourceFreeTriangleHom_cuspCohomologyFreeWord_inv
#print axioms W4W1.CenterHigherCuspSpecialization.sourceFreeTriangleHom_cuspCohomologyFreeWord_inv
#check W4W1.CenterHigherCuspSpecialization.cuspMonodromy_dualMap_eq_regularCohomologyRepresentation
#print axioms W4W1.CenterHigherCuspSpecialization.cuspMonodromy_dualMap_eq_regularCohomologyRepresentation
#check W4W1.CenterHigherCuspSpecialization.commonCharacterTwo_cusp_fixed
#print axioms W4W1.CenterHigherCuspSpecialization.commonCharacterTwo_cusp_fixed
#check W4W1.CenterHigherCuspSpecialization.commonCharacterThree_cusp_fixed
#print axioms W4W1.CenterHigherCuspSpecialization.commonCharacterThree_cusp_fixed
#check W4W1.CenterHigherCuspSpecialization.smul_commonCharacterTwo_mem_evaluatedCuspPullbackTwo_range
#print axioms W4W1.CenterHigherCuspSpecialization.smul_commonCharacterTwo_mem_evaluatedCuspPullbackTwo_range
#check W4W1.CenterHigherCuspSpecialization.smul_commonCharacterThree_mem_evaluatedCuspPullbackThree_range
#print axioms W4W1.CenterHigherCuspSpecialization.smul_commonCharacterThree_mem_evaluatedCuspPullbackThree_range

-- CD17: actual-base cohomological dimension and the existing conditional circuit.
#check W4W1.CenterBaseCohomologicalDimension.derivedGlobalSections_isZero
#print axioms W4W1.CenterBaseCohomologicalDimension.derivedGlobalSections_isZero
#check W4W1.CenterBaseCohomologicalDimension.r1_derivedGlobalSections_three_four_isZero
#print axioms W4W1.CenterBaseCohomologicalDimension.r1_derivedGlobalSections_three_four_isZero
#check W4W1.CenterBaseCohomologicalDimension.higherDirectImage_derivedGlobalSections_isZero
#print axioms W4W1.CenterBaseCohomologicalDimension.higherDirectImage_derivedGlobalSections_isZero
#check W4W1.CenterBaseCohomologicalDimension.baseUnitSheaf_hasProjectiveDimensionLT_three
#print axioms W4W1.CenterBaseCohomologicalDimension.baseUnitSheaf_hasProjectiveDimensionLT_three
#check W4W1.CenterBaseCohomologicalDimension.fullCircuit
#print axioms W4W1.CenterBaseCohomologicalDimension.fullCircuit
#check W4W1.CenterNativeFundamentalGroup.localOverlapToFilling_fundamentalGroup_surjective
#print axioms W4W1.CenterNativeFundamentalGroup.localOverlapToFilling_fundamentalGroup_surjective
#check W4W1.CenterNativeFundamentalGroup.regularPieceInclusion
#print axioms W4W1.CenterNativeFundamentalGroup.regularPieceInclusion
#check W4W1.CenterNativeFundamentalGroup.regularPieceInclusion_fundamentalGroup_surjective
#print axioms W4W1.CenterNativeFundamentalGroup.regularPieceInclusion_fundamentalGroup_surjective
#check W4W1.CenterNativeFundamentalGroup.cuspPieceInclusion
#print axioms W4W1.CenterNativeFundamentalGroup.cuspPieceInclusion
#check W4W1.CenterNativeFundamentalGroup.regularLatticeImage
#print axioms W4W1.CenterNativeFundamentalGroup.regularLatticeImage
#check W4W1.CenterNativeFundamentalGroup.cuspKernel_image_eq_one
#print axioms W4W1.CenterNativeFundamentalGroup.cuspKernel_image_eq_one
#check W4W1.CenterNativeFundamentalGroup.markedPoint
#print axioms W4W1.CenterNativeFundamentalGroup.markedPoint
#check W4W1.CenterNativeFundamentalGroup.markedCuspKernel_image_eq_one
#print axioms W4W1.CenterNativeFundamentalGroup.markedCuspKernel_image_eq_one
#check W4W1.CenterNativeFundamentalGroup.markedMeridian
#print axioms W4W1.CenterNativeFundamentalGroup.markedMeridian
#check W4W1.CenterNativeFundamentalGroup.markedMeridian_first_conjugation
#print axioms W4W1.CenterNativeFundamentalGroup.markedMeridian_first_conjugation
#check W4W1.CenterNativeFundamentalGroup.markedMeridian_second_conjugation
#print axioms W4W1.CenterNativeFundamentalGroup.markedMeridian_second_conjugation
#check W4W1.CenterNativeFundamentalGroup.markedMeridian_product_eq_one
#print axioms W4W1.CenterNativeFundamentalGroup.markedMeridian_product_eq_one
#check W4W1.CenterNativeFundamentalGroup.markedLatticeImage_eq_zpow_gamma
#print axioms W4W1.CenterNativeFundamentalGroup.markedLatticeImage_eq_zpow_gamma
#check W4W1.CenterNativeFundamentalGroup.markedLatticeEpsilon_commute_first
#print axioms W4W1.CenterNativeFundamentalGroup.markedLatticeEpsilon_commute_first
#check W4W1.CenterNativeFundamentalGroup.markedLatticeEpsilon_commute_second
#print axioms W4W1.CenterNativeFundamentalGroup.markedLatticeEpsilon_commute_second
#check W4W1.CenterNativeFundamentalGroup.markedHom_ext
#print axioms W4W1.CenterNativeFundamentalGroup.markedHom_ext
#check W4W1.CenterNativeFundamentalGroup.markedHom_eq_one
#print axioms W4W1.CenterNativeFundamentalGroup.markedHom_eq_one
#check W4W1.CenterNativeFundamentalGroup.marked_all_commute
#print axioms W4W1.CenterNativeFundamentalGroup.marked_all_commute
#check W4W1.CenterNativeFundamentalGroup.ellipticPieceInclusion
#print axioms W4W1.CenterNativeFundamentalGroup.ellipticPieceInclusion
#check W4W1.CenterNativeFundamentalGroup.ellipticAttachingBasepoint_eq
#print axioms W4W1.CenterNativeFundamentalGroup.ellipticAttachingBasepoint_eq
#check W4W1.CenterNativeFundamentalGroup.ellipticAttachingLoop_eq_regular
#print axioms W4W1.CenterNativeFundamentalGroup.ellipticAttachingLoop_eq_regular
#check W4W1.CenterNativeFundamentalGroup.ellipticAttachingFibreLoop_eq_regularColumn
#print axioms W4W1.CenterNativeFundamentalGroup.ellipticAttachingFibreLoop_eq_regularColumn
#check W4W1.CenterNativeFundamentalGroup.ellipticTransportedAttachingClass
#print axioms W4W1.CenterNativeFundamentalGroup.ellipticTransportedAttachingClass
#check W4W1.CenterNativeFundamentalGroup.ellipticTransportedAttachingClass_pow_order
#print axioms W4W1.CenterNativeFundamentalGroup.ellipticTransportedAttachingClass_pow_order
#check W4W1.CenterNativeFundamentalGroup.ellipticTransportedAttachingClass_eq_baseSection
#print axioms W4W1.CenterNativeFundamentalGroup.ellipticTransportedAttachingClass_eq_baseSection
#check W4W1.CenterNativeFundamentalGroup.markedMeridian_finite_powers
#print axioms W4W1.CenterNativeFundamentalGroup.markedMeridian_finite_powers
#check W4W1.CenterNativeFundamentalGroup.markedFundamentalGroup_eq_one
#print axioms W4W1.CenterNativeFundamentalGroup.markedFundamentalGroup_eq_one
#check W4W1.CenterNativeFundamentalGroup.zero_simplyConnectedSpace
#print axioms W4W1.CenterNativeFundamentalGroup.zero_simplyConnectedSpace
#check W4W1.CenterNativeComplexAtlas.centerSpace_zero_isComplexManifold
#print axioms W4W1.CenterNativeComplexAtlas.centerSpace_zero_isComplexManifold
#check W4W1.CenterNativeComplexAtlas.w4_zero
#print axioms W4W1.CenterNativeComplexAtlas.w4_zero
#check W4W1.CenterNativeComplexAtlas.w1_zero
#print axioms W4W1.CenterNativeComplexAtlas.w1_zero
#check W4W1.CenterNativeComplexAtlas.homeomorph
#print axioms W4W1.CenterNativeComplexAtlas.homeomorph
#check W4W1.CenterNativeComplexAtlas.modelEquiv
#print axioms W4W1.CenterNativeComplexAtlas.modelEquiv
#check W4W1.CenterNativeComplexAtlas.exists_complex_analytic_atlas
#print axioms W4W1.CenterNativeComplexAtlas.exists_complex_analytic_atlas
#check W4W1.CenterNativeComplexAtlas.exists_complex_atlas
#print axioms W4W1.CenterNativeComplexAtlas.exists_complex_atlas
#check W4W1.CenterNativeComplexAtlas.mathoverflow_1973_native
#print axioms W4W1.CenterNativeComplexAtlas.mathoverflow_1973_native

#check W4W1.NativeCornerThree.width
#print axioms W4W1.NativeCornerThree.width
#check W4W1.NativeCornerThree.stripLeft
#print axioms W4W1.NativeCornerThree.stripLeft
#check W4W1.NativeCornerThree.corner
#print axioms W4W1.NativeCornerThree.corner
#check W4W1.NativeCornerThree.domain
#print axioms W4W1.NativeCornerThree.domain
#check W4W1.NativeCornerThree.cornerCayley
#print axioms W4W1.NativeCornerThree.cornerCayley
#check W4W1.NativeCornerThree.cornerChart
#print axioms W4W1.NativeCornerThree.cornerChart
#check W4W1.NativeCornerThree.rootRadius
#print axioms W4W1.NativeCornerThree.rootRadius
#check W4W1.NativeCornerThree.chartRadius
#print axioms W4W1.NativeCornerThree.chartRadius
#check W4W1.NativeCornerThree.localSector
#print axioms W4W1.NativeCornerThree.localSector

#check W4W1.NativeCornerThree.chart_properties
#print axioms W4W1.NativeCornerThree.chart_properties

#check W4W1.NativeCornerThree.exists_discHomeomorph
#print axioms W4W1.NativeCornerThree.exists_discHomeomorph

#check W4W1.NativeCornerThree.exists_reflected_germ
#print axioms W4W1.NativeCornerThree.exists_reflected_germ

#check W4W1.NativeCornerFour.corner
#print axioms W4W1.NativeCornerFour.corner
#check W4W1.NativeCornerFour.cornerCayley
#print axioms W4W1.NativeCornerFour.cornerCayley
#check W4W1.NativeCornerFour.cornerChart
#print axioms W4W1.NativeCornerFour.cornerChart
#check W4W1.NativeCornerFour.rootRadius
#print axioms W4W1.NativeCornerFour.rootRadius
#check W4W1.NativeCornerFour.chartRadius
#print axioms W4W1.NativeCornerFour.chartRadius
#check W4W1.NativeCornerFour.localSector
#print axioms W4W1.NativeCornerFour.localSector

#check W4W1.NativeCornerFour.chart_properties
#print axioms W4W1.NativeCornerFour.chart_properties

#check W4W1.NativeCornerFour.exists_reflected_germ
#print axioms W4W1.NativeCornerFour.exists_reflected_germ

#check W4W1.NativeStraightSides.left_chart_properties
#print axioms W4W1.NativeStraightSides.left_chart_properties
#check W4W1.NativeStraightSides.right_chart_properties
#print axioms W4W1.NativeStraightSides.right_chart_properties

#check W4W1.NativeStraightSides.exists_left_reflected_germ
#print axioms W4W1.NativeStraightSides.exists_left_reflected_germ
#check W4W1.NativeStraightSides.exists_right_reflected_germ
#print axioms W4W1.NativeStraightSides.exists_right_reflected_germ

#check W4W1.NativeCircleSide.chart_properties
#print axioms W4W1.NativeCircleSide.chart_properties

#check W4W1.NativeCircleSide.exists_reflected_germ
#print axioms W4W1.NativeCircleSide.exists_reflected_germ

#check W4W1.NativeIdealCusp.parameter_geometry
#print axioms W4W1.NativeIdealCusp.parameter_geometry

#check W4W1.NativeIdealCusp.exists_reflected_germ
#print axioms W4W1.NativeIdealCusp.exists_reflected_germ

#check W4W1.NativeStraightSides.exists_left_boundary_limits
#print axioms W4W1.NativeStraightSides.exists_left_boundary_limits

#check W4W1.NativeStraightSides.exists_right_boundary_limits
#print axioms W4W1.NativeStraightSides.exists_right_boundary_limits

#check W4W1.NativeCircleSide.exists_boundary_limits
#print axioms W4W1.NativeCircleSide.exists_boundary_limits

#check W4W1.NativeCornerThree.exists_boundary_limits
#print axioms W4W1.NativeCornerThree.exists_boundary_limits

#check W4W1.NativeCornerFour.exists_boundary_limits
#print axioms W4W1.NativeCornerFour.exists_boundary_limits

#check W4W1.NativeIdealCusp.exists_boundary_limits
#print axioms W4W1.NativeIdealCusp.exists_boundary_limits

#check W4W1.NativeCompactifiedDomain.topology_properties
#print axioms W4W1.NativeCompactifiedDomain.topology_properties

#check W4W1.NativeCompactifiedDomain.domainHomeomorph
#print axioms W4W1.NativeCompactifiedDomain.domainHomeomorph

#check W4W1.NativeCompactifiedDomain.domainHomeomorph_coordinates
#print axioms W4W1.NativeCompactifiedDomain.domainHomeomorph_coordinates

#check W4W1.NativeCompactifiedDomain.closure_geometry
#print axioms W4W1.NativeCompactifiedDomain.closure_geometry

#check W4W1.NativeCompactifiedDomain.boundary_classification
#print axioms W4W1.NativeCompactifiedDomain.boundary_classification

#check W4W1.NativeBoundaryLimits.disc_boundary_limits
#print axioms W4W1.NativeBoundaryLimits.disc_boundary_limits

#check W4W1.NativeClosedDisc.closed_disc_extension
#print axioms W4W1.NativeClosedDisc.closed_disc_extension

#check W4W1.NativeMarkedNormalization.marked_normalization
#print axioms W4W1.NativeMarkedNormalization.marked_normalization

#check W4W1.NativeHalfFord.geometry
#print axioms W4W1.NativeHalfFord.geometry

#check W4W1.NativeHalfFord.supplied_signed_map
#print axioms W4W1.NativeHalfFord.supplied_signed_map

#check W4W1.NativeHalfFord.exists_signed_map
#print axioms W4W1.NativeHalfFord.exists_signed_map

#check W4W1.NativeFordFold.geometry
#print axioms W4W1.NativeFordFold.geometry

#check W4W1.NativeFordFold.supplied_fold
#print axioms W4W1.NativeFordFold.supplied_fold

#check W4W1.NativeFordFold.exists_fold
#print axioms W4W1.NativeFordFold.exists_fold

#check W4W1.LegacyAnalyticRealization.homeomorph
#print axioms W4W1.LegacyAnalyticRealization.homeomorph

#check W4W1.LegacyAnalyticRealization.legacyAnalyticRealization
#print axioms W4W1.LegacyAnalyticRealization.legacyAnalyticRealization

#check W4W1.LegacyAnalyticRealization.mathoverflow_1973_of_legacyRealization
#print axioms W4W1.LegacyAnalyticRealization.mathoverflow_1973_of_legacyRealization

#check Center.Native.Placeholders.closed_eq
#print axioms Center.Native.Placeholders.closed_eq
#check Center.Native.nativeCarrierDataOfHomology
#print axioms Center.Native.nativeCarrierDataOfHomology
#check Center.Native.native_w1_zero_of_homology
#print axioms Center.Native.native_w1_zero_of_homology
#check Center.Native.mathoverflow_1973_of_native_homology
#print axioms Center.Native.mathoverflow_1973_of_native_homology
#check Center.Native.native_w1_zero
#print axioms Center.Native.native_w1_zero
#check Center.Native.mathoverflow_1973_of_native
#print axioms Center.Native.mathoverflow_1973_of_native
#check Center.Native.mathoverflow_1973_of_native_realization
#print axioms Center.Native.mathoverflow_1973_of_native_realization

-- The old-threefold identification applied to the native endpoint.
#check Center.Native.mathoverflow_1973_of_identification
#print axioms Center.Native.mathoverflow_1973_of_identification

-- The native member is a six-sphere exactly at zero framing; the carrier circuit through simple
-- connectivity; the raw circuit of the native family and its supplier from the local lifts.
#check @Center.Native.native_w1_iff_of_homology
#print axioms Center.Native.native_w1_iff_of_homology
#check @Center.CarrierData.circuit_of_zero_condition
#print axioms Center.CarrierData.circuit_of_zero_condition
#check @Center.CarrierData.simplyConnected_and_iff_zero
#print axioms Center.CarrierData.simplyConnected_and_iff_zero
#check @Center.Native.native_raw_threeStepCircuit
#print axioms Center.Native.native_raw_threeStepCircuit
#check @Center.Native.native_raw_w2_iff
#print axioms Center.Native.native_raw_w2_iff
#check @Center.Native.native_raw_threeStepCircuit_of_localLifts
#print axioms Center.Native.native_raw_threeStepCircuit_of_localLifts
-- The native six-sphere endpoint with no hypothesis (`W4W1/NativeEndpoint.lean`): the homology
-- receipts `closedCenter_homologyReceipts` and the analytic realization
-- `Complex.FixedCarrier.nativeAnalyticRealization` of the native zero member.
#check @Center.Native.native_w1_zero_native
#print axioms Center.Native.native_w1_zero_native
#check @Center.Native.mathoverflow_1973_native
#print axioms Center.Native.mathoverflow_1973_native
-- The raw three-step circuit of the native family with no hypothesis
-- (`W4W1/NativeCircuitEndpoint.lean`): `native_raw_threeStepCircuit` and `native_raw_w2_iff`
-- applied to `closedCenter_homologyReceipts` and the nontrivial `E₂^{0,3}` of the zero member.
#check @Center.Native.pageTwo_zeroThree_nontrivial_zero
#print axioms Center.Native.pageTwo_zeroThree_nontrivial_zero
#check @Center.Native.native_raw_threeStepCircuit_native
#print axioms Center.Native.native_raw_threeStepCircuit_native
#check @Center.Native.native_raw_w2_iff_native
#print axioms Center.Native.native_raw_w2_iff_native
