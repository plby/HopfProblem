/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Proof.Topology.Sheaves.Cohomology.SphereTwo
import Center.Proof.Analysis.Complex.RiemannMapping.SectorRoots
import Center.Proof.AlgebraicTopology.Hurewicz.SphereGenerator
import Center.Proof.Algebra.Group.ResidualRelations
import Center.Proof.AlgebraicTopology.FundamentalGroup.VanKampen.FiniteStarCharacter
import Center.Proof.Compat.Contragredient
import Center.Proof.Compat.LerayDegreeZero
import Center.Native.Lattice
import Center.Native.TriangleGroup
import Center.Native.LatticeData
import Center.Native.Torus
import Center.Native.EulerClass
import Center.Native.LatticeTable
import Center.Native.Carrier
import Center.Native.HomeomorphAction
import Center.Native.HyperbolicBase
import Center.Native.OpenCenter
import Center.Native.DeckGroupStructure
import Center.Native.BaseProjection
import Center.Native.BaseFaithful
import Center.Native.DeckGroupProper
import Center.Native.BaseFixedPoint
import Center.Native.CuspLift
import Center.Native.CuspCoordinate
import Center.Native.CuspEnd
import Lib.Topology.Covering.Naturality
import Center.Native.CuspEndFundamentalGroup
import Center.Native.DeckGroupCharacter
import Center.Native.ClosedCenterFundamentalGroup
import Center.Native.CapFundamentalGroup
import Center.Native.CuspEndProper
import Center.Native.BaseDiscrete
import Center.Native.CuspStabilizer
import Center.Native.Covering
import Center.Native.CompactCore
import Center.Native.TileBoundary
import Center.Native.BasePlane
import Center.Native.BaseCuspEnd
import Center.Native.LerayPage
import Lib.Topology.Gluing.OpenEmbedding
import Center.Native.OpenCenterFundamentalGroup
import Center.Native.ClosedCenterGluing
import Center.Native.BaseSphere
import Center.Native.BaseCohomology
import Center.Native.LowerPage
import Center.Native.ZeroCohomology
import Center.Native.ToricClosed
import Center.Native.Placeholders
import Center.Native.CuspShear
import Center.Native.ClosedCenter
import Center.Native.LatticeTableHigher
import Center.Native.CyclicCohomology
import Center.Native.RankOne
import Center.Native.ToricCap.Fan
import Center.Native.ToricCap.Charts
import Center.Native.ToricCap.Threefold
import Center.Native.ToricCap.Action
import Center.Native.ToricCap.CollarParam
import Center.Native.ToricCap.Collar
import Center.Native.ToricCap.InnerCap
import Center.Native.ToricCap.Projection
import Center.Native.ToricCap.Freeness
import Center.Native.ToricCap.SimplyConnected
import Center.Native.ToricCap.FundamentalGroup
import Center.Native.ToricCap.CuspData
import Center.Native.ToricCap.CentralFibre
import Lib.Geometry.Manifold.Gluing.OpenEmbedding
import Center.Native.Smooth.OpenCenter
import Center.Native.Smooth.ToricCap
import Center.Native.Smooth.Overlap
import Center.Native.Smooth.OverlapInverse
import Center.Native.Smooth.ClosedCenter
import Center.Native.RegularLocus
import Center.Native.RegularFibre
import Center.Native.RegularStalk
import Center.Native.RegularConnected
import Center.Native.TorusCohomologyAction
import Center.Native.RegularStalkMap
import Center.Native.RegularLocalConstancy
import Center.Native.RegularLocalSystem
import Center.Native.TorusInvariants
import Center.Native.NoTransfer
import Center.Native.CuspFibre.Invariants
import Center.Native.CuspFibre.BranchRows
import Center.Native.CuspFibre.Divisor
import Center.Native.CuspFibre.Stalk
import Center.Native.CuspFibre.Specialization
import Center.Native.AnalyticRealization
import Center.Native.LatticeAgreement
import Center.Native.BaseAgreement
import Center.Native.CuspFibre.Geometry
import Center.Native.CuspFibre.Retraction
import Center.Native.CuspFibre.StalkEvaluation
import Center.Native.CuspFibre.NearbyUnit
import Center.Native.CuspFibre.ModelNearbyUnit
import Center.Native.TorusCohomologyRing
import Center.Native.Complex.OpenCenter
import Center.Native.Complex.ToricCap
import Center.Native.Complex.ClosedCenter
import Center.Native.Complex.FinitePointCharts
import Center.Native.RawLowerPage
import Center.Native.CharacterSection
import Center.Native.FinitePointWang
import Center.Native.FinitePointSpecialization
import Center.Native.Complex.PeriodInput
import Center.Native.Complex.PeriodFamily
import Center.Native.Complex.AttachingInput
import Center.Native.CuspFibre.CollapseCoordinates
import Center.Native.CuspFibre.CollapseSeparation
import Center.Native.CuspFibre.CollapseEdges
import Center.Native.CuspFibre.CollapsePeriods
import Center.Native.CuspFibre.MixedCollapse
import Center.Native.CuspFibre.PolygonClass
import Center.Native.CuspFibre.CollapseFormula
import Center.Native.CuspFibre.PositiveGeometry
import Center.Native.CuspFibre.BoundaryLift
import Center.Native.CuspFibre.PositiveLogarithms
import Center.Native.CuspFibre.InwardPush
import Center.Native.CuspFibre.Collapse
import Center.Native.CuspFibre.InwardSpecialization
import Center.Native.CuspFibre.LowDegrees
import Center.Native.CuspFibre.DegreeTwoSpecialization
import Center.Native.CuspFibre.CupSpecialization
import Center.Native.CuspFibre.CupSections
import Center.Native.CuspFibre.IntegralSpecialization
import Center.Native.Complex.GraphAlgebra
import Center.Native.Complex.GraphNormalization
import Center.Native.Algebra.MarkedExtension
import Center.Native.Algebra.AffineDeckComparison
import Center.Native.Algebra.ExteriorForm
import Center.Native.Algebra.SquareZeroQuotient
import Center.Native.Complex.Geometry
import Center.Native.Complex.Marking
import Center.Native.Complex.ScalarLift
import Center.Native.Complex.CoefficientTorsor
import Center.Native.Complex.CoefficientLine
import Center.Native.Complex.FirstExtension
import Center.Native.Complex.SecondExtension
import Center.Native.Complex.Nondegeneracy
import Center.Native.Complex.PeriodPlane
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Complex.Freedom
import Center.Native.Complex.CuspFrame
import Center.Native.Complex.CuspGauge
import Center.Native.Complex.CuspInput
import Center.Native.Complex.Fan
import Center.Native.Complex.Existence
import Center.Native.Complex.CuspScope
import Center.Native.Complex.CuspLift
import Center.Native.Complex.AnnularComparison
import Center.Native.Complex.BoundaryClass
import Center.Native.Complex.CuspReceipt
import Center.Native.Complex.RelativeAttachment
import Center.Native.Algebra.MappingTorusTranslations
import Center.Native.Algebra.SmoothFillingGauge
import Center.Native.Algebra.NoetherComplement.BaseData
import Center.Native.Algebra.NoetherComplement.InnerEnd
import Center.Native.Algebra.NoetherComplement.Character
import Center.Native.Algebra.NoetherComplement.Coordinates
import Center.Native.Algebra.NoetherComplement.Nonsplitting
import Center.Native.Algebra.NoetherComplement.Forms
import Center.Native.Algebra.NoetherComplement.FormDivisors
import Center.Native.Algebra.NoetherComplement.OpenComparison
import Center.Native.Algebra.NoetherComplement.FiniteCharts
import Center.Native.Algebra.NoetherComplement.Deck
import Center.Native.Algebra.NoetherComplement.KernelTorus
import Center.Native.Algebra.NoetherComplement.Cusp
import Center.Native.Algebra.NoetherComplement.Gauge
import Center.Native.Algebra.NoetherComplement.GaugeGenerator
import Center.Native.Algebra.NoetherComplement.GaugeImage
import Center.Native.Algebra.NoetherComplement.Residues
import Center.Native.Algebra.NoetherComplement.Collar
import Center.Native.Algebra.NoetherComplement.PuncturedCap
import Center.Native.Algebra.NoetherComplement.OverlapComparison
import Center.Native.Algebra.NoetherComplement.CapComparison
import Center.Native.Algebra.NoetherComplement.Reconstruction
import Center.Native.Algebra.NoetherComplement.SmoothComparison
import Center.Native.Algebra.NoetherComplement.Coherence
import Center.Native.Algebra.NoetherComplement.EqualWinding
import Center.Native.Algebra.NoetherComplement.MeridianDisc
import Center.Native.Algebra.NoetherComplement.Meridian
import Center.Native.Algebra.NoetherComplement.SignedCharge
import Center.Native.Algebra.ProjectorExchangeCore
import Center.Native.Algebra.NoetherComplement.CoreFlag
import Center.Native.Algebra.NoetherComplement.CorePairing
import Center.Native.Algebra.NoetherComplement.CoreInverse
import Center.Native.Algebra.NoetherComplement.Nilpotents
import Center.Native.Algebra.NoetherComplement.Nonfactorization
import Center.Native.Algebra.NoetherComplement.NativeCarrier
import Center.Native.Algebra.NoetherComplement
import Center.Native.Complex.CuspTopology
import Center.Native.Complex.NaturalCusp
import Center.Native.Complex.CuspIntegralPlane
import Center.Native.Complex.CuspBase
import Center.Native.Complex.ClosedCuspEnd
import Center.Native.Complex.CuspObstruction
import Center.Native.Algebra.PeriodConvention
import Center.Native.Complex.FiniteMarking
import Center.Native.Complex.FiniteCoordinates
import Center.Native.Complex.FinitePeriods
import Center.Native.Complex.FiniteNeighborhoods
import Center.Native.Complex.FiniteOpenQuotient
import Center.Native.Complex.FiniteOverlap
import Center.Native.Complex.FiniteSmooth
import Center.Native.Complex.FiniteFillings
import Center.Native.Algebra.ThetaRecognition
import Center.Native.Complex.FixedCarrierTopology
import Center.Native.Complex.MarkedPeriods
import Center.Native.Complex.PeriodicFan
import Center.Native.Complex.MarkedOpenCenter
import Center.Native.Complex.RestrictedCover
import Center.Native.Complex.MarkedCompactBase
import Center.Native.Complex.CuspAttachment
import Center.Native.Complex.CommonHeightCollar
import Center.Native.Complex.CommonHeightRegluing
import Center.Native.Complex.FilledCuspComparison
import Center.Native.Complex.CuspFraming
import Center.Native.Complex.FilledCuspBoundary
import Center.Native.Complex.CompletedCuspComparison
import Center.Native.Complex.CuspCompactness
import Center.Native.Complex.CuspAlgebraicDimension
import Center.Native.Complex.MarkedCuspReceipt
import Center.Native.Complex.MarkedAttachment
import Center.Native.Complex.RestrictedComparison
import Center.Native.Complex.AnalyticCenterData
import Center.Native.Complex.FixedCarrierAtlas
import Center.Native.Complex.NativeRealization
import Center.Native.Complex.SmoothObstruction
import Center.Native.ForwardPageGeometry
import Center.Native.ForwardTorusMarking
import Center.Native.HomologyTopology
import Center.Native.HomologyApplication
import Center.Native.HomologyReceipts
import Center.Native.Algebra.SelectedRoundTrip
import Center.Native.ForwardStalks
import Center.Native.ForwardSections
import Center.Native.ForwardMiddle
import Center.Native.ForwardMiddleColumn
import Center.Native.ForwardClutching
import Center.Native.ForwardProducts
import Center.Native.ForwardTargets
import Center.Native.ForwardDifferentials
import Center.Native.ForwardFundamentalGroup
import Center.Native.FundamentalGroupPresentation
import Center.Native.Realization.Integral
import Center.Native.Realization.PeriodConvention
import Center.Native.Realization.CanonicalCap
import Center.Native.Realization.Analytic
import Center.Native.Realization.BoundaryComparison
import Lib.Topology.Sheaves.Cohomology.Parabolic
import Center.Native.Complex.ConifoldEdge
import Center.Native.Complex.ConifoldCenter

/-!
# Axiom probes for the center construction's declarations under `Center/Proof`

Compile this file directly; nothing imports it, because `#print axioms` is an evidence
command rather than library content.

`Solution.lean` probes the native proof's final theorem and `Lib/AxiomAudit.lean` the reusable
library; neither covers `Center/Proof`.  The probes below moved here verbatim from
`Hopf/Proof/AxiomAudit.lean` together with their declarations:

* the four two-sphere vanishing theorems of
  `Center/Proof/Topology/Sheaves/Cohomology/SphereTwo.lean`;
* the cube-root wedge reversal `RiemannBoundary.principalRoot_three_reverse_of_wedge` and the
  rotated fourth-root wedge reversal `RiemannBoundary.rotatedPrincipalRootFour_reverse_of_wedge`
  of `Center/Proof/Analysis/Complex/RiemannMapping/SectorRoots.lean` (the latter was the last
  probe of `Hopf/Proof/AxiomAudit.lean`, now deleted).

`SixthHurewicz.exists_sphereMap_of_homologySixEquiv` of
`Center/Proof/AlgebraicTopology/Hurewicz/SphereGenerator.lean` had no probe before; it gets one
here.  So do `ResidualRelations.eq_one_of_mul_eq_one_cube_fourth` and
`FundamentalGroup.VanKampen.exists_stageCharacter`, whose `Lib/AxiomAudit.lean` probes were dropped
when their files went to `Hopf/Proof` (review of 2026-10-04, F6); with them every declaration of
`Center/Proof` is probed.
-/

/-! ## `Center.Proof.Topology.Sheaves.Cohomology.SphereTwo` -/

#check @TopCat.Sheaf.derivedGlobalSections_isZero_of_homeomorph_sphereTwo
#print axioms TopCat.Sheaf.derivedGlobalSections_isZero_of_homeomorph_sphereTwo
#check @TopCat.Sheaf.hasProjectiveDimensionLT_three_of_homeomorph_sphereTwo
#print axioms TopCat.Sheaf.hasProjectiveDimensionLT_three_of_homeomorph_sphereTwo
#check @TopCat.Sheaf.higherDirectImage_derivedGlobalSections_isZero_of_homeomorph_sphereTwo
#print axioms TopCat.Sheaf.higherDirectImage_derivedGlobalSections_isZero_of_homeomorph_sphereTwo
#check @TopCat.Sheaf.higherDirectImage_one_derivedGlobalSections_three_four_isZero_of_homeomorph_sphereTwo
#print axioms TopCat.Sheaf.higherDirectImage_one_derivedGlobalSections_three_four_isZero_of_homeomorph_sphereTwo

/-! ## `Center.Proof.Analysis.Complex.RiemannMapping.SectorRoots` -/

#check RiemannBoundary.principalRoot_three_reverse_of_wedge
#print axioms RiemannBoundary.principalRoot_three_reverse_of_wedge
#check RiemannBoundary.rotatedPrincipalRootFour_reverse_of_wedge
#print axioms RiemannBoundary.rotatedPrincipalRootFour_reverse_of_wedge

/-! ## `Center.Proof.AlgebraicTopology.Hurewicz.SphereGenerator` -/

#check SixthHurewicz.exists_sphereMap_of_homologySixEquiv
#print axioms SixthHurewicz.exists_sphereMap_of_homologySixEquiv

/-! ## `Center.Proof.Algebra.Group.ResidualRelations` -/

#check ResidualRelations.eq_one_of_mul_eq_one_cube_fourth
#print axioms ResidualRelations.eq_one_of_mul_eq_one_cube_fourth

/-! ## `Center.Proof.AlgebraicTopology.FundamentalGroup.VanKampen.FiniteStarCharacter` -/

#check FundamentalGroup.VanKampen.exists_stageCharacter
#print axioms FundamentalGroup.VanKampen.exists_stageCharacter

/-! ## `Center.Proof.Compat.Contragredient` -/

#check @LinearRepresentation.ofMultiplicativeEquiv
#print axioms LinearRepresentation.ofMultiplicativeEquiv
#check @LinearRepresentation.ofMultiplicative
#print axioms LinearRepresentation.ofMultiplicative
#check @LinearRepresentation.contragredient
#print axioms LinearRepresentation.contragredient
#check @LinearRepresentation.freeGroup_invariant_iff
#print axioms LinearRepresentation.freeGroup_invariant_iff

/-! ## `Center.Proof.Compat.LerayDegreeZero` -/

#check @CategoryTheory.Sheaf.Leray.higherDirectImageZeroIsoPushforward
#print axioms CategoryTheory.Sheaf.Leray.higherDirectImageZeroIsoPushforward
#check @CategoryTheory.Sheaf.Leray.higherDirectImageZeroSheafIsoPushforward
#print axioms CategoryTheory.Sheaf.Leray.higherDirectImageZeroSheafIsoPushforward

/-! ## `Center.Native.Lattice` -/

#check @Center.Native.A₁_pow_three
#print axioms Center.Native.A₁_pow_three
#check @Center.Native.A₂_pow_four
#print axioms Center.Native.A₂_pow_four
#check @Center.Native.A₁_transpose_mul_T₁
#print axioms Center.Native.A₁_transpose_mul_T₁
#check @Center.Native.A₁_norm_eγ
#print axioms Center.Native.A₁_norm_eγ
#check @Center.Native.γ_A₁_pow
#print axioms Center.Native.γ_A₁_pow
#check @Center.Native.M₀_sub_one_mulVec
#print axioms Center.Native.M₀_sub_one_mulVec

/-! ## `Center.Native.TriangleGroup` -/

#check @Center.Native.MonoidHom.ofPowEqOne
#print axioms Center.Native.MonoidHom.ofPowEqOne
#check @Center.Native.Γ.hom_ext
#print axioms Center.Native.Γ.hom_ext
#check @Center.Native.homologyRep
#print axioms Center.Native.homologyRep
#check @Center.Native.homologyRep_a₀
#print axioms Center.Native.homologyRep_a₀
#check @Center.Native.homologyRep_transpose_mul_cohomologyRep
#print axioms Center.Native.homologyRep_transpose_mul_cohomologyRep
#check @Center.Native.γ_homologyRep
#print axioms Center.Native.γ_homologyRep

/-! ## `Center.Native.Torus` -/

#check @Center.Native.intAct_mul
#print axioms Center.Native.intAct_mul
#check @Center.Native.affineCap_iterate
#print axioms Center.Native.affineCap_iterate
#check @Center.Native.capMap₁_iterate_ne
#print axioms Center.Native.capMap₁_iterate_ne
#check @Center.Native.capMap₂_iterate_ne
#print axioms Center.Native.capMap₂_iterate_ne
#check @Center.Native.capMap₁_iterate_three
#print axioms Center.Native.capMap₁_iterate_three
#check @Center.Native.capMap₂_iterate_four
#print axioms Center.Native.capMap₂_iterate_four
#check @Center.Native.continuous_capMap₁
#print axioms Center.Native.continuous_capMap₁

/-! ## `Center.Native.EulerClass` -/

#check @Center.Native.det_R
#print axioms Center.Native.det_R
#check @Center.Native.p_isUnit_iff
#print axioms Center.Native.p_isUnit_iff
#check @Center.Native.R_isUnit_iff
#print axioms Center.Native.R_isUnit_iff
#check @Center.Native.twelve_mul_euler
#print axioms Center.Native.twelve_mul_euler

/-! ## `Center.Native.LatticeTable` -/

#check @Center.Native.invariant_iff
#print axioms Center.Native.invariant_iff
#check @Center.Native.mem_coinvariantRelations_iff
#print axioms Center.Native.mem_coinvariantRelations_iff
#check @Center.Native.hiddenKernelRelation_iff
#print axioms Center.Native.hiddenKernelRelation_iff

/-! ## `Center.Native.Carrier` -/

#check @Center.Native.w4_to_w3
#print axioms Center.Native.w4_to_w3
#check @Center.Native.w3_to_w4
#print axioms Center.Native.w3_to_w4
#check @Center.CarrierData
#print axioms Center.CarrierData
#check @Center.Carrier
#print axioms Center.Carrier
#check @Center.FamilyCarrier
#print axioms Center.FamilyCarrier
#check @Center.FamilyCarrier.lowerTransferAtZero
#print axioms Center.FamilyCarrier.lowerTransferAtZero
#check @Center.FamilyCarrier.w3_to_w2
#print axioms Center.FamilyCarrier.w3_to_w2
#check @Center.FamilyCarrier.w1_to_w2
#print axioms Center.FamilyCarrier.w1_to_w2
#check @Center.Carrier.w1_to_w2
#print axioms Center.Carrier.w1_to_w2
#check @Center.Carrier.w2_to_w3
#print axioms Center.Carrier.w2_to_w3
#check @Center.Carrier.w3_to_w2
#print axioms Center.Carrier.w3_to_w2

/-! ## `Center.Native.HyperbolicBase` -/

#check @Center.Native.rot_mul
#print axioms Center.Native.rot_mul
#check @Center.Native.ell₁_pow_three
#print axioms Center.Native.ell₁_pow_three
#check @Center.Native.ell₂_pow_four
#print axioms Center.Native.ell₂_pow_four
#check @Center.Native.trace_ell₁_mul_ell₂
#print axioms Center.Native.trace_ell₁_mul_ell₂
#check @Center.Native.sl2_sq_eq
#print axioms Center.Native.sl2_sq_eq
#check @Center.Native.sl_neg_one_smul
#print axioms Center.Native.sl_neg_one_smul
#check @Center.Native.baseAction
#print axioms Center.Native.baseAction

/-! ## `Center.Native.OpenCenter` -/

#check @Center.Native.liftHomeo₁_mul_translation
#print axioms Center.Native.liftHomeo₁_mul_translation
#check @Center.Native.liftHomeo₂_mul_translation
#print axioms Center.Native.liftHomeo₂_mul_translation
#check @Center.Native.liftHomeo₁_pow_three
#print axioms Center.Native.liftHomeo₁_pow_three
#check @Center.Native.liftHomeo₂_pow_four
#print axioms Center.Native.liftHomeo₂_pow_four
#check @Center.Native.OpenCenter
#print axioms Center.Native.OpenCenter
#check @Center.Native.LatticeData.OpenCenterHypotheses.t2Space
#print axioms Center.Native.LatticeData.OpenCenterHypotheses.t2Space

/-! ## `Center.Native.CuspShear` -/

#check @Center.Native.shearVector_succ
#print axioms Center.Native.shearVector_succ
#check @Center.Native.shearHomeo_comm_glueHomeo
#print axioms Center.Native.shearHomeo_comm_glueHomeo
#check @Center.Native.cuspShear
#print axioms Center.Native.cuspShear
#check @Center.Native.continuous_cuspShear
#print axioms Center.Native.continuous_cuspShear

/-! ## `Center.Native.ClosedCenter` -/

#check @Center.Native.ClosedCenter
#print axioms Center.Native.ClosedCenter
#check @Center.Native.Placeholders
#print axioms Center.Native.Placeholders
#check @Center.Native.nativeCarrier
#print axioms Center.Native.nativeCarrier

/-! ## `Center.Native.LatticeTableHigher` -/

#check @Center.Native.wedge2_T₁
#print axioms Center.Native.wedge2_T₁
#check @Center.Native.wedge2_invariant_iff
#print axioms Center.Native.wedge2_invariant_iff
#check @Center.Native.wedge3_invariant_iff
#print axioms Center.Native.wedge3_invariant_iff
#check @Center.Native.mem_wedge2CoinvariantRelations_iff
#print axioms Center.Native.mem_wedge2CoinvariantRelations_iff
#check @Center.Native.coinvariantFunctional_q
#print axioms Center.Native.coinvariantFunctional_q

/-! ## `Center.Native.CyclicCohomology` -/

#check @Center.Native.smul_v₁_not_mem_range_N₁
#print axioms Center.Native.smul_v₁_not_mem_range_N₁
#check @Center.Native.smul_v₂_not_mem_range_N₂
#print axioms Center.Native.smul_v₂_not_mem_range_N₂
#check @Center.Native.three_smul_v₁_mem_range_N₁
#print axioms Center.Native.three_smul_v₁_mem_range_N₁
#check @Center.Native.extendsOverBothCaps_iff
#print axioms Center.Native.extendsOverBothCaps_iff
#check @Center.Native.clutching_sum
#print axioms Center.Native.clutching_sum

/-! ## `Center.Native.RankOne` -/

#check @Center.Native.rankOne_relations_imply
#print axioms Center.Native.rankOne_relations_imply
#check @Center.Native.rankOne_model
#print axioms Center.Native.rankOne_model
#check @Center.Native.rankOneCharacter_surjective
#print axioms Center.Native.rankOneCharacter_surjective
#check @Center.Native.rankOneCharacter_injective
#print axioms Center.Native.rankOneCharacter_injective
#check @Center.Native.rankOnePresentedGroup_equiv
#print axioms Center.Native.rankOnePresentedGroup_equiv
#check @Center.Native.rankOnePresentedGroup_subsingleton_iff
#print axioms Center.Native.rankOnePresentedGroup_subsingleton_iff

/-! ## `Center.Native.LatticeData`, the generic torus and deck group, and the rank-one instance -/

#check @Center.Native.paperData
#print axioms Center.Native.paperData
#check @Center.Native.rankOneData
#print axioms Center.Native.rankOneData
#check @Center.Native.affineCap_iterate_ne
#print axioms Center.Native.affineCap_iterate_ne
#check @Center.Native.chargeTorus_intAct
#print axioms Center.Native.chargeTorus_intAct
#check @Center.Native.rankOne_capMap₁_iterate_ne
#print axioms Center.Native.rankOne_capMap₁_iterate_ne
#check @Center.Native.LatticeData.liftHomeo₁_pow_three
#print axioms Center.Native.LatticeData.liftHomeo₁_pow_three
#check @Center.Native.LatticeData.liftHomeo₁_mul_translation
#print axioms Center.Native.LatticeData.liftHomeo₁_mul_translation
#check @Center.Native.LatticeData.OpenCenterHypotheses.isCoveringMap
#print axioms Center.Native.LatticeData.OpenCenterHypotheses.isCoveringMap

/-! ## `Center.Native.DeckGroupStructure` -/

#check @Center.Native.LatticeData.torusAction
#print axioms Center.Native.LatticeData.torusAction
#check @Center.Native.LatticeData.linRep
#print axioms Center.Native.LatticeData.linRep
#check @Center.Native.LatticeData.AffineLift
#print axioms Center.Native.LatticeData.AffineLift
#check @Center.Native.LatticeData.deckGroup_le_affineLift
#print axioms Center.Native.LatticeData.deckGroup_le_affineLift
#check @Center.Native.BaseFixedPointConjugate
#print axioms Center.Native.BaseFixedPointConjugate
#check @Center.Native.LatticeData.isCancelSMul_of_baseFixedPointConjugate
#print axioms Center.Native.LatticeData.isCancelSMul_of_baseFixedPointConjugate
#check @Center.Native.LatticeData.OpenCenterHypotheses.ofBase
#print axioms Center.Native.LatticeData.OpenCenterHypotheses.ofBase

/-! ## `Center.Native.BaseProjection` -/

#check @Center.Native.BaseOrbifold
#print axioms Center.Native.BaseOrbifold
#check @Center.Native.LatticeData.baseProjection
#print axioms Center.Native.LatticeData.baseProjection
#check @Center.Native.LatticeData.continuous_baseProjection
#print axioms Center.Native.LatticeData.continuous_baseProjection
#check @Center.Native.LatticeData.baseProjection_surjective
#print axioms Center.Native.LatticeData.baseProjection_surjective
#check @Center.Native.LatticeData.exists_stabilizer_of_openCenterMk_eq
#print axioms Center.Native.LatticeData.exists_stabilizer_of_openCenterMk_eq

/-! ## `Center.Native.DeckGroupProper` -/

#check @Center.Native.BaseDiscreteness
#print axioms Center.Native.BaseDiscreteness
#check @Center.Native.finite_coset_inter_of_isBounded
#print axioms Center.Native.finite_coset_inter_of_isBounded
#check @Center.Native.LatticeData.properlyDiscontinuousSMul_of_base
#print axioms Center.Native.LatticeData.properlyDiscontinuousSMul_of_base
#check @Center.Native.LatticeData.OpenCenterHypotheses.ofBaseStatements
#print axioms Center.Native.LatticeData.OpenCenterHypotheses.ofBaseStatements

/-! ## `Center.Native.OpenCenterFundamentalGroup` -/

#check @Center.Native.LatticeData.fundamentalGroupEquiv
#print axioms Center.Native.LatticeData.fundamentalGroupEquiv
#check @Center.Native.openCenter_fundamentalGroupEquiv
#print axioms Center.Native.openCenter_fundamentalGroupEquiv

/-! ## `Center.Native.ClosedCenterGluing`, `Center.Native.Placeholders` -/

#check @Center.Native.CuspCapData
#print axioms Center.Native.CuspCapData
#check @Center.Native.CuspCapData.Glued
#print axioms Center.Native.CuspCapData.Glued
#check @Center.Native.CuspCapData.inclusion_cuspEnd
#print axioms Center.Native.CuspCapData.inclusion_cuspEnd
#check @Center.Native.CuspCapData.Glued.compactSpace
#print axioms Center.Native.CuspCapData.Glued.compactSpace
#check @Center.Native.CuspCapData.separated
#print axioms Center.Native.CuspCapData.separated
#check @Center.Native.CuspCapData.glued_t2Space
#print axioms Center.Native.CuspCapData.glued_t2Space
#check @Center.Native.CuspCapData.Glued.secondCountableTopology
#print axioms Center.Native.CuspCapData.Glued.secondCountableTopology
#check @Center.Native.CuspCapData.inclusion_isOpenEmbedding
#print axioms Center.Native.CuspCapData.inclusion_isOpenEmbedding
#check @Center.Native.CuspCapData.isCompact_compl_range_inclusion
#print axioms Center.Native.CuspCapData.isCompact_compl_range_inclusion
#check @Center.Native.CuspCapData.toClosedCenter
#print axioms Center.Native.CuspCapData.toClosedCenter
#check @Center.Native.CuspData
#print axioms Center.Native.CuspData
#check @Center.Native.CuspCapData.projection
#print axioms Center.Native.CuspCapData.projection
#check @Center.Native.CuspCapData.continuous_projection
#print axioms Center.Native.CuspCapData.continuous_projection
#check @Center.Native.CuspCapData.spectralSequence
#print axioms Center.Native.CuspCapData.spectralSequence
#check @Center.Native.CuspCapData.Packaging.page
#print axioms Center.Native.CuspCapData.Packaging.page
#check @Center.Native.Placeholders.page
#print axioms Center.Native.Placeholders.page
#check @Center.Native.CuspData.toCuspCapData
#print axioms Center.Native.CuspData.toCuspCapData
#check @Center.Native.Placeholders.closed
#print axioms Center.Native.Placeholders.closed

/-! ## `Center.Native.BaseFaithful` -/

#check @Center.Native.ell₂_smul_coe
#print axioms Center.Native.ell₂_smul_coe
#check @Center.Native.ell₁_smul_coe
#print axioms Center.Native.ell₁_smul_coe
#check @Center.Native.pingX_disjoint
#print axioms Center.Native.pingX_disjoint
#check @Center.Native.ell₁_smul_mem
#print axioms Center.Native.ell₁_smul_mem
#check @Center.Native.coprodI_lift_injective
#print axioms Center.Native.coprodI_lift_injective
#check @Center.Native.baseAction_injective
#print axioms Center.Native.baseAction_injective

/-! ## `Center.Native.BaseFixedPoint` (the free-product torsion theorem is probed in `Lib/AxiomAudit.lean`) -/

#check @Center.Native.eq_one_or_conj_of_isOfFinOrder
#print axioms Center.Native.eq_one_or_conj_of_isOfFinOrder
#check @Center.Native.isOfFinOrder_of_fixed
#print axioms Center.Native.isOfFinOrder_of_fixed
#check @Center.Native.baseFixedPointConjugate_of_properlyDiscontinuous
#print axioms Center.Native.baseFixedPointConjugate_of_properlyDiscontinuous
#check @Center.Native.LatticeData.openCenterHypotheses_of_baseDiscreteness
#print axioms Center.Native.LatticeData.openCenterHypotheses_of_baseDiscreteness

/-! ## `Center.Native.CuspLift` -/

#check @Center.Native.LatticeData.liftHomeo₀_isAffineLift
#print axioms Center.Native.LatticeData.liftHomeo₀_isAffineLift
#check @Center.Native.chargeReal_cuspShift
#print axioms Center.Native.chargeReal_cuspShift

/-! ## `Center.Native.CuspCoordinate` -/

#check @Center.Native.ell₁_mul_ell₂_val
#print axioms Center.Native.ell₁_mul_ell₂_val
#check @Center.Native.cuspCoordMat_mul_ell₀
#print axioms Center.Native.cuspCoordMat_mul_ell₀
#check @Center.Native.cuspCoord_ell₀
#print axioms Center.Native.cuspCoord_ell₀
#check @Center.Native.cuspCoord_a₀_zpow
#print axioms Center.Native.cuspCoord_a₀_zpow
#check @Center.Native.baseAction_a₀_zpow_mem_horoball_iff
#print axioms Center.Native.baseAction_a₀_zpow_mem_horoball_iff
#check @Center.Native.HoroballPreciselyInvariant
#print axioms Center.Native.HoroballPreciselyInvariant

/-! ## `Center.Native.CuspEndProper` -/

#check @Center.Native.baseAction_dist
#print axioms Center.Native.baseAction_dist
#check @Center.Native.log_two_le_dist_of_mem
#print axioms Center.Native.log_two_le_dist_of_mem
#check @Center.Native.isClosed_iUnion_preimage_closedHoroball
#print axioms Center.Native.isClosed_iUnion_preimage_closedHoroball
#check @Center.Native.isClosed_image_closedHoroball
#print axioms Center.Native.isClosed_image_closedHoroball

/-! ## `Center.Native.BaseDiscrete` -/

#check @Center.Native.disjoint_smul_pingRegion
#print axioms Center.Native.disjoint_smul_pingRegion
#check @Center.Native.instProperlyDiscontinuousSMulΓ
#print axioms Center.Native.instProperlyDiscontinuousSMulΓ
#check @Center.Native.baseDiscreteness
#print axioms Center.Native.baseDiscreteness
#check @Center.Native.Placeholders.openCenter
#print axioms Center.Native.Placeholders.openCenter

/-! ## `Center.Native.CuspStabilizer` -/

#check @Center.Native.two_le_abs_entry
#print axioms Center.Native.two_le_abs_entry
#check @Center.Native.entry_eq_zero_of_mem_horoball
#print axioms Center.Native.entry_eq_zero_of_mem_horoball
#check @Center.Native.sq_eq_one_of_entry_eq_zero
#print axioms Center.Native.sq_eq_one_of_entry_eq_zero
#check @Center.Native.not_dense_translations
#print axioms Center.Native.not_dense_translations
#check @Center.Native.not_translation_small
#print axioms Center.Native.not_translation_small
#check @Center.Native.not_sq_eq_a₀
#print axioms Center.Native.not_sq_eq_a₀
#check @Center.Native.translations_eq
#print axioms Center.Native.translations_eq
#check @Center.Native.horoballPreciselyInvariant
#print axioms Center.Native.horoballPreciselyInvariant
#check @Center.Native.CuspData.preciselyInvariant
#print axioms Center.Native.CuspData.preciselyInvariant

/-! ## `Center.Native.Covering`, `Center.Native.CompactCore` -/

#check @Center.Native.exists_dist_lt_of_not_mem_closedTile
#print axioms Center.Native.exists_dist_lt_of_not_mem_closedTile
#check @Center.Native.exists_min_dist_orbit
#print axioms Center.Native.exists_min_dist_orbit
#check @Center.Native.exists_baseAction_mem_closedTile
#print axioms Center.Native.exists_baseAction_mem_closedTile
#check @Center.Native.mem_horoball_of_im_lt
#print axioms Center.Native.mem_horoball_of_im_lt
#check @Center.Native.isCompact_coreTile
#print axioms Center.Native.isCompact_coreTile
#check @Center.Native.exists_deck_lift
#print axioms Center.Native.exists_deck_lift
#check @Center.Native.isCompact_core
#print axioms Center.Native.isCompact_core

/-! ## `Center.Native.TileBoundary` -/

#check @Center.Native.ell₂_smul_eq_reflect
#print axioms Center.Native.ell₂_smul_eq_reflect
#check @Center.Native.ell₁_smul_eq_reflect
#print axioms Center.Native.ell₁_smul_eq_reflect
#check @Center.Native.closedTile_subset_closure_pingRegion
#print axioms Center.Native.closedTile_subset_closure_pingRegion
#check @Center.Native.inv_mem_of_smul_mem_closedTile
#print axioms Center.Native.inv_mem_of_smul_mem_closedTile
#check @Center.Native.smul_eq_reflect_of_mem_closedTile
#print axioms Center.Native.smul_eq_reflect_of_mem_closedTile

/-! ## `Center.Native.BasePlane` -/

#check @Center.Native.mem_halfTile_iff_stripAngle
#print axioms Center.Native.mem_halfTile_iff_stripAngle
#check @Center.Native.chart_injOn
#print axioms Center.Native.chart_injOn
#check @Center.Native.exists_chart_eq
#print axioms Center.Native.exists_chart_eq
#check @Center.Native.continuous_plane
#print axioms Center.Native.continuous_plane
#check @Center.Native.plane_reflect
#print axioms Center.Native.plane_reflect
#check @Center.Native.eq_or_reflect_of_plane_eq
#print axioms Center.Native.eq_or_reflect_of_plane_eq
#check @Center.Native.norm_plane_large
#print axioms Center.Native.norm_plane_large

/-! ## `Center.Native.BaseSphere` -/

#check @Center.Native.orbitPlane_smul
#print axioms Center.Native.orbitPlane_smul
#check @Center.Native.continuous_orbitPlane
#print axioms Center.Native.continuous_orbitPlane
#check @Center.Native.isProperMap_orbitPlaneQuot
#print axioms Center.Native.isProperMap_orbitPlaneQuot
#check @Center.Native.baseOrbifoldHomeomorphPlane
#print axioms Center.Native.baseOrbifoldHomeomorphPlane
#check @Center.Native.compactBaseHomeomorphOnePoint
#print axioms Center.Native.compactBaseHomeomorphOnePoint
#check @Center.Native.compactBaseHomeomorphSphere
#print axioms Center.Native.compactBaseHomeomorphSphere

/-! ## `Center.Native.BaseCohomology` -/

#check @Center.Native.baseUnitSheaf_hasProjectiveDimensionLT_three
#print axioms Center.Native.baseUnitSheaf_hasProjectiveDimensionLT_three
#check @Center.Native.CuspCapData.pageTwo_isZero_of_three_le
#print axioms Center.Native.CuspCapData.pageTwo_isZero_of_three_le
#check @Center.Native.baseConstantH2EquivInt
#print axioms Center.Native.baseConstantH2EquivInt

/-! ## `Center.Native.LowerPage` -/

#check @Center.Native.CuspCapData.page_isZero_of_total
#print axioms Center.Native.CuspCapData.page_isZero_of_total
#check @Center.Native.CuspCapData.PageInputs.lowerD₂_bijective
#print axioms Center.Native.CuspCapData.PageInputs.lowerD₂_bijective
#check @Center.Native.CuspCapData.PageInputs.middle_subsingleton
#print axioms Center.Native.CuspCapData.PageInputs.middle_subsingleton
#check @Center.Native.CuspCapData.PageInputs.packaging
#print axioms Center.Native.CuspCapData.PageInputs.packaging
#check @Center.Native.CuspCapData.PageInputs.lowerTransfer
#print axioms Center.Native.CuspCapData.PageInputs.lowerTransfer
#check @Center.Native.Placeholders.lowerTransfer_iff
#print axioms Center.Native.Placeholders.lowerTransfer_iff

/-! ## `Center.Native.ZeroCohomology` -/

#check @Center.Native.ClosedCenter.locallyContractibleSpace_zero
#print axioms Center.Native.ClosedCenter.locallyContractibleSpace_zero
#check @Center.Native.ClosedCenter.Receipts.sheafCohomology_subsingleton
#print axioms Center.Native.ClosedCenter.Receipts.sheafCohomology_subsingleton
#check @Center.Native.Placeholders.zeroInputs
#print axioms Center.Native.Placeholders.zeroInputs

/-! ## `Center.Native.BaseCuspEnd` -/

#check @Center.Native.mtProj_cuspShear
#print axioms Center.Native.mtProj_cuspShear
#check @Center.Native.baseCuspEnd_isOpenEmbedding
#print axioms Center.Native.baseCuspEnd_isOpenEmbedding
#check @Center.Native.baseProjection_cuspEnd
#print axioms Center.Native.baseProjection_cuspEnd

/-! ## `Center.Native.CuspEnd` -/

#check @Center.Native.cuspData_liftHomeo₀
#print axioms Center.Native.cuspData_liftHomeo₀
#check @Center.Native.cuspData_mk_eq_of_mem
#print axioms Center.Native.cuspData_mk_eq_of_mem
#check @Center.Native.cuspSubgroup_le_deckGroup
#print axioms Center.Native.cuspSubgroup_le_deckGroup
#check @Center.Native.LatticeData.eq_translationHomeo_of_isAffineLift_one
#print axioms Center.Native.LatticeData.eq_translationHomeo_of_isAffineLift_one
#check @Center.Native.mem_cuspSubgroup_of_isAffineLift_a₀_zpow
#print axioms Center.Native.mem_cuspSubgroup_of_isAffineLift_a₀_zpow
#check @Center.Native.cuspEndToOpen_injective
#print axioms Center.Native.cuspEndToOpen_injective
#check @Center.Native.horoCoord
#print axioms Center.Native.horoCoord
#check @Center.Native.cuspEndHomeo
#print axioms Center.Native.cuspEndHomeo
#check @Center.Native.cuspEnd
#print axioms Center.Native.cuspEnd
#check @Center.Native.isOpenMap_cuspEnd
#print axioms Center.Native.isOpenMap_cuspEnd
#check @Center.Native.cuspEnd_isOpenEmbedding
#print axioms Center.Native.cuspEnd_isOpenEmbedding
#check @Center.Native.cuspEnd_image_inner
#print axioms Center.Native.cuspEnd_image_inner
#check @Center.Native.cuspEnd_image_inner_le
#print axioms Center.Native.cuspEnd_image_inner_le
#check @Center.Native.cuspShearHomeo
#print axioms Center.Native.cuspShearHomeo

/-! ## `Center.Native.CuspEndFundamentalGroup` -/

#check @Center.Native.isQuotientCoveringMap_openCenterMk
#print axioms Center.Native.isQuotientCoveringMap_openCenterMk
#check @Center.Native.isQuotientCoveringMap_cuspEndMk
#print axioms Center.Native.isQuotientCoveringMap_cuspEndMk
#check @Center.Native.cuspEndFundamentalGroupEquiv
#print axioms Center.Native.cuspEndFundamentalGroupEquiv
#check @Center.Native.fundamentalGroupToMulOpposite_cuspEndToOpen
#print axioms Center.Native.fundamentalGroupToMulOpposite_cuspEndToOpen
#check @Center.Native.shearLiftHomeo_mul_liftHomeo₀
#print axioms Center.Native.shearLiftHomeo_mul_liftHomeo₀
#check @Center.Native.shearConj_liftHomeo₀
#print axioms Center.Native.shearConj_liftHomeo₀
#check @Center.Native.fundamentalGroupToMulOpposite_cuspEndShear
#print axioms Center.Native.fundamentalGroupToMulOpposite_cuspEndShear
#check @Center.Native.collarGroupEquiv
#print axioms Center.Native.collarGroupEquiv
#check @Center.Native.collarGroupEquiv_map_shear
#print axioms Center.Native.collarGroupEquiv_map_shear

/-! ## `Center.Native.DeckGroupCharacter` -/

#check @Center.Native.deckCharacter
#print axioms Center.Native.deckCharacter
#check @Center.Native.deckCharacter_surjective
#print axioms Center.Native.deckCharacter_surjective
#check @Center.Native.deckCharacter_meridianRelator
#print axioms Center.Native.deckCharacter_meridianRelator
#check @Center.Native.relationSubgroup_le_ker_deckCharacterMod
#print axioms Center.Native.relationSubgroup_le_ker_deckCharacterMod
#check @Center.Native.dTrans_mem_of_charge_zero
#print axioms Center.Native.dTrans_mem_of_charge_zero
#check @Center.Native.relationSubgroup_zero_eq_top
#print axioms Center.Native.relationSubgroup_zero_eq_top

/-! ## `Center.Native.ClosedCenterFundamentalGroup` -/

#check @Center.Native.CuspData.cover
#print axioms Center.Native.CuspData.cover
#check @Center.Native.CuspData.equivU_overlapHomU
#print axioms Center.Native.CuspData.equivU_overlapHomU
#check @Center.Native.CuspData.equivV_overlapHomV
#print axioms Center.Native.CuspData.equivV_overlapHomV
#check @Center.Native.CuspData.compatible
#print axioms Center.Native.CuspData.compatible
#check @Center.Native.CuspData.fundamentalGroupCharacter_surjective
#print axioms Center.Native.CuspData.fundamentalGroupCharacter_surjective
#check @Center.Native.CuspData.ell_eq_zero_of_simplyConnected
#print axioms Center.Native.CuspData.ell_eq_zero_of_simplyConnected
#check @Center.Native.CuspData.relationSubgroup_le_inclusionKernel
#print axioms Center.Native.CuspData.relationSubgroup_le_inclusionKernel
#check @Center.Native.CuspData.simplyConnectedSpace_zero
#print axioms Center.Native.CuspData.simplyConnectedSpace_zero
#check @Center.Native.Placeholders.receipts
#print axioms Center.Native.Placeholders.receipts
#check @Center.Native.ClosedCenter.Receipts.of_homology
#print axioms Center.Native.ClosedCenter.Receipts.of_homology
#check @Center.Native.ClosedCenter.homologySix_of_simplyConnectedSpace
#print axioms Center.Native.ClosedCenter.homologySix_of_simplyConnectedSpace
#check @Center.Native.ClosedCenter.HomologyReceipts
#print axioms Center.Native.ClosedCenter.HomologyReceipts
#check @Center.Native.ClosedCenter.HomologyReceipts.mk
#print axioms Center.Native.ClosedCenter.HomologyReceipts.mk
#check @Center.Native.ClosedCenter.HomologyReceipts.homology_subsingleton
#print axioms Center.Native.ClosedCenter.HomologyReceipts.homology_subsingleton
#check @Center.Native.ClosedCenter.HomologyReceipts.homologySix
#print axioms Center.Native.ClosedCenter.HomologyReceipts.homologySix

/-! ## `Center.Native.CapFundamentalGroup` -/

#check @Center.Native.exists_isAffineLift_of_mem_cuspSubgroup
#print axioms Center.Native.exists_isAffineLift_of_mem_cuspSubgroup
#check @Center.Native.barCharacter
#print axioms Center.Native.barCharacter
#check @Center.Native.ker_barCharacter
#print axioms Center.Native.ker_barCharacter
#check @Center.Native.cuspQuotientEquiv
#print axioms Center.Native.cuspQuotientEquiv
#check @Center.Native.CuspData.capFundamentalGroupEquiv
#print axioms Center.Native.CuspData.capFundamentalGroupEquiv

/-! ## `Center.Native.ToricCap` (the toric cusp cap, branch `center/cap`) -/

#check @Center.Native.ToricCap.pair_dual_ray
#print axioms Center.Native.ToricCap.pair_dual_ray
#check @Center.Native.ToricCap.sum_pair_smul_dual
#print axioms Center.Native.ToricCap.sum_pair_smul_dual
#check @Center.Native.ToricCap.exists_separating
#print axioms Center.Native.ToricCap.exists_separating
#check @Center.Native.ToricCap.chartInv_eq_iff
#print axioms Center.Native.ToricCap.chartInv_eq_iff
#check @Center.Native.ToricCap.continuousOn_transition
#print axioms Center.Native.ToricCap.continuousOn_transition
#check @Center.Native.ToricCap.isOpenMap_toric
#print axioms Center.Native.ToricCap.isOpenMap_toric
#check @Center.Native.ToricCap.chart_isOpenEmbedding
#print axioms Center.Native.ToricCap.chart_isOpenEmbedding
#check @Center.Native.ToricCap.isClosed_relation
#print axioms Center.Native.ToricCap.isClosed_relation
#check @Center.Native.ToricCap.instT2SpaceThreefold
#print axioms Center.Native.ToricCap.instT2SpaceThreefold
#check @Center.Native.ToricCap.instLocallyCompactSpaceThreefold
#print axioms Center.Native.ToricCap.instLocallyCompactSpaceThreefold
#check @Center.Native.ToricCap.instSecondCountableTopologyThreefold
#print axioms Center.Native.ToricCap.instSecondCountableTopologyThreefold
#check @Center.Native.ToricCap.continuous_height
#print axioms Center.Native.ToricCap.continuous_height
#check @Center.Native.ToricCap.chart_eq_torusMk
#print axioms Center.Native.ToricCap.chart_eq_torusMk
#check @Center.Native.ToricCap.exists_torus_mem
#print axioms Center.Native.ToricCap.exists_torus_mem
#check @Center.Native.ToricCap.deckAct_torusMk
#print axioms Center.Native.ToricCap.deckAct_torusMk
#check @Center.Native.ToricCap.deck_bound
#print axioms Center.Native.ToricCap.deck_bound
#check @Center.Native.ToricCap.instProperlyDiscontinuousSMulDeckTube
#print axioms Center.Native.ToricCap.instProperlyDiscontinuousSMulDeckTube
#check @Center.Native.ToricCap.instT2SpaceCap
#print axioms Center.Native.ToricCap.instT2SpaceCap
#check @Center.Native.ToricCap.instSecondCountableTopologyCap
#print axioms Center.Native.ToricCap.instSecondCountableTopologyCap
#check @Center.Native.ToricCap.continuous_capHeight
#print axioms Center.Native.ToricCap.continuous_capHeight
#check @Center.Native.ToricCap.param_M₀
#print axioms Center.Native.ToricCap.param_M₀
#check @Center.Native.ToricCap.affineParam_glue
#print axioms Center.Native.ToricCap.affineParam_glue
#check @Center.Native.ToricCap.isOpen_affineParam_image
#print axioms Center.Native.ToricCap.isOpen_affineParam_image
#check @Center.Native.ToricCap.affineParam_twist_eq_same
#print axioms Center.Native.ToricCap.affineParam_twist_eq_same
#check @Center.Native.ToricCap.collar
#print axioms Center.Native.ToricCap.collar
#check @Center.Native.ToricCap.collar_isOpenEmbedding
#print axioms Center.Native.ToricCap.collar_isOpenEmbedding
#check @Center.Native.ToricCap.collar_image_outer
#print axioms Center.Native.ToricCap.collar_image_outer
#check @Center.Native.ToricCap.isClosed_collar_outer
#print axioms Center.Native.ToricCap.isClosed_collar_outer
#check @Center.Native.ToricCap.isCompact_innerCap
#print axioms Center.Native.ToricCap.isCompact_innerCap
#check @Center.Native.ToricCap.isCompact_compl_collar_outer
#print axioms Center.Native.ToricCap.isCompact_compl_collar_outer
#check @Center.Native.ToricCap.exists_depth_of_isCompact
#print axioms Center.Native.ToricCap.exists_depth_of_isCompact
#check @Center.Native.ToricCap.continuous_capProjection
#print axioms Center.Native.ToricCap.continuous_capProjection
#check @Center.Native.ToricCap.capProjection_collar
#print axioms Center.Native.ToricCap.capProjection_collar
#check @Center.Native.ToricCap.deckAct_eq_self_imp
#print axioms Center.Native.ToricCap.deckAct_eq_self_imp
#check @Center.Native.ToricCap.isQuotientCoveringMap_capMk
#print axioms Center.Native.ToricCap.isQuotientCoveringMap_capMk
#check @Center.Native.ToricCap.isPathConnected_domBall
#print axioms Center.Native.ToricCap.isPathConnected_domBall
#check @Center.Native.ToricCap.instSimplyConnectedSpaceTube
#print axioms Center.Native.ToricCap.instSimplyConnectedSpaceTube
#check @Center.Native.ToricCap.instPathConnectedSpaceCap
#print axioms Center.Native.ToricCap.instPathConnectedSpaceCap
#check @Center.Native.ToricCap.collarLiftHoro_smul
#print axioms Center.Native.ToricCap.collarLiftHoro_smul
#check @Center.Native.ToricCap.capEquiv_map_collar
#print axioms Center.Native.ToricCap.capEquiv_map_collar
#check @Center.Native.ToricCap.collar_surjective
#print axioms Center.Native.ToricCap.collar_surjective
#check @Center.Native.ToricCap.collar_ker
#print axioms Center.Native.ToricCap.collar_ker
#check @Center.Native.ToricCap.ker_collarChar
#print axioms Center.Native.ToricCap.ker_collarChar
#check @Center.Native.ToricCap.toricCuspData
#print axioms Center.Native.ToricCap.toricCuspData
#check @Center.Native.ToricCap.toricCuspDataHalf
#print axioms Center.Native.ToricCap.toricCuspDataHalf
#check @Center.Native.ToricCap.toricCapFundamentalGroupEquiv
#print axioms Center.Native.ToricCap.toricCapFundamentalGroupEquiv

/-! ## `Center.Native.Placeholders`: the toric closed center (round 10, P3 retired) -/

#check @Center.Native.toricCusp
#print axioms Center.Native.toricCusp
#check @Center.Native.toricCuspCap
#print axioms Center.Native.toricCuspCap
#check @Center.Native.ToricClosed
#print axioms Center.Native.ToricClosed
#check @Center.Native.continuous_toricProjection
#print axioms Center.Native.continuous_toricProjection
#check @Center.Native.toric_fundamentalGroupCharacter_surjective
#print axioms Center.Native.toric_fundamentalGroupCharacter_surjective
#check @Center.Native.toric_simplyConnectedSpace_zero
#print axioms Center.Native.toric_simplyConnectedSpace_zero
#check @Center.Native.toric_ell_eq_zero_of_simplyConnected
#print axioms Center.Native.toric_ell_eq_zero_of_simplyConnected

/-! ## `Center.Native.Smooth`: the smooth structure of `X_0` (round 10, P4 discharged) -/

#check @Center.Native.instIsManifoldTotal
#print axioms Center.Native.instIsManifoldTotal
#check @Center.Native.contMDiff_deck_smul
#print axioms Center.Native.contMDiff_deck_smul
#check @Center.Native.instIsManifoldOpenCenter
#print axioms Center.Native.instIsManifoldOpenCenter
#check @Center.Native.ToricCap.Threefold.instIsManifold
#print axioms Center.Native.ToricCap.Threefold.instIsManifold
#check @Center.Native.ToricCap.contMDiff_deckAct
#print axioms Center.Native.ToricCap.contMDiff_deckAct
#check @Center.Native.ToricCap.Cap.instIsManifold
#print axioms Center.Native.ToricCap.Cap.instIsManifold
#check @Center.Native.ToricCap.contMDiff_overlapLift
#print axioms Center.Native.ToricCap.contMDiff_overlapLift
#check @Center.Native.ToricCap.contMDiffOn_transitionLR
#print axioms Center.Native.ToricCap.contMDiffOn_transitionLR
#check @Center.Native.ToricCap.affineParam_localParam
#print axioms Center.Native.ToricCap.affineParam_localParam
#check @Center.Native.ToricCap.transitionRL_capMk
#print axioms Center.Native.ToricCap.transitionRL_capMk
#check @Center.Native.ToricCap.contMDiffOn_transitionRL
#print axioms Center.Native.ToricCap.contMDiffOn_transitionRL
#check @Center.Native.ToricCap.gluedIsManifold
#print axioms Center.Native.ToricCap.gluedIsManifold
#check @Center.Native.ToricCap.toricSmoothZero
#print axioms Center.Native.ToricCap.toricSmoothZero
#check @Center.Native.toricSmoothZero
#print axioms Center.Native.toricSmoothZero

/-! ## `Center.Native.ToricCap.CentralFibre` (round 10, item 26) -/

#check @Center.Native.ToricCap.centralFibre
#print axioms Center.Native.ToricCap.centralFibre
#check @Center.Native.ToricCap.isCompact_centralFibre
#print axioms Center.Native.ToricCap.isCompact_centralFibre
#check @Center.Native.ToricCap.capProjection_preimage_cuspPoint
#print axioms Center.Native.ToricCap.capProjection_preimage_cuspPoint
#check @Center.Native.ToricCap.centralFibre_eq_compl_range_collar
#print axioms Center.Native.ToricCap.centralFibre_eq_compl_range_collar

/-! ## `Center.Native.RegularLocus`, `Center.Native.RegularFibre` (round 11, item 28) -/

#check @Center.Native.isOpen_regularLocus
#print axioms Center.Native.isOpen_regularLocus
#check @Center.Native.exists_isFreeOpen_subset
#print axioms Center.Native.exists_isFreeOpen_subset
#check @Center.Native.isQuotientCoveringMap_regularMk
#print axioms Center.Native.isQuotientCoveringMap_regularMk
#check @Center.Native.localTrivHomeo
#print axioms Center.Native.localTrivHomeo
#check @Center.Native.localTriv_image_slice
#print axioms Center.Native.localTriv_image_slice
#check @Center.Native.isLocalHomeomorph_toTorus
#print axioms Center.Native.isLocalHomeomorph_toTorus
#check @Center.Native.torus_stronglyLocallyContractibleSpace
#print axioms Center.Native.torus_stronglyLocallyContractibleSpace
#check @Center.Native.mem_range_inclusion_of_toricProjection_eq_coe
#print axioms Center.Native.mem_range_inclusion_of_toricProjection_eq_coe
#check @Center.Native.closedLocalTrivHomeo
#print axioms Center.Native.closedLocalTrivHomeo
#check @Center.Native.regularFibreHomeo
#print axioms Center.Native.regularFibreHomeo

/-! ## `Center.Native.RegularStalk` (round 11, item 28) -/

#check @Center.Native.contractibleSpace_disc
#print axioms Center.Native.contractibleSpace_disc
#check @Center.Native.cofinalEvaluation_bijective
#print axioms Center.Native.cofinalEvaluation_bijective
#check @Center.Native.regularStalkToFibre_isIso
#print axioms Center.Native.regularStalkToFibre_isIso
#check @Center.Native.fibreAt_smul
#print axioms Center.Native.fibreAt_smul
#check @Center.Native.fibreAt_injective
#print axioms Center.Native.fibreAt_injective

/-! ## `Center.Native.RegularConnected`, `Center.Native.TorusCohomologyAction` (round 11, item 29) -/

#check @Center.Native.countable_compl_regularLocus
#print axioms Center.Native.countable_compl_regularLocus
#check @Center.Native.isPathConnected_regularLocus
#print axioms Center.Native.isPathConnected_regularLocus
#check @Center.Native.continuous_torusAction
#print axioms Center.Native.continuous_torusAction
#check @Center.Native.torusCohomologyAction
#print axioms Center.Native.torusCohomologyAction

/-! ## `Center.Native.RegularStalkMap`, `RegularLocalConstancy`, `RegularLocalSystem` (round 11, item 29) -/

#check @Center.Native.isQuotientCoveringMap_regularMkOpen
#print axioms Center.Native.isQuotientCoveringMap_regularMkOpen
#check @Center.Native.stalkMap_isIso
#print axioms Center.Native.stalkMap_isIso
#check @Center.Native.stalkMap_smul
#print axioms Center.Native.stalkMap_smul
#check @Center.Native.stalkMap_germ_isLocallyConstant
#print axioms Center.Native.stalkMap_germ_isLocallyConstant
#check @Center.Native.comparisonHom_isIso
#print axioms Center.Native.comparisonHom_isIso
#check @Center.Native.regularSectionsEquivInvariants
#print axioms Center.Native.regularSectionsEquivInvariants

/-! ## `Center.Native.TorusInvariants` (round 11, item 29) -/

#check @Center.Native.torusCohomologyDual_smul
#print axioms Center.Native.torusCohomologyDual_smul
#check @Center.Native.singularHomologyMap_torusActionMap
#print axioms Center.Native.singularHomologyMap_torusActionMap
#check @Center.Native.mem_torusInvariants_iff_coords
#print axioms Center.Native.mem_torusInvariants_iff_coords
#check @Center.Native.torusInvariantsEquivInt
#print axioms Center.Native.torusInvariantsEquivInt
#check @Center.Native.regularSectionsEquivInt
#print axioms Center.Native.regularSectionsEquivInt
/-! ## `Center.Native.NoTransfer` (round 11, item 27: P10 discharged) -/

#check @Center.Native.CuspCapData.spectralObject_isFirstQuadrant
#print axioms Center.Native.CuspCapData.spectralObject_isFirstQuadrant
#check @Center.Native.CuspCapData.total_two_subsingleton_of_lowerTransfer
#print axioms Center.Native.CuspCapData.total_two_subsingleton_of_lowerTransfer
#check @Center.Native.CuspCapData.sheafCohomology_two_subsingleton_of_lowerTransfer
#print axioms Center.Native.CuspCapData.sheafCohomology_two_subsingleton_of_lowerTransfer
#check @Center.Native.deckHom_dTrans_eγ_zpow_p_eq_one
#print axioms Center.Native.deckHom_dTrans_eγ_zpow_p_eq_one
#check @Center.Native.deckCharacterMod_dTrans_eγ_ne_one
#print axioms Center.Native.deckCharacterMod_dTrans_eγ_ne_one
#check @Center.Native.CuspData.torsionLoop
#print axioms Center.Native.CuspData.torsionLoop
#check @Center.Native.CuspData.abelianization_torsionLoop_zpow
#print axioms Center.Native.CuspData.abelianization_torsionLoop_zpow
#check @Center.Native.CuspData.fundamentalGroupCharacter_torsionLoop_ne_one
#print axioms Center.Native.CuspData.fundamentalGroupCharacter_torsionLoop_ne_one
#check @Center.Native.CuspData.hurewiczFunction_torsionLoop
#print axioms Center.Native.CuspData.hurewiczFunction_torsionLoop
#check @Center.Native.CuspData.singularCohomology_two_nontrivial
#print axioms Center.Native.CuspData.singularCohomology_two_nontrivial
#check @Center.Native.ToricCap.locallyContractibleSpace_glued
#print axioms Center.Native.ToricCap.locallyContractibleSpace_glued
#check @Center.Native.CuspData.sheafCohomology_two_not_subsingleton
#print axioms Center.Native.CuspData.sheafCohomology_two_not_subsingleton
#check @Center.Native.CuspData.notTransfer
#print axioms Center.Native.CuspData.notTransfer
#check @Center.Native.toric_locallyContractibleSpace
#print axioms Center.Native.toric_locallyContractibleSpace
#check @Center.Native.toric_notTransfer
#print axioms Center.Native.toric_notTransfer
#check @Center.Native.toric_notTransfer_field
#print axioms Center.Native.toric_notTransfer_field

/-! ## `Center.Native.Placeholders.notTransfer` (round 11: the field retired, now a theorem) -/

#check @Center.Native.Placeholders.notTransfer
#print axioms Center.Native.Placeholders.notTransfer

/-! ## Integral cusp lattices, the marked divisor, and cusp stalk evaluation -/

#check @Center.Native.CuspFibre.invariantsEquiv
#print axioms Center.Native.CuspFibre.invariantsEquiv
#check @Center.Native.CuspFibre.invariantBasis
#print axioms Center.Native.CuspFibre.invariantBasis
#check @Center.Native.CuspFibre.invariants_finrank
#print axioms Center.Native.CuspFibre.invariants_finrank
#check @Center.Native.CuspFibre.T₀_eq_inverse_transpose
#print axioms Center.Native.CuspFibre.T₀_eq_inverse_transpose
#check @Center.Native.CuspFibre.branchZeroKernelEquiv
#print axioms Center.Native.CuspFibre.branchZeroKernelEquiv
#check @Center.Native.CuspFibre.branchTwoKernelEquiv
#print axioms Center.Native.CuspFibre.branchTwoKernelEquiv
#check @Center.Native.CuspFibre.branchZeroCokernelEquiv
#print axioms Center.Native.CuspFibre.branchZeroCokernelEquiv
#check @Center.Native.CuspFibre.branchTwoCokernelEquiv
#print axioms Center.Native.CuspFibre.branchTwoCokernelEquiv
#check @Center.Native.CuspFibre.det_mixedCertificate
#print axioms Center.Native.CuspFibre.det_mixedCertificate
#check @Center.Native.CuspFibre.mixedCertificateEquiv_apply
#print axioms Center.Native.CuspFibre.mixedCertificateEquiv_apply
#check @Center.Native.CuspFibre.projectionFibreHomeo
#print axioms Center.Native.CuspFibre.projectionFibreHomeo
#check @Center.Native.CuspFibre.exists_coordinateFace
#print axioms Center.Native.CuspFibre.exists_coordinateFace
#check @Center.Native.CuspFibre.height_zero_iff_zeroRaySet_nonempty
#print axioms Center.Native.CuspFibre.height_zero_iff_zeroRaySet_nonempty
#check @Center.Native.CuspFibre.continuous_divisorToCentral
#print axioms Center.Native.CuspFibre.continuous_divisorToCentral
#check @Center.Native.CuspFibre.divisorToCentral_surjective
#print axioms Center.Native.CuspFibre.divisorToCentral_surjective
#check @Center.Native.CuspFibre.cuspStalkToFibre_isIso
#print axioms Center.Native.CuspFibre.cuspStalkToFibre_isIso
#check @Center.Native.CuspFibre.cuspStalkEquiv
#print axioms Center.Native.CuspFibre.cuspStalkEquiv

/-! ## Degree-two pullback from marked collapse homology -/

#check @Center.Native.CuspFibre.collapseHomologyTwo_section
#print axioms Center.Native.CuspFibre.collapseHomologyTwo_section
#check @Center.Native.CuspFibre.collapseDualEquiv
#print axioms Center.Native.CuspFibre.collapseDualEquiv
#check @Center.Native.CuspFibre.collapseDualEquiv_pairing
#print axioms Center.Native.CuspFibre.collapseDualEquiv_pairing
#check @Center.Native.CuspFibre.centralCohomologyDualTwo
#print axioms Center.Native.CuspFibre.centralCohomologyDualTwo
#check @Center.Native.CuspFibre.centralDualCoordinates_eval
#print axioms Center.Native.CuspFibre.centralDualCoordinates_eval
#check @Center.Native.CuspFibre.collapsePullbackTwo_dual
#print axioms Center.Native.CuspFibre.collapsePullbackTwo_dual
#check @Center.Native.CuspFibre.cuspSpecializationTwo
#print axioms Center.Native.CuspFibre.cuspSpecializationTwo
#check @Center.Native.CuspFibre.cuspSpecializationTwo_eq_pullback
#print axioms Center.Native.CuspFibre.cuspSpecializationTwo_eq_pullback
#check @Center.Native.CuspFibre.collapsePullbackTwo_injective
#print axioms Center.Native.CuspFibre.collapsePullbackTwo_injective
#check @Center.Native.CuspFibre.collapsePullbackTwo_surjective_invariants
#print axioms Center.Native.CuspFibre.collapsePullbackTwo_surjective_invariants
#check @Center.Native.CuspFibre.centralBasisTwo
#print axioms Center.Native.CuspFibre.centralBasisTwo
#check @Center.Native.CuspFibre.cohomologyTwo_free
#print axioms Center.Native.CuspFibre.cohomologyTwo_free
#check @Center.Native.CuspFibre.cohomologyTwo_finrank
#print axioms Center.Native.CuspFibre.cohomologyTwo_finrank

/-! ## `Center.Native.AnalyticRealization`, `Center.Native.LatticeAgreement`, `Center.Native.BaseAgreement` -/

#check @Center.Native.closedCenter
#print axioms Center.Native.closedCenter
#check @Center.Native.closedCenter_homologySix
#print axioms Center.Native.closedCenter_homologySix
#check @Center.Native.legacyThreefold_isManifold
#print axioms Center.Native.legacyThreefold_isManifold
#check @Center.Native.ZeroIdentification.homeomorph
#print axioms Center.Native.ZeroIdentification.homeomorph
#check @Center.Native.ZeroIdentification.analyticRealization
#print axioms Center.Native.ZeroIdentification.analyticRealization
#check @Center.Native.T₁_eq_legacy
#print axioms Center.Native.T₁_eq_legacy
#check @Center.Native.A₂_eq_legacy
#print axioms Center.Native.A₂_eq_legacy
#check @Center.Native.BaseAgreement.conjugator_mul_ell₁
#print axioms Center.Native.BaseAgreement.conjugator_mul_ell₁
#check @Center.Native.BaseAgreement.conjugator_mul_ell₂
#print axioms Center.Native.BaseAgreement.conjugator_mul_ell₂
#check @Center.Native.BaseAgreement.conjugatedRep_eq
#print axioms Center.Native.BaseAgreement.conjugatedRep_eq
#check @Center.Native.BaseAgreement.baseHomeomorph
#print axioms Center.Native.BaseAgreement.baseHomeomorph
#check @Center.Native.BaseAgreement.compactBaseHomeomorph
#print axioms Center.Native.BaseAgreement.compactBaseHomeomorph
#check @Center.Native.BaseAgreement.compactBaseHomeomorph_cuspPoint
#print axioms Center.Native.BaseAgreement.compactBaseHomeomorph_cuspPoint


/-! ## `Center.Native.CuspFibre.Geometry` (cusp-fibre Stage 6, N02) -/

#check @Center.Native.CuspFibre.nativeYEquiv
#print axioms Center.Native.CuspFibre.nativeYEquiv
#check @Center.Native.CuspFibre.nativeCapEquiv
#print axioms Center.Native.CuspFibre.nativeCapEquiv
#check @Center.Native.CuspFibre.nativeYEquiv_chart
#print axioms Center.Native.CuspFibre.nativeYEquiv_chart
#check @Center.Native.CuspFibre.nativeYEquiv_deck
#print axioms Center.Native.CuspFibre.nativeYEquiv_deck
#check @Center.Native.CuspFibre.nativeCapEquiv_q
#print axioms Center.Native.CuspFibre.nativeCapEquiv_q
#check @Center.Native.CuspFibre.nativeCapEquiv_mk
#print axioms Center.Native.CuspFibre.nativeCapEquiv_mk
#check @Center.Native.CuspFibre.nativeModelHypotheses
#print axioms Center.Native.CuspFibre.nativeModelHypotheses
#check @Center.Native.CuspFibre.nativeFibreEquiv
#print axioms Center.Native.CuspFibre.nativeFibreEquiv
#check @Center.Native.CuspFibre.nativeFibreEquiv_val
#print axioms Center.Native.CuspFibre.nativeFibreEquiv_val
#check @Center.Native.CuspFibre.nativeYEquiv_height
#print axioms Center.Native.CuspFibre.nativeYEquiv_height
#check @Center.Native.CuspFibre.nativeYEquiv_zeroRays
#print axioms Center.Native.CuspFibre.nativeYEquiv_zeroRays
#check @Center.Native.CuspFibre.nativeDivisorEquiv
#print axioms Center.Native.CuspFibre.nativeDivisorEquiv
#check @Center.Native.CuspFibre.nativeDivisorEquiv_val
#print axioms Center.Native.CuspFibre.nativeDivisorEquiv_val


/-! ## `Center.Native.CuspFibre.Geometry` (cusp-fibre Stage 6, N04) -/

#check @Center.Native.CuspFibre.native_log_exponent
#print axioms Center.Native.CuspFibre.native_log_exponent
#check @Center.Native.CuspFibre.native_marking
#print axioms Center.Native.CuspFibre.native_marking


/-! ## `Center.Native.CuspFibre.Geometry` (cusp-fibre Stage 6, N06) -/

#check @Center.Native.CuspFibre.native_local_topology
#print axioms Center.Native.CuspFibre.native_local_topology


/-! ## `Center.Native.CuspFibre.Geometry` (cusp-fibre Stage 6, N25) -/

#check @Center.Native.CuspFibre.nativeRetraction
#print axioms Center.Native.CuspFibre.nativeRetraction
#check @Center.Native.CuspFibre.nativeRetraction_transport
#print axioms Center.Native.CuspFibre.nativeRetraction_transport


/-! ## `Center.Native.CuspFibre.Geometry` (cusp-fibre Stage 6, N40) -/

#check @Center.Native.CuspFibre.nativeEnd
#print axioms Center.Native.CuspFibre.nativeEnd
#check @Center.Native.CuspFibre.nativeClosedEnd
#print axioms Center.Native.CuspFibre.nativeClosedEnd
#check @Center.Native.CuspFibre.native_base_inputs
#print axioms Center.Native.CuspFibre.native_base_inputs


/-! ## `Center.Native.CuspFibre.Geometry` (cusp-fibre Stage 6, N42) -/

#check @Center.Native.CuspFibre.nativeCuspSet
#print axioms Center.Native.CuspFibre.nativeCuspSet
#check @Center.Native.CuspFibre.native_gluing_inputs
#print axioms Center.Native.CuspFibre.native_gluing_inputs


/-! ## `Center.Native.CuspFibre.Geometry` (cusp-fibre Stage 6, N44) -/

#check @Center.Native.CuspFibre.nativeCuspOpen
#print axioms Center.Native.CuspFibre.nativeCuspOpen
#check @Center.Native.CuspFibre.nativeTubeHomeo
#print axioms Center.Native.CuspFibre.nativeTubeHomeo
#check @Center.Native.CuspFibre.nativeTubeHomeo_val
#print axioms Center.Native.CuspFibre.nativeTubeHomeo_val
#check @Center.Native.CuspFibre.nativeTubeHomeo_local_topology
#print axioms Center.Native.CuspFibre.nativeTubeHomeo_local_topology
#check @Center.Native.CuspFibre.nativeTubeHomeo_fibre_square
#print axioms Center.Native.CuspFibre.nativeTubeHomeo_fibre_square


/-! ## `Center.Native.CuspFibre.Retraction` (cusp-fibre Stage 6, N46) -/

#check @Center.Native.CuspFibre.nativeCompatibleFibreRetractions
#print axioms Center.Native.CuspFibre.nativeCompatibleFibreRetractions
#check @Center.Native.CuspFibre.nativeCofinalRetractions
#print axioms Center.Native.CuspFibre.nativeCofinalRetractions
#check @Center.Native.CuspFibre.clemensNeighbourhoods
#print axioms Center.Native.CuspFibre.clemensNeighbourhoods
#check @Center.Native.CuspFibre.clemensNeighbourhoods_fibre
#print axioms Center.Native.CuspFibre.clemensNeighbourhoods_fibre

/-! ## `Center.Native.TorusCohomologyRing` (torus-ring Stage 6, TR024–TR025) -/
-- N24
#check @Center.Native.paperCharacterClass
#print axioms Center.Native.paperCharacterClass
#check @Center.Native.paperGradedMarking
#print axioms Center.Native.paperGradedMarking
#check @Center.Native.paperMarking
#print axioms Center.Native.paperMarking
#check @Center.Native.paperCharacterClass_period
#print axioms Center.Native.paperCharacterClass_period
#check @Center.Native.paperCoordinateClass_period
#print axioms Center.Native.paperCoordinateClass_period
#check @Center.Native.eq_paperCharacterClass_of_periods
#print axioms Center.Native.eq_paperCharacterClass_of_periods
#check @Center.Native.paperGradedMarking_normalize
#print axioms Center.Native.paperGradedMarking_normalize
#check @Center.Native.paperGradedMarking_product
#print axioms Center.Native.paperGradedMarking_product
#check @Center.Native.paperGradedMarking_dual_two
#print axioms Center.Native.paperGradedMarking_dual_two
#check @Center.Native.paperGradedMarking_dual_three
#print axioms Center.Native.paperGradedMarking_dual_three
#check @Center.Native.paperGamma_period
#print axioms Center.Native.paperGamma_period
-- N25
#check @Center.Native.paperMarking_action
#print axioms Center.Native.paperMarking_action
#check @Center.Native.paperGradedMarking_action
#print axioms Center.Native.paperGradedMarking_action
#check @Center.Native.paperGradedMarking_a₁
#print axioms Center.Native.paperGradedMarking_a₁
#check @Center.Native.paperGradedMarking_a₂
#print axioms Center.Native.paperGradedMarking_a₂
#check @Center.Native.paperMarking_a₁
#print axioms Center.Native.paperMarking_a₁
#check @Center.Native.paperMarking_a₂
#print axioms Center.Native.paperMarking_a₂


/-! ## `Center.Native.Complex.OpenCenter` -/

#check @Center.Native.Complex.openAtlas
#print axioms Center.Native.Complex.openAtlas
#check @Center.Native.Complex.open_isManifold
#print axioms Center.Native.Complex.open_isManifold

/-! ## `Center.Native.Complex.ToricCap` -/

#check @Center.Native.Complex.toricThreefold_isManifold
#print axioms Center.Native.Complex.toricThreefold_isManifold
#check @Center.Native.Complex.toricDeck_holomorphic
#print axioms Center.Native.Complex.toricDeck_holomorphic
#check @Center.Native.Complex.toricTube_isManifold
#print axioms Center.Native.Complex.toricTube_isManifold
#check @Center.Native.Complex.toricTube_action_holomorphic
#print axioms Center.Native.Complex.toricTube_action_holomorphic
#check @Center.Native.Complex.toricCap_isManifold
#print axioms Center.Native.Complex.toricCap_isManifold
#check @Center.Native.Complex.capAtlas
#print axioms Center.Native.Complex.capAtlas
#check @Center.Native.Complex.cap_isManifold
#print axioms Center.Native.Complex.cap_isManifold

/-! ## `Center.Native.Complex.ClosedCenter` -/

#check @Center.Native.Complex.closedAtlas
#print axioms Center.Native.Complex.closedAtlas
#check @Center.Native.Complex.closed_isManifold
#print axioms Center.Native.Complex.closed_isManifold
#check @Center.Native.Complex.analyticRealization
#print axioms Center.Native.Complex.analyticRealization
#check @Center.Native.Complex.analyticRealization_chartedSpace
#print axioms Center.Native.Complex.analyticRealization_chartedSpace
#check @Center.Native.Complex.projection_holomorphic
#print axioms Center.Native.Complex.projection_holomorphic

/-! ## `Center.Native.Complex.FinitePointCharts` -/

#check @Center.Native.Complex.finitePoint_torus_free
#print axioms Center.Native.Complex.finitePoint_torus_free
#check @Center.Native.Complex.finitePoint_family_free
#print axioms Center.Native.Complex.finitePoint_family_free
#check @Center.Native.Complex.finiteQuotientAtlas
#print axioms Center.Native.Complex.finiteQuotientAtlas
#check @Center.Native.Complex.finiteNeighborhoodAtlas
#print axioms Center.Native.Complex.finiteNeighborhoodAtlas
#check @Center.Native.Complex.finiteFamily_quotient
#print axioms Center.Native.Complex.finiteFamily_quotient
#check @Center.Native.Complex.finiteNeighborhood_isManifold
#print axioms Center.Native.Complex.finiteNeighborhood_isManifold
#check @Center.Native.Complex.finiteNeighborhood_atlas_unique
#print axioms Center.Native.Complex.finiteNeighborhood_atlas_unique

/-! ## `Center.Native.RawLowerPage` -/

#check @Center.Native.native_singularChains_free
#print axioms Center.Native.native_singularChains_free
#check @Center.Native.native_homologyZeroEquiv
#print axioms Center.Native.native_homologyZeroEquiv
#check @Center.Native.native_homology_subsingleton
#print axioms Center.Native.native_homology_subsingleton
#check @Center.Native.native_homologyZero_projective
#print axioms Center.Native.native_homologyZero_projective
#check @Center.Native.native_singularCohomology_subsingleton
#print axioms Center.Native.native_singularCohomology_subsingleton
#check @Center.Native.native_locallyContractibleSpace_zero
#print axioms Center.Native.native_locallyContractibleSpace_zero
#check @Center.Native.native_metrizableSpace_zero
#print axioms Center.Native.native_metrizableSpace_zero
#check @Center.Native.native_total_subsingleton
#print axioms Center.Native.native_total_subsingleton
#check @Center.Native.CuspCapData.RawLowerTransfer
#print axioms Center.Native.CuspCapData.RawLowerTransfer
#check @Center.Native.CuspCapData.rawLowerTransfer_of_total_vanishing
#print axioms Center.Native.CuspCapData.rawLowerTransfer_of_total_vanishing
#check @Center.Native.native_rawLowerTransfer_zero
#print axioms Center.Native.native_rawLowerTransfer_zero
#check @Center.Native.CuspCapData.RawW2
#print axioms Center.Native.CuspCapData.RawW2
#check @Center.Native.CuspCapData.rawLowerTransfer_iff_packaging
#print axioms Center.Native.CuspCapData.rawLowerTransfer_iff_packaging
#check @Center.Native.CuspCapData.pageTwo_zeroThree_nontrivial_of_sections
#print axioms Center.Native.CuspCapData.pageTwo_zeroThree_nontrivial_of_sections

/-! ## `Center.Native.CharacterSection` -/

#check @Center.Native.CharacterSection.regularSection
#print axioms Center.Native.CharacterSection.regularSection
#check @Center.Native.CharacterSection.regularSection_infiniteOrder
#print axioms Center.Native.CharacterSection.regularSection_infiniteOrder
#check @Center.Native.CharacterSection.regularSection_invariantCoordinate
#print axioms Center.Native.CharacterSection.regularSection_invariantCoordinate
#check @Center.Native.CharacterSection.regularSectionOnOpen
#print axioms Center.Native.CharacterSection.regularSectionOnOpen
#check @Center.Native.CharacterSection.nearbySection
#print axioms Center.Native.CharacterSection.nearbySection
#check @Center.Native.CharacterSection.nearbyGerm
#print axioms Center.Native.CharacterSection.nearbyGerm
#check @Center.Native.CharacterSection.regularFibreClass
#print axioms Center.Native.CharacterSection.regularFibreClass
#check @Center.Native.CharacterSection.finiteValue
#print axioms Center.Native.CharacterSection.finiteValue
#check @Center.Native.CharacterSection.exceptionalValues
#print axioms Center.Native.CharacterSection.exceptionalValues
#check @Center.Native.CharacterSection.card_stabilizer_point
#print axioms Center.Native.CharacterSection.card_stabilizer_point
#check @Center.Native.CharacterSection.baseMk_point_ne
#print axioms Center.Native.CharacterSection.baseMk_point_ne
#check @Center.Native.CharacterSection.notMem_regularLocus_iff
#print axioms Center.Native.CharacterSection.notMem_regularLocus_iff
#check @Center.Native.CharacterSection.coe_baseMk_mem_regularOpen_iff
#print axioms Center.Native.CharacterSection.coe_baseMk_mem_regularOpen_iff
#check @Center.Native.CharacterSection.exceptionalValues_distinct
#print axioms Center.Native.CharacterSection.exceptionalValues_distinct
#check @Center.Native.CharacterSection.regularOpen_complement
#print axioms Center.Native.CharacterSection.regularOpen_complement
#check @Center.Native.CharacterSection.finiteInvariantClasses
#print axioms Center.Native.CharacterSection.finiteInvariantClasses
#check @Center.Native.CharacterSection.FiniteComparison
#print axioms Center.Native.CharacterSection.FiniteComparison
#check @Center.Native.CharacterSection.finiteLift
#print axioms Center.Native.CharacterSection.finiteLift
#check @Center.Native.CharacterSection.pullback_transfer_regularFibreClass
#print axioms Center.Native.CharacterSection.pullback_transfer_regularFibreClass
#check @Center.Native.CharacterSection.nearbyStalkUnit_finiteLift
#print axioms Center.Native.CharacterSection.nearbyStalkUnit_finiteLift
#check @Center.Native.CharacterSection.finiteLift_three
#print axioms Center.Native.CharacterSection.finiteLift_three
#check @Center.Native.CharacterSection.finiteLift_four
#print axioms Center.Native.CharacterSection.finiteLift_four
#check @Center.Native.CharacterSection.CuspLift
#print axioms Center.Native.CharacterSection.CuspLift
#check @Center.Native.CharacterSection.exists_globalSection_of_localLifts
#print axioms Center.Native.CharacterSection.exists_globalSection_of_localLifts
#check @Center.Native.pageTwo_zeroThree_equiv_globalSections
#print axioms Center.Native.pageTwo_zeroThree_equiv_globalSections
#check @Center.Native.pageTwo_zeroThree_nontrivial_of_globalSection
#print axioms Center.Native.pageTwo_zeroThree_nontrivial_of_globalSection

/-! ## `Center.Native.FinitePointWang` (N08) -/

#check @Center.Native.FinitePoint.Wang.monodromy_period
#print axioms Center.Native.FinitePoint.Wang.monodromy_period
#check @Center.Native.FinitePoint.Wang.norm_z
#print axioms Center.Native.FinitePoint.Wang.norm_z
#check @Center.Native.FinitePoint.Wang.norm_minus_alpha_z
#print axioms Center.Native.FinitePoint.Wang.norm_minus_alpha_z

/-! ## `Center.Native.FinitePointCohomology` (N08) -/

#check @Center.Native.FinitePoint.Cohomology.action_one
#print axioms Center.Native.FinitePoint.Cohomology.action_one
#check @Center.Native.FinitePoint.Cohomology.action_two
#print axioms Center.Native.FinitePoint.Cohomology.action_two
#check @Center.Native.FinitePoint.Cohomology.action_zero
#print axioms Center.Native.FinitePoint.Cohomology.action_zero
#check @Center.Native.FinitePoint.Cohomology.action_three
#print axioms Center.Native.FinitePoint.Cohomology.action_three

/-! ## `Center.Native.FinitePointLattices` (N08) -/

#check @Center.Native.FinitePoint.Lattice.exteriorOne
#print axioms Center.Native.FinitePoint.Lattice.exteriorOne
#check @Center.Native.FinitePoint.Lattice.exteriorTwo
#print axioms Center.Native.FinitePoint.Lattice.exteriorTwo
#check @Center.Native.FinitePoint.Lattice.kernel_exteriorOne
#print axioms Center.Native.FinitePoint.Lattice.kernel_exteriorOne
#check @Center.Native.FinitePoint.Lattice.kernel_exteriorTwo
#print axioms Center.Native.FinitePoint.Lattice.kernel_exteriorTwo
#check @Center.Native.FinitePoint.Lattice.range_exteriorOne
#print axioms Center.Native.FinitePoint.Lattice.range_exteriorOne
#check @Center.Native.FinitePoint.Lattice.range_exteriorTwo
#print axioms Center.Native.FinitePoint.Lattice.range_exteriorTwo
#check @Center.Native.FinitePoint.Lattice.cokernelOne
#print axioms Center.Native.FinitePoint.Lattice.cokernelOne
#check @Center.Native.FinitePoint.Lattice.cokernelOne_mk
#print axioms Center.Native.FinitePoint.Lattice.cokernelOne_mk
#check @Center.Native.FinitePoint.Lattice.cokernelTwo
#print axioms Center.Native.FinitePoint.Lattice.cokernelTwo
#check @Center.Native.FinitePoint.Lattice.cokernelTwo_mk
#print axioms Center.Native.FinitePoint.Lattice.cokernelTwo_mk
#check @Center.Native.FinitePoint.Lattice.norm_1_1
#print axioms Center.Native.FinitePoint.Lattice.norm_1_1
#check @Center.Native.FinitePoint.Lattice.norm_1_2
#print axioms Center.Native.FinitePoint.Lattice.norm_1_2
#check @Center.Native.FinitePoint.Lattice.norm_2_1
#print axioms Center.Native.FinitePoint.Lattice.norm_2_1
#check @Center.Native.FinitePoint.Lattice.norm_2_2
#print axioms Center.Native.FinitePoint.Lattice.norm_2_2

/-! ## `Center.Native.FinitePointWang` (N09) -/

#check @Center.Native.FinitePoint.Wang.unrolling_eq_wang
#print axioms Center.Native.FinitePoint.Wang.unrolling_eq_wang
#check @Center.Native.FinitePoint.Cohomology.cohomology_finite_wang
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_finite_wang
#check @Center.Native.FinitePoint.Cohomology.cohomology_free_N11
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_free_N11
#check @Center.Native.FinitePoint.Cohomology.cohomology_rank_N11_0
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_rank_N11_0
#check @Center.Native.FinitePoint.Cohomology.cohomology_rank_N11_1
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_rank_N11_1
#check @Center.Native.FinitePoint.Cohomology.cohomology_rank_N11_2
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_rank_N11_2
#check @Center.Native.FinitePoint.Cohomology.cohomology_rank_N11_3
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_rank_N11_3
#check @Center.Native.FinitePoint.Cohomology.cohomology_rank_N11_4
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_rank_N11_4
#check @Center.Native.FinitePoint.Cohomology.cohomology_vanishing_N11
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_vanishing_N11
#check @Center.Native.FinitePoint.Cohomology.coverPullback_injective_manifold
#print axioms Center.Native.FinitePoint.Cohomology.coverPullback_injective_manifold
#check @Center.Native.FinitePoint.Cohomology.cohomology_free_N32
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_free_N32
#check @Center.Native.FinitePoint.Cohomology.cohomology_rank_N32_0
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_rank_N32_0
#check @Center.Native.FinitePoint.Cohomology.cohomology_rank_N32_1
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_rank_N32_1
#check @Center.Native.FinitePoint.Cohomology.cohomology_rank_N32_2
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_rank_N32_2
#check @Center.Native.FinitePoint.Cohomology.cohomology_rank_N32_3
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_rank_N32_3
#check @Center.Native.FinitePoint.Cohomology.cohomology_rank_N32_4
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_rank_N32_4
#check @Center.Native.FinitePoint.Cohomology.cohomology_vanishing_N32
#print axioms Center.Native.FinitePoint.Cohomology.cohomology_vanishing_N32
#check @Center.Native.FinitePoint.Cohomology.coverPullback_injective_cellular
#print axioms Center.Native.FinitePoint.Cohomology.coverPullback_injective_cellular

/-! ## `Center.Native.FinitePointWang` (N10) -/

#check @Center.Native.FinitePoint.Wang.k
#print axioms Center.Native.FinitePoint.Wang.k
#check @Center.Native.FinitePoint.Wang.d
#print axioms Center.Native.FinitePoint.Wang.d
#check @Center.Native.FinitePoint.Wang.e
#print axioms Center.Native.FinitePoint.Wang.e
#check @Center.Native.FinitePoint.Wang.order_eq_de
#print axioms Center.Native.FinitePoint.Wang.order_eq_de
#check @Center.Native.FinitePoint.Wang.alphaFibre
#print axioms Center.Native.FinitePoint.Wang.alphaFibre
#check @Center.Native.FinitePoint.Wang.betaFibre
#print axioms Center.Native.FinitePoint.Wang.betaFibre
#check @Center.Native.FinitePoint.Wang.zFibre
#print axioms Center.Native.FinitePoint.Wang.zFibre
#check @Center.Native.FinitePoint.Wang.etaFibre
#print axioms Center.Native.FinitePoint.Wang.etaFibre
#check @Center.Native.FinitePoint.Wang.aFibre
#print axioms Center.Native.FinitePoint.Wang.aFibre
#check @Center.Native.FinitePoint.Wang.thetaFibre
#print axioms Center.Native.FinitePoint.Wang.thetaFibre
#check @Center.Native.FinitePoint.Wang.axis
#print axioms Center.Native.FinitePoint.Wang.axis
#check @Center.Native.FinitePoint.Wang.axis_fixed
#print axioms Center.Native.FinitePoint.Wang.axis_fixed
#check @Center.Native.FinitePoint.Wang.axis_restrictions
#print axioms Center.Native.FinitePoint.Wang.axis_restrictions
#check @Center.Native.FinitePoint.Wang.planeMatrix
#print axioms Center.Native.FinitePoint.Wang.planeMatrix
#check @Center.Native.FinitePoint.Wang.plane
#print axioms Center.Native.FinitePoint.Wang.plane
#check @Center.Native.FinitePoint.Wang.planeKernel
#print axioms Center.Native.FinitePoint.Wang.planeKernel
#check @Center.Native.FinitePoint.Wang.planeKernel_val
#print axioms Center.Native.FinitePoint.Wang.planeKernel_val
#check @Center.Native.FinitePoint.Wang.planeAction
#print axioms Center.Native.FinitePoint.Wang.planeAction
#check @Center.Native.FinitePoint.Wang.planeMonodromy
#print axioms Center.Native.FinitePoint.Wang.planeMonodromy
#check @Center.Native.FinitePoint.Wang.planeMonodromy_apply
#print axioms Center.Native.FinitePoint.Wang.planeMonodromy_apply
#check @Center.Native.FinitePoint.Wang.plane_intertwines
#print axioms Center.Native.FinitePoint.Wang.plane_intertwines
#check @Center.Native.FinitePoint.Wang.plane_period
#print axioms Center.Native.FinitePoint.Wang.plane_period
#check @Center.Native.FinitePoint.Wang.plane_det
#print axioms Center.Native.FinitePoint.Wang.plane_det
#check @Center.Native.FinitePoint.Wang.plane_restrictions
#print axioms Center.Native.FinitePoint.Wang.plane_restrictions

/-! ## `Center.Native.FinitePointWang` (N11) -/

#check @Center.Native.FinitePoint.Wang.product
#print axioms Center.Native.FinitePoint.Wang.product
#check @Center.Native.FinitePoint.Wang.horizontal
#print axioms Center.Native.FinitePoint.Wang.horizontal
#check @Center.Native.FinitePoint.Wang.cover
#print axioms Center.Native.FinitePoint.Wang.cover
#check @Center.Native.FinitePoint.Wang.product_image_zero
#print axioms Center.Native.FinitePoint.Wang.product_image_zero
#check @Center.Native.FinitePoint.Wang.product_image_one
#print axioms Center.Native.FinitePoint.Wang.product_image_one
#check @Center.Native.FinitePoint.Wang.product_image_two
#print axioms Center.Native.FinitePoint.Wang.product_image_two
#check @Center.Native.FinitePoint.Wang.product_image_three
#print axioms Center.Native.FinitePoint.Wang.product_image_three
#check @Center.Native.FinitePoint.Wang.product_image_four
#print axioms Center.Native.FinitePoint.Wang.product_image_four

/-! ## `Center.Native.FinitePointWang` (N12) -/

#check @Center.Native.FinitePoint.Wang.splitting_marking
#print axioms Center.Native.FinitePoint.Wang.splitting_marking
#check @Center.Native.FinitePoint.Cohomology.image_0
#print axioms Center.Native.FinitePoint.Cohomology.image_0
#check @Center.Native.FinitePoint.Cohomology.image_1
#print axioms Center.Native.FinitePoint.Cohomology.image_1
#check @Center.Native.FinitePoint.Cohomology.image_2
#print axioms Center.Native.FinitePoint.Cohomology.image_2
#check @Center.Native.FinitePoint.Cohomology.image_3
#print axioms Center.Native.FinitePoint.Cohomology.image_3
#check @Center.Native.FinitePoint.Cohomology.image_4
#print axioms Center.Native.FinitePoint.Cohomology.image_4

/-! ## `Center.Native.FinitePointWang` (N13) -/

#check @Center.Native.FinitePoint.Cohomology.imageInvariants
#print axioms Center.Native.FinitePoint.Cohomology.imageInvariants
#check @Center.Native.FinitePoint.Cohomology.common_lines
#print axioms Center.Native.FinitePoint.Cohomology.common_lines
#check @Center.Native.FinitePoint.Cohomology.index_N18_1
#print axioms Center.Native.FinitePoint.Cohomology.index_N18_1
#check @Center.Native.FinitePoint.Cohomology.index_N18_2
#print axioms Center.Native.FinitePoint.Cohomology.index_N18_2
#check @Center.Native.FinitePoint.Cohomology.index_N18_3
#print axioms Center.Native.FinitePoint.Cohomology.index_N18_3
#check @Center.Native.FinitePoint.Cohomology.index_N18_4
#print axioms Center.Native.FinitePoint.Cohomology.index_N18_4
#check @Center.Native.FinitePoint.Cohomology.line_intersection_N18e
#print axioms Center.Native.FinitePoint.Cohomology.line_intersection_N18e
#check @Center.Native.FinitePoint.Cohomology.line_intersection_N18f
#print axioms Center.Native.FinitePoint.Cohomology.line_intersection_N18f
#check @Center.Native.FinitePoint.Cohomology.line_intersection_N18g
#print axioms Center.Native.FinitePoint.Cohomology.line_intersection_N18g
#check @Center.Native.FinitePoint.Cohomology.line_intersection_N18h
#print axioms Center.Native.FinitePoint.Cohomology.line_intersection_N18h
#check @Center.Native.FinitePoint.Cohomology.index_N35_1
#print axioms Center.Native.FinitePoint.Cohomology.index_N35_1
#check @Center.Native.FinitePoint.Cohomology.index_N35_2
#print axioms Center.Native.FinitePoint.Cohomology.index_N35_2
#check @Center.Native.FinitePoint.Cohomology.index_N35_3
#print axioms Center.Native.FinitePoint.Cohomology.index_N35_3
#check @Center.Native.FinitePoint.Cohomology.index_N35_4
#print axioms Center.Native.FinitePoint.Cohomology.index_N35_4
#check @Center.Native.FinitePoint.Cohomology.line_intersection_N35k
#print axioms Center.Native.FinitePoint.Cohomology.line_intersection_N35k
#check @Center.Native.FinitePoint.Cohomology.line_intersection_N35l
#print axioms Center.Native.FinitePoint.Cohomology.line_intersection_N35l
#check @Center.Native.FinitePoint.Cohomology.line_intersection_N35m
#print axioms Center.Native.FinitePoint.Cohomology.line_intersection_N35m
#check @Center.Native.FinitePoint.Cohomology.line_intersection_N35n
#print axioms Center.Native.FinitePoint.Cohomology.line_intersection_N35n

/-! ## `Center.Native.Complex.PeriodInput` -/
#check @Center.Native.Complex.baseAtlas
#print axioms Center.Native.Complex.baseAtlas
#check @Center.Native.Complex.realForm
#print axioms Center.Native.Complex.realForm
#check @Center.Native.Complex.realForm_coordinates
#print axioms Center.Native.Complex.realForm_coordinates
#check @Center.Native.Complex.monodromy
#print axioms Center.Native.Complex.monodromy
#check @Center.Native.Complex.monodromy_apply
#print axioms Center.Native.Complex.monodromy_apply
#check @Center.Native.Complex.PeriodInput
#print axioms Center.Native.Complex.PeriodInput
#check @Center.Native.Complex.PeriodInput.mk
#print axioms Center.Native.Complex.PeriodInput.mk
#check @Center.Native.Complex.PeriodInput.periods
#print axioms Center.Native.Complex.PeriodInput.periods
#check @Center.Native.Complex.PeriodInput.covariance
#print axioms Center.Native.Complex.PeriodInput.covariance
#check @Center.Native.Complex.ClosedTarget
#print axioms Center.Native.Complex.ClosedTarget
#check @Center.Native.Complex.closedCarrier_eq
#print axioms Center.Native.Complex.closedCarrier_eq
#check @Center.Native.Complex.analyticRealizationOfAtlas
#print axioms Center.Native.Complex.analyticRealizationOfAtlas


/-! ## `Center.Native.Complex.PeriodFamily` -/
#check @Center.Native.Complex.periodOpenAtlas
#print axioms Center.Native.Complex.periodOpenAtlas
#check @Center.Native.Complex.deck_holomorphic
#print axioms Center.Native.Complex.deck_holomorphic
#check @Center.Native.Complex.openCenterMk_holomorphic
#print axioms Center.Native.Complex.openCenterMk_holomorphic
#check @Center.Native.Complex.open_real_compatible
#print axioms Center.Native.Complex.open_real_compatible
#check @Center.Native.Complex.coarseBaseAtlas
#print axioms Center.Native.Complex.coarseBaseAtlas
#check @Center.Native.Complex.baseMk_holomorphic
#print axioms Center.Native.Complex.baseMk_holomorphic
#check @Center.Native.Complex.open_projection_holomorphic
#print axioms Center.Native.Complex.open_projection_holomorphic


/-! ## `Center.Native.Complex.AttachingInput` -/
#check @Center.Native.Complex.AttachingInput
#print axioms Center.Native.Complex.AttachingInput
#check @Center.Native.Complex.AttachingInput.mk
#print axioms Center.Native.Complex.AttachingInput.mk
#check @Center.Native.Complex.AttachingInput.openPart
#print axioms Center.Native.Complex.AttachingInput.openPart
#check @Center.Native.Complex.AttachingInput.cap
#print axioms Center.Native.Complex.AttachingInput.cap
#check @Center.Native.Complex.AttachingInput.forward
#print axioms Center.Native.Complex.AttachingInput.forward
#check @Center.Native.Complex.AttachingInput.backward
#print axioms Center.Native.Complex.AttachingInput.backward
#check @Center.Native.Complex.closedRealization
#print axioms Center.Native.Complex.closedRealization

/-! ## `Center.Native.CuspFibre.CollapseCoordinates` -/
#check @Geometry.Toric.A2.baseHexagon_eq_coordinateProjection
#print axioms Geometry.Toric.A2.baseHexagon_eq_coordinateProjection

/-! ## `Center.Native.CuspFibre.CollapseSeparation` -/
#check @Geometry.Toric.A2.doubleLocus_t2
#print axioms Geometry.Toric.A2.doubleLocus_t2
#check @Geometry.Toric.A2.doubleSphere_range_t2
#print axioms Geometry.Toric.A2.doubleSphere_range_t2
#check @Geometry.Toric.A2.doubleEndpoints_discrete
#print axioms Geometry.Toric.A2.doubleEndpoints_discrete
#check @Geometry.Toric.A2.fibreEndpoints_discrete
#print axioms Geometry.Toric.A2.fibreEndpoints_discrete
#check @Geometry.Toric.A2.sphereEndpoints_discrete
#print axioms Geometry.Toric.A2.sphereEndpoints_discrete
#check @Geometry.Toric.A2.doubleSphere_inclusion_embedding
#print axioms Geometry.Toric.A2.doubleSphere_inclusion_embedding
#check @Geometry.Toric.A2.doubleSphere_inclusion_poles_ne
#print axioms Geometry.Toric.A2.doubleSphere_inclusion_poles_ne

/-! ## `Center.Native.CuspFibre.CollapseEdges` -/
#check @Geometry.Toric.A2.collapseSide
#print axioms Geometry.Toric.A2.collapseSide
#check @Geometry.Toric.A2.collapseBaseEdge
#print axioms Geometry.Toric.A2.collapseBaseEdge
#check @Geometry.Toric.A2.collapseBaseLift
#print axioms Geometry.Toric.A2.collapseBaseLift
#check @Geometry.Toric.A2.collapseSide_coordinates
#print axioms Geometry.Toric.A2.collapseSide_coordinates
#check @Geometry.Toric.A2.collapseBaseLift_projection
#print axioms Geometry.Toric.A2.collapseBaseLift_projection
#check @Geometry.Toric.A2.collapseBaseLift_zero
#print axioms Geometry.Toric.A2.collapseBaseLift_zero
#check @Geometry.Toric.A2.collapseBaseLift_one
#print axioms Geometry.Toric.A2.collapseBaseLift_one
#check @Geometry.Toric.A2.collapseBaseEdge_endpoints
#print axioms Geometry.Toric.A2.collapseBaseEdge_endpoints
#check @Geometry.Toric.A2.collapseBaseLift_marking
#print axioms Geometry.Toric.A2.collapseBaseLift_marking
#check @Geometry.Toric.A2.collapse_edge_character
#print axioms Geometry.Toric.A2.collapse_edge_character
#check @Geometry.Toric.A2.collapse_edge_loop
#print axioms Geometry.Toric.A2.collapse_edge_loop
#check @Geometry.Toric.A2.collapseGraph
#print axioms Geometry.Toric.A2.collapseGraph
#check @Geometry.Toric.A2.collapseGraphVertex
#print axioms Geometry.Toric.A2.collapseGraphVertex
#check @Geometry.Toric.A2.collapseGraphEdge
#print axioms Geometry.Toric.A2.collapseGraphEdge
#check @Geometry.Toric.A2.collapseGraph_isFiniteGraph
#print axioms Geometry.Toric.A2.collapseGraph_isFiniteGraph

/-! ## `Center.Native.CuspFibre.CollapsePeriods` -/
#check @Geometry.Toric.A2.collapseBaseChain
#print axioms Geometry.Toric.A2.collapseBaseChain
#check @Geometry.Toric.A2.collapseBaseChain_cycle
#print axioms Geometry.Toric.A2.collapseBaseChain_cycle
#check @Geometry.Toric.A2.collapseBaseChain_class
#print axioms Geometry.Toric.A2.collapseBaseChain_class
#check @Geometry.Toric.A2.collapseBaseChain_character
#print axioms Geometry.Toric.A2.collapseBaseChain_character
#check @Geometry.Toric.A2.collapseBaseEdge_g
#print axioms Geometry.Toric.A2.collapseBaseEdge_g
#check @Geometry.Toric.A2.collapseBaseEdge_u
#print axioms Geometry.Toric.A2.collapseBaseEdge_u
#check @Geometry.Toric.A2.collapseGraphChain
#print axioms Geometry.Toric.A2.collapseGraphChain
#check @Geometry.Toric.A2.collapseGraphChain_cycle
#print axioms Geometry.Toric.A2.collapseGraphChain_cycle
#check @Geometry.Toric.A2.collapseGraphChain_class
#print axioms Geometry.Toric.A2.collapseGraphChain_class

/-! ## `Center.Native.CuspFibre.MixedCollapse` -/
#check @Geometry.Toric.A2.doubleClass_eq_sphere
#print axioms Geometry.Toric.A2.doubleClass_eq_sphere
#check @Geometry.Toric.A2.collapseStrip
#print axioms Geometry.Toric.A2.collapseStrip
#check @Geometry.Toric.A2.collapseStrip_boundary
#print axioms Geometry.Toric.A2.collapseStrip_boundary
#check @Geometry.Toric.A2.collapseStrip_relative
#print axioms Geometry.Toric.A2.collapseStrip_relative
#check @Geometry.Toric.A2.collapseGraphCollapse
#print axioms Geometry.Toric.A2.collapseGraphCollapse
#check @Geometry.Toric.A2.collapseGraphCollapse_vertex
#print axioms Geometry.Toric.A2.collapseGraphCollapse_vertex
#check @Geometry.Toric.A2.collapseGraphCollapse_edge
#print axioms Geometry.Toric.A2.collapseGraphCollapse_edge
#check @Geometry.Toric.A2.mixedCycle_collapse
#print axioms Geometry.Toric.A2.mixedCycle_collapse

/-! ## `Center.Native.CuspFibre.PolygonClass` -/
#check @Geometry.Toric.A2.hexagonIntoPlane
#print axioms Geometry.Toric.A2.hexagonIntoPlane
#check @Geometry.Toric.A2.polygonChain_plane_boundary
#print axioms Geometry.Toric.A2.polygonChain_plane_boundary
#check @Geometry.Toric.A2.polygonChain_positive_local
#print axioms Geometry.Toric.A2.polygonChain_positive_local
#check @Geometry.Toric.A2.polygonChain_base_cycle
#print axioms Geometry.Toric.A2.polygonChain_base_cycle
#check @Geometry.Toric.A2.polygonChain_base_local
#print axioms Geometry.Toric.A2.polygonChain_base_local
#check @Geometry.Toric.A2.polygonChain_baseClass
#print axioms Geometry.Toric.A2.polygonChain_baseClass
#check @Geometry.Toric.A2.baseSection_baseHexagon
#print axioms Geometry.Toric.A2.baseSection_baseHexagon
#check @Geometry.Toric.A2.baseSection_topClass_eq_polygonClass
#print axioms Geometry.Toric.A2.baseSection_topClass_eq_polygonClass
#check @Geometry.Toric.A2.baseClass_coordinates
#print axioms Geometry.Toric.A2.baseClass_coordinates

/-! ## `Center.Native.CuspFibre.CollapseFormula` -/
#check @Geometry.Toric.A2.collapseMatrix_formula
#print axioms Geometry.Toric.A2.collapseMatrix_formula

/-! ## `Center.Native.CuspFibre.IntegralSpecialization` -/
#check @Center.Native.CuspFibre.nativeCollapseCoordinates
#print axioms Center.Native.CuspFibre.nativeCollapseCoordinates
#check @Center.Native.CuspFibre.nativeFirstHomology_projective
#print axioms Center.Native.CuspFibre.nativeFirstHomology_projective
#check @Center.Native.CuspFibre.nativeCollapse_formula
#print axioms Center.Native.CuspFibre.nativeCollapse_formula

/-! ## `Center.Native.CuspFibre.PositiveGeometry` -/
#check @Geometry.Toric.A2.inwardAngularChart
#print axioms Geometry.Toric.A2.inwardAngularChart
#check @Geometry.Toric.A2.positiveInterior
#print axioms Geometry.Toric.A2.positiveInterior
#check @Geometry.Toric.A2.PositiveCover
#print axioms Geometry.Toric.A2.PositiveCover
#check @Geometry.Toric.A2.positiveCoverProjection
#print axioms Geometry.Toric.A2.positiveCoverProjection
#check @Geometry.Toric.A2.positiveCoverProjection_isCoveringMap
#print axioms Geometry.Toric.A2.positiveCoverProjection_isCoveringMap
#check @Geometry.Toric.A2.positiveCover_iff_chart
#print axioms Geometry.Toric.A2.positiveCover_iff_chart
#check @Geometry.Toric.A2.positiveDepth_nonnegative
#print axioms Geometry.Toric.A2.positiveDepth_nonnegative
#check @Geometry.Toric.A2.positiveDepth_norm
#print axioms Geometry.Toric.A2.positiveDepth_norm
#check @Geometry.Toric.A2.positive_boundary_compact
#print axioms Geometry.Toric.A2.positive_boundary_compact
#check @Geometry.Toric.A2.positive_boundary_charts
#print axioms Geometry.Toric.A2.positive_boundary_charts
#check @Geometry.Toric.A2.inwardAngularChart_height
#print axioms Geometry.Toric.A2.inwardAngularChart_height
#check @Geometry.Toric.A2.capAngularAction
#print axioms Geometry.Toric.A2.capAngularAction
#check @Geometry.Toric.A2.capAngularAction_mk
#print axioms Geometry.Toric.A2.capAngularAction_mk
#check @Geometry.Toric.A2.capAngularAction_height
#print axioms Geometry.Toric.A2.capAngularAction_height
#check @Geometry.Toric.A2.capAngularAction_central
#print axioms Geometry.Toric.A2.capAngularAction_central
#check @Geometry.Toric.A2.inwardLambda
#print axioms Geometry.Toric.A2.inwardLambda
#check @Geometry.Toric.A2.inwardHexagonRegion
#print axioms Geometry.Toric.A2.inwardHexagonRegion
#check @Geometry.Toric.A2.inwardHexagonCoordinates
#print axioms Geometry.Toric.A2.inwardHexagonCoordinates
#check @Geometry.Toric.A2.inwardHexagonHomeo
#print axioms Geometry.Toric.A2.inwardHexagonHomeo
#check @Geometry.Toric.A2.inwardHexagonInverse
#print axioms Geometry.Toric.A2.inwardHexagonInverse
#check @Geometry.Toric.A2.normalized_hexagon_coordinates
#print axioms Geometry.Toric.A2.normalized_hexagon_coordinates
#check @Geometry.Toric.A2.normalized_hexagon_inverse
#print axioms Geometry.Toric.A2.normalized_hexagon_inverse
#check @Geometry.Toric.A2.hexagon_balance_unique
#print axioms Geometry.Toric.A2.hexagon_balance_unique
#check @Geometry.Toric.A2.inwardSidePair
#print axioms Geometry.Toric.A2.inwardSidePair
#check @Geometry.Toric.A2.oppShift_eq_neg_B0_sidePair
#print axioms Geometry.Toric.A2.oppShift_eq_neg_B0_sidePair
#check @Geometry.Toric.A2.side_coordinate_triples
#print axioms Geometry.Toric.A2.side_coordinate_triples
#check @Geometry.Toric.A2.hexInv_deck
#print axioms Geometry.Toric.A2.hexInv_deck
#check @Geometry.Toric.A2.inwardHexLinear
#print axioms Geometry.Toric.A2.inwardHexLinear
#check @Geometry.Toric.A2.inwardOnSide
#print axioms Geometry.Toric.A2.inwardOnSide
#check @Geometry.Toric.A2.boundaryCell
#print axioms Geometry.Toric.A2.boundaryCell
#check @Geometry.Toric.A2.boundaryCell_cover
#print axioms Geometry.Toric.A2.boundaryCell_cover
#check @Geometry.Toric.A2.boundaryCell_closed
#print axioms Geometry.Toric.A2.boundaryCell_closed
#check @Geometry.Toric.A2.boundaryCell_locallyFinite
#print axioms Geometry.Toric.A2.boundaryCell_locallyFinite
#check @Geometry.Toric.A2.boundaryCell_overlap
#print axioms Geometry.Toric.A2.boundaryCell_overlap

/-! ## `Center.Native.CuspFibre.BoundaryLift` -/
#check @Geometry.Toric.A2.boundaryLift
#print axioms Geometry.Toric.A2.boundaryLift
#check @Geometry.Toric.A2.boundaryLift_cell
#print axioms Geometry.Toric.A2.boundaryLift_cell
#check @Geometry.Toric.A2.boundaryLift_deck
#print axioms Geometry.Toric.A2.boundaryLift_deck
#check @Geometry.Toric.A2.boundaryLift_height
#print axioms Geometry.Toric.A2.boundaryLift_height
#check @Geometry.Toric.A2.positiveBoundaryParam
#print axioms Geometry.Toric.A2.positiveBoundaryParam
#check @Geometry.Toric.A2.boundaryParam_lift
#print axioms Geometry.Toric.A2.boundaryParam_lift
#check @Geometry.Toric.A2.collapseProd_boundaryParam
#print axioms Geometry.Toric.A2.collapseProd_boundaryParam

/-! ## `Center.Native.CuspFibre.PositiveLogarithms` -/
#check @Geometry.Toric.A2.PositiveInteriorTube
#print axioms Geometry.Toric.A2.PositiveInteriorTube
#check @Geometry.Toric.A2.positiveExpCover
#print axioms Geometry.Toric.A2.positiveExpCover
#check @Geometry.Toric.A2.positiveExpCover_value
#print axioms Geometry.Toric.A2.positiveExpCover_value
#check @Geometry.Toric.A2.positiveLogLift
#print axioms Geometry.Toric.A2.positiveLogLift
#check @Geometry.Toric.A2.positiveLogLift_deck
#print axioms Geometry.Toric.A2.positiveLogLift_deck
#check @Geometry.Toric.A2.positiveLogChart
#print axioms Geometry.Toric.A2.positiveLogChart
#check @Geometry.Toric.A2.positiveLogChart_height
#print axioms Geometry.Toric.A2.positiveLogChart_height
#check @Geometry.Toric.A2.positiveLogChart_lift
#print axioms Geometry.Toric.A2.positiveLogChart_lift
#check @Geometry.Toric.A2.positiveLogChart_inverse
#print axioms Geometry.Toric.A2.positiveLogChart_inverse

/-! ## `Center.Native.CuspFibre.InwardPush` -/
#check @Geometry.Toric.A2.collapse_marking_homotopic
#print axioms Geometry.Toric.A2.collapse_marking_homotopic

/-! ## `Center.Native.CuspFibre.Collapse` -/
#check @Center.Native.CuspFibre.native_marked_homotopy
#print axioms Center.Native.CuspFibre.native_marked_homotopy
#check @Center.Native.CuspFibre.native_marked_tube_homotopy
#print axioms Center.Native.CuspFibre.native_marked_tube_homotopy

/-! ## `Center.Native.CuspFibre.InwardSpecialization` -/
#check @Geometry.Toric.A2.specialization_eq_collapse
#print axioms Geometry.Toric.A2.specialization_eq_collapse
#check @Geometry.Toric.A2.specialization_shrink
#print axioms Geometry.Toric.A2.specialization_shrink
#check @Geometry.Toric.A2.collapse_monodromy_fixed
#print axioms Geometry.Toric.A2.collapse_monodromy_fixed

/-! ## `Center.Native.CuspFibre.LowDegrees` -/
#check @Geometry.Toric.A2.baseCohomologyA
#print axioms Geometry.Toric.A2.baseCohomologyA
#check @Geometry.Toric.A2.baseCohomologyB
#print axioms Geometry.Toric.A2.baseCohomologyB
#check @Geometry.Toric.A2.baseProjection_homology_one_bijective
#print axioms Geometry.Toric.A2.baseProjection_homology_one_bijective
#check @Geometry.Toric.A2.baseSection_baseProjection_one
#print axioms Geometry.Toric.A2.baseSection_baseProjection_one
#check @Geometry.Toric.A2.baseProjection_collapse
#print axioms Geometry.Toric.A2.baseProjection_collapse
#check @Geometry.Toric.A2.baseCohomologyA_pullback
#print axioms Geometry.Toric.A2.baseCohomologyA_pullback
#check @Geometry.Toric.A2.baseCohomologyB_pullback
#print axioms Geometry.Toric.A2.baseCohomologyB_pullback
#check @Geometry.Toric.A2.baseCohomology_basis
#print axioms Geometry.Toric.A2.baseCohomology_basis

/-! ## `Center.Native.CuspFibre.CollapseFormula` -/
#check @Geometry.Toric.A2.CollapseFormula
#print axioms Geometry.Toric.A2.CollapseFormula

/-! ## `Center.Native.CuspFibre.DegreeTwoSpecialization` -/
#check @Geometry.Toric.A2.degreeTwoClassC
#print axioms Geometry.Toric.A2.degreeTwoClassC
#check @Geometry.Toric.A2.degreeTwoClassD
#print axioms Geometry.Toric.A2.degreeTwoClassD
#check @Geometry.Toric.A2.collapse_pullback_two
#print axioms Geometry.Toric.A2.collapse_pullback_two
#check @Geometry.Toric.A2.collapse_pullback_two_range
#print axioms Geometry.Toric.A2.collapse_pullback_two_range
#check @Geometry.Toric.A2.collapse_pullback_two_inverse
#print axioms Geometry.Toric.A2.collapse_pullback_two_inverse
#check @Geometry.Toric.A2.degreeTwoClassC_pullback
#print axioms Geometry.Toric.A2.degreeTwoClassC_pullback
#check @Geometry.Toric.A2.degreeTwoClassD_pullback
#print axioms Geometry.Toric.A2.degreeTwoClassD_pullback

/-! ## `Center.Native.CuspFibre.CupSpecialization` -/
#check @Geometry.Toric.A2.cupAC
#print axioms Geometry.Toric.A2.cupAC
#check @Geometry.Toric.A2.cupBD
#print axioms Geometry.Toric.A2.cupBD
#check @Geometry.Toric.A2.cupDC
#print axioms Geometry.Toric.A2.cupDC
#check @Geometry.Toric.A2.cupAC_pullback
#print axioms Geometry.Toric.A2.cupAC_pullback
#check @Geometry.Toric.A2.cupBD_pullback
#print axioms Geometry.Toric.A2.cupBD_pullback
#check @Geometry.Toric.A2.cupDC_pullback
#print axioms Geometry.Toric.A2.cupDC_pullback
#check @Geometry.Toric.A2.higher_pullback_bijective
#print axioms Geometry.Toric.A2.higher_pullback_bijective

/-! ## `Center.Native.CuspFibre.CupSections` -/
#check @Geometry.Toric.A2.cupHomologySectionThree
#print axioms Geometry.Toric.A2.cupHomologySectionThree
#check @Geometry.Toric.A2.cupHomologySectionThree_apply
#print axioms Geometry.Toric.A2.cupHomologySectionThree_apply
#check @Geometry.Toric.A2.cupHomologySectionFour
#print axioms Geometry.Toric.A2.cupHomologySectionFour
#check @Geometry.Toric.A2.cupHomologySectionFour_apply
#print axioms Geometry.Toric.A2.cupHomologySectionFour_apply
#check @Geometry.Toric.A2.cupHomologySectionThree_rightInverse
#print axioms Geometry.Toric.A2.cupHomologySectionThree_rightInverse
#check @Geometry.Toric.A2.cupHomologySectionFour_rightInverse
#print axioms Geometry.Toric.A2.cupHomologySectionFour_rightInverse
#check @Geometry.Toric.A2.cupHomologyThree_basis
#print axioms Geometry.Toric.A2.cupHomologyThree_basis
#check @Geometry.Toric.A2.cupHomologyFour_basis
#print axioms Geometry.Toric.A2.cupHomologyFour_basis
#check @Geometry.Toric.A2.cupCollapseHomologySection
#print axioms Geometry.Toric.A2.cupCollapseHomologySection
#check @Geometry.Toric.A2.cupCollapseHomologySection_zero
#print axioms Geometry.Toric.A2.cupCollapseHomologySection_zero
#check @Geometry.Toric.A2.cupCollapseHomologySection_one
#print axioms Geometry.Toric.A2.cupCollapseHomologySection_one
#check @Geometry.Toric.A2.cupCollapseHomologySection_two
#print axioms Geometry.Toric.A2.cupCollapseHomologySection_two
#check @Geometry.Toric.A2.cupCollapseHomologySection_three
#print axioms Geometry.Toric.A2.cupCollapseHomologySection_three
#check @Geometry.Toric.A2.cupCollapseHomologySection_four
#print axioms Geometry.Toric.A2.cupCollapseHomologySection_four
#check @Geometry.Toric.A2.cupCollapseHomologySection_rightInverse
#print axioms Geometry.Toric.A2.cupCollapseHomologySection_rightInverse

/-! ## `Center.Native.CuspFibre.IntegralSpecialization` -/
#check @Geometry.Toric.A2.torusExteriorCoordinates_zero
#print axioms Geometry.Toric.A2.torusExteriorCoordinates_zero
#check @Geometry.Toric.A2.torusExteriorCoordinates_monodromy
#print axioms Geometry.Toric.A2.torusExteriorCoordinates_monodromy
#check @Geometry.Toric.A2.specializationIso
#print axioms Geometry.Toric.A2.specializationIso
#check @Geometry.Toric.A2.specializationIso_eq_pullback
#print axioms Geometry.Toric.A2.specializationIso_eq_pullback
#check @Geometry.Toric.A2.specialization_dual_matrix
#print axioms Geometry.Toric.A2.specialization_dual_matrix
#check @Center.Native.CuspFibre.nativeDegreeTwoCollapse
#print axioms Center.Native.CuspFibre.nativeDegreeTwoCollapse
#check @Center.Native.CuspFibre.nativeDegreeTwoCollapse_map
#print axioms Center.Native.CuspFibre.nativeDegreeTwoCollapse_map
#check @Center.Native.CuspFibre.nativeDegreeTwoCollapse_coordinates
#print axioms Center.Native.CuspFibre.nativeDegreeTwoCollapse_coordinates
#check @Center.Native.CuspFibre.collapseMatrix_eq_native
#print axioms Center.Native.CuspFibre.collapseMatrix_eq_native
#check @Center.Native.CuspFibre.nativeSpecialization
#print axioms Center.Native.CuspFibre.nativeSpecialization
#check @Center.Native.CuspFibre.nativeSpecialization_pullback
#print axioms Center.Native.CuspFibre.nativeSpecialization_pullback
#check @Center.Native.CuspFibre.nativeDegreeTwoCollapse_coordinates
#print axioms Center.Native.CuspFibre.nativeDegreeTwoCollapse_coordinates

/-! ## `Center.Native.Complex.GraphAlgebra` -/

#check @Center.Native.Complex.periodMatrix
#print axioms Center.Native.Complex.periodMatrix
#check @Center.Native.Complex.graphMatrix
#print axioms Center.Native.Complex.graphMatrix
#check @Center.Native.Complex.discriminant
#print axioms Center.Native.Complex.discriminant
#check @Center.Native.Complex.firstTransform
#print axioms Center.Native.Complex.firstTransform
#check @Center.Native.Complex.secondTransform
#print axioms Center.Native.Complex.secondTransform
#check @Center.Native.Complex.nativeForm
#print axioms Center.Native.Complex.nativeForm
#check @Center.Native.Complex.nativeForm_invariant
#print axioms Center.Native.Complex.nativeForm_invariant
#check @Center.Native.Complex.graph_determinant
#print axioms Center.Native.Complex.graph_determinant
#check @Center.Native.Complex.graph_nondegenerate
#print axioms Center.Native.Complex.graph_nondegenerate
#check @Center.Native.Complex.first_covariance
#print axioms Center.Native.Complex.first_covariance
#check @Center.Native.Complex.second_covariance
#print axioms Center.Native.Complex.second_covariance
#check @Center.Native.Complex.nativeNilpotent
#print axioms Center.Native.Complex.nativeNilpotent
#check @Center.Native.Complex.nativeLastPlane
#print axioms Center.Native.Complex.nativeLastPlane
#check @Center.Native.Complex.nativeNilpotent_exact
#print axioms Center.Native.Complex.nativeNilpotent_exact
#check @Center.Native.Complex.nativeLastPlane_primitive
#print axioms Center.Native.Complex.nativeLastPlane_primitive
#check @Center.Native.Complex.native_affine_shifts
#print axioms Center.Native.Complex.native_affine_shifts
#check @Center.Native.Complex.nativePeriodMap
#print axioms Center.Native.Complex.nativePeriodMap
#check @Center.Native.Complex.nativePeriodMap_apply
#print axioms Center.Native.Complex.nativePeriodMap_apply
#check @Center.Native.Complex.nativeGraphPlane
#print axioms Center.Native.Complex.nativeGraphPlane
#check @Center.Native.Complex.nativeGraphFrame
#print axioms Center.Native.Complex.nativeGraphFrame
#check @Center.Native.Complex.nativeGraphFrame_apply
#print axioms Center.Native.Complex.nativeGraphFrame_apply
#check @Center.Native.Complex.nativeSymplecticBasis
#print axioms Center.Native.Complex.nativeSymplecticBasis
#check @Center.Native.Complex.nativeSymplecticBasis_coordinates
#print axioms Center.Native.Complex.nativeSymplecticBasis_coordinates
#check @Center.Native.Complex.nativeSymmetricPeriod
#print axioms Center.Native.Complex.nativeSymmetricPeriod
#check @Center.Native.Complex.nativeSymplectic_graph
#print axioms Center.Native.Complex.nativeSymplectic_graph
#check @Center.Native.Complex.nativeOrderedRealPeriodMatrix
#print axioms Center.Native.Complex.nativeOrderedRealPeriodMatrix
#check @Center.Native.Complex.native_real_determinant
#print axioms Center.Native.Complex.native_real_determinant
#check @Center.Native.Complex.native_hermitian_signature
#print axioms Center.Native.Complex.native_hermitian_signature
#check @Center.Native.Complex.native_transform_product
#print axioms Center.Native.Complex.native_transform_product
#check @Center.Native.Complex.native_transform_orders
#print axioms Center.Native.Complex.native_transform_orders

/-! ## `Center.Native.Algebra.MarkedExtension` (marked lattice extensions, B11) -/

#check @Center.Native.Algebra.nativeAction
#print axioms Center.Native.Algebra.nativeAction
#check @Center.Native.Algebra.nativeAction_apply
#print axioms Center.Native.Algebra.nativeAction_apply
#check @Center.Native.Algebra.nativeExtension
#print axioms Center.Native.Algebra.nativeExtension
#check @Center.Native.Algebra.nativeAffineData
#print axioms Center.Native.Algebra.nativeAffineData
#check @Center.Native.Algebra.nativeRealEquiv
#print axioms Center.Native.Algebra.nativeRealEquiv
#check @Center.Native.Algebra.nativeRealHomeomorph
#print axioms Center.Native.Algebra.nativeRealHomeomorph
#check @Center.Native.Algebra.nativeRealEquiv_tmul
#print axioms Center.Native.Algebra.nativeRealEquiv_tmul
#check @Center.Native.Algebra.native_input_comparisons
#print axioms Center.Native.Algebra.native_input_comparisons
#check @Center.Native.Algebra.native_kernel_coordinates
#print axioms Center.Native.Algebra.native_kernel_coordinates
#check @Center.Native.Algebra.nativeExtension_data
#print axioms Center.Native.Algebra.nativeExtension_data
#check @Center.Native.Algebra.nativeAffineData_values
#print axioms Center.Native.Algebra.nativeAffineData_values
#check @Center.Native.Algebra.nativePresentation
#print axioms Center.Native.Algebra.nativePresentation
#check @Center.Native.Algebra.nativeReconstruction
#print axioms Center.Native.Algebra.nativeReconstruction
#check @Center.Native.Algebra.native_reconstruction_equations
#print axioms Center.Native.Algebra.native_reconstruction_equations
#check @Center.Native.Algebra.native_normalized_view
#print axioms Center.Native.Algebra.native_normalized_view
#check @Center.Native.Algebra.native_gauge_comparison
#print axioms Center.Native.Algebra.native_gauge_comparison

/-! ## `Center.Native.Algebra.AffineDeckComparison` (marked lattice extensions, B12) -/

#check @Center.Native.Algebra.nativeBasePerm
#print axioms Center.Native.Algebra.nativeBasePerm
#check @Center.Native.Algebra.nativeBasePerm_apply
#print axioms Center.Native.Algebra.nativeBasePerm_apply
#check @Center.Native.Algebra.nativeDeckEquiv
#print axioms Center.Native.Algebra.nativeDeckEquiv
#check @Center.Native.Algebra.nativeDeckProjection
#print axioms Center.Native.Algebra.nativeDeckProjection
#check @Center.Native.Algebra.native_deck_comparisons
#print axioms Center.Native.Algebra.native_deck_comparisons
#check @Center.Native.Algebra.nativeProductHomeomorph
#print axioms Center.Native.Algebra.nativeProductHomeomorph
#check @Center.Native.Algebra.nativeOrbitHomeomorph
#print axioms Center.Native.Algebra.nativeOrbitHomeomorph
#check @Center.Native.Algebra.nativeOrbitHomeomorph_mk
#print axioms Center.Native.Algebra.nativeOrbitHomeomorph_mk
#check @Center.Native.Algebra.nativeSplitAffineData
#print axioms Center.Native.Algebra.nativeSplitAffineData
#check @Center.Native.Algebra.nativeSplitAffineIso
#print axioms Center.Native.Algebra.nativeSplitAffineIso
#check @Center.Native.Algebra.nativeSplitOrbitHomeomorph
#print axioms Center.Native.Algebra.nativeSplitOrbitHomeomorph
#check @Center.Native.Algebra.nativeSplitOrbitHomeomorph_mk
#print axioms Center.Native.Algebra.nativeSplitOrbitHomeomorph_mk
#check @Center.Native.Algebra.native_split_gauge_quotient
#print axioms Center.Native.Algebra.native_split_gauge_quotient

/-! ## `Center.Native.Algebra.ExteriorForm` (marked lattice extensions, B13) -/

#check @Center.Native.Algebra.nativeCohomologyAction
#print axioms Center.Native.Algebra.nativeCohomologyAction
#check @Center.Native.Algebra.nativeBivector
#print axioms Center.Native.Algebra.nativeBivector
#check @Center.Native.Algebra.nativeVolume
#print axioms Center.Native.Algebra.nativeVolume
#check @Center.Native.Algebra.nativeQ0
#print axioms Center.Native.Algebra.nativeQ0
#check @Center.Native.Algebra.nativeQLambda
#print axioms Center.Native.Algebra.nativeQLambda
#check @Center.Native.Algebra.native_exterior_comparisons
#print axioms Center.Native.Algebra.native_exterior_comparisons
#check @Center.Native.Algebra.nativePairIndexEquiv
#print axioms Center.Native.Algebra.nativePairIndexEquiv
#check @Center.Native.Algebra.nativePairIndexEquiv_val
#print axioms Center.Native.Algebra.nativePairIndexEquiv_val
#check @Center.Native.Algebra.native_bivector_coordinates
#print axioms Center.Native.Algebra.native_bivector_coordinates
#check @Center.Native.Algebra.native_exterior_action_coordinates
#print axioms Center.Native.Algebra.native_exterior_action_coordinates

/-! ## `Center.Native.Algebra.SquareZeroQuotient` (marked lattice extensions, B14) -/

#check @Center.Native.Algebra.nativeNLambda
#print axioms Center.Native.Algebra.nativeNLambda
#check @Center.Native.Algebra.native_squareZero_facts
#print axioms Center.Native.Algebra.native_squareZero_facts
#check @Center.Native.Algebra.nativeSquareZeroEquiv
#print axioms Center.Native.Algebra.nativeSquareZeroEquiv
#check @Center.Native.Algebra.nativeQuotientCoordinates
#print axioms Center.Native.Algebra.nativeQuotientCoordinates
#check @Center.Native.Algebra.nativeImageCoordinates
#print axioms Center.Native.Algebra.nativeImageCoordinates
#check @Center.Native.Algebra.native_squareZero_coordinates
#print axioms Center.Native.Algebra.native_squareZero_coordinates
#check @Center.Native.Algebra.nativeSquareZeroCharacter
#print axioms Center.Native.Algebra.nativeSquareZeroCharacter
#check @Center.Native.Algebra.native_squareZero_character_exact
#print axioms Center.Native.Algebra.native_squareZero_character_exact
#check @Center.Native.Complex.nativeFullLattice
#print axioms Center.Native.Complex.nativeFullLattice
#check @Center.Native.Complex.nativeFullLattice_mem
#print axioms Center.Native.Complex.nativeFullLattice_mem
#check @Center.Native.Complex.nativeFullLattice_discrete
#print axioms Center.Native.Complex.nativeFullLattice_discrete
#check @Center.Native.Complex.nativeFullLattice_full
#print axioms Center.Native.Complex.nativeFullLattice_full
#check @Center.Native.Complex.nativeDeckProjection
#print axioms Center.Native.Complex.nativeDeckProjection
#check @Center.Native.Complex.nativeDeckBaseAction
#print axioms Center.Native.Complex.nativeDeckBaseAction
#check @Center.Native.Complex.nativeDeckAffine
#print axioms Center.Native.Complex.nativeDeckAffine
#check @Center.Native.Complex.nativeExactExtension
#print axioms Center.Native.Complex.nativeExactExtension
#check @Center.Native.Complex.nativeExactExtension_project
#print axioms Center.Native.Complex.nativeExactExtension_project
#check @Center.Native.Complex.nativeDeckAffine_coordinates
#print axioms Center.Native.Complex.nativeDeckAffine_coordinates
#check @Center.Native.Complex.nativeDeck_exact_kernel
#print axioms Center.Native.Complex.nativeDeck_exact_kernel
#check @Center.Native.Complex.nativeDeck_free_proper
#print axioms Center.Native.Complex.nativeDeck_free_proper
#check @Center.Native.Complex.nativeAffineQuotientHomeomorph
#print axioms Center.Native.Complex.nativeAffineQuotientHomeomorph
#check @Center.Native.Complex.nativeAffineQuotientHomeomorph_mk
#print axioms Center.Native.Complex.nativeAffineQuotientHomeomorph_mk
#check @Center.Native.Complex.nativeFirstPoint
#print axioms Center.Native.Complex.nativeFirstPoint
#check @Center.Native.Complex.nativeSecondPoint
#print axioms Center.Native.Complex.nativeSecondPoint
#check @Center.Native.Complex.nativeTriangle
#print axioms Center.Native.Complex.nativeTriangle
#check @Center.Native.Complex.nativeTriangle_chamber
#print axioms Center.Native.Complex.nativeTriangle_chamber
#check @Center.Native.Complex.nativeTriangle_marking
#print axioms Center.Native.Complex.nativeTriangle_marking
#check @Center.Native.Complex.native_geometric_inputs
#print axioms Center.Native.Complex.native_geometric_inputs

#check @Center.Native.Complex.cuspParameter
#print axioms Center.Native.Complex.cuspParameter
#check @Center.Native.Complex.cuspExponential
#print axioms Center.Native.Complex.cuspExponential
#check @Center.Native.Complex.cuspParameter_formula
#print axioms Center.Native.Complex.cuspParameter_formula
#check @Center.Native.Complex.cuspParameter_positive
#print axioms Center.Native.Complex.cuspParameter_positive
#check @Center.Native.Complex.cuspParameter_holomorphic
#print axioms Center.Native.Complex.cuspParameter_holomorphic
#check @Center.Native.Complex.cuspParameter_shift
#print axioms Center.Native.Complex.cuspParameter_shift
#check @Center.Native.Complex.cuspExponential_shift
#print axioms Center.Native.Complex.cuspExponential_shift
#check @Center.Native.Complex.nativeFirstMobius
#print axioms Center.Native.Complex.nativeFirstMobius
#check @Center.Native.Complex.nativeSecondMobius
#print axioms Center.Native.Complex.nativeSecondMobius
#check @Center.Native.Complex.nativeReflectionS
#print axioms Center.Native.Complex.nativeReflectionS
#check @Center.Native.Complex.nativeReflectionU
#print axioms Center.Native.Complex.nativeReflectionU
#check @Center.Native.Complex.nativeReflectionV
#print axioms Center.Native.Complex.nativeReflectionV
#check @Center.Native.Complex.native_generator_formulas
#print axioms Center.Native.Complex.native_generator_formulas
#check @Center.Native.Complex.native_fixed_point_characters
#print axioms Center.Native.Complex.native_fixed_point_characters
#check @Center.Native.Complex.nativeTriangle_reflections
#print axioms Center.Native.Complex.nativeTriangle_reflections
#check @Center.Native.Complex.nativeCuspHomeomorph
#print axioms Center.Native.Complex.nativeCuspHomeomorph
#check @Center.Native.Complex.nativeCuspHomeomorph_apply
#print axioms Center.Native.Complex.nativeCuspHomeomorph_apply
#check @Center.Native.Complex.nativeCuspHomeomorph_biholomorphic
#print axioms Center.Native.Complex.nativeCuspHomeomorph_biholomorphic
#check @Center.Native.Complex.nativeCusp_primitive
#print axioms Center.Native.Complex.nativeCusp_primitive
#check @Center.Native.Complex.nativeTriangle_cusp_strip
#print axioms Center.Native.Complex.nativeTriangle_cusp_strip

#check @Center.Native.Complex.nativeCoarseCoordinate
#print axioms Center.Native.Complex.nativeCoarseCoordinate
#check @Center.Native.Complex.nativeCoarseCoordinate_holomorphic
#print axioms Center.Native.Complex.nativeCoarseCoordinate_holomorphic
#check @Center.Native.Complex.ScalarLiftCondition
#print axioms Center.Native.Complex.ScalarLiftCondition
#check @Center.Native.Complex.scalarLift_exists_unique
#print axioms Center.Native.Complex.scalarLift_exists_unique
#check @Center.Native.Complex.scalarLift
#print axioms Center.Native.Complex.scalarLift
#check @Center.Native.Complex.scalarLift_spec
#print axioms Center.Native.Complex.scalarLift_spec
#check @Center.Native.Complex.scalarLift_finite_marking
#print axioms Center.Native.Complex.scalarLift_finite_marking
#check @Center.Native.Complex.scalarLift_cusp
#print axioms Center.Native.Complex.scalarLift_cusp

#check @Center.Native.Complex.CuspRegular
#print axioms Center.Native.Complex.CuspRegular
#check @Center.Native.Complex.HomogeneousCondition
#print axioms Center.Native.Complex.HomogeneousCondition
#check @Center.Native.Complex.FirstAffineCondition
#print axioms Center.Native.Complex.FirstAffineCondition
#check @Center.Native.Complex.nativeCoefficientLine
#print axioms Center.Native.Complex.nativeCoefficientLine
#check @Center.Native.Complex.nativeCoefficientFrame
#print axioms Center.Native.Complex.nativeCoefficientFrame
#check @Center.Native.Complex.nativeFirstTorsor
#print axioms Center.Native.Complex.nativeFirstTorsor
#check @Center.Native.Complex.nativeFirstLocalSolution
#print axioms Center.Native.Complex.nativeFirstLocalSolution
#check @Center.Native.Complex.nativeHomogeneousSectionEquiv
#print axioms Center.Native.Complex.nativeHomogeneousSectionEquiv
#check @Center.Native.Complex.nativeHomogeneousSectionEquiv_apply
#print axioms Center.Native.Complex.nativeHomogeneousSectionEquiv_apply
#check @Center.Native.Complex.nativeFirstSectionEquiv
#print axioms Center.Native.Complex.nativeFirstSectionEquiv
#check @Center.Native.Complex.nativeFirstSectionEquiv_apply
#print axioms Center.Native.Complex.nativeFirstSectionEquiv_apply
#check @Center.Native.Complex.nativeEllipticCoordinate
#print axioms Center.Native.Complex.nativeEllipticCoordinate
#check @Center.Native.Complex.nativeCoefficient_finite_frames
#print axioms Center.Native.Complex.nativeCoefficient_finite_frames
#check @Center.Native.Complex.nativeCoefficient_cusp_frame
#print axioms Center.Native.Complex.nativeCoefficient_cusp_frame
#check @Center.Native.Complex.nativeCoefficient_frame_overlap
#print axioms Center.Native.Complex.nativeCoefficient_frame_overlap

/-! ## The coefficient line and its meromorphic frame -/

#check @Center.Native.Complex.nativeDerivativeRatio
#print axioms Center.Native.Complex.nativeDerivativeRatio
#check @Center.Native.Complex.nativeAuxiliaryG
#print axioms Center.Native.Complex.nativeAuxiliaryG
#check @Center.Native.Complex.nativeAuxiliaryG_holomorphic
#print axioms Center.Native.Complex.nativeAuxiliaryG_holomorphic
#check @Center.Native.Complex.nativeAuxiliaryG_orders
#print axioms Center.Native.Complex.nativeAuxiliaryG_orders
#check @Center.Native.Complex.nativeAuxiliaryG_automorphy
#print axioms Center.Native.Complex.nativeAuxiliaryG_automorphy
#check @Center.Native.Complex.nativeAuxiliaryRoot_exists
#print axioms Center.Native.Complex.nativeAuxiliaryRoot_exists
#check @Center.Native.Complex.nativeAuxiliaryRoot
#print axioms Center.Native.Complex.nativeAuxiliaryRoot
#check @Center.Native.Complex.nativeAuxiliaryRoot_spec
#print axioms Center.Native.Complex.nativeAuxiliaryRoot_spec
#check @Center.Native.Complex.nativeAuxiliaryRoot_cusp
#print axioms Center.Native.Complex.nativeAuxiliaryRoot_cusp
#check @Center.Native.Complex.nativeRootSection
#print axioms Center.Native.Complex.nativeRootSection
#check @Center.Native.Complex.nativeRootSection_upstairs
#print axioms Center.Native.Complex.nativeRootSection_upstairs
#check @Center.Native.Complex.nativeRootSection_divisor
#print axioms Center.Native.Complex.nativeRootSection_divisor
#check @Center.Native.Complex.nativeCoefficientLine_iso
#print axioms Center.Native.Complex.nativeCoefficientLine_iso
#check @Center.Native.Complex.nativeCoefficientLine_iso_multiply
#print axioms Center.Native.Complex.nativeCoefficientLine_iso_multiply
#check @Center.Native.Complex.nativeCoefficientFrame_holomorphic
#print axioms Center.Native.Complex.nativeCoefficientFrame_holomorphic
#check @Center.Native.Complex.nativeCoefficientFrame_at_cusp
#print axioms Center.Native.Complex.nativeCoefficientFrame_at_cusp
#check @Center.Native.Complex.nativeCoefficientFrame_descend
#print axioms Center.Native.Complex.nativeCoefficientFrame_descend
#check @Center.Native.Complex.nativeCoefficientFrame_unique
#print axioms Center.Native.Complex.nativeCoefficientFrame_unique
#check @Center.Native.Complex.nativeCoarseCoordinate_tendsto_cusp
#print axioms Center.Native.Complex.nativeCoarseCoordinate_tendsto_cusp
#check @Center.Native.Complex.nativeCoarseCoordinate_onto
#print axioms Center.Native.Complex.nativeCoarseCoordinate_onto

/-! ## The first affine function -/

#check @Center.Native.Complex.firstAffine_exists_unique
#print axioms Center.Native.Complex.firstAffine_exists_unique
#check @Center.Native.Complex.firstAffineFunction
#print axioms Center.Native.Complex.firstAffineFunction
#check @Center.Native.Complex.firstAffineFunction_spec
#print axioms Center.Native.Complex.firstAffineFunction_spec
#check @Center.Native.Complex.firstAffineFunction_root_sign_independent
#print axioms Center.Native.Complex.firstAffineFunction_root_sign_independent

/-! ## The normalized second affine function -/

#check @Center.Native.Complex.SecondAffineCondition
#print axioms Center.Native.Complex.SecondAffineCondition
#check @Center.Native.Complex.NormalizedSecondAffineCondition
#print axioms Center.Native.Complex.NormalizedSecondAffineCondition
#check @Center.Native.Complex.nativeSecondLine
#print axioms Center.Native.Complex.nativeSecondLine
#check @Center.Native.Complex.nativeSecondLine_iso
#print axioms Center.Native.Complex.nativeSecondLine_iso
#check @Center.Native.Complex.nativeSecondTorsor
#print axioms Center.Native.Complex.nativeSecondTorsor
#check @Center.Native.Complex.nativeSecondSectionEquiv
#print axioms Center.Native.Complex.nativeSecondSectionEquiv
#check @Center.Native.Complex.secondAffine_exists_normalized_unique
#print axioms Center.Native.Complex.secondAffine_exists_normalized_unique
#check @Center.Native.Complex.secondAffineFunction
#print axioms Center.Native.Complex.secondAffineFunction
#check @Center.Native.Complex.secondAffineFunction_spec
#print axioms Center.Native.Complex.secondAffineFunction_spec
#check @Center.Native.Complex.secondAffine_constant_freedom
#print axioms Center.Native.Complex.secondAffine_constant_freedom
#check @Center.Native.Complex.nativeOrbitSaturation
#print axioms Center.Native.Complex.nativeOrbitSaturation
#check @Center.Native.Complex.nativeOrbitSaturation_coarse
#print axioms Center.Native.Complex.nativeOrbitSaturation_coarse
#check @Center.Native.Complex.nativeCoarseCoordinate_isOpenMap
#print axioms Center.Native.Complex.nativeCoarseCoordinate_isOpenMap
#check @Center.Native.Complex.nativeCoarseCusp_neighborhood
#print axioms Center.Native.Complex.nativeCoarseCusp_neighborhood
#check @Center.Native.Complex.nativeCuspRegular_sub
#print axioms Center.Native.Complex.nativeCuspRegular_sub
#check @Center.Native.Complex.nativeCuspRegular_of_constant_high
#print axioms Center.Native.Complex.nativeCuspRegular_of_constant_high
#check @Center.Native.Complex.nativeCoefficientFrame_nonzero
#print axioms Center.Native.Complex.nativeCoefficientFrame_nonzero
#check @Center.Native.Complex.nativeCoefficientFrame_generators
#print axioms Center.Native.Complex.nativeCoefficientFrame_generators
#check @Center.Native.Complex.nativeCuspRegular_of_sphere_germ
#print axioms Center.Native.Complex.nativeCuspRegular_of_sphere_germ

/-! ## The native discriminant and its minimum -/

#check @Center.Native.Complex.nativeDiscriminant
#print axioms Center.Native.Complex.nativeDiscriminant
#check @Center.Native.Complex.discriminant_transform_invariant
#print axioms Center.Native.Complex.discriminant_transform_invariant
#check @Center.Native.Complex.nativeDiscriminant_invariant
#print axioms Center.Native.Complex.nativeDiscriminant_invariant
#check @Center.Native.Complex.coarseDiscriminant
#print axioms Center.Native.Complex.coarseDiscriminant
#check @Center.Native.Complex.coarseDiscriminant_mk
#print axioms Center.Native.Complex.coarseDiscriminant_mk
#check @Center.Native.Complex.coarseDiscriminant_continuous
#print axioms Center.Native.Complex.coarseDiscriminant_continuous
#check @Center.Native.Complex.nativeDiscriminant_uniform_divergence
#print axioms Center.Native.Complex.nativeDiscriminant_uniform_divergence
#check @Center.Native.Complex.coarseDiscriminant_cusp_divergence
#print axioms Center.Native.Complex.coarseDiscriminant_cusp_divergence
#check @Center.Native.Complex.nativeDiscriminant_minimum_exists
#print axioms Center.Native.Complex.nativeDiscriminant_minimum_exists
#check @Center.Native.Complex.nativeDiscriminantMinimum
#print axioms Center.Native.Complex.nativeDiscriminantMinimum
#check @Center.Native.Complex.AdmissibleConstant
#print axioms Center.Native.Complex.AdmissibleConstant
#check @Center.Native.Complex.shiftedSecond
#print axioms Center.Native.Complex.shiftedSecond
#check @Center.Native.Complex.admissibleConstant_iff
#print axioms Center.Native.Complex.admissibleConstant_iff
#check @Center.Native.Complex.admissibleConstant_nonempty_open
#print axioms Center.Native.Complex.admissibleConstant_nonempty_open

/-! ## The native period plane -/

#check @Center.Native.Complex.nativeMatrixInput
#print axioms Center.Native.Complex.nativeMatrixInput
#check @Center.Native.Complex.constructedPeriodInput
#print axioms Center.Native.Complex.constructedPeriodInput
#check @Center.Native.Complex.constructedQuotientFrame
#print axioms Center.Native.Complex.constructedQuotientFrame
#check @Center.Native.Complex.constructedPeriodInput_kernel
#print axioms Center.Native.Complex.constructedPeriodInput_kernel
#check @Center.Native.Complex.constructedPeriodInput_equivariant
#print axioms Center.Native.Complex.constructedPeriodInput_equivariant
#check @Center.Native.Complex.constructedPeriodInput_indefinite
#print axioms Center.Native.Complex.constructedPeriodInput_indefinite
#check @Center.Native.Complex.constructedPeriodInput_stabilizer
#print axioms Center.Native.Complex.constructedPeriodInput_stabilizer
#check @Center.Native.Complex.firstAffineFunction_fixed_values
#print axioms Center.Native.Complex.firstAffineFunction_fixed_values
#check @Center.Native.Complex.finite_quotient_characters
#print axioms Center.Native.Complex.finite_quotient_characters

/-! ## The native open-center atlas and complex fibres -/

#check @Center.Native.Complex.constructedOpenAtlas
#print axioms Center.Native.Complex.constructedOpenAtlas
#check @Center.Native.Complex.constructedOpen_smooth
#print axioms Center.Native.Complex.constructedOpen_smooth
#check @Center.Native.Complex.constructedOpen_projection
#print axioms Center.Native.Complex.constructedOpen_projection
#check @Center.Native.Complex.constructedDeck_holomorphic
#print axioms Center.Native.Complex.constructedDeck_holomorphic
#check @Center.Native.Complex.constructedCoarseCoordinate
#print axioms Center.Native.Complex.constructedCoarseCoordinate
#check @Center.Native.Complex.constructedCoarseCoordinate_mk
#print axioms Center.Native.Complex.constructedCoarseCoordinate_mk
#check @Center.Native.Complex.constructedCoarseCoordinate_biholomorphic
#print axioms Center.Native.Complex.constructedCoarseCoordinate_biholomorphic
#check @Center.Native.Complex.NativeOpenFibre
#print axioms Center.Native.Complex.NativeOpenFibre
#check @Center.Native.Complex.nativeOpenFibreTopology
#print axioms Center.Native.Complex.nativeOpenFibreTopology
#check @Center.Native.Complex.nativeOpenFibreHomeomorph
#print axioms Center.Native.Complex.nativeOpenFibreHomeomorph
#check @Center.Native.Complex.nativeOpenFibreHomeomorph_mk
#print axioms Center.Native.Complex.nativeOpenFibreHomeomorph_mk
#check @Center.Native.Complex.nativeOpenFibre_complex
#print axioms Center.Native.Complex.nativeOpenFibre_complex

/-! ## Uniqueness and exact freedom of the graph functions -/

#check @Center.Native.Complex.normalized_graph_canonicity
#print axioms Center.Native.Complex.normalized_graph_canonicity
#check @Center.Native.Complex.graph_freedom_exact
#print axioms Center.Native.Complex.graph_freedom_exact

/-! ## Native logarithmic periods on a common cusp disc -/

#check @Center.Native.Complex.NativeCuspData
#print axioms Center.Native.Complex.NativeCuspData
#check @Center.Native.Complex.nativeCuspData
#print axioms Center.Native.Complex.nativeCuspData
#check @Center.Native.Complex.nativeCuspCorrection
#print axioms Center.Native.Complex.nativeCuspCorrection
#check @Center.Native.Complex.nativeLogPeriodMatrix
#print axioms Center.Native.Complex.nativeLogPeriodMatrix
#check @Center.Native.Complex.nativeLogPeriod_original_columns
#print axioms Center.Native.Complex.nativeLogPeriod_original_columns
#check @Center.Native.Complex.nativeLogPeriod_shift
#print axioms Center.Native.Complex.nativeLogPeriod_shift
#check @Center.Native.Complex.nativeLogPeriod_exponential
#print axioms Center.Native.Complex.nativeLogPeriod_exponential
#check @Center.Native.Complex.NativeCuspData.mk
#print axioms Center.Native.Complex.NativeCuspData.mk
#check @Center.Native.Complex.NativeCuspData.radius
#print axioms Center.Native.Complex.NativeCuspData.radius
#check @Center.Native.Complex.NativeCuspData.positive
#print axioms Center.Native.Complex.NativeCuspData.positive
#check @Center.Native.Complex.NativeCuspData.less_one
#print axioms Center.Native.Complex.NativeCuspData.less_one
#check @Center.Native.Complex.NativeCuspData.h
#print axioms Center.Native.Complex.NativeCuspData.h
#check @Center.Native.Complex.NativeCuspData.m
#print axioms Center.Native.Complex.NativeCuspData.m
#check @Center.Native.Complex.NativeCuspData.b
#print axioms Center.Native.Complex.NativeCuspData.b
#check @Center.Native.Complex.NativeCuspData.h_holomorphic
#print axioms Center.Native.Complex.NativeCuspData.h_holomorphic
#check @Center.Native.Complex.NativeCuspData.m_holomorphic
#print axioms Center.Native.Complex.NativeCuspData.m_holomorphic
#check @Center.Native.Complex.NativeCuspData.b_holomorphic
#print axioms Center.Native.Complex.NativeCuspData.b_holomorphic
#check @Center.Native.Complex.NativeCuspData.normalized
#print axioms Center.Native.Complex.NativeCuspData.normalized
#check @Center.Native.Complex.NativeCuspData.expansion
#print axioms Center.Native.Complex.NativeCuspData.expansion

/-! ## The native affine cusp gauge -/

#check @Center.Native.Complex.nativeNilpotentOperator
#print axioms Center.Native.Complex.nativeNilpotentOperator
#check @Center.Native.Complex.nativeNilpotentOperator_apply
#print axioms Center.Native.Complex.nativeNilpotentOperator_apply
#check @Center.Native.Complex.nativeAffinePolynomial
#print axioms Center.Native.Complex.nativeAffinePolynomial
#check @Center.Native.Complex.nativeLogPeriodMap
#print axioms Center.Native.Complex.nativeLogPeriodMap
#check @Center.Native.Complex.nativeLogPeriodMap_apply
#print axioms Center.Native.Complex.nativeLogPeriodMap_apply
#check @Center.Native.Complex.nativeAffineGauge
#print axioms Center.Native.Complex.nativeAffineGauge
#check @Center.Native.Complex.nativeAffineGauge_holomorphic
#print axioms Center.Native.Complex.nativeAffineGauge_holomorphic
#check @Center.Native.Complex.nativeAffineGauge_peripheral
#print axioms Center.Native.Complex.nativeAffineGauge_peripheral
#check @Center.Native.Complex.nativeCusp_no_constant_real_conjugacy
#print axioms Center.Native.Complex.nativeCusp_no_constant_real_conjugacy

/-! ## Simultaneous native cusp data -/

#check @Center.Native.Complex.nativeCuspPeriodData
#print axioms Center.Native.Complex.nativeCuspPeriodData
#check @Center.Native.Complex.nativeToricCorrection
#print axioms Center.Native.Complex.nativeToricCorrection
#check @Center.Native.Complex.nativeCusp_four_clauses
#print axioms Center.Native.Complex.nativeCusp_four_clauses
#check @Center.Native.Complex.nativeRegularPeriodMap
#print axioms Center.Native.Complex.nativeRegularPeriodMap
#check @Center.Native.Complex.native_quantitative_radius
#print axioms Center.Native.Complex.native_quantitative_radius
#check @Center.Native.Complex.NativeCuspInput
#print axioms Center.Native.Complex.NativeCuspInput
#check @Center.Native.Complex.nativeCuspInput_exists
#print axioms Center.Native.Complex.nativeCuspInput_exists
#check @Center.Native.Complex.nativeCuspInput
#print axioms Center.Native.Complex.nativeCuspInput
#check @Center.Native.Complex.NativeCuspInput.mk
#print axioms Center.Native.Complex.NativeCuspInput.mk
#check @Center.Native.Complex.NativeCuspInput.radius
#print axioms Center.Native.Complex.NativeCuspInput.radius
#check @Center.Native.Complex.NativeCuspInput.positive
#print axioms Center.Native.Complex.NativeCuspInput.positive
#check @Center.Native.Complex.NativeCuspInput.less_original
#print axioms Center.Native.Complex.NativeCuspInput.less_original
#check @Center.Native.Complex.NativeCuspInput.primitive
#print axioms Center.Native.Complex.NativeCuspInput.primitive
#check @Center.Native.Complex.NativeCuspInput.affine_lift
#print axioms Center.Native.Complex.NativeCuspInput.affine_lift
#check @Center.Native.Complex.NativeCuspInput.integral_kernel
#print axioms Center.Native.Complex.NativeCuspInput.integral_kernel
#check @Center.Native.Complex.NativeCuspInput.real_kernel
#print axioms Center.Native.Complex.NativeCuspInput.real_kernel
#check @Center.Native.Complex.NativeCuspInput.marked_frame
#print axioms Center.Native.Complex.NativeCuspInput.marked_frame
#check @Center.Native.Complex.NativeCuspInput.untwisted
#print axioms Center.Native.Complex.NativeCuspInput.untwisted
#check @Center.Native.Complex.NativeCuspInput.first_order
#print axioms Center.Native.Complex.NativeCuspInput.first_order
#check @Center.Native.Complex.NativeCuspInput.gauge
#print axioms Center.Native.Complex.NativeCuspInput.gauge
#check @Center.Native.Complex.NativeCuspInput.exponential
#print axioms Center.Native.Complex.NativeCuspInput.exponential
#check @Center.Native.Complex.NativeCuspInput.unit_bound
#print axioms Center.Native.Complex.NativeCuspInput.unit_bound
#check @Center.Native.Complex.NativeCuspInput.toric_convention
#print axioms Center.Native.Complex.NativeCuspInput.toric_convention
#check @Center.Native.Complex.nativeCusp_logarithmic_disc
#print axioms Center.Native.Complex.nativeCusp_logarithmic_disc
#check @Center.Native.Complex.nativeNilpotentOperator_comp_self
#print axioms Center.Native.Complex.nativeNilpotentOperator_comp_self
#check @Center.Native.Complex.nativeLogPeriodMap_monodromy
#print axioms Center.Native.Complex.nativeLogPeriodMap_monodromy

/-! ## The native height-one fan -/

#check @Center.Native.Complex.nativeUpRays
#print axioms Center.Native.Complex.nativeUpRays
#check @Center.Native.Complex.nativeDownRays
#print axioms Center.Native.Complex.nativeDownRays
#check @Center.Native.Complex.nativeFan_ordered_determinants
#print axioms Center.Native.Complex.nativeFan_ordered_determinants
#check @Center.Native.Complex.nativeFaceCone
#print axioms Center.Native.Complex.nativeFaceCone
#check @Center.Native.Complex.NativeFanIndex
#print axioms Center.Native.Complex.NativeFanIndex
#check @Center.Native.Complex.nativeFanIndexCountable
#print axioms Center.Native.Complex.nativeFanIndexCountable
#check @Center.Native.Complex.nativeSmoothFan
#print axioms Center.Native.Complex.nativeSmoothFan
#check @Center.Native.Complex.nativeSmoothFan_cones
#print axioms Center.Native.Complex.nativeSmoothFan_cones
#check @Center.Native.Complex.nativeFanHeightOne
#print axioms Center.Native.Complex.nativeFanHeightOne
#check @Center.Native.Complex.nativeFanShears
#print axioms Center.Native.Complex.nativeFanShears
#check @Center.Native.Complex.nativeFan_translation_label
#print axioms Center.Native.Complex.nativeFan_translation_label
#check @Center.Native.Complex.nativeFan_translation_full
#print axioms Center.Native.Complex.nativeFan_translation_full
#check @Center.Native.Complex.nativeUnits
#print axioms Center.Native.Complex.nativeUnits
#check @Center.Native.Complex.native_units_filled_chart_holomorphic
#print axioms Center.Native.Complex.native_units_filled_chart_holomorphic
#check @Center.Native.Complex.nativeFan_existing_rays
#print axioms Center.Native.Complex.nativeFan_existing_rays
#check @Center.Native.Complex.nativeFan_existing_latticeShift
#print axioms Center.Native.Complex.nativeFan_existing_latticeShift

/-! ## The native marked period plane -/

#check @Center.Native.Complex.nativeEquivariantPeriodPlane
#print axioms Center.Native.Complex.nativeEquivariantPeriodPlane
#check @Center.Native.Complex.nativeEquivariantPeriodPlane_family
#print axioms Center.Native.Complex.nativeEquivariantPeriodPlane_family
#check @Center.Native.Complex.nativeMarkedPeriodPlane
#print axioms Center.Native.Complex.nativeMarkedPeriodPlane
#check @Center.Native.Complex.nativeMarkedPeriodPlane_marking
#print axioms Center.Native.Complex.nativeMarkedPeriodPlane_marking
#check @Center.Native.Complex.native_period_plane_exists
#print axioms Center.Native.Complex.native_period_plane_exists

/-! ## Cusp asymptotics and radial nonholomorphy -/

#check @Center.Native.Complex.nativeRadialBaseChange
#print axioms Center.Native.Complex.nativeRadialBaseChange
#check @Center.Native.Complex.nativeRadialBaseChange_not_holomorphic
#print axioms Center.Native.Complex.nativeRadialBaseChange_not_holomorphic
#check @Center.Native.Complex.nativeNilpotent_indefinite
#print axioms Center.Native.Complex.nativeNilpotent_indefinite
#check @Center.Native.Complex.nativeSymmetricPeriod_cusp
#print axioms Center.Native.Complex.nativeSymmetricPeriod_cusp

/-! ## Complex cusp polynomial and affine lift -/

#check @Center.Native.Complex.nativeCuspPolynomial
#print axioms Center.Native.Complex.nativeCuspPolynomial
#check @Center.Native.Complex.nativeCuspPolynomial_shift
#print axioms Center.Native.Complex.nativeCuspPolynomial_shift
#check @Center.Native.Complex.nativeCuspShift_coordinates
#print axioms Center.Native.Complex.nativeCuspShift_coordinates
#check @Center.Native.Complex.nativeCuspShift_nilpotent
#print axioms Center.Native.Complex.nativeCuspShift_nilpotent
#check @Center.Native.Complex.cuspCorrection
#print axioms Center.Native.Complex.cuspCorrection
#check @Center.Native.Complex.native_logarithmic_frame
#print axioms Center.Native.Complex.native_logarithmic_frame
#check @Center.Native.Complex.native_affine_quotient_shift
#print axioms Center.Native.Complex.native_affine_quotient_shift
#check @Center.Native.Complex.nativeCuspFirstBlock
#print axioms Center.Native.Complex.nativeCuspFirstBlock
#check @Center.Native.Complex.nativeCuspLastBlock
#print axioms Center.Native.Complex.nativeCuspLastBlock
#check @Center.Native.Complex.nativeCuspNilpotentBlock
#print axioms Center.Native.Complex.nativeCuspNilpotentBlock
#check @Center.Native.Complex.nativeCuspPolynomial_eq
#print axioms Center.Native.Complex.nativeCuspPolynomial_eq
#check @Center.Native.Complex.nativeCusp_product_shifts
#print axioms Center.Native.Complex.nativeCusp_product_shifts
#check @Center.Native.Complex.nativePeripheralLift_literal
#print axioms Center.Native.Complex.nativePeripheralLift_literal
#check @Center.Native.Complex.nativeAffineGauge_vector_formula
#print axioms Center.Native.Complex.nativeAffineGauge_vector_formula
#check @Center.Native.Complex.nativeAffineGauge_shift_formula
#print axioms Center.Native.Complex.nativeAffineGauge_shift_formula

/-! ## Annular comparison of the real periods -/

#check @Center.Native.Complex.nativeSigma
#print axioms Center.Native.Complex.nativeSigma
#check @Center.Native.Complex.nativeS
#print axioms Center.Native.Complex.nativeS
#check @Center.Native.Complex.nativeVarpi
#print axioms Center.Native.Complex.nativeVarpi
#check @Center.Native.Complex.nativeQ
#print axioms Center.Native.Complex.nativeQ
#check @Center.Native.Complex.nativeBoundaryMk
#print axioms Center.Native.Complex.nativeBoundaryMk
#check @Center.Native.Complex.nativeUncorrectedPeriod
#print axioms Center.Native.Complex.nativeUncorrectedPeriod
#check @Center.Native.Complex.nativeCapPeriodPoint
#print axioms Center.Native.Complex.nativeCapPeriodPoint
#check @Center.Native.Complex.NativeAnnularParameters
#print axioms Center.Native.Complex.NativeAnnularParameters
#check @Center.Native.Complex.nativeAnnularParameters_exists
#print axioms Center.Native.Complex.nativeAnnularParameters_exists
#check @Center.Native.Complex.NativeCapAnnulus
#print axioms Center.Native.Complex.NativeCapAnnulus
#check @Center.Native.Complex.nativeCapAnnulusTopology
#print axioms Center.Native.Complex.nativeCapAnnulusTopology
#check @Center.Native.Complex.nativeCapAnnulusCharts
#print axioms Center.Native.Complex.nativeCapAnnulusCharts
#check @Center.Native.Complex.NativeBoundaryAnnulus
#print axioms Center.Native.Complex.NativeBoundaryAnnulus
#check @Center.Native.Complex.nativeAnnularCollar
#print axioms Center.Native.Complex.nativeAnnularCollar
#check @Center.Native.Complex.nativeCollarAnnulusHomeomorph
#print axioms Center.Native.Complex.nativeCollarAnnulusHomeomorph
#check @Center.Native.Complex.nativeCollarAnnulusHomeomorph_apply
#print axioms Center.Native.Complex.nativeCollarAnnulusHomeomorph_apply
#check @Center.Native.Complex.nativeAnnularEmbedding
#print axioms Center.Native.Complex.nativeAnnularEmbedding
#check @Center.Native.Complex.NativeCuspAnnulus
#print axioms Center.Native.Complex.NativeCuspAnnulus
#check @Center.Native.Complex.nativeCuspAnnulusTopology
#print axioms Center.Native.Complex.nativeCuspAnnulusTopology
#check @Center.Native.Complex.nativeCuspAnnulusHomeomorph
#print axioms Center.Native.Complex.nativeCuspAnnulusHomeomorph
#check @Center.Native.Complex.nativeCuspAnnulusHomeomorph_apply
#print axioms Center.Native.Complex.nativeCuspAnnulusHomeomorph_apply
#check @Center.Native.Complex.correctedCuspHeight
#print axioms Center.Native.Complex.correctedCuspHeight
#check @Center.Native.Complex.correctedCuspHeight_mk
#print axioms Center.Native.Complex.correctedCuspHeight_mk
#check @Center.Native.Complex.correctedNativeRadius
#print axioms Center.Native.Complex.correctedNativeRadius
#check @Center.Native.Complex.CorrectedAnnulus
#print axioms Center.Native.Complex.CorrectedAnnulus
#check @Center.Native.Complex.correctedAnnulusTopology
#print axioms Center.Native.Complex.correctedAnnulusTopology
#check @Center.Native.Complex.correctedAnnulusAtlas
#print axioms Center.Native.Complex.correctedAnnulusAtlas
#check @Center.Native.Complex.nativeCuspAnnulusAtlas
#print axioms Center.Native.Complex.nativeCuspAnnulusAtlas
#check @Center.Native.Complex.correctedRealPeriodPoint
#print axioms Center.Native.Complex.correctedRealPeriodPoint
#check @Center.Native.Complex.nativeRealPeriodPoint
#print axioms Center.Native.Complex.nativeRealPeriodPoint
#check @Center.Native.Complex.nativeAnnularComparison
#print axioms Center.Native.Complex.nativeAnnularComparison
#check @Center.Native.Complex.nativeAnnularComparison_real_period
#print axioms Center.Native.Complex.nativeAnnularComparison_real_period
#check @Center.Native.Complex.nativeAnnularComparison_smooth
#print axioms Center.Native.Complex.nativeAnnularComparison_smooth
#check @Center.Native.Complex.nativeHolomorphicCuspIdentification
#print axioms Center.Native.Complex.nativeHolomorphicCuspIdentification
#check @Center.Native.Complex.nativeHolomorphicCuspIdentification_biholomorphic
#print axioms Center.Native.Complex.nativeHolomorphicCuspIdentification_biholomorphic
#check @Center.Native.Complex.nativeHolomorphicCuspIdentification_formula
#print axioms Center.Native.Complex.nativeHolomorphicCuspIdentification_formula
#check @Center.Native.Complex.nativeBoundaryComparison
#print axioms Center.Native.Complex.nativeBoundaryComparison
#check @Center.Native.Complex.nativeBoundaryDelta
#print axioms Center.Native.Complex.nativeBoundaryDelta
#check @Center.Native.Complex.nativeCollar_formula
#print axioms Center.Native.Complex.nativeCollar_formula
#check @Center.Native.Complex.nativeCollar_original_logarithms
#print axioms Center.Native.Complex.nativeCollar_original_logarithms
#check @Center.Native.Complex.nativeAnnular_coordinates
#print axioms Center.Native.Complex.nativeAnnular_coordinates
#check @Center.Native.Complex.nativeBoundaryComparison_identity
#print axioms Center.Native.Complex.nativeBoundaryComparison_identity
#check @Center.Native.Complex.NativeAnnularParameters.mk
#print axioms Center.Native.Complex.NativeAnnularParameters.mk
#check @Center.Native.Complex.NativeAnnularParameters.R
#print axioms Center.Native.Complex.NativeAnnularParameters.R
#check @Center.Native.Complex.NativeAnnularParameters.half_le
#print axioms Center.Native.Complex.NativeAnnularParameters.half_le
#check @Center.Native.Complex.NativeAnnularParameters.inner
#print axioms Center.Native.Complex.NativeAnnularParameters.inner
#check @Center.Native.Complex.NativeAnnularParameters.outer
#print axioms Center.Native.Complex.NativeAnnularParameters.outer
#check @Center.Native.Complex.NativeAnnularParameters.inner_positive
#print axioms Center.Native.Complex.NativeAnnularParameters.inner_positive
#check @Center.Native.Complex.NativeAnnularParameters.ordered
#print axioms Center.Native.Complex.NativeAnnularParameters.ordered
#check @Center.Native.Complex.NativeAnnularParameters.outer_less_one
#print axioms Center.Native.Complex.NativeAnnularParameters.outer_less_one
#check @Center.Native.Complex.NativeAnnularParameters.disc
#print axioms Center.Native.Complex.NativeAnnularParameters.disc

#check @Center.Native.Complex.nativeBoundaryT
#print axioms Center.Native.Complex.nativeBoundaryT
#check @Center.Native.Complex.nativeBoundaryV
#print axioms Center.Native.Complex.nativeBoundaryV
#check @Center.Native.Complex.nativeExplicitDelta
#print axioms Center.Native.Complex.nativeExplicitDelta
#check @Center.Native.Complex.nativePeripheralLinear
#print axioms Center.Native.Complex.nativePeripheralLinear
#check @Center.Native.Complex.nativePeripheralLinear_apply
#print axioms Center.Native.Complex.nativePeripheralLinear_apply
#check @Center.Native.Complex.nativePeripheralLattice
#print axioms Center.Native.Complex.nativePeripheralLattice
#check @Center.Native.Complex.nativeCoinvariantRelations
#print axioms Center.Native.Complex.nativeCoinvariantRelations
#check @Center.Native.Complex.NativeCoinvariants
#print axioms Center.Native.Complex.NativeCoinvariants
#check @Center.Native.Complex.nativeCoinvariantEquiv
#print axioms Center.Native.Complex.nativeCoinvariantEquiv
#check @Center.Native.Complex.nativeCoinvariantEquiv_mk
#print axioms Center.Native.Complex.nativeCoinvariantEquiv_mk
#check @Center.Native.Complex.nativeCoinvariantRelations_exact
#print axioms Center.Native.Complex.nativeCoinvariantRelations_exact
#check @Center.Native.Complex.nativeRealCoinvariantEquiv
#print axioms Center.Native.Complex.nativeRealCoinvariantEquiv
#check @Center.Native.Complex.nativeRealCoinvariantEquiv_mk
#print axioms Center.Native.Complex.nativeRealCoinvariantEquiv_mk
#check @Center.Native.Complex.nativeMappingTorusHomeomorph
#print axioms Center.Native.Complex.nativeMappingTorusHomeomorph
#check @Center.Native.Complex.nativeMappingTorusHomeomorph_mk
#print axioms Center.Native.Complex.nativeMappingTorusHomeomorph_mk
#check @Center.Native.Complex.nativeBoundaryV_formula
#print axioms Center.Native.Complex.nativeBoundaryV_formula
#check @Center.Native.Complex.nativeBoundaryDelta_explicit
#print axioms Center.Native.Complex.nativeBoundaryDelta_explicit
#check @Center.Native.Complex.nativeBoundaryDelta_defect
#print axioms Center.Native.Complex.nativeBoundaryDelta_defect
#check @Center.Native.Complex.nativeBoundaryDelta_continuous
#print axioms Center.Native.Complex.nativeBoundaryDelta_continuous
#check @Center.Native.Complex.nativeBoundaryTranslation
#print axioms Center.Native.Complex.nativeBoundaryTranslation
#check @Center.Native.Complex.nativeBoundaryTranslationLift
#print axioms Center.Native.Complex.nativeBoundaryTranslationLift
#check @Center.Native.Complex.nativeBoundaryTranslation_zero
#print axioms Center.Native.Complex.nativeBoundaryTranslation_zero
#check @Center.Native.Complex.nativeBoundaryComparison_isotopy
#print axioms Center.Native.Complex.nativeBoundaryComparison_isotopy
#check @Center.Native.Complex.nativeBoundaryMk_surjective
#print axioms Center.Native.Complex.nativeBoundaryMk_surjective
#check @Center.Native.Complex.nativeAnnularEmbedding_mk
#print axioms Center.Native.Complex.nativeAnnularEmbedding_mk
#check @Center.Native.Complex.nativeShearTranslation
#print axioms Center.Native.Complex.nativeShearTranslation
#check @Center.Native.Complex.nativeShearTranslation_class
#print axioms Center.Native.Complex.nativeShearTranslation_class

#check @Center.Native.Complex.NativeMarkedCuspReceipt
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt
#check @Center.Native.Complex.nativeMarkedCuspReceipt_exists
#print axioms Center.Native.Complex.nativeMarkedCuspReceipt_exists
#check @Center.Native.Complex.nativeMarkedCuspReceipt
#print axioms Center.Native.Complex.nativeMarkedCuspReceipt
#check @Center.Native.Complex.NativeMarkedCuspReceipt.mk
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.mk
#check @Center.Native.Complex.NativeMarkedCuspReceipt.input
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.input
#check @Center.Native.Complex.NativeMarkedCuspReceipt.annulus
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.annulus
#check @Center.Native.Complex.NativeMarkedCuspReceipt.native_radius
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.native_radius
#check @Center.Native.Complex.NativeMarkedCuspReceipt.common_disc
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.common_disc
#check @Center.Native.Complex.NativeMarkedCuspReceipt.same_plane
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.same_plane
#check @Center.Native.Complex.NativeMarkedCuspReceipt.positive_primitive
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.positive_primitive
#check @Center.Native.Complex.NativeMarkedCuspReceipt.signed_exchange
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.signed_exchange
#check @Center.Native.Complex.NativeMarkedCuspReceipt.remainder
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.remainder
#check @Center.Native.Complex.NativeMarkedCuspReceipt.vanishing_periods
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.vanishing_periods
#check @Center.Native.Complex.NativeMarkedCuspReceipt.affine_parabolic
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.affine_parabolic
#check @Center.Native.Complex.NativeMarkedCuspReceipt.multiplicative_marking
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.multiplicative_marking
#check @Center.Native.Complex.NativeMarkedCuspReceipt.boundary
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.boundary
#check @Center.Native.Complex.NativeMarkedCuspReceipt.uniform_control
#print axioms Center.Native.Complex.NativeMarkedCuspReceipt.uniform_control

#check @Center.Native.Complex.nativeRestrictedUnits
#print axioms Center.Native.Complex.nativeRestrictedUnits
#check @Center.Native.Complex.nativeFilledToricAction
#print axioms Center.Native.Complex.nativeFilledToricAction
#check @Center.Native.Complex.C5CorrectedFilling
#print axioms Center.Native.Complex.C5CorrectedFilling
#check @Center.Native.Complex.NativeFilledNeighborhood
#print axioms Center.Native.Complex.NativeFilledNeighborhood
#check @Center.Native.Complex.nativeFilledNeighborhoodTopology
#print axioms Center.Native.Complex.nativeFilledNeighborhoodTopology
#check @Center.Native.Complex.C5RelativeFilledComparison
#print axioms Center.Native.Complex.C5RelativeFilledComparison
#check @Center.Native.Complex.C5RelativeFilledComparison.punctured
#print axioms Center.Native.Complex.C5RelativeFilledComparison.punctured
#check @Center.Native.Complex.relativeFilledComparison_zero_framing
#print axioms Center.Native.Complex.relativeFilledComparison_zero_framing
#check @Center.Native.Complex.C5CorrectedFilling.mk
#print axioms Center.Native.Complex.C5CorrectedFilling.mk
#check @Center.Native.Complex.C5CorrectedFilling.radius
#print axioms Center.Native.Complex.C5CorrectedFilling.radius
#check @Center.Native.Complex.C5CorrectedFilling.positive
#print axioms Center.Native.Complex.C5CorrectedFilling.positive
#check @Center.Native.Complex.C5CorrectedFilling.smaller
#print axioms Center.Native.Complex.C5CorrectedFilling.smaller
#check @Center.Native.Complex.C5CorrectedFilling.free
#print axioms Center.Native.Complex.C5CorrectedFilling.free
#check @Center.Native.Complex.C5CorrectedFilling.proper_action
#print axioms Center.Native.Complex.C5CorrectedFilling.proper_action
#check @Center.Native.Complex.C5CorrectedFilling.Space
#print axioms Center.Native.Complex.C5CorrectedFilling.Space
#check @Center.Native.Complex.C5CorrectedFilling.topology
#print axioms Center.Native.Complex.C5CorrectedFilling.topology
#check @Center.Native.Complex.C5CorrectedFilling.hausdorff
#print axioms Center.Native.Complex.C5CorrectedFilling.hausdorff
#check @Center.Native.Complex.C5CorrectedFilling.secondCountable
#print axioms Center.Native.Complex.C5CorrectedFilling.secondCountable
#check @Center.Native.Complex.C5CorrectedFilling.quotient
#print axioms Center.Native.Complex.C5CorrectedFilling.quotient
#check @Center.Native.Complex.C5CorrectedFilling.atlas
#print axioms Center.Native.Complex.C5CorrectedFilling.atlas
#check @Center.Native.Complex.C5CorrectedFilling.quotient_holomorphic
#print axioms Center.Native.Complex.C5CorrectedFilling.quotient_holomorphic
#check @Center.Native.Complex.C5CorrectedFilling.height
#print axioms Center.Native.Complex.C5CorrectedFilling.height
#check @Center.Native.Complex.C5CorrectedFilling.height_formula
#print axioms Center.Native.Complex.C5CorrectedFilling.height_formula
#check @Center.Native.Complex.C5CorrectedFilling.proper_height
#print axioms Center.Native.Complex.C5CorrectedFilling.proper_height
#check @Center.Native.Complex.C5CorrectedFilling.holomorphic_height
#print axioms Center.Native.Complex.C5CorrectedFilling.holomorphic_height
#check @Center.Native.Complex.C5CorrectedFilling.height_charts
#print axioms Center.Native.Complex.C5CorrectedFilling.height_charts
#check @Center.Native.Complex.C5CorrectedFilling.punctured
#print axioms Center.Native.Complex.C5CorrectedFilling.punctured
#check @Center.Native.Complex.C5CorrectedFilling.punctured_over_disc
#print axioms Center.Native.Complex.C5CorrectedFilling.punctured_over_disc
#check @Center.Native.Complex.C5CorrectedFilling.punctured_biholomorphic
#print axioms Center.Native.Complex.C5CorrectedFilling.punctured_biholomorphic
#check @Center.Native.Complex.C5RelativeFilledComparison.mk
#print axioms Center.Native.Complex.C5RelativeFilledComparison.mk
#check @Center.Native.Complex.C5RelativeFilledComparison.filling
#print axioms Center.Native.Complex.C5RelativeFilledComparison.filling
#check @Center.Native.Complex.C5RelativeFilledComparison.radius
#print axioms Center.Native.Complex.C5RelativeFilledComparison.radius
#check @Center.Native.Complex.C5RelativeFilledComparison.outer_lt
#print axioms Center.Native.Complex.C5RelativeFilledComparison.outer_lt
#check @Center.Native.Complex.C5RelativeFilledComparison.radius_le_one
#print axioms Center.Native.Complex.C5RelativeFilledComparison.radius_le_one
#check @Center.Native.Complex.C5RelativeFilledComparison.annulus_in_filling
#print axioms Center.Native.Complex.C5RelativeFilledComparison.annulus_in_filling
#check @Center.Native.Complex.C5RelativeFilledComparison.comparison
#print axioms Center.Native.Complex.C5RelativeFilledComparison.comparison
#check @Center.Native.Complex.C5RelativeFilledComparison.restriction
#print axioms Center.Native.Complex.C5RelativeFilledComparison.restriction
/-! ## `Center.Native.Algebra.MappingTorusTranslations` (B48) -/

#check @Center.Native.Algebra.MappingTorusTranslations.integerLattice
#print axioms Center.Native.Algebra.MappingTorusTranslations.integerLattice
#check @Center.Native.Algebra.MappingTorusTranslations.mem_integerLattice
#print axioms Center.Native.Algebra.MappingTorusTranslations.mem_integerLattice
#check @Center.Native.Algebra.MappingTorusTranslations.realMonodromy
#print axioms Center.Native.Algebra.MappingTorusTranslations.realMonodromy
#check @Center.Native.Algebra.MappingTorusTranslations.realMonodromy_apply
#print axioms Center.Native.Algebra.MappingTorusTranslations.realMonodromy_apply
#check @Center.Native.Algebra.MappingTorusTranslations.integralMonodromy
#print axioms Center.Native.Algebra.MappingTorusTranslations.integralMonodromy
#check @Center.Native.Algebra.MappingTorusTranslations.integralMonodromy_apply
#print axioms Center.Native.Algebra.MappingTorusTranslations.integralMonodromy_apply
#check @Center.Native.Algebra.MappingTorusTranslations.nativeData
#print axioms Center.Native.Algebra.MappingTorusTranslations.nativeData
#check @Center.Native.Algebra.MappingTorusTranslations.nativeDiscrete
#print axioms Center.Native.Algebra.MappingTorusTranslations.nativeDiscrete
#check @Center.Native.Algebra.MappingTorusTranslations.nativeFull
#print axioms Center.Native.Algebra.MappingTorusTranslations.nativeFull
#check @Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates
#print axioms Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates
#check @Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates_apply
#print axioms Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates_apply
#check @Center.Native.Algebra.MappingTorusTranslations.image_coordinates
#print axioms Center.Native.Algebra.MappingTorusTranslations.image_coordinates
#check @Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
#print axioms Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
#check @Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates_mk
#print axioms Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates_mk

/-! ## `Center.Native.Algebra.MappingTorusTranslations` (B49) -/

#check @Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates
#print axioms Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates
#check @Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates_mk
#print axioms Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates_mk
#check @Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph
#print axioms Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph
#check @Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph_mk
#print axioms Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph_mk
#check @Center.Native.Algebra.MappingTorusTranslations.shearSection
#print axioms Center.Native.Algebra.MappingTorusTranslations.shearSection
#check @Center.Native.Algebra.MappingTorusTranslations.shearSection_apply
#print axioms Center.Native.Algebra.MappingTorusTranslations.shearSection_apply
#check @Center.Native.Algebra.MappingTorusTranslations.shear_polynomial
#print axioms Center.Native.Algebra.MappingTorusTranslations.shear_polynomial
#check @Center.Native.Algebra.MappingTorusTranslations.native_shear_agreement
#print axioms Center.Native.Algebra.MappingTorusTranslations.native_shear_agreement
#check @Center.Native.Algebra.MappingTorusTranslations.shear_full_class
#print axioms Center.Native.Algebra.MappingTorusTranslations.shear_full_class

/-! ## `Center.Native.Algebra.MappingTorusTranslations` (B50) -/

#check @Center.Native.Algebra.MappingTorusTranslations.nativeTranslation
#print axioms Center.Native.Algebra.MappingTorusTranslations.nativeTranslation
#check @Center.Native.Algebra.MappingTorusTranslations.native_classification
#print axioms Center.Native.Algebra.MappingTorusTranslations.native_classification
#check @Center.Native.Algebra.MappingTorusTranslations.native_smooth_classification
#print axioms Center.Native.Algebra.MappingTorusTranslations.native_smooth_classification
#check @Center.Native.Algebra.MappingTorusTranslations.nativeTotalChartedSpace
#print axioms Center.Native.Algebra.MappingTorusTranslations.nativeTotalChartedSpace
#check @Center.Native.Algebra.MappingTorusTranslations.nativeChartedSpace
#print axioms Center.Native.Algebra.MappingTorusTranslations.nativeChartedSpace
#check @Center.Native.Algebra.MappingTorusTranslations.native_chart_compatibility
#print axioms Center.Native.Algebra.MappingTorusTranslations.native_chart_compatibility
#check @Center.Native.Algebra.MappingTorusTranslations.nativeTranslation_smooth
#print axioms Center.Native.Algebra.MappingTorusTranslations.nativeTranslation_smooth

/-! ## `Center.Native.Algebra.MappingTorusTranslations` (B51) -/

#check @Center.Native.Algebra.MappingTorusTranslations.native_untwisting_polynomial
#print axioms Center.Native.Algebra.MappingTorusTranslations.native_untwisting_polynomial
#check @Center.Native.Algebra.MappingTorusTranslations.native_affineParam
#print axioms Center.Native.Algebra.MappingTorusTranslations.native_affineParam

/-! ## `Center.Native.Algebra.MappingTorusTranslations` (B52) -/

#check @Center.Native.Algebra.MappingTorusTranslations.forward_attachment
#print axioms Center.Native.Algebra.MappingTorusTranslations.forward_attachment

/-! ## `Center.Native.Algebra.MappingTorusTranslations` (B53) -/

#check @Center.Native.Algebra.MappingTorusTranslations.attachment
#print axioms Center.Native.Algebra.MappingTorusTranslations.attachment
#check @Center.Native.Algebra.MappingTorusTranslations.TranslationGluing
#print axioms Center.Native.Algebra.MappingTorusTranslations.TranslationGluing
#check @Center.Native.Algebra.MappingTorusTranslations.native_gluing_comparison
#print axioms Center.Native.Algebra.MappingTorusTranslations.native_gluing_comparison
#check @Center.Native.Algebra.MappingTorusTranslations.native_smooth_gluing_of_extension
#print axioms Center.Native.Algebra.MappingTorusTranslations.native_smooth_gluing_of_extension

/-! ## Native exterior form: outputs added by the 2026-10-26 amendment (marked lattice extensions, B13) -/

#check @Center.Native.Algebra.native_pfaffian
#print axioms Center.Native.Algebra.native_pfaffian
#check @Center.Native.Algebra.nativeQLambda_eq_bivectorMatrix
#print axioms Center.Native.Algebra.nativeQLambda_eq_bivectorMatrix

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B18) -/

#check @Center.Native.Algebra.SmoothFillingGauge.coinvariants_native_comparison
#print axioms Center.Native.Algebra.SmoothFillingGauge.coinvariants_native_comparison
#check @Center.Native.Algebra.SmoothFillingGauge.integralCoinvariantCoordinates
#print axioms Center.Native.Algebra.SmoothFillingGauge.integralCoinvariantCoordinates
#check @Center.Native.Algebra.SmoothFillingGauge.integralCoinvariantCoordinates_mk
#print axioms Center.Native.Algebra.SmoothFillingGauge.integralCoinvariantCoordinates_mk
#check @Center.Native.Algebra.SmoothFillingGauge.integralCoinvariants
#print axioms Center.Native.Algebra.SmoothFillingGauge.integralCoinvariants
#check @Center.Native.Algebra.SmoothFillingGauge.latticeNilpotent
#print axioms Center.Native.Algebra.SmoothFillingGauge.latticeNilpotent
#check @Center.Native.Algebra.SmoothFillingGauge.lattice_kernel_image
#print axioms Center.Native.Algebra.SmoothFillingGauge.lattice_kernel_image

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B19) -/

#check @Center.Native.Algebra.SmoothFillingGauge.directedEdges
#print axioms Center.Native.Algebra.SmoothFillingGauge.directedEdges
#check @Center.Native.Algebra.SmoothFillingGauge.fan_locally_finite
#print axioms Center.Native.Algebra.SmoothFillingGauge.fan_locally_finite
#check @Center.Native.Algebra.SmoothFillingGauge.nativeTriangle
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeTriangle
#check @Center.Native.Algebra.SmoothFillingGauge.native_geometric_inputs
#print axioms Center.Native.Algebra.SmoothFillingGauge.native_geometric_inputs
#check @Center.Native.Algebra.SmoothFillingGauge.retained_fan
#print axioms Center.Native.Algebra.SmoothFillingGauge.retained_fan

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B24) -/

#check @Center.Native.Algebra.SmoothFillingGauge.deltaVector
#print axioms Center.Native.Algebra.SmoothFillingGauge.deltaVector
#check @Center.Native.Algebra.SmoothFillingGauge.fillingVector
#print axioms Center.Native.Algebra.SmoothFillingGauge.fillingVector
#check @Center.Native.Algebra.SmoothFillingGauge.filling_fixed_charge
#print axioms Center.Native.Algebra.SmoothFillingGauge.filling_fixed_charge
#check @Center.Native.Algebra.SmoothFillingGauge.integral_filling_lift_change
#print axioms Center.Native.Algebra.SmoothFillingGauge.integral_filling_lift_change
#check @Center.Native.Algebra.SmoothFillingGauge.invariant_filling_vectors
#print axioms Center.Native.Algebra.SmoothFillingGauge.invariant_filling_vectors
#check @Center.Native.Algebra.SmoothFillingGauge.residueData
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueData

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B25) -/

#check @Center.Native.Algebra.SmoothFillingGauge.residueChartedSpace
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueChartedSpace
#check @Center.Native.Algebra.SmoothFillingGauge.residueHypotheses
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueHypotheses
#check @Center.Native.Algebra.SmoothFillingGauge.residue_deck_smooth
#print axioms Center.Native.Algebra.SmoothFillingGauge.residue_deck_smooth
#check @Center.Native.Algebra.SmoothFillingGauge.residue_manifold
#print axioms Center.Native.Algebra.SmoothFillingGauge.residue_manifold

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B27) -/

#check @Center.Native.Algebra.SmoothFillingGauge.latticeForm
#print axioms Center.Native.Algebra.SmoothFillingGauge.latticeForm
#check @Center.Native.Algebra.SmoothFillingGauge.native_shear
#print axioms Center.Native.Algebra.SmoothFillingGauge.native_shear
#check @Center.Native.Algebra.SmoothFillingGauge.native_shear_marks
#print axioms Center.Native.Algebra.SmoothFillingGauge.native_shear_marks
#check @Center.Native.Algebra.SmoothFillingGauge.residue_normalizers
#print axioms Center.Native.Algebra.SmoothFillingGauge.residue_normalizers
#check @Center.Native.Algebra.SmoothFillingGauge.residue_stabilizer
#print axioms Center.Native.Algebra.SmoothFillingGauge.residue_stabilizer
#check @Center.Native.Algebra.SmoothFillingGauge.shearMatrix
#print axioms Center.Native.Algebra.SmoothFillingGauge.shearMatrix
#check @Center.Native.Algebra.SmoothFillingGauge.shear_fillings
#print axioms Center.Native.Algebra.SmoothFillingGauge.shear_fillings

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B48) -/

#check @Center.Native.Algebra.SmoothFillingGauge.normalizedFrame
#print axioms Center.Native.Algebra.SmoothFillingGauge.normalizedFrame
#check @Center.Native.Algebra.SmoothFillingGauge.normalizing_period_lifts
#print axioms Center.Native.Algebra.SmoothFillingGauge.normalizing_period_lifts
#check @Center.Native.Algebra.SmoothFillingGauge.period_lift_admissibility
#print axioms Center.Native.Algebra.SmoothFillingGauge.period_lift_admissibility
#check @Center.Native.Algebra.SmoothFillingGauge.period_lift_covariance
#print axioms Center.Native.Algebra.SmoothFillingGauge.period_lift_covariance

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B40) -/

#check @Center.Native.Algebra.SmoothFillingGauge.framing_sign
#print axioms Center.Native.Algebra.SmoothFillingGauge.framing_sign

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B02) -/

#check @Center.Native.Algebra.SmoothFillingGauge.affine_untwisting_zero
#print axioms Center.Native.Algebra.SmoothFillingGauge.affine_untwisting_zero
#check @Center.Native.Algebra.SmoothFillingGauge.whole_punctured_shear_nonextension
#print axioms Center.Native.Algebra.SmoothFillingGauge.whole_punctured_shear_nonextension

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B29) -/

#check @Center.Native.Algebra.SmoothFillingGauge.ResidueBoundary
#print axioms Center.Native.Algebra.SmoothFillingGauge.ResidueBoundary
#check @Center.Native.Algebra.SmoothFillingGauge.cuspPolynomial
#print axioms Center.Native.Algebra.SmoothFillingGauge.cuspPolynomial
#check @Center.Native.Algebra.SmoothFillingGauge.radiusChartedSpace
#print axioms Center.Native.Algebra.SmoothFillingGauge.radiusChartedSpace
#check @Center.Native.Algebra.SmoothFillingGauge.residueBoundaryChartedSpace
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueBoundaryChartedSpace
#check @Center.Native.Algebra.SmoothFillingGauge.residueCollar
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueCollar
#check @Center.Native.Algebra.SmoothFillingGauge.residueCollarLift
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueCollarLift
#check @Center.Native.Algebra.SmoothFillingGauge.residueCollar_point
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueCollar_point
#check @Center.Native.Algebra.SmoothFillingGauge.residueCuspShift
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueCuspShift
#check @Center.Native.Algebra.SmoothFillingGauge.residue_collar_geometry
#print axioms Center.Native.Algebra.SmoothFillingGauge.residue_collar_geometry
#check @Center.Native.Algebra.SmoothFillingGauge.residue_collar_height
#print axioms Center.Native.Algebra.SmoothFillingGauge.residue_collar_height
#check @Center.Native.Algebra.SmoothFillingGauge.residue_cusp_shift_formula
#print axioms Center.Native.Algebra.SmoothFillingGauge.residue_cusp_shift_formula
#check @Center.Native.Algebra.SmoothFillingGauge.residue_cusp_shift_shear
#print axioms Center.Native.Algebra.SmoothFillingGauge.residue_cusp_shift_shear
#check @Center.Native.Algebra.SmoothFillingGauge.residue_lift_word
#print axioms Center.Native.Algebra.SmoothFillingGauge.residue_lift_word

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B30) -/

#check @Center.Native.Algebra.SmoothFillingGauge.normalizeOpen
#print axioms Center.Native.Algebra.SmoothFillingGauge.normalizeOpen
#check @Center.Native.Algebra.SmoothFillingGauge.normalizeOpen_point
#print axioms Center.Native.Algebra.SmoothFillingGauge.normalizeOpen_point
#check @Center.Native.Algebra.SmoothFillingGauge.openShear
#print axioms Center.Native.Algebra.SmoothFillingGauge.openShear
#check @Center.Native.Algebra.SmoothFillingGauge.openShear_point
#print axioms Center.Native.Algebra.SmoothFillingGauge.openShear_point
#check @Center.Native.Algebra.SmoothFillingGauge.open_comparisons_base
#print axioms Center.Native.Algebra.SmoothFillingGauge.open_comparisons_base
#check @Center.Native.Algebra.SmoothFillingGauge.residueEnd
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueEnd
#check @Center.Native.Algebra.SmoothFillingGauge.residueEnd_point
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueEnd_point
#check @Center.Native.Algebra.SmoothFillingGauge.residue_end_geometry
#print axioms Center.Native.Algebra.SmoothFillingGauge.residue_end_geometry

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B33) -/

#check @Center.Native.Algebra.SmoothFillingGauge.boundaryLiftChange
#print axioms Center.Native.Algebra.SmoothFillingGauge.boundaryLiftChange
#check @Center.Native.Algebra.SmoothFillingGauge.boundaryLiftChange_point
#print axioms Center.Native.Algebra.SmoothFillingGauge.boundaryLiftChange_point
#check @Center.Native.Algebra.SmoothFillingGauge.delta_class_zero
#print axioms Center.Native.Algebra.SmoothFillingGauge.delta_class_zero
#check @Center.Native.Algebra.SmoothFillingGauge.finiteLiftChange
#print axioms Center.Native.Algebra.SmoothFillingGauge.finiteLiftChange
#check @Center.Native.Algebra.SmoothFillingGauge.finiteLiftChange_point
#print axioms Center.Native.Algebra.SmoothFillingGauge.finiteLiftChange_point
#check @Center.Native.Algebra.SmoothFillingGauge.finite_lift_collar
#print axioms Center.Native.Algebra.SmoothFillingGauge.finite_lift_collar
#check @Center.Native.Algebra.SmoothFillingGauge.finite_lift_exact_annulus
#print axioms Center.Native.Algebra.SmoothFillingGauge.finite_lift_exact_annulus

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B37) -/

#check @Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift
#print axioms Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift
#check @Center.Native.Algebra.SmoothFillingGauge.boundaryClass
#print axioms Center.Native.Algebra.SmoothFillingGauge.boundaryClass
#check @Center.Native.Algebra.SmoothFillingGauge.boundaryClass_lift_independent
#print axioms Center.Native.Algebra.SmoothFillingGauge.boundaryClass_lift_independent
#check @Center.Native.Algebra.SmoothFillingGauge.boundary_generator
#print axioms Center.Native.Algebra.SmoothFillingGauge.boundary_generator
#check @Center.Native.Algebra.SmoothFillingGauge.globalTranslation
#print axioms Center.Native.Algebra.SmoothFillingGauge.globalTranslation
#check @Center.Native.Algebra.SmoothFillingGauge.globalTranslation_point
#print axioms Center.Native.Algebra.SmoothFillingGauge.globalTranslation_point
#check @Center.Native.Algebra.SmoothFillingGauge.global_boundary_image
#print axioms Center.Native.Algebra.SmoothFillingGauge.global_boundary_image
#check @Center.Native.Algebra.SmoothFillingGauge.global_translation_finite_lifts
#print axioms Center.Native.Algebra.SmoothFillingGauge.global_translation_finite_lifts
#check @Center.Native.Algebra.SmoothFillingGauge.lift_smooth_torus_translation
#print axioms Center.Native.Algebra.SmoothFillingGauge.lift_smooth_torus_translation
#check @Center.Native.Algebra.SmoothFillingGauge.liftedTranslation
#print axioms Center.Native.Algebra.SmoothFillingGauge.liftedTranslation
#check @Center.Native.Algebra.SmoothFillingGauge.liftedTranslation_apply
#print axioms Center.Native.Algebra.SmoothFillingGauge.liftedTranslation_apply
#check @Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.cocycle
#print axioms Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.cocycle
#check @Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.cocycle_mul
#print axioms Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.cocycle_mul
#check @Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.equivariant
#print axioms Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.equivariant
#check @Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.lift
#print axioms Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.lift
#check @Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.mk
#print axioms Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.mk
#check @Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.smooth
#print axioms Center.Native.Algebra.SmoothFillingGauge.SmoothTranslationLift.smooth

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B39) -/

#check @Center.Native.Algebra.SmoothFillingGauge.second_coordinate_exact_annulus
#print axioms Center.Native.Algebra.SmoothFillingGauge.second_coordinate_exact_annulus


/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B44) -/

#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.Overlap
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.Overlap
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.Space
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.Space
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.capPart
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.capPart
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.capSet
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.capSet
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.capSet_open
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.capSet_open
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.charts
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.charts
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.collar_mem
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.collar_mem
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.continuous_projection
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.continuous_projection
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.left
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.left
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.left_openEmbedding
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.left_openEmbedding
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.manifold
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.manifold
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.openPart
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.openPart
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.openSet
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.openSet
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.openSet_open
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.openSet_open
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.projection
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.projection
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.projection_match
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.projection_match
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.restrict
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.restrict
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.restrictionDiffeomorph
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.restrictionDiffeomorph
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.restriction_projection
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.restriction_projection
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.right
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.right
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.right_openEmbedding
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.right_openEmbedding
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.sigma
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.sigma
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.sigma_coordinates
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.sigma_coordinates
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.translatedEnd
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.translatedEnd
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.translatedEnd_mem
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.translatedEnd_mem
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.translatedEnd_point
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.translatedEnd_point
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.a
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.a
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.a_lo
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.a_lo
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.a_pos
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.a_pos
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.b
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.b
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.b_one
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.b_one
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.equivariant
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.equivariant
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.hi
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.hi
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.hi_b
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.hi_b
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.lambda
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.lambda
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.lift
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.lift
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.lo
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.lo
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.lo_hi
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.lo_hi
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.mk
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.mk
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.r₁
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.r₁
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.r₂
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.r₂
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.smooth
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.smooth
/-! ## `Center.Native.Algebra.NoetherComplement.BaseData` (Noether complement B29) -/

#check @Center.Native.Algebra.NoetherComplement.base_geometry
#print axioms Center.Native.Algebra.NoetherComplement.base_geometry
#check @Center.Native.Algebra.NoetherComplement.finite_input
#print axioms Center.Native.Algebra.NoetherComplement.finite_input

/-! ## `Center.Native.Algebra.NoetherComplement.InnerEnd` (Noether complement B30) -/

#check @Center.Native.Algebra.NoetherComplement.native_inner_end
#print axioms Center.Native.Algebra.NoetherComplement.native_inner_end

/-! ## `Center.Native.Algebra.NoetherComplement.Character` (Noether complement B31) -/

#check @Center.Native.Algebra.NoetherComplement.signed_character_unique
#print axioms Center.Native.Algebra.NoetherComplement.signed_character_unique
#check @Center.Native.Algebra.NoetherComplement.kernelBasis
#print axioms Center.Native.Algebra.NoetherComplement.kernelBasis
#check @Center.Native.Algebra.NoetherComplement.kernelBasis_values
#print axioms Center.Native.Algebra.NoetherComplement.kernelBasis_values
#check @Center.Native.Algebra.NoetherComplement.kernel_primitive
#print axioms Center.Native.Algebra.NoetherComplement.kernel_primitive

/-! ## `Center.Native.Algebra.NoetherComplement.Coordinates` (Noether complement B32) -/

#check @Center.Native.Algebra.NoetherComplement.presentation
#print axioms Center.Native.Algebra.NoetherComplement.presentation
#check @Center.Native.Algebra.NoetherComplement.marked_coordinates
#print axioms Center.Native.Algebra.NoetherComplement.marked_coordinates
#check @Center.Native.Algebra.NoetherComplement.finite_norms
#print axioms Center.Native.Algebra.NoetherComplement.finite_norms
#check @Center.Native.Algebra.NoetherComplement.cusp_framing_coordinates
#print axioms Center.Native.Algebra.NoetherComplement.cusp_framing_coordinates

/-! ## `Center.Native.Algebra.NoetherComplement.Nonsplitting` (Noether complement B34) -/

#check @Center.Native.Algebra.NoetherComplement.canonical_view
#print axioms Center.Native.Algebra.NoetherComplement.canonical_view
#check @Center.Native.Algebra.NoetherComplement.fixed_lattices
#print axioms Center.Native.Algebra.NoetherComplement.fixed_lattices
#check @Center.Native.Algebra.NoetherComplement.cocycle_infinite_order
#print axioms Center.Native.Algebra.NoetherComplement.cocycle_infinite_order
#check @Center.Native.Algebra.NoetherComplement.finite_factor_splittings
#print axioms Center.Native.Algebra.NoetherComplement.finite_factor_splittings

/-! ## `Center.Native.Algebra.NoetherComplement.Forms` (Noether complement B35) -/

#check @Center.Native.Algebra.NoetherComplement.signed_exterior
#print axioms Center.Native.Algebra.NoetherComplement.signed_exterior

/-! ## `Center.Native.Algebra.NoetherComplement.FormDivisors` (Noether complement B36) -/

#check @Center.Native.Algebra.NoetherComplement.form_arithmetic
#print axioms Center.Native.Algebra.NoetherComplement.form_arithmetic

/-! ## `Center.Native.Algebra.NoetherComplement.OpenComparison` (Noether complement B37) -/

#check @Center.Native.Algebra.NoetherComplement.SplitOpen
#print axioms Center.Native.Algebra.NoetherComplement.SplitOpen
#check @Center.Native.Algebra.NoetherComplement.SplitTorus
#print axioms Center.Native.Algebra.NoetherComplement.SplitTorus
#check @Center.Native.Algebra.NoetherComplement.splitTorusEquiv
#print axioms Center.Native.Algebra.NoetherComplement.splitTorusEquiv
#check @Center.Native.Algebra.NoetherComplement.splitTorusEquiv_mk
#print axioms Center.Native.Algebra.NoetherComplement.splitTorusEquiv_mk
#check @Center.Native.Algebra.NoetherComplement.split_open_over_base
#print axioms Center.Native.Algebra.NoetherComplement.split_open_over_base

/-! ## `Center.Native.Algebra.NoetherComplement.FiniteCharts` (Noether complement B38) -/

#check @Center.Native.Algebra.NoetherComplement.splitFiniteChart
#print axioms Center.Native.Algebra.NoetherComplement.splitFiniteChart
#check @Center.Native.Algebra.NoetherComplement.splitFiniteChart_mk
#print axioms Center.Native.Algebra.NoetherComplement.splitFiniteChart_mk
#check @Center.Native.Algebra.NoetherComplement.splitFiniteChart_embedding
#print axioms Center.Native.Algebra.NoetherComplement.splitFiniteChart_embedding
#check @Center.Native.Algebra.NoetherComplement.finite_lift_marks
#print axioms Center.Native.Algebra.NoetherComplement.finite_lift_marks

/-! ## `Center.Native.Algebra.NoetherComplement.Deck` (Noether complement B39) -/

#check @Center.Native.Algebra.NoetherComplement.actual_deck_torsion_free
#print axioms Center.Native.Algebra.NoetherComplement.actual_deck_torsion_free
#check @Center.Native.Algebra.NoetherComplement.actual_deck_nonsplit
#print axioms Center.Native.Algebra.NoetherComplement.actual_deck_nonsplit
#check @Center.Native.Algebra.NoetherComplement.character_values
#print axioms Center.Native.Algebra.NoetherComplement.character_values

/-! ## `Center.Native.Algebra.NoetherComplement.KernelTorus` (Noether complement B40) -/

#check @Center.Native.Algebra.NoetherComplement.circleCharge
#print axioms Center.Native.Algebra.NoetherComplement.circleCharge
#check @Center.Native.Algebra.NoetherComplement.circleCharge_apply
#print axioms Center.Native.Algebra.NoetherComplement.circleCharge_apply
#check @Center.Native.Algebra.NoetherComplement.kernelTorusEquiv
#print axioms Center.Native.Algebra.NoetherComplement.kernelTorusEquiv
#check @Center.Native.Algebra.NoetherComplement.kernelTorusEquiv_mk
#print axioms Center.Native.Algebra.NoetherComplement.kernelTorusEquiv_mk
#check @Center.Native.Algebra.NoetherComplement.circleQuotient
#print axioms Center.Native.Algebra.NoetherComplement.circleQuotient
#check @Center.Native.Algebra.NoetherComplement.circleQuotient_mk
#print axioms Center.Native.Algebra.NoetherComplement.circleQuotient_mk
#check @Center.Native.Algebra.NoetherComplement.circle_affine_values
#print axioms Center.Native.Algebra.NoetherComplement.circle_affine_values

/-! ## `Center.Native.Algebra.NoetherComplement.Cusp` (Noether complement B42) -/

#check @Center.Native.Algebra.NoetherComplement.cuspPolynomial
#print axioms Center.Native.Algebra.NoetherComplement.cuspPolynomial
#check @Center.Native.Algebra.NoetherComplement.cusp_shift_values
#print axioms Center.Native.Algebra.NoetherComplement.cusp_shift_values
#check @Center.Native.Algebra.NoetherComplement.cusp_polynomial_covariance
#print axioms Center.Native.Algebra.NoetherComplement.cusp_polynomial_covariance
#check @Center.Native.Algebra.NoetherComplement.negative_native_isotopy
#print axioms Center.Native.Algebra.NoetherComplement.negative_native_isotopy
#check @Center.Native.Algebra.NoetherComplement.no_constant_untwisting
#print axioms Center.Native.Algebra.NoetherComplement.no_constant_untwisting

/-! ## `Center.Native.Algebra.NoetherComplement.Gauge` (Noether complement B45) -/

#check @Center.Native.Algebra.NoetherComplement.globalRealAction
#print axioms Center.Native.Algebra.NoetherComplement.globalRealAction
#check @Center.Native.Algebra.NoetherComplement.globalIntegralAction
#print axioms Center.Native.Algebra.NoetherComplement.globalIntegralAction
#check @Center.Native.Algebra.NoetherComplement.global_action_values
#print axioms Center.Native.Algebra.NoetherComplement.global_action_values
#check @Center.Native.Algebra.NoetherComplement.globalData
#print axioms Center.Native.Algebra.NoetherComplement.globalData
#check @Center.Native.Algebra.NoetherComplement.GlobalTranslations
#print axioms Center.Native.Algebra.NoetherComplement.GlobalTranslations
#check @Center.Native.Algebra.NoetherComplement.cuspRestriction
#print axioms Center.Native.Algebra.NoetherComplement.cuspRestriction
#check @Center.Native.Algebra.NoetherComplement.cuspRestriction_apply
#print axioms Center.Native.Algebra.NoetherComplement.cuspRestriction_apply
#check @Center.Native.Algebra.NoetherComplement.boundaryClass
#print axioms Center.Native.Algebra.NoetherComplement.boundaryClass
#check @Center.Native.Algebra.NoetherComplement.boundaryClass_containment
#print axioms Center.Native.Algebra.NoetherComplement.boundaryClass_containment

/-! ## `Center.Native.Algebra.NoetherComplement.GaugeGenerator` (Noether complement B46) -/

#check @Center.Native.Algebra.NoetherComplement.gaugeCocycle
#print axioms Center.Native.Algebra.NoetherComplement.gaugeCocycle
#check @Center.Native.Algebra.NoetherComplement.gaugeCocycle_values
#print axioms Center.Native.Algebra.NoetherComplement.gaugeCocycle_values
#check @Center.Native.Algebra.NoetherComplement.gaugeSection
#print axioms Center.Native.Algebra.NoetherComplement.gaugeSection
#check @Center.Native.Algebra.NoetherComplement.gaugeSection_equivariant
#print axioms Center.Native.Algebra.NoetherComplement.gaugeSection_equivariant
#check @Center.Native.Algebra.NoetherComplement.gaugeSection_charge
#print axioms Center.Native.Algebra.NoetherComplement.gaugeSection_charge
#check @Center.Native.Algebra.NoetherComplement.gaugeTranslation
#print axioms Center.Native.Algebra.NoetherComplement.gaugeTranslation
#check @Center.Native.Algebra.NoetherComplement.gaugeTranslation_values
#print axioms Center.Native.Algebra.NoetherComplement.gaugeTranslation_values

/-! ## `Center.Native.Algebra.NoetherComplement.GaugeImage` (Noether complement B47) -/

#check @Center.Native.Algebra.NoetherComplement.boundaryClass_range
#print axioms Center.Native.Algebra.NoetherComplement.boundaryClass_range
#check @Center.Native.Algebra.NoetherComplement.gaugeProductHomeomorph
#print axioms Center.Native.Algebra.NoetherComplement.gaugeProductHomeomorph
#check @Center.Native.Algebra.NoetherComplement.gaugeProductHomeomorph_values
#print axioms Center.Native.Algebra.NoetherComplement.gaugeProductHomeomorph_values
#check @Center.Native.Algebra.NoetherComplement.gauge_conjugacy
#print axioms Center.Native.Algebra.NoetherComplement.gauge_conjugacy
#check @Center.Native.Algebra.NoetherComplement.gaugeOpenHomeomorph
#print axioms Center.Native.Algebra.NoetherComplement.gaugeOpenHomeomorph
#check @Center.Native.Algebra.NoetherComplement.gaugeOpenHomeomorph_mk
#print axioms Center.Native.Algebra.NoetherComplement.gaugeOpenHomeomorph_mk
#check @Center.Native.Algebra.NoetherComplement.gaugeOpenHomeomorph_base
#print axioms Center.Native.Algebra.NoetherComplement.gaugeOpenHomeomorph_base
#check @Center.Native.Algebra.NoetherComplement.gaugeGluingHomeomorph
#print axioms Center.Native.Algebra.NoetherComplement.gaugeGluingHomeomorph
#check @Center.Native.Algebra.NoetherComplement.gaugeGluingHomeomorph_values
#print axioms Center.Native.Algebra.NoetherComplement.gaugeGluingHomeomorph_values

/-! ## `Center.Native.Algebra.NoetherComplement.Residues` (Noether complement B48) -/

#check @Center.Native.Algebra.NoetherComplement.residueShear
#print axioms Center.Native.Algebra.NoetherComplement.residueShear
#check @Center.Native.Algebra.NoetherComplement.residueShear_apply
#print axioms Center.Native.Algebra.NoetherComplement.residueShear_apply
#check @Center.Native.Algebra.NoetherComplement.admissible_vectors
#print axioms Center.Native.Algebra.NoetherComplement.admissible_vectors
#check @Center.Native.Algebra.NoetherComplement.residueShear_preserves
#print axioms Center.Native.Algebra.NoetherComplement.residueShear_preserves
#check @Center.Native.Algebra.NoetherComplement.residue_orbit
#print axioms Center.Native.Algebra.NoetherComplement.residue_orbit

/-! ## `Center.Native.Algebra.NoetherComplement.Collar` (Noether complement B49) -/

#check @Center.Native.Algebra.NoetherComplement.collar_formula
#print axioms Center.Native.Algebra.NoetherComplement.collar_formula
#check @Center.Native.Algebra.NoetherComplement.collar_deck_label
#print axioms Center.Native.Algebra.NoetherComplement.collar_deck_label
#check @Center.Native.Algebra.NoetherComplement.retained_fan_rays
#print axioms Center.Native.Algebra.NoetherComplement.retained_fan_rays

/-! ## `Center.Native.Algebra.NoetherComplement.PuncturedCap` (Noether complement B50) -/

#check @Center.Native.Algebra.NoetherComplement.nativeRadialCap
#print axioms Center.Native.Algebra.NoetherComplement.nativeRadialCap
#check @Center.Native.Algebra.NoetherComplement.nativeRadialCap_values
#print axioms Center.Native.Algebra.NoetherComplement.nativeRadialCap_values
#check @Center.Native.Algebra.NoetherComplement.puncturedCapHomeomorph
#print axioms Center.Native.Algebra.NoetherComplement.puncturedCapHomeomorph
#check @Center.Native.Algebra.NoetherComplement.puncturedCapHomeomorph_apply
#print axioms Center.Native.Algebra.NoetherComplement.puncturedCapHomeomorph_apply

/-! ## `Center.Native.Algebra.NoetherComplement.OverlapComparison` (Noether complement B52) -/

#check @Center.Native.Algebra.NoetherComplement.splitOverlapSetoid
#print axioms Center.Native.Algebra.NoetherComplement.splitOverlapSetoid
#check @Center.Native.Algebra.NoetherComplement.SplitMappingTorus
#print axioms Center.Native.Algebra.NoetherComplement.SplitMappingTorus
#check @Center.Native.Algebra.NoetherComplement.overlapComparison
#print axioms Center.Native.Algebra.NoetherComplement.overlapComparison
#check @Center.Native.Algebra.NoetherComplement.overlapComparison_mk
#print axioms Center.Native.Algebra.NoetherComplement.overlapComparison_mk
#check @Center.Native.Algebra.NoetherComplement.splitEnd
#print axioms Center.Native.Algebra.NoetherComplement.splitEnd
#check @Center.Native.Algebra.NoetherComplement.open_square
#print axioms Center.Native.Algebra.NoetherComplement.open_square

/-! ## `Center.Native.Algebra.NoetherComplement.CapComparison` (Noether complement B53) -/

#check @Center.Native.Algebra.NoetherComplement.splitCollar
#print axioms Center.Native.Algebra.NoetherComplement.splitCollar
#check @Center.Native.Algebra.NoetherComplement.splitShear
#print axioms Center.Native.Algebra.NoetherComplement.splitShear
#check @Center.Native.Algebra.NoetherComplement.cap_square
#print axioms Center.Native.Algebra.NoetherComplement.cap_square
#check @Center.Native.Algebra.NoetherComplement.splitShear_conjugacy
#print axioms Center.Native.Algebra.NoetherComplement.splitShear_conjugacy

/-! ## `Center.Native.Algebra.NoetherComplement.Reconstruction` (Noether complement B54) -/

#check @Center.Native.Algebra.NoetherComplement.Reconstructed
#print axioms Center.Native.Algebra.NoetherComplement.Reconstructed
#check @Center.Native.Algebra.NoetherComplement.reconstructedProjection
#print axioms Center.Native.Algebra.NoetherComplement.reconstructedProjection
#check @Center.Native.Algebra.NoetherComplement.reconstructionHomeomorph
#print axioms Center.Native.Algebra.NoetherComplement.reconstructionHomeomorph
#check @Center.Native.Algebra.NoetherComplement.reconstruction_values
#print axioms Center.Native.Algebra.NoetherComplement.reconstruction_values
#check @Center.Native.Algebra.NoetherComplement.reconstruction_unique
#print axioms Center.Native.Algebra.NoetherComplement.reconstruction_unique

/-! ## `Center.Native.Algebra.NoetherComplement.SmoothComparison` (Noether complement B55) -/

#check @Center.Native.Algebra.NoetherComplement.splitOpenCharts
#print axioms Center.Native.Algebra.NoetherComplement.splitOpenCharts
#check @Center.Native.Algebra.NoetherComplement.splitEmbeddings
#print axioms Center.Native.Algebra.NoetherComplement.splitEmbeddings
#check @Center.Native.Algebra.NoetherComplement.reconstructedZeroCharts
#print axioms Center.Native.Algebra.NoetherComplement.reconstructedZeroCharts
#check @Center.Native.Algebra.NoetherComplement.reconstructed_zero_smooth
#print axioms Center.Native.Algebra.NoetherComplement.reconstructed_zero_smooth

/-! ## `Center.Native.Algebra.NoetherComplement.Coherence` (Noether complement B56) -/

#check @Center.Native.Algebra.NoetherComplement.splittingComparison
#print axioms Center.Native.Algebra.NoetherComplement.splittingComparison
#check @Center.Native.Algebra.NoetherComplement.splittingComparison_comp
#print axioms Center.Native.Algebra.NoetherComplement.splittingComparison_comp
#check @Center.Native.Algebra.NoetherComplement.splittingComparison_identity
#print axioms Center.Native.Algebra.NoetherComplement.splittingComparison_identity
#check @Center.Native.Algebra.NoetherComplement.extraction_inverse
#print axioms Center.Native.Algebra.NoetherComplement.extraction_inverse

/-! ## `Center.Native.Algebra.NoetherComplement.EqualWinding` (Noether complement B57) -/

#check @Center.Native.Algebra.NoetherComplement.nativeFamilyTranslation
#print axioms Center.Native.Algebra.NoetherComplement.nativeFamilyTranslation
#check @Center.Native.Algebra.NoetherComplement.native_equal_winding
#print axioms Center.Native.Algebra.NoetherComplement.native_equal_winding
#check @Center.Native.Algebra.NoetherComplement.native_equal_winding_piece_equations
#print axioms Center.Native.Algebra.NoetherComplement.native_equal_winding_piece_equations

/-! ## `Center.Native.Algebra.NoetherComplement.MeridianDisc` (Noether complement B58) -/

#check @Center.Native.Algebra.NoetherComplement.transverseDisc
#print axioms Center.Native.Algebra.NoetherComplement.transverseDisc
#check @Center.Native.Algebra.NoetherComplement.transverseDisc_chart
#print axioms Center.Native.Algebra.NoetherComplement.transverseDisc_chart
#check @Center.Native.Algebra.NoetherComplement.transverseDisc_continuous
#print axioms Center.Native.Algebra.NoetherComplement.transverseDisc_continuous
#check @Center.Native.Algebra.NoetherComplement.transverseDisc_height
#print axioms Center.Native.Algebra.NoetherComplement.transverseDisc_height
#check @Center.Native.Algebra.NoetherComplement.transverseDisc_boundary
#print axioms Center.Native.Algebra.NoetherComplement.transverseDisc_boundary

/-! ## `Center.Native.Algebra.NoetherComplement.Meridian` (Noether complement B59) -/

#check @Center.Native.Algebra.NoetherComplement.meridianLift
#print axioms Center.Native.Algebra.NoetherComplement.meridianLift
#check @Center.Native.Algebra.NoetherComplement.meridian_endpoint
#print axioms Center.Native.Algebra.NoetherComplement.meridian_endpoint
#check @Center.Native.Algebra.NoetherComplement.meridian_disc_boundary
#print axioms Center.Native.Algebra.NoetherComplement.meridian_disc_boundary
#check @Center.Native.Algebra.NoetherComplement.meridian_disc_fills
#print axioms Center.Native.Algebra.NoetherComplement.meridian_disc_fills

/-! ## `Center.Native.Algebra.NoetherComplement.SignedCharge` (Noether complement B60) -/

#check @Center.Native.Algebra.NoetherComplement.geometric_charge
#print axioms Center.Native.Algebra.NoetherComplement.geometric_charge
#check @Center.Native.Algebra.NoetherComplement.signed_unit_framing
#print axioms Center.Native.Algebra.NoetherComplement.signed_unit_framing

/-! ## `Center.Native.Algebra.ProjectorExchangeCore`, `Center.Native.Algebra.NoetherComplement.CoreFlag`, `Center.Native.Algebra.NoetherComplement.CorePairing`, `Center.Native.Algebra.NoetherComplement.CoreInverse`, `Center.Native.Algebra.NoetherComplement.Nilpotents` (Noether complement B61_CORE) -/

#check @Center.Native.Algebra.NoetherComplement.primitive_flag
#print axioms Center.Native.Algebra.NoetherComplement.primitive_flag
#check @Center.Native.Algebra.NoetherComplement.annihilator_flag
#print axioms Center.Native.Algebra.NoetherComplement.annihilator_flag
#check @Center.Native.ProjectorExchangeCore.V0
#print axioms Center.Native.ProjectorExchangeCore.V0
#check @Center.Native.ProjectorExchangeCore.gammaLine
#print axioms Center.Native.ProjectorExchangeCore.gammaLine
#check @Center.Native.ProjectorExchangeCore.gammaInV0
#print axioms Center.Native.ProjectorExchangeCore.gammaInV0
#check @Center.Native.ProjectorExchangeCore.U_V
#print axioms Center.Native.ProjectorExchangeCore.U_V
#check @Center.Native.ProjectorExchangeCore.qV
#print axioms Center.Native.ProjectorExchangeCore.qV
#check @Center.Native.ProjectorExchangeCore.uV
#print axioms Center.Native.ProjectorExchangeCore.uV
#check @Center.Native.ProjectorExchangeCore.wV
#print axioms Center.Native.ProjectorExchangeCore.wV
#check @Center.Native.ProjectorExchangeCore.V0_span
#print axioms Center.Native.ProjectorExchangeCore.V0_span
#check @Center.Native.ProjectorExchangeCore.gammaLine_le_V0
#print axioms Center.Native.ProjectorExchangeCore.gammaLine_le_V0
#check @Center.Native.ProjectorExchangeCore.V0_invariant
#print axioms Center.Native.ProjectorExchangeCore.V0_invariant
#check @Center.Native.ProjectorExchangeCore.gammaLine_invariant
#print axioms Center.Native.ProjectorExchangeCore.gammaLine_invariant
#check @Center.Native.ProjectorExchangeCore.basisV
#print axioms Center.Native.ProjectorExchangeCore.basisV
#check @Center.Native.ProjectorExchangeCore.basisV_apply
#print axioms Center.Native.ProjectorExchangeCore.basisV_apply
#check @Center.Native.ProjectorExchangeCore.basisV_coordinates
#print axioms Center.Native.ProjectorExchangeCore.basisV_coordinates
#check @Center.Native.ProjectorExchangeCore.freeUV
#print axioms Center.Native.ProjectorExchangeCore.freeUV
#check @Center.Native.ProjectorExchangeCore.finiteUV
#print axioms Center.Native.ProjectorExchangeCore.finiteUV
#check @Center.Native.ProjectorExchangeCore.finrank_UV
#print axioms Center.Native.ProjectorExchangeCore.finrank_UV
#check @Center.Native.ProjectorExchangeCore.actionV
#print axioms Center.Native.ProjectorExchangeCore.actionV
#check @Center.Native.ProjectorExchangeCore.actionV_quotient
#print axioms Center.Native.ProjectorExchangeCore.actionV_quotient
#check @Center.Native.ProjectorExchangeCore.K
#print axioms Center.Native.ProjectorExchangeCore.K
#check @Center.Native.ProjectorExchangeCore.deltaLine
#print axioms Center.Native.ProjectorExchangeCore.deltaLine
#check @Center.Native.ProjectorExchangeCore.deltaInK
#print axioms Center.Native.ProjectorExchangeCore.deltaInK
#check @Center.Native.ProjectorExchangeCore.U_Lambda
#print axioms Center.Native.ProjectorExchangeCore.U_Lambda
#check @Center.Native.ProjectorExchangeCore.qLambda
#print axioms Center.Native.ProjectorExchangeCore.qLambda
#check @Center.Native.ProjectorExchangeCore.euK
#print axioms Center.Native.ProjectorExchangeCore.euK
#check @Center.Native.ProjectorExchangeCore.ewK
#print axioms Center.Native.ProjectorExchangeCore.ewK
#check @Center.Native.ProjectorExchangeCore.deltaLine_le_K
#print axioms Center.Native.ProjectorExchangeCore.deltaLine_le_K
#check @Center.Native.ProjectorExchangeCore.K_invariant
#print axioms Center.Native.ProjectorExchangeCore.K_invariant
#check @Center.Native.ProjectorExchangeCore.deltaLine_invariant
#print axioms Center.Native.ProjectorExchangeCore.deltaLine_invariant
#check @Center.Native.ProjectorExchangeCore.basisLambda
#print axioms Center.Native.ProjectorExchangeCore.basisLambda
#check @Center.Native.ProjectorExchangeCore.basisLambda_apply
#print axioms Center.Native.ProjectorExchangeCore.basisLambda_apply
#check @Center.Native.ProjectorExchangeCore.basisLambda_coordinates
#print axioms Center.Native.ProjectorExchangeCore.basisLambda_coordinates
#check @Center.Native.ProjectorExchangeCore.freeULambda
#print axioms Center.Native.ProjectorExchangeCore.freeULambda
#check @Center.Native.ProjectorExchangeCore.finiteULambda
#print axioms Center.Native.ProjectorExchangeCore.finiteULambda
#check @Center.Native.ProjectorExchangeCore.actionLambda
#print axioms Center.Native.ProjectorExchangeCore.actionLambda
#check @Center.Native.ProjectorExchangeCore.actionLambda_quotient
#print axioms Center.Native.ProjectorExchangeCore.actionLambda_quotient
#check @Center.Native.ProjectorExchangeCore.evaluation
#print axioms Center.Native.ProjectorExchangeCore.evaluation
#check @Center.Native.ProjectorExchangeCore.evaluation_quotient
#print axioms Center.Native.ProjectorExchangeCore.evaluation_quotient
#check @Center.Native.ProjectorExchangeCore.evaluationEquiv
#print axioms Center.Native.ProjectorExchangeCore.evaluationEquiv
#check @Center.Native.ProjectorExchangeCore.evaluationEquiv_apply
#print axioms Center.Native.ProjectorExchangeCore.evaluationEquiv_apply
#check @Center.Native.ProjectorExchangeCore.evaluationRightEquiv
#print axioms Center.Native.ProjectorExchangeCore.evaluationRightEquiv
#check @Center.Native.ProjectorExchangeCore.evaluationRightEquiv_apply
#print axioms Center.Native.ProjectorExchangeCore.evaluationRightEquiv_apply
#check @Center.Native.ProjectorExchangeCore.evaluation_dual_basis
#print axioms Center.Native.ProjectorExchangeCore.evaluation_dual_basis
#check @Center.Native.ProjectorExchangeCore.evaluation_invariant
#print axioms Center.Native.ProjectorExchangeCore.evaluation_invariant
#check @Center.Native.ProjectorExchangeCore.g3
#print axioms Center.Native.ProjectorExchangeCore.g3
#check @Center.Native.ProjectorExchangeCore.g4
#print axioms Center.Native.ProjectorExchangeCore.g4
#check @Center.Native.ProjectorExchangeCore.gInf
#print axioms Center.Native.ProjectorExchangeCore.gInf
#check @Center.Native.ProjectorExchangeCore.native_matrices
#print axioms Center.Native.ProjectorExchangeCore.native_matrices
#check @Center.Native.ProjectorExchangeCore.native_descent
#print axioms Center.Native.ProjectorExchangeCore.native_descent
#check @Center.Native.Algebra.NoetherComplement.intermediate_dual_matrices
#print axioms Center.Native.Algebra.NoetherComplement.intermediate_dual_matrices
#check @Center.Native.ProjectorExchangeCore.rotatedBasisLambda
#print axioms Center.Native.ProjectorExchangeCore.rotatedBasisLambda
#check @Center.Native.ProjectorExchangeCore.rotatedBasisLambda_apply
#print axioms Center.Native.ProjectorExchangeCore.rotatedBasisLambda_apply
#check @Center.Native.ProjectorExchangeCore.rotated_pairing_matrix
#print axioms Center.Native.ProjectorExchangeCore.rotated_pairing_matrix
#check @Center.Native.ProjectorExchangeCore.native_dual_transport
#print axioms Center.Native.ProjectorExchangeCore.native_dual_transport
#check @Center.Native.ProjectorExchangeCore.native_rotated_transport
#print axioms Center.Native.ProjectorExchangeCore.native_rotated_transport
#check @Center.Native.ProjectorExchangeCore.pullbackV
#print axioms Center.Native.ProjectorExchangeCore.pullbackV
#check @Center.Native.ProjectorExchangeCore.native_pullback_matrix
#print axioms Center.Native.ProjectorExchangeCore.native_pullback_matrix
#check @Center.Native.ProjectorExchangeCore.native_full_transport
#print axioms Center.Native.ProjectorExchangeCore.native_full_transport
#check @Center.Native.ProjectorExchangeCore.n
#print axioms Center.Native.ProjectorExchangeCore.n
#check @Center.Native.ProjectorExchangeCore.P
#print axioms Center.Native.ProjectorExchangeCore.P
#check @Center.Native.ProjectorExchangeCore.F
#print axioms Center.Native.ProjectorExchangeCore.F
#check @Center.Native.ProjectorExchangeCore.nativePair
#print axioms Center.Native.ProjectorExchangeCore.nativePair
#check @Center.Native.ProjectorExchangeCore.native_recovery
#print axioms Center.Native.ProjectorExchangeCore.native_recovery
#check @Center.Native.ProjectorExchangeCore.native_pair_unique
#print axioms Center.Native.ProjectorExchangeCore.native_pair_unique
#check @Center.Native.ProjectorExchangeCore.native_pair_matrices
#print axioms Center.Native.ProjectorExchangeCore.native_pair_matrices
#check @Center.Native.ProjectorExchangeCore.native_representation_injective
#print axioms Center.Native.ProjectorExchangeCore.native_representation_injective
#check @Center.Native.ProjectorExchangeCore.nativeAlgebraEquiv
#print axioms Center.Native.ProjectorExchangeCore.nativeAlgebraEquiv
#check @Center.Native.ProjectorExchangeCore.nativeAlgebraEquiv_apply
#print axioms Center.Native.ProjectorExchangeCore.nativeAlgebraEquiv_apply
#check @Center.Native.ProjectorExchangeCore.rangeBasisV
#print axioms Center.Native.ProjectorExchangeCore.rangeBasisV
#check @Center.Native.ProjectorExchangeCore.rangeBasisV_apply
#print axioms Center.Native.ProjectorExchangeCore.rangeBasisV_apply
#check @Center.Native.Algebra.NoetherComplement.native_primitive_inverse
#print axioms Center.Native.Algebra.NoetherComplement.native_primitive_inverse
#check @Center.Native.ProjectorExchangeCore.orientationV
#print axioms Center.Native.ProjectorExchangeCore.orientationV
#check @Center.Native.ProjectorExchangeCore.orientationV_apply
#print axioms Center.Native.ProjectorExchangeCore.orientationV_apply
#check @Center.Native.ProjectorExchangeCore.orientationV_sign
#print axioms Center.Native.ProjectorExchangeCore.orientationV_sign
#check @Center.Native.ProjectorExchangeCore.native_all_intertwiners
#print axioms Center.Native.ProjectorExchangeCore.native_all_intertwiners
#check @Center.Native.ProjectorExchangeCore.native_two_isomorphisms
#print axioms Center.Native.ProjectorExchangeCore.native_two_isomorphisms
#check @Center.Native.ProjectorExchangeCore.native_neg_determinant
#print axioms Center.Native.ProjectorExchangeCore.native_neg_determinant
#check @Center.Native.ProjectorExchangeCore.native_oriented_conjugacy
#print axioms Center.Native.ProjectorExchangeCore.native_oriented_conjugacy
#check @Center.Native.Algebra.NoetherComplement.nilpotent_values
#print axioms Center.Native.Algebra.NoetherComplement.nilpotent_values
#check @Center.Native.ProjectorExchangeCore.N_V
#print axioms Center.Native.ProjectorExchangeCore.N_V
#check @Center.Native.ProjectorExchangeCore.descendedNV
#print axioms Center.Native.ProjectorExchangeCore.descendedNV
#check @Center.Native.ProjectorExchangeCore.N_V_preserves
#print axioms Center.Native.ProjectorExchangeCore.N_V_preserves
#check @Center.Native.ProjectorExchangeCore.descendedNV_quotient
#print axioms Center.Native.ProjectorExchangeCore.descendedNV_quotient
#check @Center.Native.ProjectorExchangeCore.native_peripheral_sign
#print axioms Center.Native.ProjectorExchangeCore.native_peripheral_sign
#check @Center.Native.ProjectorExchangeCore.fullT2
#print axioms Center.Native.ProjectorExchangeCore.fullT2
#check @Center.Native.ProjectorExchangeCore.fullA2
#print axioms Center.Native.ProjectorExchangeCore.fullA2
#check @Center.Native.ProjectorExchangeCore.N_Lambda
#print axioms Center.Native.ProjectorExchangeCore.N_Lambda
#check @Center.Native.ProjectorExchangeCore.native_fixed_witnesses
#print axioms Center.Native.ProjectorExchangeCore.native_fixed_witnesses
#check @Center.Native.ProjectorExchangeCore.native_full_square_obstruction
#print axioms Center.Native.ProjectorExchangeCore.native_full_square_obstruction
#check @Center.Native.ProjectorExchangeCore.native_scalar_obstruction
#print axioms Center.Native.ProjectorExchangeCore.native_scalar_obstruction
#check @Center.Native.ProjectorExchangeCore.native_nilpotent_ranks
#print axioms Center.Native.ProjectorExchangeCore.native_nilpotent_ranks
#check @Center.Native.ProjectorExchangeCore.native_rank_obstruction_V
#print axioms Center.Native.ProjectorExchangeCore.native_rank_obstruction_V
#check @Center.Native.ProjectorExchangeCore.native_rank_obstruction_Lambda
#print axioms Center.Native.ProjectorExchangeCore.native_rank_obstruction_Lambda
#check @Center.Native.ProjectorExchangeCore.native_exact_orders
#print axioms Center.Native.ProjectorExchangeCore.native_exact_orders
#check @Center.Native.ProjectorExchangeCore.native_peripheral_zpow
#print axioms Center.Native.ProjectorExchangeCore.native_peripheral_zpow
#check @Center.Native.ProjectorExchangeCore.nativeCoordinateRep
#print axioms Center.Native.ProjectorExchangeCore.nativeCoordinateRep
#check @Center.Native.ProjectorExchangeCore.actionV_eq_generic
#print axioms Center.Native.ProjectorExchangeCore.actionV_eq_generic
#check @Center.Native.ProjectorExchangeCore.nativeCoordinateRep_apply
#print axioms Center.Native.ProjectorExchangeCore.nativeCoordinateRep_apply
#check @Center.Native.ProjectorExchangeCore.nativeCoordinateRep_surjective
#print axioms Center.Native.ProjectorExchangeCore.nativeCoordinateRep_surjective
#check @Center.Native.ProjectorExchangeCore.nativeKilledWord
#print axioms Center.Native.ProjectorExchangeCore.nativeKilledWord
#check @Center.Native.ProjectorExchangeCore.native_killed_word
#print axioms Center.Native.ProjectorExchangeCore.native_killed_word

/-! ## `Center.Native.Algebra.NoetherComplement.Nonfactorization` (Noether complement B70) -/

#check @Center.Native.Algebra.NoetherComplement.full_killed_word_matrix
#print axioms Center.Native.Algebra.NoetherComplement.full_killed_word_matrix
#check @Center.Native.Algebra.NoetherComplement.full_nonfactorization
#print axioms Center.Native.Algebra.NoetherComplement.full_nonfactorization
#check @Center.Native.Algebra.NoetherComplement.full_functorial_obstruction
#print axioms Center.Native.Algebra.NoetherComplement.full_functorial_obstruction

/-! ## `Center.Native.Algebra.NoetherComplement.NativeCarrier` (Noether complement B71) -/

#check @Center.Native.Algebra.NoetherComplement.retained_carrier
#print axioms Center.Native.Algebra.NoetherComplement.retained_carrier
#check @Center.Native.Algebra.NoetherComplement.retained_zero_signed
#print axioms Center.Native.Algebra.NoetherComplement.retained_zero_signed

/-! ## `Center.Native.Algebra.NoetherComplement` (Noether complement B72) -/

#check @Center.Native.Algebra.NoetherComplement.Export
#print axioms Center.Native.Algebra.NoetherComplement.Export
#check @Center.Native.Algebra.NoetherComplement.nativeNoetherComplement
#print axioms Center.Native.Algebra.NoetherComplement.nativeNoetherComplement
#check @Center.Native.Algebra.NoetherComplement.native_noether_complement
#print axioms Center.Native.Algebra.NoetherComplement.native_noether_complement
#check @Center.Native.Algebra.NoetherComplement.Export.mk
#print axioms Center.Native.Algebra.NoetherComplement.Export.mk
#check @Center.Native.Algebra.NoetherComplement.Export.signedCharacter
#print axioms Center.Native.Algebra.NoetherComplement.Export.signedCharacter
#check @Center.Native.Algebra.NoetherComplement.Export.signedCharacter_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.signedCharacter_eq
#check @Center.Native.Algebra.NoetherComplement.Export.kernelLattice
#print axioms Center.Native.Algebra.NoetherComplement.Export.kernelLattice
#check @Center.Native.Algebra.NoetherComplement.Export.kernelLattice_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.kernelLattice_eq
#check @Center.Native.Algebra.NoetherComplement.Export.kernelRepresentation
#print axioms Center.Native.Algebra.NoetherComplement.Export.kernelRepresentation
#check @Center.Native.Algebra.NoetherComplement.Export.kernelRepresentation_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.kernelRepresentation_eq
#check @Center.Native.Algebra.NoetherComplement.Export.markedExtension
#print axioms Center.Native.Algebra.NoetherComplement.Export.markedExtension
#check @Center.Native.Algebra.NoetherComplement.Export.markedExtension_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.markedExtension_eq
#check @Center.Native.Algebra.NoetherComplement.Export.markedPresentation
#print axioms Center.Native.Algebra.NoetherComplement.Export.markedPresentation
#check @Center.Native.Algebra.NoetherComplement.Export.markedPresentation_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.markedPresentation_eq
#check @Center.Native.Algebra.NoetherComplement.Export.extensionCocycle
#print axioms Center.Native.Algebra.NoetherComplement.Export.extensionCocycle
#check @Center.Native.Algebra.NoetherComplement.Export.extensionCocycle_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.extensionCocycle_eq
#check @Center.Native.Algebra.NoetherComplement.Export.finiteCharges
#print axioms Center.Native.Algebra.NoetherComplement.Export.finiteCharges
#check @Center.Native.Algebra.NoetherComplement.Export.finiteCharges_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.finiteCharges_eq
#check @Center.Native.Algebra.NoetherComplement.Export.finiteMarks
#print axioms Center.Native.Algebra.NoetherComplement.Export.finiteMarks
#check @Center.Native.Algebra.NoetherComplement.Export.finiteMarks_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.finiteMarks_eq
#check @Center.Native.Algebra.NoetherComplement.Export.canonicalPresentation
#print axioms Center.Native.Algebra.NoetherComplement.Export.canonicalPresentation
#check @Center.Native.Algebra.NoetherComplement.Export.canonicalPresentation_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.canonicalPresentation_eq
#check @Center.Native.Algebra.NoetherComplement.Export.exteriorGenerator
#print axioms Center.Native.Algebra.NoetherComplement.Export.exteriorGenerator
#check @Center.Native.Algebra.NoetherComplement.Export.exteriorGenerator_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.exteriorGenerator_eq
#check @Center.Native.Algebra.NoetherComplement.Export.cohomologyForm
#print axioms Center.Native.Algebra.NoetherComplement.Export.cohomologyForm
#check @Center.Native.Algebra.NoetherComplement.Export.cohomologyForm_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.cohomologyForm_eq
#check @Center.Native.Algebra.NoetherComplement.Export.homologyForm
#print axioms Center.Native.Algebra.NoetherComplement.Export.homologyForm
#check @Center.Native.Algebra.NoetherComplement.Export.homologyForm_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.homologyForm_eq
#check @Center.Native.Algebra.NoetherComplement.Export.affineShift
#print axioms Center.Native.Algebra.NoetherComplement.Export.affineShift
#check @Center.Native.Algebra.NoetherComplement.Export.affineShift_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.affineShift_eq
#check @Center.Native.Algebra.NoetherComplement.Export.untwistingPolynomial
#print axioms Center.Native.Algebra.NoetherComplement.Export.untwistingPolynomial
#check @Center.Native.Algebra.NoetherComplement.Export.untwistingPolynomial_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.untwistingPolynomial_eq
#check @Center.Native.Algebra.NoetherComplement.Export.fullWinding
#print axioms Center.Native.Algebra.NoetherComplement.Export.fullWinding
#check @Center.Native.Algebra.NoetherComplement.Export.fullWinding_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.fullWinding_eq
#check @Center.Native.Algebra.NoetherComplement.Export.retainedCap
#print axioms Center.Native.Algebra.NoetherComplement.Export.retainedCap
#check @Center.Native.Algebra.NoetherComplement.Export.retainedCap_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.retainedCap_eq
#check @Center.Native.Algebra.NoetherComplement.Export.retainedCollar
#print axioms Center.Native.Algebra.NoetherComplement.Export.retainedCollar
#check @Center.Native.Algebra.NoetherComplement.Export.retainedCollar_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.retainedCollar_eq
#check @Center.Native.Algebra.NoetherComplement.Export.cohomologyCore
#print axioms Center.Native.Algebra.NoetherComplement.Export.cohomologyCore
#check @Center.Native.Algebra.NoetherComplement.Export.cohomologyCore_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.cohomologyCore_eq
#check @Center.Native.Algebra.NoetherComplement.Export.homologyCore
#print axioms Center.Native.Algebra.NoetherComplement.Export.homologyCore
#check @Center.Native.Algebra.NoetherComplement.Export.homologyCore_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.homologyCore_eq
#check @Center.Native.Algebra.NoetherComplement.Export.coreProjector
#print axioms Center.Native.Algebra.NoetherComplement.Export.coreProjector
#check @Center.Native.Algebra.NoetherComplement.Export.coreProjector_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.coreProjector_eq
#check @Center.Native.Algebra.NoetherComplement.Export.coreExchange
#print axioms Center.Native.Algebra.NoetherComplement.Export.coreExchange
#check @Center.Native.Algebra.NoetherComplement.Export.coreExchange_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.coreExchange_eq
#check @Center.Native.Algebra.NoetherComplement.Export.coreNilpotent
#print axioms Center.Native.Algebra.NoetherComplement.Export.coreNilpotent
#check @Center.Native.Algebra.NoetherComplement.Export.coreNilpotent_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.coreNilpotent_eq
#check @Center.Native.Algebra.NoetherComplement.Export.fullHomologyNilpotent
#print axioms Center.Native.Algebra.NoetherComplement.Export.fullHomologyNilpotent
#check @Center.Native.Algebra.NoetherComplement.Export.fullHomologyNilpotent_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.fullHomologyNilpotent_eq
#check @Center.Native.Algebra.NoetherComplement.Export.fullCohomologyNilpotent
#print axioms Center.Native.Algebra.NoetherComplement.Export.fullCohomologyNilpotent
#check @Center.Native.Algebra.NoetherComplement.Export.fullCohomologyNilpotent_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.fullCohomologyNilpotent_eq
#check @Center.Native.Algebra.NoetherComplement.Export.modularQuotient
#print axioms Center.Native.Algebra.NoetherComplement.Export.modularQuotient
#check @Center.Native.Algebra.NoetherComplement.Export.modularQuotient_eq
#print axioms Center.Native.Algebra.NoetherComplement.Export.modularQuotient_eq
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N29_base_geometry
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N29_base_geometry
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N29_finite_input
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N29_finite_input
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N30_native_inner_end
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N30_native_inner_end
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N31_signed_character_unique
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N31_signed_character_unique
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N31_kernelBasis_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N31_kernelBasis_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N31_kernel_primitive
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N31_kernel_primitive
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N32_marked_coordinates
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N32_marked_coordinates
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N32_finite_norms
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N32_finite_norms
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N32_cusp_framing_coordinates
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N32_cusp_framing_coordinates
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N34_canonical_view
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N34_canonical_view
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N34_fixed_lattices
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N34_fixed_lattices
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N34_cocycle_infinite_order
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N34_cocycle_infinite_order
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N34_finite_factor_splittings
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N34_finite_factor_splittings
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N35_signed_exterior
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N35_signed_exterior
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N36_form_arithmetic
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N36_form_arithmetic
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N37_splitTorusEquiv_mk
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N37_splitTorusEquiv_mk
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N37_split_open_over_base
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N37_split_open_over_base
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N38_splitFiniteChart_mk
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N38_splitFiniteChart_mk
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N38_splitFiniteChart_embedding
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N38_splitFiniteChart_embedding
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N38_finite_lift_marks
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N38_finite_lift_marks
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N39_actual_deck_torsion_free
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N39_actual_deck_torsion_free
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N39_actual_deck_nonsplit
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N39_actual_deck_nonsplit
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N39_character_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N39_character_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N40_circleCharge_apply
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N40_circleCharge_apply
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N40_kernelTorusEquiv_mk
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N40_kernelTorusEquiv_mk
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N40_circleQuotient_mk
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N40_circleQuotient_mk
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N40_circle_affine_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N40_circle_affine_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N42_cusp_shift_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N42_cusp_shift_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N42_cusp_polynomial_covariance
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N42_cusp_polynomial_covariance
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N42_negative_native_isotopy
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N42_negative_native_isotopy
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N42_no_constant_untwisting
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N42_no_constant_untwisting
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N45_global_action_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N45_global_action_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N45_cuspRestriction_apply
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N45_cuspRestriction_apply
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N45_boundaryClass_containment
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N45_boundaryClass_containment
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N46_gaugeCocycle_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N46_gaugeCocycle_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N46_gaugeSection_equivariant
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N46_gaugeSection_equivariant
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N46_gaugeSection_charge
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N46_gaugeSection_charge
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N46_gaugeTranslation_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N46_gaugeTranslation_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N47_boundaryClass_range
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N47_boundaryClass_range
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N47_gaugeProductHomeomorph_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N47_gaugeProductHomeomorph_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N47_gauge_conjugacy
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N47_gauge_conjugacy
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N47_gaugeOpenHomeomorph_mk
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N47_gaugeOpenHomeomorph_mk
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N47_gaugeOpenHomeomorph_base
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N47_gaugeOpenHomeomorph_base
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N47_gaugeGluingHomeomorph_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N47_gaugeGluingHomeomorph_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N48_residueShear_apply
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N48_residueShear_apply
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N48_admissible_vectors
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N48_admissible_vectors
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N48_residueShear_preserves
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N48_residueShear_preserves
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N48_residue_orbit
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N48_residue_orbit
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N49_collar_formula
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N49_collar_formula
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N49_collar_deck_label
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N49_collar_deck_label
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N49_retained_fan_rays
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N49_retained_fan_rays
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N50_nativeRadialCap_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N50_nativeRadialCap_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N50_puncturedCapHomeomorph_apply
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N50_puncturedCapHomeomorph_apply
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N52_overlapComparison_mk
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N52_overlapComparison_mk
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N52_open_square
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N52_open_square
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N53_cap_square
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N53_cap_square
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N53_splitShear_conjugacy
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N53_splitShear_conjugacy
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N54_reconstruction_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N54_reconstruction_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N54_reconstruction_unique
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N54_reconstruction_unique
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N55_splitEmbeddings
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N55_splitEmbeddings
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N55_reconstructed_zero_smooth
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N55_reconstructed_zero_smooth
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N56_splittingComparison_comp
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N56_splittingComparison_comp
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N56_splittingComparison_identity
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N56_splittingComparison_identity
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N56_extraction_inverse
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N56_extraction_inverse
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N57_native_equal_winding
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N57_native_equal_winding
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N57_native_equal_winding_piece_equations
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N57_native_equal_winding_piece_equations
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N58_transverseDisc_chart
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N58_transverseDisc_chart
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N58_transverseDisc_continuous
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N58_transverseDisc_continuous
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N58_transverseDisc_height
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N58_transverseDisc_height
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N58_transverseDisc_boundary
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N58_transverseDisc_boundary
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N59_meridian_endpoint
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N59_meridian_endpoint
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N59_meridian_disc_boundary
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N59_meridian_disc_boundary
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N59_meridian_disc_fills
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N59_meridian_disc_fills
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N60_geometric_charge
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N60_geometric_charge
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N60_signed_unit_framing
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N60_signed_unit_framing
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N61_primitive_flag
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N61_primitive_flag
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N61_annihilator_flag
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N61_annihilator_flag
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N63_intermediate_dual_matrices
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N63_intermediate_dual_matrices
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N65_native_primitive_inverse
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N65_native_primitive_inverse
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N66_nilpotent_values
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N66_nilpotent_values
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N70_full_killed_word_matrix
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N70_full_killed_word_matrix
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N70_full_nonfactorization
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N70_full_nonfactorization
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N70_full_functorial_obstruction
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N70_full_functorial_obstruction
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N71_retained_carrier
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N71_retained_carrier
#check @Center.Native.Algebra.NoetherComplement.Export.certificate_N71_retained_zero_signed
#print axioms Center.Native.Algebra.NoetherComplement.Export.certificate_N71_retained_zero_signed
#check @Center.Native.Algebra.NoetherComplement.Export.core_surjective
#print axioms Center.Native.Algebra.NoetherComplement.Export.core_surjective
#check @Center.Native.Algebra.NoetherComplement.Export.core_nonfaithful
#print axioms Center.Native.Algebra.NoetherComplement.Export.core_nonfaithful

/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B43) -/

#check @Center.Native.Algebra.SmoothFillingGauge.native_meridian_character
#print axioms Center.Native.Algebra.SmoothFillingGauge.native_meridian_character
#check @Center.Native.Algebra.SmoothFillingGauge.positive_meridian_endpoints
#print axioms Center.Native.Algebra.SmoothFillingGauge.positive_meridian_endpoints
#check @Center.Native.Algebra.SmoothFillingGauge.residueCharacter
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueCharacter
#check @Center.Native.Algebra.SmoothFillingGauge.residueCharacter_real
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueCharacter_real
#check @Center.Native.Algebra.SmoothFillingGauge.residueLiftOne
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueLiftOne
#check @Center.Native.Algebra.SmoothFillingGauge.residueLiftTwo
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueLiftTwo
#check @Center.Native.Algebra.SmoothFillingGauge.residueLiftZero
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueLiftZero
#check @Center.Native.Algebra.SmoothFillingGauge.residueTranslation
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueTranslation
#check @Center.Native.Algebra.SmoothFillingGauge.residue_character_generators
#print axioms Center.Native.Algebra.SmoothFillingGauge.residue_character_generators
#check @Center.Native.Algebra.SmoothFillingGauge.signed_attachment_charge
#print axioms Center.Native.Algebra.SmoothFillingGauge.signed_attachment_charge
#check @Center.Native.Algebra.SmoothFillingGauge.translatedMeridian
#print axioms Center.Native.Algebra.SmoothFillingGauge.translatedMeridian
#check @Center.Native.Complex.Finite.nativeTorusAction
#print axioms Center.Native.Complex.Finite.nativeTorusAction
#check @Center.Native.Complex.Finite.nativeTorusAction_formula
#print axioms Center.Native.Complex.Finite.nativeTorusAction_formula
#check @Center.Native.Complex.Finite.marking
#print axioms Center.Native.Complex.Finite.marking
#check @Center.Native.Complex.Finite.nativeTorusHomeomorph
#print axioms Center.Native.Complex.Finite.nativeTorusHomeomorph
#check @Center.Native.Complex.Finite.nativeTorusHomeomorph_mk
#print axioms Center.Native.Complex.Finite.nativeTorusHomeomorph_mk
#check @Center.Native.Complex.Finite.nativeTorusHomeomorph_symm_toTorus
#print axioms Center.Native.Complex.Finite.nativeTorusHomeomorph_symm_toTorus
#check @Center.Native.Complex.Finite.native_affine_data
#print axioms Center.Native.Complex.Finite.native_affine_data
#check @Center.Native.Complex.Finite.nativeMultiplier
#print axioms Center.Native.Complex.Finite.nativeMultiplier
#check @Center.Native.Complex.Finite.native_positive_rotation
#print axioms Center.Native.Complex.Finite.native_positive_rotation
#check @Center.Native.Complex.Finite.native_multiplier_primitive
#print axioms Center.Native.Complex.Finite.native_multiplier_primitive
#check @Center.Native.Complex.Finite.cayleyRadius
#print axioms Center.Native.Complex.Finite.cayleyRadius
#check @Center.Native.Complex.Finite.nativeDiscCoordinate
#print axioms Center.Native.Complex.Finite.nativeDiscCoordinate
#check @Center.Native.Complex.Finite.nativeDiscCoordinate_formula
#print axioms Center.Native.Complex.Finite.nativeDiscCoordinate_formula
#check @Center.Native.Complex.Finite.nativeDiscCoordinate_biholomorphic
#print axioms Center.Native.Complex.Finite.nativeDiscCoordinate_biholomorphic
#check @Center.Native.Complex.Finite.finitePeriods
#print axioms Center.Native.Complex.Finite.finitePeriods
#check @Center.Native.Complex.Finite.finitePeriods_plane
#print axioms Center.Native.Complex.Finite.finitePeriods_plane
#check @Center.Native.Complex.Finite.finitePeriods_covariance
#print axioms Center.Native.Complex.Finite.finitePeriods_covariance
#check @Center.Native.Complex.Finite.supplied_periods
#print axioms Center.Native.Complex.Finite.supplied_periods
#check @Center.Native.Complex.Finite.finiteProductAtlas
#print axioms Center.Native.Complex.Finite.finiteProductAtlas
#check @Center.Native.Complex.Finite.finiteProductAtlas_marking
#print axioms Center.Native.Complex.Finite.finiteProductAtlas_marking
#check @Center.Native.Complex.Finite.finiteSourceAtlas
#print axioms Center.Native.Complex.Finite.finiteSourceAtlas
#check @Center.Native.Complex.Finite.finiteSourceAtlas_cover
#print axioms Center.Native.Complex.Finite.finiteSourceAtlas_cover
#check @Center.Native.Complex.Finite.finiteNeighborhoodAtlas
#print axioms Center.Native.Complex.Finite.finiteNeighborhoodAtlas
#check @Center.Native.Complex.Finite.finiteBaseAtlas
#print axioms Center.Native.Complex.Finite.finiteBaseAtlas
#check @Center.Native.Complex.Finite.finiteBaseToOpen
#print axioms Center.Native.Complex.Finite.finiteBaseToOpen
#check @Center.Native.Complex.Finite.finiteBaseToOpen_val
#print axioms Center.Native.Complex.Finite.finiteBaseToOpen_val
#check @Center.Native.Complex.Finite.finiteBaseToOpen_localBiholomorphic
#print axioms Center.Native.Complex.Finite.finiteBaseToOpen_localBiholomorphic
#check @Center.Native.Complex.Finite.finiteProjection
#print axioms Center.Native.Complex.Finite.finiteProjection
#check @Center.Native.Complex.Finite.coarseDiscCoordinate
#print axioms Center.Native.Complex.Finite.coarseDiscCoordinate
#check @Center.Native.Complex.Finite.coarseDiscCoordinate_formula
#print axioms Center.Native.Complex.Finite.coarseDiscCoordinate_formula
#check @Center.Native.Complex.Finite.finite_chart_biholomorphic
#print axioms Center.Native.Complex.Finite.finite_chart_biholomorphic
#check @Center.Native.Complex.Finite.finite_projection_holomorphic
#print axioms Center.Native.Complex.Finite.finite_projection_holomorphic
#check @Center.Native.Complex.Finite.coarseDiscCoordinate_biholomorphic
#print axioms Center.Native.Complex.Finite.coarseDiscCoordinate_biholomorphic
#check @Center.Native.Complex.Finite.native_finite_multiplicity
#print axioms Center.Native.Complex.Finite.native_finite_multiplicity
#check @Center.Native.Complex.Finite.native_reduced_fibre
#print axioms Center.Native.Complex.Finite.native_reduced_fibre
#check @Center.Native.Complex.Finite.native_lattice_iff
#print axioms Center.Native.Complex.Finite.native_lattice_iff
#check @Center.Native.Complex.Finite.native_torus_shift
#print axioms Center.Native.Complex.Finite.native_torus_shift
#check @Center.Native.Complex.Finite.native_covariance
#print axioms Center.Native.Complex.Finite.native_covariance
#check @Center.Native.Complex.Finite.mem_disc_iff_cayley
#print axioms Center.Native.Complex.Finite.mem_disc_iff_cayley
#check @Center.Native.Complex.Finite.cayleyRadius_lt_one
#print axioms Center.Native.Complex.Finite.cayleyRadius_lt_one
#check @Center.Native.Complex.Finite.mem_discOpen_one_of_mem
#print axioms Center.Native.Complex.Finite.mem_discOpen_one_of_mem
#check @Center.Native.Complex.Finite.nativeTorusFamilyAtlas
#print axioms Center.Native.Complex.Finite.nativeTorusFamilyAtlas
#check @Center.Native.Complex.Finite.nativeTorusFamilyAtlas_marking
#print axioms Center.Native.Complex.Finite.nativeTorusFamilyAtlas_marking
#check @Center.Native.Complex.Finite.native_diagonal_holomorphic
#print axioms Center.Native.Complex.Finite.native_diagonal_holomorphic
#check @Center.Native.Complex.Finite.native_diagonal_free_proper
#print axioms Center.Native.Complex.Finite.native_diagonal_free_proper
#check @Center.Native.Complex.Finite.nativeDiagonalAtlas
#print axioms Center.Native.Complex.Finite.nativeDiagonalAtlas
#check @Center.Native.Complex.Finite.nativeDiagonalAtlas_cover
#print axioms Center.Native.Complex.Finite.nativeDiagonalAtlas_cover
#check @Center.Native.Complex.Finite.nativeDiagonalHomeomorph
#print axioms Center.Native.Complex.Finite.nativeDiagonalHomeomorph
#check @Center.Native.Complex.Finite.nativeDiagonalHomeomorph_mk
#print axioms Center.Native.Complex.Finite.nativeDiagonalHomeomorph_mk
#check @Center.Native.Complex.Finite.nativeDiagonalHomeomorph_biholomorphic
#print axioms Center.Native.Complex.Finite.nativeDiagonalHomeomorph_biholomorphic
#check @Center.Native.Complex.Finite.finiteToOpen
#print axioms Center.Native.Complex.Finite.finiteToOpen
#check @Center.Native.Complex.Finite.finiteToOpen_inclusion
#print axioms Center.Native.Complex.Finite.finiteToOpen_inclusion
#check @Center.Native.Complex.Finite.finiteToOpen_projection
#print axioms Center.Native.Complex.Finite.finiteToOpen_projection
#check @Center.Native.Complex.Finite.finiteToOpen_mk
#print axioms Center.Native.Complex.Finite.finiteToOpen_mk
#check @Center.Native.Complex.Finite.finiteToOpen_openEmbedding
#print axioms Center.Native.Complex.Finite.finiteToOpen_openEmbedding
#check @Center.Native.Complex.Finite.finiteToOpen_localBiholomorphic
#print axioms Center.Native.Complex.Finite.finiteToOpen_localBiholomorphic
#check @Center.Native.Complex.Finite.finite_punctured_identity
#print axioms Center.Native.Complex.Finite.finite_punctured_identity
#check @Center.Native.Complex.Finite.nativeNeighborhoodSmoothCharts
#print axioms Center.Native.Complex.Finite.nativeNeighborhoodSmoothCharts
#check @Center.Native.Complex.Finite.finite_smooth_compatible
#print axioms Center.Native.Complex.Finite.finite_smooth_compatible
#check @Center.Native.Complex.Finite.finite_projection_equation
#print axioms Center.Native.Complex.Finite.finite_projection_equation
#check @Center.Native.Complex.Finite.finite_shrink_holomorphic
#print axioms Center.Native.Complex.Finite.finite_shrink_holomorphic
#check @Center.Native.Complex.Finite.finite_frames_compatible
#print axioms Center.Native.Complex.Finite.finite_frames_compatible
#check @Center.Native.Complex.Finite.finite_local_conclusion
#print axioms Center.Native.Complex.Finite.finite_local_conclusion
/-! ## `Center.Native.Complex.CuspTopology` (C5-N02) -/
#check @Center.Native.Complex.CuspFilling.native_topological_inputs
#print axioms Center.Native.Complex.CuspFilling.native_topological_inputs
/-! ## `Center.Native.Complex.NaturalCusp` (C5-N03) -/
#check @Center.Native.Complex.CuspFilling.nativeConeIndex
#print axioms Center.Native.Complex.CuspFilling.nativeConeIndex
#check @Center.Native.Complex.CuspFilling.nativeChartCharacter
#print axioms Center.Native.Complex.CuspFilling.nativeChartCharacter
#check @Center.Native.Complex.CuspFilling.nativeChartCharacter_apply
#print axioms Center.Native.Complex.CuspFilling.nativeChartCharacter_apply
#check @Center.Native.Complex.CuspFilling.nativeFanHomeomorph
#print axioms Center.Native.Complex.CuspFilling.nativeFanHomeomorph
#check @Center.Native.Complex.CuspFilling.nativeFanHomeomorph_chart
#print axioms Center.Native.Complex.CuspFilling.nativeFanHomeomorph_chart
#check @Center.Native.Complex.CuspFilling.nativeFanHomeomorph_height
#print axioms Center.Native.Complex.CuspFilling.nativeFanHomeomorph_height
#check @Center.Native.Complex.CuspFilling.native_natural_complex
#print axioms Center.Native.Complex.CuspFilling.native_natural_complex
#check @Center.Native.Complex.CuspFilling.naturalCapAtlas
#print axioms Center.Native.Complex.CuspFilling.naturalCapAtlas
#check @Center.Native.Complex.CuspFilling.nativeFanHomeomorph_holomorphic
#print axioms Center.Native.Complex.CuspFilling.nativeFanHomeomorph_holomorphic
/-! ## `Center.Native.Complex.CuspIntegralPlane` (C5-N11) -/
#check @Center.Native.Complex.CuspFilling.nilpotent_integral_and_scalar_kernels
#print axioms Center.Native.Complex.CuspFilling.nilpotent_integral_and_scalar_kernels
/-! ## `Center.Native.Complex.CuspBase` (C5-N13) -/
#check @Center.Native.Complex.CuspFilling.compactBaseAtlas
#print axioms Center.Native.Complex.CuspFilling.compactBaseAtlas
#check @Center.Native.Complex.CuspFilling.compactBaseSphere
#print axioms Center.Native.Complex.CuspFilling.compactBaseSphere
#check @Center.Native.Complex.CuspFilling.compactBase_compatibility
#print axioms Center.Native.Complex.CuspFilling.compactBase_compatibility
/-! ## `Center.Native.Complex.ClosedCuspEnd` (C5-N27) -/
#check @Center.Native.Complex.CuspFilling.compact_closed_native_end
#print axioms Center.Native.Complex.CuspFilling.compact_closed_native_end
/-! ## `Center.Native.Complex.CuspObstruction` (C5-N18) -/
#check @Center.Native.Complex.CuspFilling.naturalPuncturedCap
#print axioms Center.Native.Complex.CuspFilling.naturalPuncturedCap
#check @Center.Native.Complex.CuspFilling.natural_cap_base_obstruction
#print axioms Center.Native.Complex.CuspFilling.natural_cap_base_obstruction
#check @Center.Native.Complex.CuspFilling.native_correction_nonzero
#print axioms Center.Native.Complex.CuspFilling.native_correction_nonzero
#check @Center.Native.Complex.CuspFilling.native_marked_period_obstruction
#print axioms Center.Native.Complex.CuspFilling.native_marked_period_obstruction
#check @Center.Native.Complex.CuspFilling.nativeChart_holomorphic
#print axioms Center.Native.Complex.CuspFilling.nativeChart_holomorphic
/-! ## Holomorphic graph normalization, `Center.Native.Complex.GraphNormalization` (K6 N47) -/
#check @Center.Native.Complex.GraphNormalization.nativeHomologyCoordinates
#print axioms Center.Native.Complex.GraphNormalization.nativeHomologyCoordinates
#check @Center.Native.Complex.GraphNormalization.nativeCohomologyCoordinates
#print axioms Center.Native.Complex.GraphNormalization.nativeCohomologyCoordinates
#check @Center.Native.Complex.GraphNormalization.nativeHomologyCoordinates_tmul
#print axioms Center.Native.Complex.GraphNormalization.nativeHomologyCoordinates_tmul
#check @Center.Native.Complex.GraphNormalization.nativeCohomologyCoordinates_tmul
#print axioms Center.Native.Complex.GraphNormalization.nativeCohomologyCoordinates_tmul
#check @Center.Native.Complex.GraphNormalization.nativeHomologyForm
#print axioms Center.Native.Complex.GraphNormalization.nativeHomologyForm
#check @Center.Native.Complex.GraphNormalization.nativeCohomologyForm
#print axioms Center.Native.Complex.GraphNormalization.nativeCohomologyForm
#check @Center.Native.Complex.GraphNormalization.native_form_dictionary
#print axioms Center.Native.Complex.GraphNormalization.native_form_dictionary
#check @Center.Native.Complex.GraphNormalization.nativeRealCoordinates
#print axioms Center.Native.Complex.GraphNormalization.nativeRealCoordinates
#check @Center.Native.Complex.GraphNormalization.nativeRealCoordinates_tmul
#print axioms Center.Native.Complex.GraphNormalization.nativeRealCoordinates_tmul
#check @Center.Native.Complex.GraphNormalization.nativeComplexification
#print axioms Center.Native.Complex.GraphNormalization.nativeComplexification
#check @Center.Native.Complex.GraphNormalization.nativeComplexification_tmul
#print axioms Center.Native.Complex.GraphNormalization.nativeComplexification_tmul
#check @Center.Native.Complex.GraphNormalization.nativeEvaluation
#print axioms Center.Native.Complex.GraphNormalization.nativeEvaluation
#check @Center.Native.Complex.GraphNormalization.nativeEvaluation_coordinates
#print axioms Center.Native.Complex.GraphNormalization.nativeEvaluation_coordinates
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N16) -/
#check @Center.Native.PeriodConvention.native_data
#print axioms Center.Native.PeriodConvention.native_data
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N17) -/
#check @Center.Native.PeriodConvention.native_geometric_receipt
#print axioms Center.Native.PeriodConvention.native_geometric_receipt
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N18) -/
#check @Center.Native.PeriodConvention.nativeTriple
#print axioms Center.Native.PeriodConvention.nativeTriple
#check @Center.Native.PeriodConvention.nativeTriple_spec
#print axioms Center.Native.PeriodConvention.nativeTriple_spec
#check @Center.Native.PeriodConvention.native_cusp_germs
#print axioms Center.Native.PeriodConvention.native_cusp_germs
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N19) -/
#check @Center.Native.PeriodConvention.native_kernel_covariance
#print axioms Center.Native.PeriodConvention.native_kernel_covariance
#check @Center.Native.PeriodConvention.native_peripheral_increment
#print axioms Center.Native.PeriodConvention.native_peripheral_increment
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N20) -/
#check @Center.Native.PeriodConvention.markingInvolution
#print axioms Center.Native.PeriodConvention.markingInvolution
#check @Center.Native.PeriodConvention.markingInvolution_identities
#print axioms Center.Native.PeriodConvention.markingInvolution_identities
#check @Center.Native.PeriodConvention.markingReal
#print axioms Center.Native.PeriodConvention.markingReal
#check @Center.Native.PeriodConvention.markingComplex
#print axioms Center.Native.PeriodConvention.markingComplex
#check @Center.Native.PeriodConvention.marking_coordinates
#print axioms Center.Native.PeriodConvention.marking_coordinates
#check @Center.Native.PeriodConvention.marking_involutive
#print axioms Center.Native.PeriodConvention.marking_involutive
#check @Center.Native.PeriodConvention.totalMarking
#print axioms Center.Native.PeriodConvention.totalMarking
#check @Center.Native.PeriodConvention.totalMarking_apply
#print axioms Center.Native.PeriodConvention.totalMarking_apply
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N21) -/
#check @Center.Native.PeriodConvention.conversion
#print axioms Center.Native.PeriodConvention.conversion
#check @Center.Native.PeriodConvention.conversionMultiplier
#print axioms Center.Native.PeriodConvention.conversionMultiplier
#check @Center.Native.PeriodConvention.conversionFinalBlock
#print axioms Center.Native.PeriodConvention.conversionFinalBlock
#check @Center.Native.PeriodConvention.conversion_normalized
#print axioms Center.Native.PeriodConvention.conversion_normalized
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N22) -/
#check @Center.Native.PeriodConvention.conversion_sign
#print axioms Center.Native.PeriodConvention.conversion_sign
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N23) -/
#check @Center.Native.PeriodConvention.lowerRegion
#print axioms Center.Native.PeriodConvention.lowerRegion
#check @Center.Native.PeriodConvention.upperRegion
#print axioms Center.Native.PeriodConvention.upperRegion
#check @Center.Native.PeriodConvention.graphRegionHomeomorph
#print axioms Center.Native.PeriodConvention.graphRegionHomeomorph
#check @Center.Native.PeriodConvention.graphRegionHomeomorph_apply
#print axioms Center.Native.PeriodConvention.graphRegionHomeomorph_apply
#check @Center.Native.PeriodConvention.graphRegionHomeomorph_symm_apply
#print axioms Center.Native.PeriodConvention.graphRegionHomeomorph_symm_apply
#check @Center.Native.PeriodConvention.conversion_biholomorphic
#print axioms Center.Native.PeriodConvention.conversion_biholomorphic
#check @Center.Native.PeriodConvention.rowPlane
#print axioms Center.Native.PeriodConvention.rowPlane
#check @Center.Native.PeriodConvention.period_real_determinant
#print axioms Center.Native.PeriodConvention.period_real_determinant
#check @Center.Native.PeriodConvention.native_and_converted_transverse
#print axioms Center.Native.PeriodConvention.native_and_converted_transverse
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N24) -/
#check @Center.Native.PeriodConvention.coordinateDual
#print axioms Center.Native.PeriodConvention.coordinateDual
#check @Center.Native.PeriodConvention.coordinateDual_apply
#print axioms Center.Native.PeriodConvention.coordinateDual_apply
#check @Center.Native.PeriodConvention.rowHermitian
#print axioms Center.Native.PeriodConvention.rowHermitian
#check @Center.Native.PeriodConvention.planes_annihilator
#print axioms Center.Native.PeriodConvention.planes_annihilator
#check @Center.Native.PeriodConvention.converted_kernel
#print axioms Center.Native.PeriodConvention.converted_kernel
#check @Center.Native.PeriodConvention.normalized_block_lagrangian
#print axioms Center.Native.PeriodConvention.normalized_block_lagrangian
#check @Center.Native.PeriodConvention.row_form_signature
#print axioms Center.Native.PeriodConvention.row_form_signature
#check @Center.Native.PeriodConvention.exterior_transport
#print axioms Center.Native.PeriodConvention.exterior_transport
#check @Center.Native.PeriodConvention.normalized_row_lagrangian
#print axioms Center.Native.PeriodConvention.normalized_row_lagrangian
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N25) -/
#check @Center.Native.PeriodConvention.factorInversion
#print axioms Center.Native.PeriodConvention.factorInversion
#check @Center.Native.PeriodConvention.upperTriple
#print axioms Center.Native.PeriodConvention.upperTriple
#check @Center.Native.PeriodConvention.inverse_generator_covariance
#print axioms Center.Native.PeriodConvention.inverse_generator_covariance
#check @Center.Native.PeriodConvention.converted_plane_covariance
#print axioms Center.Native.PeriodConvention.converted_plane_covariance
#check @Center.Native.PeriodConvention.conversion_intertwines
#print axioms Center.Native.PeriodConvention.conversion_intertwines
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N26) -/
#check @Center.Native.PeriodConvention.reversedPeripheral
#print axioms Center.Native.PeriodConvention.reversedPeripheral
#check @Center.Native.PeriodConvention.rebasedLog
#print axioms Center.Native.PeriodConvention.rebasedLog
#check @Center.Native.PeriodConvention.rebasedParameter
#print axioms Center.Native.PeriodConvention.rebasedParameter
#check @Center.Native.PeriodConvention.reversed_peripheral_word
#print axioms Center.Native.PeriodConvention.reversed_peripheral_word
#check @Center.Native.PeriodConvention.reversed_peripheral_coordinate
#print axioms Center.Native.PeriodConvention.reversed_peripheral_coordinate
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N27) -/
#check @Center.Native.PeriodConvention.convertedShiftOne
#print axioms Center.Native.PeriodConvention.convertedShiftOne
#check @Center.Native.PeriodConvention.convertedShiftTwo
#print axioms Center.Native.PeriodConvention.convertedShiftTwo
#check @Center.Native.PeriodConvention.residueInvolution
#print axioms Center.Native.PeriodConvention.residueInvolution
#check @Center.Native.PeriodConvention.convertedLiftOne
#print axioms Center.Native.PeriodConvention.convertedLiftOne
#check @Center.Native.PeriodConvention.convertedLiftTwo
#print axioms Center.Native.PeriodConvention.convertedLiftTwo
#check @Center.Native.PeriodConvention.converted_lift_coordinates
#print axioms Center.Native.PeriodConvention.converted_lift_coordinates
#check @Center.Native.PeriodConvention.converted_lift_powers
#print axioms Center.Native.PeriodConvention.converted_lift_powers
#check @Center.Native.PeriodConvention.finite_marking_transport
#print axioms Center.Native.PeriodConvention.finite_marking_transport
#check @Center.Native.PeriodConvention.finite_charge_table
#print axioms Center.Native.PeriodConvention.finite_charge_table
#check @Center.Native.PeriodConvention.converted_finite_powers
#print axioms Center.Native.PeriodConvention.converted_finite_powers
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N28) -/
#check @Center.Native.PeriodConvention.convertedCuspShift
#print axioms Center.Native.PeriodConvention.convertedCuspShift
#check @Center.Native.PeriodConvention.convertedCuspLift
#print axioms Center.Native.PeriodConvention.convertedCuspLift
#check @Center.Native.PeriodConvention.converted_cusp_lift
#print axioms Center.Native.PeriodConvention.converted_cusp_lift
#check @Center.Native.PeriodConvention.affine_cusp_transport
#print axioms Center.Native.PeriodConvention.affine_cusp_transport
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N29) -/
#check @Center.Native.PeriodConvention.signed_deck_receipt
#print axioms Center.Native.PeriodConvention.signed_deck_receipt
#check @Center.Native.PeriodConvention.deck_character_transport
#print axioms Center.Native.PeriodConvention.deck_character_transport
#check @Center.Native.PeriodConvention.converted_deck_values
#print axioms Center.Native.PeriodConvention.converted_deck_values
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N30) -/
#check @Center.Native.PeriodConvention.transportedSplitting
#print axioms Center.Native.PeriodConvention.transportedSplitting
#check @Center.Native.PeriodConvention.noether_joint_transport
#print axioms Center.Native.PeriodConvention.noether_joint_transport
#check @Center.Native.PeriodConvention.transportedSplitting_eγ
#print axioms Center.Native.PeriodConvention.transportedSplitting_eγ
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N31) -/
#check @Center.Native.PeriodConvention.cuspImage
#print axioms Center.Native.PeriodConvention.cuspImage
#check @Center.Native.PeriodConvention.cuspCoinvariants
#print axioms Center.Native.PeriodConvention.cuspCoinvariants
#check @Center.Native.PeriodConvention.cuspCoinvariantCoordinates
#print axioms Center.Native.PeriodConvention.cuspCoinvariantCoordinates
#check @Center.Native.PeriodConvention.cuspCoinvariantCoordinates_mk
#print axioms Center.Native.PeriodConvention.cuspCoinvariantCoordinates_mk
#check @Center.Native.PeriodConvention.cuspImage_exact
#print axioms Center.Native.PeriodConvention.cuspImage_exact
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N32) -/
#check @Center.Native.PeriodConvention.rebaseMatrix
#print axioms Center.Native.PeriodConvention.rebaseMatrix
#check @Center.Native.PeriodConvention.windingTransport
#print axioms Center.Native.PeriodConvention.windingTransport
#check @Center.Native.PeriodConvention.windingTransport_mk
#print axioms Center.Native.PeriodConvention.windingTransport_mk
#check @Center.Native.PeriodConvention.winding_coordinates
#print axioms Center.Native.PeriodConvention.winding_coordinates
#check @Center.Native.PeriodConvention.boundary_section_transport
#print axioms Center.Native.PeriodConvention.boundary_section_transport
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N33) -/
#check @Center.Native.PeriodConvention.convertedMatrixInput
#print axioms Center.Native.PeriodConvention.convertedMatrixInput
#check @Center.Native.PeriodConvention.convertedPeriods
#print axioms Center.Native.PeriodConvention.convertedPeriods
#check @Center.Native.PeriodConvention.convertedQuotientFrame
#print axioms Center.Native.PeriodConvention.convertedQuotientFrame
#check @Center.Native.PeriodConvention.standardFibreAtlas
#print axioms Center.Native.PeriodConvention.standardFibreAtlas
#check @Center.Native.PeriodConvention.nativePeriodChart
#print axioms Center.Native.PeriodConvention.nativePeriodChart
#check @Center.Native.PeriodConvention.convertedPeriodChart
#print axioms Center.Native.PeriodConvention.convertedPeriodChart
#check @Center.Native.PeriodConvention.period_charts_apply
#print axioms Center.Native.PeriodConvention.period_charts_apply
#check @Center.Native.PeriodConvention.period_charts_biholomorphic
#print axioms Center.Native.PeriodConvention.period_charts_biholomorphic
#check @Center.Native.PeriodConvention.native_affine_coordinates
#print axioms Center.Native.PeriodConvention.native_affine_coordinates
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N34) -/
#check @Center.Native.PeriodConvention.upstairs_comparison
#print axioms Center.Native.PeriodConvention.upstairs_comparison
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N35) -/
#check @Center.Native.PeriodConvention.convertedDeckGroup
#print axioms Center.Native.PeriodConvention.convertedDeckGroup
#check @Center.Native.PeriodConvention.deckConjugacy
#print axioms Center.Native.PeriodConvention.deckConjugacy
#check @Center.Native.PeriodConvention.deckConjugacy_apply
#print axioms Center.Native.PeriodConvention.deckConjugacy_apply
#check @Center.Native.PeriodConvention.ConvertedOpen
#print axioms Center.Native.PeriodConvention.ConvertedOpen
#check @Center.Native.PeriodConvention.convertedOpenTopology
#print axioms Center.Native.PeriodConvention.convertedOpenTopology
#check @Center.Native.PeriodConvention.convertedMk
#print axioms Center.Native.PeriodConvention.convertedMk
#check @Center.Native.PeriodConvention.converted_quotient_topology
#print axioms Center.Native.PeriodConvention.converted_quotient_topology
#check @Center.Native.PeriodConvention.convertedDeck_holomorphic
#print axioms Center.Native.PeriodConvention.convertedDeck_holomorphic
#check @Center.Native.PeriodConvention.convertedOpenAtlas
#print axioms Center.Native.PeriodConvention.convertedOpenAtlas
#check @Center.Native.PeriodConvention.openComparison
#print axioms Center.Native.PeriodConvention.openComparison
#check @Center.Native.PeriodConvention.openComparison_mk
#print axioms Center.Native.PeriodConvention.openComparison_mk
#check @Center.Native.PeriodConvention.convertedProjection
#print axioms Center.Native.PeriodConvention.convertedProjection
#check @Center.Native.PeriodConvention.open_comparison_biholomorphic
#print axioms Center.Native.PeriodConvention.open_comparison_biholomorphic
#check @Center.Native.PeriodConvention.convertedDeckProjection
#print axioms Center.Native.PeriodConvention.convertedDeckProjection
#check @Center.Native.PeriodConvention.converted_exact_kernel
#print axioms Center.Native.PeriodConvention.converted_exact_kernel
#check @Center.Native.PeriodConvention.finiteNeighborhoodComparison
#print axioms Center.Native.PeriodConvention.finiteNeighborhoodComparison
#check @Center.Native.PeriodConvention.finiteNeighborhoodComparison_apply
#print axioms Center.Native.PeriodConvention.finiteNeighborhoodComparison_apply
#check @Center.Native.PeriodConvention.finiteNeighborhood_biholomorphic
#print axioms Center.Native.PeriodConvention.finiteNeighborhood_biholomorphic
#check @Center.Native.PeriodConvention.converted_generators
#print axioms Center.Native.PeriodConvention.converted_generators
#check @Center.Native.PeriodConvention.ConvertedFibre
#print axioms Center.Native.PeriodConvention.ConvertedFibre
#check @Center.Native.PeriodConvention.convertedFibreTopology
#print axioms Center.Native.PeriodConvention.convertedFibreTopology
#check @Center.Native.PeriodConvention.fibreComparison
#print axioms Center.Native.PeriodConvention.fibreComparison
#check @Center.Native.PeriodConvention.fibreComparison_apply
#print axioms Center.Native.PeriodConvention.fibreComparison_apply
#check @Center.Native.PeriodConvention.fibre_comparison_geometry
#print axioms Center.Native.PeriodConvention.fibre_comparison_geometry
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N36) -/
#check @Center.Native.PeriodConvention.rebased_upper_triple
#print axioms Center.Native.PeriodConvention.rebased_upper_triple
#check @Center.Native.PeriodConvention.rebased_algebra
#print axioms Center.Native.PeriodConvention.rebased_algebra
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N37) -/
#check @Center.Native.PeriodConvention.rebasedRemainder
#print axioms Center.Native.PeriodConvention.rebasedRemainder
#check @Center.Native.PeriodConvention.rebased_cusp_germ
#print axioms Center.Native.PeriodConvention.rebased_cusp_germ
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N38) -/
#check @Center.Native.PeriodConvention.generatorLog
#print axioms Center.Native.PeriodConvention.generatorLog
#check @Center.Native.PeriodConvention.logarithmic_signs
#print axioms Center.Native.PeriodConvention.logarithmic_signs
#check @Center.Native.PeriodConvention.generator_log_matrix
#print axioms Center.Native.PeriodConvention.generator_log_matrix
#check @Center.Native.PeriodConvention.converted_monodromy_signs
#print axioms Center.Native.PeriodConvention.converted_monodromy_signs
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N39) -/
#check @Center.Native.PeriodConvention.upperRowRestriction
#print axioms Center.Native.PeriodConvention.upperRowRestriction
#check @Center.Native.PeriodConvention.upperRowRestriction_apply
#print axioms Center.Native.PeriodConvention.upperRowRestriction_apply
#check @Center.Native.PeriodConvention.upper_presentation
#print axioms Center.Native.PeriodConvention.upper_presentation
#check @Center.Native.PeriodConvention.upper_presentation_unique
#print axioms Center.Native.PeriodConvention.upper_presentation_unique
#check @Center.Native.PeriodConvention.upper_presentation_pullback
#print axioms Center.Native.PeriodConvention.upper_presentation_pullback
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N40) -/
#check @Center.Native.PeriodConvention.parameter_transport
#print axioms Center.Native.PeriodConvention.parameter_transport
#check @Center.Native.PeriodConvention.cusp_limits
#print axioms Center.Native.PeriodConvention.cusp_limits
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N41) -/
#check @Center.Native.PeriodConvention.Dictionary
#print axioms Center.Native.PeriodConvention.Dictionary
#check @Center.Native.PeriodConvention.nativePeriodConventionDictionary
#print axioms Center.Native.PeriodConvention.nativePeriodConventionDictionary
#check @Center.Native.PeriodConvention.Dictionary.mk
#print axioms Center.Native.PeriodConvention.Dictionary.mk
#check @Center.Native.PeriodConvention.Dictionary.markingInvolution_identities
#print axioms Center.Native.PeriodConvention.Dictionary.markingInvolution_identities
#check @Center.Native.PeriodConvention.Dictionary.conversion_normalized
#print axioms Center.Native.PeriodConvention.Dictionary.conversion_normalized
#check @Center.Native.PeriodConvention.Dictionary.conversion_sign
#print axioms Center.Native.PeriodConvention.Dictionary.conversion_sign
#check @Center.Native.PeriodConvention.Dictionary.graphRegionHomeomorph_apply
#print axioms Center.Native.PeriodConvention.Dictionary.graphRegionHomeomorph_apply
#check @Center.Native.PeriodConvention.Dictionary.graphRegionHomeomorph_symm_apply
#print axioms Center.Native.PeriodConvention.Dictionary.graphRegionHomeomorph_symm_apply
#check @Center.Native.PeriodConvention.Dictionary.conversion_biholomorphic
#print axioms Center.Native.PeriodConvention.Dictionary.conversion_biholomorphic
#check @Center.Native.PeriodConvention.Dictionary.period_real_determinant
#print axioms Center.Native.PeriodConvention.Dictionary.period_real_determinant
#check @Center.Native.PeriodConvention.Dictionary.native_and_converted_transverse
#print axioms Center.Native.PeriodConvention.Dictionary.native_and_converted_transverse
#check @Center.Native.PeriodConvention.Dictionary.planes_annihilator
#print axioms Center.Native.PeriodConvention.Dictionary.planes_annihilator
#check @Center.Native.PeriodConvention.Dictionary.converted_kernel
#print axioms Center.Native.PeriodConvention.Dictionary.converted_kernel
#check @Center.Native.PeriodConvention.Dictionary.normalized_block_lagrangian
#print axioms Center.Native.PeriodConvention.Dictionary.normalized_block_lagrangian
#check @Center.Native.PeriodConvention.Dictionary.normalized_row_lagrangian
#print axioms Center.Native.PeriodConvention.Dictionary.normalized_row_lagrangian
#check @Center.Native.PeriodConvention.Dictionary.row_form_signature
#print axioms Center.Native.PeriodConvention.Dictionary.row_form_signature
#check @Center.Native.PeriodConvention.Dictionary.exterior_transport
#print axioms Center.Native.PeriodConvention.Dictionary.exterior_transport
#check @Center.Native.PeriodConvention.Dictionary.inverse_generator_covariance
#print axioms Center.Native.PeriodConvention.Dictionary.inverse_generator_covariance
#check @Center.Native.PeriodConvention.Dictionary.converted_plane_covariance
#print axioms Center.Native.PeriodConvention.Dictionary.converted_plane_covariance
#check @Center.Native.PeriodConvention.Dictionary.conversion_intertwines
#print axioms Center.Native.PeriodConvention.Dictionary.conversion_intertwines
#check @Center.Native.PeriodConvention.Dictionary.reversed_peripheral_word
#print axioms Center.Native.PeriodConvention.Dictionary.reversed_peripheral_word
#check @Center.Native.PeriodConvention.Dictionary.reversed_peripheral_coordinate
#print axioms Center.Native.PeriodConvention.Dictionary.reversed_peripheral_coordinate
#check @Center.Native.PeriodConvention.Dictionary.finite_marking_transport
#print axioms Center.Native.PeriodConvention.Dictionary.finite_marking_transport
#check @Center.Native.PeriodConvention.Dictionary.finite_charge_table
#print axioms Center.Native.PeriodConvention.Dictionary.finite_charge_table
#check @Center.Native.PeriodConvention.Dictionary.converted_finite_powers
#print axioms Center.Native.PeriodConvention.Dictionary.converted_finite_powers
#check @Center.Native.PeriodConvention.Dictionary.converted_lift_coordinates
#print axioms Center.Native.PeriodConvention.Dictionary.converted_lift_coordinates
#check @Center.Native.PeriodConvention.Dictionary.converted_lift_powers
#print axioms Center.Native.PeriodConvention.Dictionary.converted_lift_powers
#check @Center.Native.PeriodConvention.Dictionary.affine_cusp_transport
#print axioms Center.Native.PeriodConvention.Dictionary.affine_cusp_transport
#check @Center.Native.PeriodConvention.Dictionary.converted_cusp_lift
#print axioms Center.Native.PeriodConvention.Dictionary.converted_cusp_lift
#check @Center.Native.PeriodConvention.Dictionary.signed_deck_receipt
#print axioms Center.Native.PeriodConvention.Dictionary.signed_deck_receipt
#check @Center.Native.PeriodConvention.Dictionary.deck_character_transport
#print axioms Center.Native.PeriodConvention.Dictionary.deck_character_transport
#check @Center.Native.PeriodConvention.Dictionary.converted_deck_values
#print axioms Center.Native.PeriodConvention.Dictionary.converted_deck_values
#check @Center.Native.PeriodConvention.Dictionary.noether_joint_transport
#print axioms Center.Native.PeriodConvention.Dictionary.noether_joint_transport
#check @Center.Native.PeriodConvention.Dictionary.transportedSplitting_eγ
#print axioms Center.Native.PeriodConvention.Dictionary.transportedSplitting_eγ
#check @Center.Native.PeriodConvention.Dictionary.cuspImage_exact
#print axioms Center.Native.PeriodConvention.Dictionary.cuspImage_exact
#check @Center.Native.PeriodConvention.Dictionary.cuspCoinvariantCoordinates_mk
#print axioms Center.Native.PeriodConvention.Dictionary.cuspCoinvariantCoordinates_mk
#check @Center.Native.PeriodConvention.Dictionary.windingTransport_mk
#print axioms Center.Native.PeriodConvention.Dictionary.windingTransport_mk
#check @Center.Native.PeriodConvention.Dictionary.winding_coordinates
#print axioms Center.Native.PeriodConvention.Dictionary.winding_coordinates
#check @Center.Native.PeriodConvention.Dictionary.boundary_section_transport
#print axioms Center.Native.PeriodConvention.Dictionary.boundary_section_transport
#check @Center.Native.PeriodConvention.Dictionary.period_charts_apply
#print axioms Center.Native.PeriodConvention.Dictionary.period_charts_apply
#check @Center.Native.PeriodConvention.Dictionary.period_charts_biholomorphic
#print axioms Center.Native.PeriodConvention.Dictionary.period_charts_biholomorphic
#check @Center.Native.PeriodConvention.Dictionary.native_affine_coordinates
#print axioms Center.Native.PeriodConvention.Dictionary.native_affine_coordinates
#check @Center.Native.PeriodConvention.Dictionary.upstairs_comparison
#print axioms Center.Native.PeriodConvention.Dictionary.upstairs_comparison
#check @Center.Native.PeriodConvention.Dictionary.openComparison_mk
#print axioms Center.Native.PeriodConvention.Dictionary.openComparison_mk
#check @Center.Native.PeriodConvention.Dictionary.open_comparison_biholomorphic
#print axioms Center.Native.PeriodConvention.Dictionary.open_comparison_biholomorphic
#check @Center.Native.PeriodConvention.Dictionary.converted_exact_kernel
#print axioms Center.Native.PeriodConvention.Dictionary.converted_exact_kernel
#check @Center.Native.PeriodConvention.Dictionary.converted_generators
#print axioms Center.Native.PeriodConvention.Dictionary.converted_generators
#check @Center.Native.PeriodConvention.Dictionary.fibre_comparison_geometry
#print axioms Center.Native.PeriodConvention.Dictionary.fibre_comparison_geometry
#check @Center.Native.PeriodConvention.Dictionary.rebased_upper_triple
#print axioms Center.Native.PeriodConvention.Dictionary.rebased_upper_triple
#check @Center.Native.PeriodConvention.Dictionary.rebased_algebra
#print axioms Center.Native.PeriodConvention.Dictionary.rebased_algebra
#check @Center.Native.PeriodConvention.Dictionary.rebased_cusp_germ
#print axioms Center.Native.PeriodConvention.Dictionary.rebased_cusp_germ
#check @Center.Native.PeriodConvention.Dictionary.logarithmic_signs
#print axioms Center.Native.PeriodConvention.Dictionary.logarithmic_signs
#check @Center.Native.PeriodConvention.Dictionary.generator_log_matrix
#print axioms Center.Native.PeriodConvention.Dictionary.generator_log_matrix
#check @Center.Native.PeriodConvention.Dictionary.converted_monodromy_signs
#print axioms Center.Native.PeriodConvention.Dictionary.converted_monodromy_signs
#check @Center.Native.PeriodConvention.Dictionary.upperRowRestriction_apply
#print axioms Center.Native.PeriodConvention.Dictionary.upperRowRestriction_apply
#check @Center.Native.PeriodConvention.Dictionary.upper_presentation
#print axioms Center.Native.PeriodConvention.Dictionary.upper_presentation
#check @Center.Native.PeriodConvention.Dictionary.upper_presentation_unique
#print axioms Center.Native.PeriodConvention.Dictionary.upper_presentation_unique
#check @Center.Native.PeriodConvention.Dictionary.parameter_transport
#print axioms Center.Native.PeriodConvention.Dictionary.parameter_transport
#check @Center.Native.PeriodConvention.Dictionary.cusp_limits
#print axioms Center.Native.PeriodConvention.Dictionary.cusp_limits
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N42) -/
#check @Center.Native.PeriodConvention.admissible_shifted_supplier
#print axioms Center.Native.PeriodConvention.admissible_shifted_supplier
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N43) -/
#check @Center.Native.PeriodConvention.full_kernel_supplier
#print axioms Center.Native.PeriodConvention.full_kernel_supplier
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N44) -/
#check @Center.Native.PeriodConvention.nativeQuotientFactor
#print axioms Center.Native.PeriodConvention.nativeQuotientFactor
#check @Center.Native.PeriodConvention.native_normalized_quotient
#print axioms Center.Native.PeriodConvention.native_normalized_quotient
#check @Center.Native.PeriodConvention.native_carrier_duality
#print axioms Center.Native.PeriodConvention.native_carrier_duality
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N45) -/
#check @Center.Native.PeriodConvention.nativeComplexStructureMatrix
#print axioms Center.Native.PeriodConvention.nativeComplexStructureMatrix
#check @Center.Native.PeriodConvention.native_signatures
#print axioms Center.Native.PeriodConvention.native_signatures
#check @Center.Native.PeriodConvention.nativeComplexStructure_coordinates
#print axioms Center.Native.PeriodConvention.nativeComplexStructure_coordinates
/-! ## Period convention dictionary, `Center.Native.Algebra.PeriodConvention` (K7 N46) -/
#check @Center.Native.PeriodConvention.regularLocusAtlas
#print axioms Center.Native.PeriodConvention.regularLocusAtlas
#check @Center.Native.PeriodConvention.regularBaseAtlas
#print axioms Center.Native.PeriodConvention.regularBaseAtlas
#check @Center.Native.PeriodConvention.regular_atlas_compatibility
#print axioms Center.Native.PeriodConvention.regular_atlas_compatibility
#check @Center.Native.PeriodConvention.regularCoarseCoordinate
#print axioms Center.Native.PeriodConvention.regularCoarseCoordinate
#check @Center.Native.PeriodConvention.regularCoarseCoordinate_apply
#print axioms Center.Native.PeriodConvention.regularCoarseCoordinate_apply
#check @Center.Native.PeriodConvention.native_surface_supplier
#print axioms Center.Native.PeriodConvention.native_surface_supplier
/-! ## The two presentations of the regular quotient base -/
#check @Center.Native.regularBaseHomeo
#print axioms Center.Native.regularBaseHomeo
#check @Center.Native.regularMkOpen_eq
#print axioms Center.Native.regularMkOpen_eq
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N28) -/
#check @Center.Native.ThetaRecognition.period
#print axioms Center.Native.ThetaRecognition.period
#check @Center.Native.ThetaRecognition.coarse
#print axioms Center.Native.ThetaRecognition.coarse
#check @Center.Native.ThetaRecognition.NativeHol
#print axioms Center.Native.ThetaRecognition.NativeHol
#check @Center.Native.ThetaRecognition.nativeQuotient
#print axioms Center.Native.ThetaRecognition.nativeQuotient
#check @Center.Native.ThetaRecognition.nativeQuotient_coordinate
#print axioms Center.Native.ThetaRecognition.nativeQuotient_coordinate
#check @Center.Native.ThetaRecognition.nativeQuotient_marking
#print axioms Center.Native.ThetaRecognition.nativeQuotient_marking
#check @Center.Native.ThetaRecognition.scalar_input
#print axioms Center.Native.ThetaRecognition.scalar_input
#check @Center.Native.ThetaRecognition.scalar_finite_input
#print axioms Center.Native.ThetaRecognition.scalar_finite_input
#check @Center.Native.ThetaRecognition.ScalarCuspData
#print axioms Center.Native.ThetaRecognition.ScalarCuspData
#check @Center.Native.ThetaRecognition.ScalarCuspData.mk
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.mk
#check @Center.Native.ThetaRecognition.ScalarCuspData.radius
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.radius
#check @Center.Native.ThetaRecognition.ScalarCuspData.radius_pos
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.radius_pos
#check @Center.Native.ThetaRecognition.ScalarCuspData.height
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.height
#check @Center.Native.ThetaRecognition.ScalarCuspData.leading
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.leading
#check @Center.Native.ThetaRecognition.ScalarCuspData.leading_ne_zero
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.leading_ne_zero
#check @Center.Native.ThetaRecognition.ScalarCuspData.h
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.h
#check @Center.Native.ThetaRecognition.ScalarCuspData.tail
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.tail
#check @Center.Native.ThetaRecognition.ScalarCuspData.unit
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.unit
#check @Center.Native.ThetaRecognition.ScalarCuspData.h_analytic
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.h_analytic
#check @Center.Native.ThetaRecognition.ScalarCuspData.tail_analytic
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.tail_analytic
#check @Center.Native.ThetaRecognition.ScalarCuspData.unit_analytic
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.unit_analytic
#check @Center.Native.ThetaRecognition.ScalarCuspData.unit_ne_zero
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.unit_ne_zero
#check @Center.Native.ThetaRecognition.ScalarCuspData.expansion
#print axioms Center.Native.ThetaRecognition.ScalarCuspData.expansion
#check @Center.Native.ThetaRecognition.scalarCuspData_exists
#print axioms Center.Native.ThetaRecognition.scalarCuspData_exists
#check @Center.Native.ThetaRecognition.scalarCuspData
#print axioms Center.Native.ThetaRecognition.scalarCuspData
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N29) -/
#check @Center.Native.ThetaRecognition.firstAffine
#print axioms Center.Native.ThetaRecognition.firstAffine
#check @Center.Native.ThetaRecognition.secondAffine
#print axioms Center.Native.ThetaRecognition.secondAffine
#check @Center.Native.ThetaRecognition.shifted
#print axioms Center.Native.ThetaRecognition.shifted
#check @Center.Native.ThetaRecognition.affine_input
#print axioms Center.Native.ThetaRecognition.affine_input
#check @Center.Native.ThetaRecognition.affine_laws
#print axioms Center.Native.ThetaRecognition.affine_laws
#check @Center.Native.ThetaRecognition.selected_family
#print axioms Center.Native.ThetaRecognition.selected_family
#check @Center.Native.ThetaRecognition.AffineCuspData
#print axioms Center.Native.ThetaRecognition.AffineCuspData
#check @Center.Native.ThetaRecognition.AffineCuspData.mk
#print axioms Center.Native.ThetaRecognition.AffineCuspData.mk
#check @Center.Native.ThetaRecognition.AffineCuspData.toScalarCuspData
#print axioms Center.Native.ThetaRecognition.AffineCuspData.toScalarCuspData
#check @Center.Native.ThetaRecognition.AffineCuspData.m
#print axioms Center.Native.ThetaRecognition.AffineCuspData.m
#check @Center.Native.ThetaRecognition.AffineCuspData.b
#print axioms Center.Native.ThetaRecognition.AffineCuspData.b
#check @Center.Native.ThetaRecognition.AffineCuspData.m_analytic
#print axioms Center.Native.ThetaRecognition.AffineCuspData.m_analytic
#check @Center.Native.ThetaRecognition.AffineCuspData.b_analytic
#print axioms Center.Native.ThetaRecognition.AffineCuspData.b_analytic
#check @Center.Native.ThetaRecognition.AffineCuspData.b_zero
#print axioms Center.Native.ThetaRecognition.AffineCuspData.b_zero
#check @Center.Native.ThetaRecognition.AffineCuspData.affine_expansion
#print axioms Center.Native.ThetaRecognition.AffineCuspData.affine_expansion
#check @Center.Native.ThetaRecognition.affineCuspData_exists
#print axioms Center.Native.ThetaRecognition.affineCuspData_exists
#check @Center.Native.ThetaRecognition.cuspData
#print axioms Center.Native.ThetaRecognition.cuspData
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N30) -/
#check @Center.Native.ThetaRecognition.periodMatrix
#print axioms Center.Native.ThetaRecognition.periodMatrix
#check @Center.Native.ThetaRecognition.periodPlane
#print axioms Center.Native.ThetaRecognition.periodPlane
#check @Center.Native.ThetaRecognition.periodPlane_eq_supplier
#print axioms Center.Native.ThetaRecognition.periodPlane_eq_supplier
#check @Center.Native.ThetaRecognition.selected_plane
#print axioms Center.Native.ThetaRecognition.selected_plane
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N31) -/
#check @Center.Native.ThetaRecognition.native_peripheral
#print axioms Center.Native.ThetaRecognition.native_peripheral
#check @Center.Native.ThetaRecognition.native_composition
#print axioms Center.Native.ThetaRecognition.native_composition
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N32) -/
#check @Center.Native.ThetaRecognition.derivativeRatio_exists
#print axioms Center.Native.ThetaRecognition.derivativeRatio_exists
#check @Center.Native.ThetaRecognition.derivativeRatio
#print axioms Center.Native.ThetaRecognition.derivativeRatio
#check @Center.Native.ThetaRecognition.auxiliary
#print axioms Center.Native.ThetaRecognition.auxiliary
#check @Center.Native.ThetaRecognition.auxiliary_holomorphic
#print axioms Center.Native.ThetaRecognition.auxiliary_holomorphic
#check @Center.Native.ThetaRecognition.auxiliary_generator_laws
#print axioms Center.Native.ThetaRecognition.auxiliary_generator_laws
#check @Center.Native.ThetaRecognition.auxiliary_divisor
#print axioms Center.Native.ThetaRecognition.auxiliary_divisor
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N33) -/
#check @Center.Native.ThetaRecognition.cuspAuxiliary
#print axioms Center.Native.ThetaRecognition.cuspAuxiliary
#check @Center.Native.ThetaRecognition.auxiliary_cusp
#print axioms Center.Native.ThetaRecognition.auxiliary_cusp
#check @Center.Native.ThetaRecognition.auxiliary_peripheral
#print axioms Center.Native.ThetaRecognition.auxiliary_peripheral
#check @Center.Native.ThetaRecognition.cusp_parameter_derivatives
#print axioms Center.Native.ThetaRecognition.cusp_parameter_derivatives
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N34) -/
#check @Center.Native.ThetaRecognition.native_weight_two_orders
#print axioms Center.Native.ThetaRecognition.native_weight_two_orders
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N44) -/
#check @Center.Native.ThetaRecognition.discriminant
#print axioms Center.Native.ThetaRecognition.discriminant
#check @Center.Native.ThetaRecognition.discriminant_shift
#print axioms Center.Native.ThetaRecognition.discriminant_shift
#check @Center.Native.ThetaRecognition.discriminant_invariant
#print axioms Center.Native.ThetaRecognition.discriminant_invariant
#check @Center.Native.ThetaRecognition.discriminant_coarse
#print axioms Center.Native.ThetaRecognition.discriminant_coarse
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N45) -/
#check @Center.Native.ThetaRecognition.discriminant_cusp
#print axioms Center.Native.ThetaRecognition.discriminant_cusp
#check @Center.Native.ThetaRecognition.minimum_exists
#print axioms Center.Native.ThetaRecognition.minimum_exists
#check @Center.Native.ThetaRecognition.minimum
#print axioms Center.Native.ThetaRecognition.minimum
#check @Center.Native.ThetaRecognition.admissible_iff
#print axioms Center.Native.ThetaRecognition.admissible_iff
#check @Center.Native.ThetaRecognition.admissible_supplier_iff
#print axioms Center.Native.ThetaRecognition.admissible_supplier_iff
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N47) -/
#check @Center.Native.ThetaRecognition.periodPlane_injective
#print axioms Center.Native.ThetaRecognition.periodPlane_injective
#check @Center.Native.ThetaRecognition.cusp_constant_recovery
#print axioms Center.Native.ThetaRecognition.cusp_constant_recovery
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N35) -/
#check @Center.Native.ThetaRecognition.phi
#print axioms Center.Native.ThetaRecognition.phi
#check @Center.Native.ThetaRecognition.phi_holomorphic
#print axioms Center.Native.ThetaRecognition.phi_holomorphic
#check @Center.Native.ThetaRecognition.phi_invariant
#print axioms Center.Native.ThetaRecognition.phi_invariant
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N36) -/
#check @Center.Native.ThetaRecognition.cuspPhi
#print axioms Center.Native.ThetaRecognition.cuspPhi
#check @Center.Native.ThetaRecognition.phi_cusp
#print axioms Center.Native.ThetaRecognition.phi_cusp
#check @Center.Native.ThetaRecognition.phi_sphere_extension
#print axioms Center.Native.ThetaRecognition.phi_sphere_extension
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N37) -/
#check @Center.Native.ThetaRecognition.phi_constant
#print axioms Center.Native.ThetaRecognition.phi_constant
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N38) -/
#check @Center.Native.ThetaRecognition.affine_square_point
#print axioms Center.Native.ThetaRecognition.affine_square_point
#check @Center.Native.ThetaRecognition.phi_ne_zero
#print axioms Center.Native.ThetaRecognition.phi_ne_zero
#check @Center.Native.ThetaRecognition.native_lattice_avoidance
#print axioms Center.Native.ThetaRecognition.native_lattice_avoidance
#check @Center.Native.ThetaRecognition.cusp_sine_ne_zero
#print axioms Center.Native.ThetaRecognition.cusp_sine_ne_zero
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N39) -/
#check @Center.Native.ThetaRecognition.weightTwo
#print axioms Center.Native.ThetaRecognition.weightTwo
#check @Center.Native.ThetaRecognition.weightTwo_holomorphic
#print axioms Center.Native.ThetaRecognition.weightTwo_holomorphic
#check @Center.Native.ThetaRecognition.weightTwo_generator_laws
#print axioms Center.Native.ThetaRecognition.weightTwo_generator_laws
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N40) -/
#check @Center.Native.ThetaRecognition.weightTwo_peripheral
#print axioms Center.Native.ThetaRecognition.weightTwo_peripheral
#check @Center.Native.ThetaRecognition.weightTwo_cusp
#print axioms Center.Native.ThetaRecognition.weightTwo_cusp
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N41) -/
#check @Center.Native.ThetaRecognition.native_vanishing_hypotheses
#print axioms Center.Native.ThetaRecognition.native_vanishing_hypotheses
#check @Center.Native.ThetaRecognition.native_product_invariant
#print axioms Center.Native.ThetaRecognition.native_product_invariant
#check @Center.Native.ThetaRecognition.native_product_orders
#print axioms Center.Native.ThetaRecognition.native_product_orders
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N42) -/
#check @Center.Native.ThetaRecognition.native_weierstrass_zero
#print axioms Center.Native.ThetaRecognition.native_weierstrass_zero
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N43) -/
#check @Center.Native.ThetaRecognition.scalarFactor
#print axioms Center.Native.ThetaRecognition.scalarFactor
#check @Center.Native.ThetaRecognition.psi
#print axioms Center.Native.ThetaRecognition.psi
#check @Center.Native.ThetaRecognition.cusp_sine_square
#print axioms Center.Native.ThetaRecognition.cusp_sine_square
#check @Center.Native.ThetaRecognition.scalarFactor_value
#print axioms Center.Native.ThetaRecognition.scalarFactor_value
#check @Center.Native.ThetaRecognition.scalarFactor_pos
#print axioms Center.Native.ThetaRecognition.scalarFactor_pos
#check @Center.Native.ThetaRecognition.psi_formula
#print axioms Center.Native.ThetaRecognition.psi_formula
#check @Center.Native.ThetaRecognition.native_theta_identity
#print axioms Center.Native.ThetaRecognition.native_theta_identity
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N46) -/
#check @Center.Native.ThetaRecognition.scalarRegion
#print axioms Center.Native.ThetaRecognition.scalarRegion
#check @Center.Native.ThetaRecognition.logarithmicLift
#print axioms Center.Native.ThetaRecognition.logarithmicLift
#check @Center.Native.ThetaRecognition.scalar_image
#print axioms Center.Native.ThetaRecognition.scalar_image
#check @Center.Native.ThetaRecognition.scalar_fibres
#print axioms Center.Native.ThetaRecognition.scalar_fibres
#check @Center.Native.ThetaRecognition.logarithmic_dictionary
#print axioms Center.Native.ThetaRecognition.logarithmic_dictionary
#check @Center.Native.ThetaRecognition.logarithmic_integer
#print axioms Center.Native.ThetaRecognition.logarithmic_integer
#check @Center.Native.ThetaRecognition.scalar_no_section
#print axioms Center.Native.ThetaRecognition.scalar_no_section
#check @Center.Native.ThetaRecognition.scalar_universal_cover
#print axioms Center.Native.ThetaRecognition.scalar_universal_cover
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N48) -/
#check @Center.Native.ThetaRecognition.converted
#print axioms Center.Native.ThetaRecognition.converted
#check @Center.Native.ThetaRecognition.converted_sign
#print axioms Center.Native.ThetaRecognition.converted_sign
#check @Center.Native.ThetaRecognition.converted_weierstrass
#print axioms Center.Native.ThetaRecognition.converted_weierstrass
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N49) -/
#check @Center.Native.ThetaRecognition.converted_theta
#print axioms Center.Native.ThetaRecognition.converted_theta
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N50) -/
#check @Center.Native.ThetaRecognition.converted_eq_dictionary
#print axioms Center.Native.ThetaRecognition.converted_eq_dictionary
#check @Center.Native.ThetaRecognition.marking_dictionary
#print axioms Center.Native.ThetaRecognition.marking_dictionary
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N51) -/
#check @Center.Native.ThetaRecognition.converted_marked_identities
#print axioms Center.Native.ThetaRecognition.converted_marked_identities
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N52) -/
#check @Center.Native.ThetaRecognition.selected_marked_period_receipt
#print axioms Center.Native.ThetaRecognition.selected_marked_period_receipt
/-! ## Theta recognition, `Center.Native.Algebra.ThetaRecognition` (K8 N53) -/
#check @Center.Native.ThetaRecognition.period_function_interface
#print axioms Center.Native.ThetaRecognition.period_function_interface
/-! ## Regular universal cover and period pullback -/
#check @Center.Native.PeriodConvention.UniversalRegular
#print axioms Center.Native.PeriodConvention.UniversalRegular
#check @Center.Native.PeriodConvention.universalRegularTopology
#print axioms Center.Native.PeriodConvention.universalRegularTopology
#check @Center.Native.PeriodConvention.universalRegularAtlas
#print axioms Center.Native.PeriodConvention.universalRegularAtlas
#check @Center.Native.PeriodConvention.regularIntermediate
#print axioms Center.Native.PeriodConvention.regularIntermediate
#check @Center.Native.PeriodConvention.regularEndpoint
#print axioms Center.Native.PeriodConvention.regularEndpoint
#check @Center.Native.PeriodConvention.three_covers
#print axioms Center.Native.PeriodConvention.three_covers
#check @Center.Native.PeriodConvention.pulledNativeTriple
#print axioms Center.Native.PeriodConvention.pulledNativeTriple
#check @Center.Native.PeriodConvention.marked_period_pullback
#print axioms Center.Native.PeriodConvention.marked_period_pullback
/-! ## Marked positive regular meridians -/
#check @Center.Native.PeriodConvention.positive_regular_meridian_endpoints
#print axioms Center.Native.PeriodConvention.positive_regular_meridian_endpoints
#check @Center.Native.PeriodConvention.marked_regular_meridians
#print axioms Center.Native.PeriodConvention.marked_regular_meridians
/-! ## `Center.Native.Complex.FixedCarrierTopology` -/
#check @Center.Native.Complex.FixedCarrier.E₃
#print axioms Center.Native.Complex.FixedCarrier.E₃
#check @Center.Native.Complex.FixedCarrier.native_topology_projection
#print axioms Center.Native.Complex.FixedCarrier.native_topology_projection
/-! ## `Center.Native.Complex.MarkedPeriods` -/
#check @Center.Native.Complex.FixedCarrier.MarkedPeriod
#print axioms Center.Native.Complex.FixedCarrier.MarkedPeriod
#check @Center.Native.Complex.FixedCarrier.MarkedPeriod.mk
#print axioms Center.Native.Complex.FixedCarrier.MarkedPeriod.mk
#check @Center.Native.Complex.FixedCarrier.MarkedPeriod.input
#print axioms Center.Native.Complex.FixedCarrier.MarkedPeriod.input
#check @Center.Native.Complex.FixedCarrier.MarkedPeriod.radius
#print axioms Center.Native.Complex.FixedCarrier.MarkedPeriod.radius
#check @Center.Native.Complex.FixedCarrier.MarkedPeriod.positive
#print axioms Center.Native.Complex.FixedCarrier.MarkedPeriod.positive
#check @Center.Native.Complex.FixedCarrier.MarkedPeriod.less_one
#print axioms Center.Native.Complex.FixedCarrier.MarkedPeriod.less_one
#check @Center.Native.Complex.FixedCarrier.MarkedPeriod.correction
#print axioms Center.Native.Complex.FixedCarrier.MarkedPeriod.correction
#check @Center.Native.Complex.FixedCarrier.MarkedPeriod.holomorphic
#print axioms Center.Native.Complex.FixedCarrier.MarkedPeriod.holomorphic
#check @Center.Native.Complex.FixedCarrier.MarkedPeriod.frame
#print axioms Center.Native.Complex.FixedCarrier.MarkedPeriod.frame
#check @Center.Native.Complex.FixedCarrier.MarkedPeriod.frame_formula
#print axioms Center.Native.Complex.FixedCarrier.MarkedPeriod.frame_formula
#check @Center.Native.Complex.FixedCarrier.MarkedPeriod.kernel
#print axioms Center.Native.Complex.FixedCarrier.MarkedPeriod.kernel
#check @Center.Native.Complex.FixedCarrier.constructedMarkedPeriod
#print axioms Center.Native.Complex.FixedCarrier.constructedMarkedPeriod
#check @Center.Native.Complex.FixedCarrier.constructedMarkedPeriod_input
#print axioms Center.Native.Complex.FixedCarrier.constructedMarkedPeriod_input
#check @Center.Native.Complex.FixedCarrier.marked_common_radius
#print axioms Center.Native.Complex.FixedCarrier.marked_common_radius
#check @Center.Native.Complex.FixedCarrier.marked_frame_nondegenerate
#print axioms Center.Native.Complex.FixedCarrier.marked_frame_nondegenerate
#check @Center.Native.Complex.FixedCarrier.marked_frame_covariance
#print axioms Center.Native.Complex.FixedCarrier.marked_frame_covariance
#check @Center.Native.Complex.FixedCarrier.constructedMarkedPeriod_frame
#print axioms Center.Native.Complex.FixedCarrier.constructedMarkedPeriod_frame
#check @Center.Native.Complex.FixedCarrier.selectedParameter
#print axioms Center.Native.Complex.FixedCarrier.selectedParameter
#check @Center.Native.Complex.FixedCarrier.selectedParameter_admissible
#print axioms Center.Native.Complex.FixedCarrier.selectedParameter_admissible
/-! ## `Center.Native.Complex.PeriodicFan` -/
#check @Center.Native.Complex.FixedCarrier.signedNativePeriodicFan
#print axioms Center.Native.Complex.FixedCarrier.signedNativePeriodicFan
#check @Center.Native.Complex.FixedCarrier.signedNativePeriodicFan_spec
#print axioms Center.Native.Complex.FixedCarrier.signedNativePeriodicFan_spec
/-! ## `Center.Native.Complex.MarkedOpenCenter` -/
#check @Center.Native.Complex.FixedCarrier.markedOpenAtlas
#print axioms Center.Native.Complex.FixedCarrier.markedOpenAtlas
#check @Center.Native.Complex.FixedCarrier.markedOpenAtlas_eq
#print axioms Center.Native.Complex.FixedCarrier.markedOpenAtlas_eq
#check @Center.Native.Complex.FixedCarrier.markedOpen_projection
#print axioms Center.Native.Complex.FixedCarrier.markedOpen_projection
/-! ## `Center.Native.Complex.RestrictedCover` -/
#check @Center.Native.Complex.FixedCarrier.smallCap
#print axioms Center.Native.Complex.FixedCarrier.smallCap
#check @Center.Native.Complex.FixedCarrier.smallOverlap
#print axioms Center.Native.Complex.FixedCarrier.smallOverlap
#check @Center.Native.Complex.FixedCarrier.smallEnd
#print axioms Center.Native.Complex.FixedCarrier.smallEnd
#check @Center.Native.Complex.FixedCarrier.smallCollar
#print axioms Center.Native.Complex.FixedCarrier.smallCollar
#check @Center.Native.Complex.FixedCarrier.smallInclusion
#print axioms Center.Native.Complex.FixedCarrier.smallInclusion
#check @Center.Native.Complex.FixedCarrier.smallCover
#print axioms Center.Native.Complex.FixedCarrier.smallCover
/-! ## `Center.Native.Complex.MarkedCompactBase` -/
#check @Center.Native.Complex.FixedCarrier.markedCompactBaseAtlas
#print axioms Center.Native.Complex.FixedCarrier.markedCompactBaseAtlas
#check @Center.Native.Complex.FixedCarrier.marked_compact_inclusion
#print axioms Center.Native.Complex.FixedCarrier.marked_compact_inclusion
#check @Center.Native.Complex.FixedCarrier.markedCompactBase_unique
#print axioms Center.Native.Complex.FixedCarrier.markedCompactBase_unique
/-! ## `Center.Native.Complex.CuspAttachment` (C5-N16a) -/
#check @Center.Native.Complex.CuspFilling.nativeEndOpen
#print axioms Center.Native.Complex.CuspFilling.nativeEndOpen
#check @Center.Native.Complex.CuspFilling.nativeEndOpen_exists_rep
#print axioms Center.Native.Complex.CuspFilling.nativeEndOpen_exists_rep
#check @Center.Native.Complex.CuspFilling.nativeEndOpen_mk_mem
#print axioms Center.Native.Complex.CuspFilling.nativeEndOpen_mk_mem
#check @Center.Native.Complex.CuspFilling.cuspExponential_norm_lt
#print axioms Center.Native.Complex.CuspFilling.cuspExponential_norm_lt
/-! ## `Center.Native.Complex.CuspAttachment` (C5-N16) -/
#check @Center.Native.Complex.CuspFilling.NativeAttachment
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment
#check @Center.Native.Complex.CuspFilling.NativeAttachment.mk
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.mk
#check @Center.Native.Complex.CuspFilling.NativeAttachment.filling
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.filling
#check @Center.Native.Complex.CuspFilling.NativeAttachment.radius
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.radius
#check @Center.Native.Complex.CuspFilling.NativeAttachment.positive
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.positive
#check @Center.Native.Complex.CuspFilling.NativeAttachment.less_one
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.less_one
#check @Center.Native.Complex.CuspFilling.NativeAttachment.common_radius
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.common_radius
#check @Center.Native.Complex.CuspFilling.NativeAttachment.nonempty_divisor
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.nonempty_divisor
#check @Center.Native.Complex.CuspFilling.NativeAttachment.map
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.map
#check @Center.Native.Complex.CuspFilling.NativeAttachment.holomorphic
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.holomorphic
#check @Center.Native.Complex.CuspFilling.NativeAttachment.projection
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.projection
#check @Center.Native.Complex.CuspFilling.NativeAttachment.projection_holomorphic
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.projection_holomorphic
#check @Center.Native.Complex.CuspFilling.NativeAttachment.projection_zero
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.projection_zero
#check @Center.Native.Complex.CuspFilling.NativeAttachment.over_base
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.over_base
#check @Center.Native.Complex.CuspFilling.NativeAttachment.exponential
#print axioms Center.Native.Complex.CuspFilling.NativeAttachment.exponential
#check @Center.Native.Complex.CuspFilling.NativeCompletion
#print axioms Center.Native.Complex.CuspFilling.NativeCompletion
#check @Center.Native.Complex.CuspFilling.nativeCompletionTopology
#print axioms Center.Native.Complex.CuspFilling.nativeCompletionTopology
#check @Center.Native.Complex.CuspFilling.completionProjection
#print axioms Center.Native.Complex.CuspFilling.completionProjection
#check @Center.Native.Complex.CuspFilling.completionAtlas
#print axioms Center.Native.Complex.CuspFilling.completionAtlas
#check @Center.Native.Complex.CuspFilling.completionAtlas_spec
#print axioms Center.Native.Complex.CuspFilling.completionAtlas_spec
#check @Center.Native.Complex.CuspFilling.native_attachment_exists
#print axioms Center.Native.Complex.CuspFilling.native_attachment_exists
#check @Center.Native.Complex.CuspFilling.nativePeriodicFan
#print axioms Center.Native.Complex.CuspFilling.nativePeriodicFan
#check @Center.Native.Complex.CuspFilling.nativeCorrection
#print axioms Center.Native.Complex.CuspFilling.nativeCorrection
#check @Center.Native.Complex.CuspFilling.nativeFilling
#print axioms Center.Native.Complex.CuspFilling.nativeFilling
#check @Center.Native.Complex.CuspFilling.nativeFilling_punctured
#print axioms Center.Native.Complex.CuspFilling.nativeFilling_punctured
#check @Center.Native.Complex.CuspFilling.cuspChartHeight
#print axioms Center.Native.Complex.CuspFilling.cuspChartHeight
#check @Center.Native.Complex.CuspFilling.attachmentRadius
#print axioms Center.Native.Complex.CuspFilling.attachmentRadius
#check @Center.Native.Complex.CuspFilling.attachmentRadius_spec
#print axioms Center.Native.Complex.CuspFilling.attachmentRadius_spec
#check @Center.Native.Complex.CuspFilling.nativeAttachmentOf
#print axioms Center.Native.Complex.CuspFilling.nativeAttachmentOf
#check @Center.Native.Complex.nativeRealRay
#print axioms Center.Native.Complex.nativeRealRay
#check @Center.Native.Complex.nativeRayCone
#print axioms Center.Native.Complex.nativeRayCone
#check @Center.Native.Complex.nativeRayCone_faceCone
#print axioms Center.Native.Complex.nativeRayCone_faceCone
#check @Center.Native.Complex.nativeRayPair
#print axioms Center.Native.Complex.nativeRayPair
#check @Center.Native.Complex.nativeRayDual_pair
#print axioms Center.Native.Complex.nativeRayDual_pair
#check @Center.Native.Complex.nativeRayCone_isFace
#print axioms Center.Native.Complex.nativeRayCone_isFace
#check @Center.Native.Complex.nativeRayCone_shear
#print axioms Center.Native.Complex.nativeRayCone_shear
#check @Center.Native.Complex.CuspFilling.fillingModel
#print axioms Center.Native.Complex.CuspFilling.fillingModel
#check @Center.Native.Complex.CuspFilling.attachmentFillingAtlas
#print axioms Center.Native.Complex.CuspFilling.attachmentFillingAtlas
/-! ## `Center.Native.Complex.CommonHeightCollar` (C5-N21c) -/
#check @Center.Native.Complex.CuspFilling.commonHeightRadius
#print axioms Center.Native.Complex.CuspFilling.commonHeightRadius
#check @Center.Native.Complex.CuspFilling.commonHeightRadius_pos
#print axioms Center.Native.Complex.CuspFilling.commonHeightRadius_pos
#check @Center.Native.Complex.CuspFilling.commonHeightRadius_lt_one
#print axioms Center.Native.Complex.CuspFilling.commonHeightRadius_lt_one
#check @Center.Native.Complex.CuspFilling.commonHeightRadius_strictMono
#print axioms Center.Native.Complex.CuspFilling.commonHeightRadius_strictMono
#check @Center.Native.Complex.CuspFilling.commonHeightRadius_inv_limit
#print axioms Center.Native.Complex.CuspFilling.commonHeightRadius_inv_limit
#check @Center.Native.Complex.CuspFilling.commonHeightCollarRadius
#print axioms Center.Native.Complex.CuspFilling.commonHeightCollarRadius
#check @Center.Native.Complex.CuspFilling.commonHeightScalar_exists
#print axioms Center.Native.Complex.CuspFilling.commonHeightScalar_exists
#check @Center.Native.Complex.CuspFilling.commonHeightAnnularCollar
#print axioms Center.Native.Complex.CuspFilling.commonHeightAnnularCollar
#check @Center.Native.Complex.CuspFilling.commonHeightAnnularCollar_norm
#print axioms Center.Native.Complex.CuspFilling.commonHeightAnnularCollar_norm
#check @Center.Native.Complex.CuspFilling.commonHeightAnnularCollar_mem
#print axioms Center.Native.Complex.CuspFilling.commonHeightAnnularCollar_mem
#check @Center.Native.Complex.CuspFilling.commonHeightAnnularCollar_height
#print axioms Center.Native.Complex.CuspFilling.commonHeightAnnularCollar_height
#check @Center.Native.Complex.CuspFilling.commonHeightAnnularComparison_mem
#print axioms Center.Native.Complex.CuspFilling.commonHeightAnnularComparison_mem
#check @Center.Native.Complex.CuspFilling.naturalFilledAtlas
#print axioms Center.Native.Complex.CuspFilling.naturalFilledAtlas
/-! ## `Center.Native.Complex.CommonHeightRegluing` (C5-N21d) -/
#check @Center.Native.Complex.CuspFilling.native_regluing
#print axioms Center.Native.Complex.CuspFilling.native_regluing
#check @Center.Native.Complex.CuspFilling.parameter_identity
#print axioms Center.Native.Complex.CuspFilling.parameter_identity
#check @Center.Native.Complex.CuspFilling.collar_common_height
#print axioms Center.Native.Complex.CuspFilling.collar_common_height
/-! ## `Center.Native.Complex.FilledCuspComparison` (C5-N22) -/
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison.mk
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison.mk
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison.attachment
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison.attachment
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison.annulus
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison.annulus
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison.native_radius
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison.native_radius
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison.annulus_inside
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison.annulus_inside
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison.comparison
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison.comparison
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison.height
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison.height
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison.smooth
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison.smooth
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison.smooth_symm
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison.smooth_symm
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison.strata
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison.strata
#check @Center.Native.Complex.CuspFilling.NativeFilledComparison.annular_formula
#print axioms Center.Native.Complex.CuspFilling.NativeFilledComparison.annular_formula
#check @Center.Native.Complex.CuspFilling.native_filled_comparison_at_radius
#print axioms Center.Native.Complex.CuspFilling.native_filled_comparison_at_radius
#check @Center.Native.Complex.CuspFilling.native_filled_comparison_exists
#print axioms Center.Native.Complex.CuspFilling.native_filled_comparison_exists
#check @Center.Native.Complex.CuspFilling.native_filled_comparison_small
#print axioms Center.Native.Complex.CuspFilling.native_filled_comparison_small
#check @Center.Native.Complex.C5CorrectedFilling.PunctureCompatible
#print axioms Center.Native.Complex.C5CorrectedFilling.PunctureCompatible
#check @Center.Native.Complex.CuspFilling.native_filled_comparison_puncture_exists
#print axioms Center.Native.Complex.CuspFilling.native_filled_comparison_puncture_exists
#check @Center.Native.Complex.CuspFilling.zeroHomeomorph
#print axioms Center.Native.Complex.CuspFilling.zeroHomeomorph
#check @Center.Native.Complex.CuspFilling.nativeZeroFilled
#print axioms Center.Native.Complex.CuspFilling.nativeZeroFilled
#check @Center.Native.Complex.CuspFilling.nativeFanHomeomorph_dense
#print axioms Center.Native.Complex.CuspFilling.nativeFanHomeomorph_dense
/-! ## `Center.Native.Complex.CuspFraming` (C5-N24) -/
#check @Center.Native.Complex.CuspFilling.native_zero_framing
#print axioms Center.Native.Complex.CuspFilling.native_zero_framing
#check @Center.Native.Complex.CuspFilling.attachment_annular_formula
#print axioms Center.Native.Complex.CuspFilling.attachment_annular_formula
#check @Center.Native.Complex.CuspFilling.annularEmbedding_mem_end
#print axioms Center.Native.Complex.CuspFilling.annularEmbedding_mem_end
/-! ## `Center.Native.Complex.FilledCuspBoundary` (C5-N38) -/
#check @Center.Native.Complex.CuspFilling.native_filled_boundary_defect
#print axioms Center.Native.Complex.CuspFilling.native_filled_boundary_defect
/-! ## `Center.Native.Complex.CompletedCuspComparison` (C5-N28) -/
#check @Center.Native.Complex.CuspFilling.toCollar
#print axioms Center.Native.Complex.CuspFilling.toCollar
#check @Center.Native.Complex.CuspFilling.toCollar_isOpenEmbedding
#print axioms Center.Native.Complex.CuspFilling.toCollar_isOpenEmbedding
#check @Center.Native.Complex.CuspFilling.endR
#print axioms Center.Native.Complex.CuspFilling.endR
#check @Center.Native.Complex.CuspFilling.endR_isOpenEmbedding
#print axioms Center.Native.Complex.CuspFilling.endR_isOpenEmbedding
#check @Center.Native.Complex.CuspFilling.shearedCollar_zero
#print axioms Center.Native.Complex.CuspFilling.shearedCollar_zero
#check @Center.Native.Complex.CuspFilling.cuspEnd_boundaryMk
#print axioms Center.Native.Complex.CuspFilling.cuspEnd_boundaryMk
#check @Center.Native.Complex.CuspFilling.height_map
#print axioms Center.Native.Complex.CuspFilling.height_map
#check @Center.Native.Complex.CuspFilling.capPoint
#print axioms Center.Native.Complex.CuspFilling.capPoint
#check @Center.Native.Complex.CuspFilling.capPoint_ne
#print axioms Center.Native.Complex.CuspFilling.capPoint_ne
#check @Center.Native.Complex.CuspFilling.psi
#print axioms Center.Native.Complex.CuspFilling.psi
#check @Center.Native.Complex.CuspFilling.continuous_psi
#print axioms Center.Native.Complex.CuspFilling.continuous_psi
#check @Center.Native.Complex.CuspFilling.continuous_psi_symm
#print axioms Center.Native.Complex.CuspFilling.continuous_psi_symm
#check @Center.Native.Complex.CuspFilling.psi_over
#print axioms Center.Native.Complex.CuspFilling.psi_over
#check @Center.Native.Complex.CuspFilling.endR_psi
#print axioms Center.Native.Complex.CuspFilling.endR_psi
#check @Center.Native.Complex.CuspFilling.psi_annulus
#print axioms Center.Native.Complex.CuspFilling.psi_annulus
#check @Center.Native.Complex.CuspFilling.psi_isotopy
#print axioms Center.Native.Complex.CuspFilling.psi_isotopy
#check @Center.Native.Complex.CuspFilling.native_completed_comparison
#print axioms Center.Native.Complex.CuspFilling.native_completed_comparison
/-! ## `Center.Native.Complex.CuspCompactness` (C5-N32) -/
#check @Center.Native.Complex.CuspFilling.native_completion_compact_connected
#print axioms Center.Native.Complex.CuspFilling.native_completion_compact_connected
/-! ## `Center.Native.Complex.CuspAlgebraicDimension` (C5-N33-application) -/
#check @Center.Native.Complex.CuspFilling.nativeSphereMap
#print axioms Center.Native.Complex.CuspFilling.nativeSphereMap
#check @Center.Native.Complex.CuspFilling.nativeSphereMap_holomorphic_nonconstant
#print axioms Center.Native.Complex.CuspFilling.nativeSphereMap_holomorphic_nonconstant
#check @Center.Native.Complex.CuspFilling.native_meromorphic_algebraic_dimension
#print axioms Center.Native.Complex.CuspFilling.native_meromorphic_algebraic_dimension
/-! ## `Center.Native.Complex.MarkedCuspReceipt` (C5-N39) -/
#check @Center.Native.Complex.CuspFilling.native_marked_cusp_receipt
#print axioms Center.Native.Complex.CuspFilling.native_marked_cusp_receipt
/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B31) -/
#check @Center.Native.Algebra.SmoothFillingGauge.CapShear
#print axioms Center.Native.Algebra.SmoothFillingGauge.CapShear
#check @Center.Native.Algebra.SmoothFillingGauge.CapStratum
#print axioms Center.Native.Algebra.SmoothFillingGauge.CapStratum
#check @Center.Native.Algebra.SmoothFillingGauge.capNeighborhood
#print axioms Center.Native.Algebra.SmoothFillingGauge.capNeighborhood
#check @Center.Native.Algebra.SmoothFillingGauge.capNeighborhood_open
#print axioms Center.Native.Algebra.SmoothFillingGauge.capNeighborhood_open
#check @Center.Native.Algebra.SmoothFillingGauge.nativeCapOrientation
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeCapOrientation
#check @Center.Native.Algebra.SmoothFillingGauge.nativeCapOrientation_sign
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeCapOrientation_sign
#check @Center.Native.Algebra.SmoothFillingGauge.nativeFilledComparison
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeFilledComparison
#check @Center.Native.Algebra.SmoothFillingGauge.nativeFilledComparison_mk
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeFilledComparison_mk
#check @Center.Native.Algebra.SmoothFillingGauge.nativeFilledComparison_smooth
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeFilledComparison_smooth
#check @Center.Native.Algebra.SmoothFillingGauge.nativeIntegralBlock
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeIntegralBlock
#check @Center.Native.Algebra.SmoothFillingGauge.nativeIntegralBlock_shear
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeIntegralBlock_shear
#check @Center.Native.Algebra.SmoothFillingGauge.nativePeriodicFan
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativePeriodicFan
#check @Center.Native.Algebra.SmoothFillingGauge.nativePeriodicFan_block
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativePeriodicFan_block
#check @Center.Native.Algebra.SmoothFillingGauge.nativePeriodicFan_fan
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativePeriodicFan_fan
#check @Center.Native.Algebra.SmoothFillingGauge.nativeUpstairs
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeUpstairs
#check @Center.Native.Algebra.SmoothFillingGauge.nativeUpstairs_value
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeUpstairs_value
#check @Center.Native.Algebra.SmoothFillingGauge.native_relative_cap_shear
#print axioms Center.Native.Algebra.SmoothFillingGauge.native_relative_cap_shear
/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B46) -/
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.DivisorStratum
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.DivisorStratum
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.GaugeEquivalent
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.GaugeEquivalent
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.GaugeStep
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.GaugeStep
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.LiftEqualsOn
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.LiftEqualsOn
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.SameWindow
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.SameWindow
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.TransportedMarks
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.TransportedMarks
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.gauge_orbits
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.gauge_orbits
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.gauge_step_preserves_first
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.gauge_step_preserves_first
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.normalForm
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.normalForm
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.normalForm_sigma
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.normalForm_sigma
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.normalLift
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.normalLift
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.normalLift_equivariant
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.normalLift_equivariant
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.normalLift_smooth
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.normalLift_smooth
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.orientation
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.orientation
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.orientation_inclusions
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.orientation_inclusions
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.orientation_signs
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.orientation_signs
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.overlapNonempty
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.overlapNonempty
#check @Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.smooth_normal_form
#print axioms Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.smooth_normal_form
#check @Center.Native.Algebra.SmoothFillingGauge.nativeOpenOrientation
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeOpenOrientation
#check @Center.Native.Algebra.SmoothFillingGauge.nativeOpenOrientation_sign
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeOpenOrientation_sign
#check @Center.Native.Algebra.SmoothFillingGauge.residueOrientation
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueOrientation
#check @Center.Native.Algebra.SmoothFillingGauge.residueOrientation_sign
#print axioms Center.Native.Algebra.SmoothFillingGauge.residueOrientation_sign
/-! ## Smooth filling gauge: `Center.Native.Algebra.SmoothFillingGauge` (B49) -/
#check @Center.Native.Algebra.SmoothFillingGauge.nativeOrientation
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeOrientation
#check @Center.Native.Algebra.SmoothFillingGauge.nativeOrientation_inclusions
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeOrientation_inclusions
#check @Center.Native.Algebra.SmoothFillingGauge.nativeOrientation_signs
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeOrientation_signs
#check @Center.Native.Algebra.SmoothFillingGauge.nativeZeroOpen
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeZeroOpen
#check @Center.Native.Algebra.SmoothFillingGauge.nativeZeroOpen_point
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeZeroOpen_point
#check @Center.Native.Algebra.SmoothFillingGauge.nativeZeroOpen_orientation
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeZeroOpen_orientation
#check @Center.Native.Algebra.SmoothFillingGauge.nativeDivisorStratum
#print axioms Center.Native.Algebra.SmoothFillingGauge.nativeDivisorStratum
#check @Center.Native.Algebra.SmoothFillingGauge.zeroAssemblyComparison
#print axioms Center.Native.Algebra.SmoothFillingGauge.zeroAssemblyComparison
#check @Center.Native.Algebra.SmoothFillingGauge.zeroAssemblyComparison_values
#print axioms Center.Native.Algebra.SmoothFillingGauge.zeroAssemblyComparison_values
#check @Center.Native.Algebra.SmoothFillingGauge.exact_native_smooth_receipt
#print axioms Center.Native.Algebra.SmoothFillingGauge.exact_native_smooth_receipt
#check @Center.Native.Algebra.SmoothFillingGauge.signed_minus_one_full_defect
#print axioms Center.Native.Algebra.SmoothFillingGauge.signed_minus_one_full_defect
/-! ## `Center.Native.Complex.MarkedAttachment` (C6-N11) -/
#check @Center.Native.Complex.FixedCarrier.initialPunctureComparison
#print axioms Center.Native.Complex.FixedCarrier.initialPunctureComparison
#check @Center.Native.Complex.FixedCarrier.initialComparison
#print axioms Center.Native.Complex.FixedCarrier.initialComparison
#check @Center.Native.Complex.FixedCarrier.initialComparison_punctureCompatible
#print axioms Center.Native.Complex.FixedCarrier.initialComparison_punctureCompatible
example (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    Center.Native.Complex.FixedCarrier.initialComparison c hc =
      (Center.Native.Complex.FixedCarrier.initialPunctureComparison c hc).val := rfl
#check @Center.Native.Complex.FixedCarrier.initialAttachment
#print axioms Center.Native.Complex.FixedCarrier.initialAttachment
#check @Center.Native.Complex.FixedCarrier.initialAttachment_eq
#print axioms Center.Native.Complex.FixedCarrier.initialAttachment_eq
/-! ## `Center.Native.Complex.RestrictedComparison` (C6-N16) -/
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.mk
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.mk
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.radius
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.radius
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.positive
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.positive
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.less_one
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.less_one
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.openAtlas
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.openAtlas
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.baseAtlas
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.baseAtlas
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.Cap
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.Cap
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.topology
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.topology
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.capAtlas
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.capAtlas
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.projection
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.projection
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.cap_projection_holomorphic
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.cap_projection_holomorphic
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.open_projection_holomorphic
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.open_projection_holomorphic
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.H
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.H
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.K
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.K
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.U
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.U
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.V
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.V
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.U_eq
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.U_eq
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.V_eq
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.V_eq
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.G
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.G
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.overlap_projection
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.overlap_projection
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.attachment
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.attachment
#check @Center.Native.Complex.FixedCarrier.RestrictedComparisonSpec
#print axioms Center.Native.Complex.FixedCarrier.RestrictedComparisonSpec
#check @Center.Native.Complex.FixedCarrier.restrictedComparison_exists
#print axioms Center.Native.Complex.FixedCarrier.restrictedComparison_exists
/-! ## `Center.Native.Complex.AnalyticCenterData` (C6-N17) -/
#check @Center.Native.Complex.FixedCarrier.comparisonAnalyticCenterData
#print axioms Center.Native.Complex.FixedCarrier.comparisonAnalyticCenterData
#check @Center.Native.Complex.FixedCarrier.comparisonAnalyticCenterData_spec
#print axioms Center.Native.Complex.FixedCarrier.comparisonAnalyticCenterData_spec
#check @Center.Native.Complex.FixedCarrier.constructedAnalyticCenterData
#print axioms Center.Native.Complex.FixedCarrier.constructedAnalyticCenterData
#check @Center.Native.Complex.FixedCarrier.constructedAnalyticCenterData_atlases
#print axioms Center.Native.Complex.FixedCarrier.constructedAnalyticCenterData_atlases
#check @Center.Native.Complex.FixedCarrier.selectedAnalyticCenterData
#print axioms Center.Native.Complex.FixedCarrier.selectedAnalyticCenterData
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.alpha
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.alpha
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.beta
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.beta
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.parameterizations
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.parameterizations
/-! ## `Center.Native.Complex.FixedCarrierAtlas` (C6-N18) -/
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.atlas
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.atlas
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.manifold
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.manifold
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.localDiffeomorph
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.localDiffeomorph
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.centerProjection
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.centerProjection
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.projection_equations
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.projection_equations
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.projection_holomorphic
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.projection_holomorphic
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.projection_nonconstant
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.projection_nonconstant
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.atlas_unique
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.atlas_unique
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.quotientDiffeomorph
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.quotientDiffeomorph
#check @Center.Native.Complex.FixedCarrier.constructedAtlas
#print axioms Center.Native.Complex.FixedCarrier.constructedAtlas
#check @Center.Native.Complex.FixedCarrier.constructedAtlas_manifold
#print axioms Center.Native.Complex.FixedCarrier.constructedAtlas_manifold
#check @Center.Native.Complex.FixedCarrier.constructedCenterProjection
#print axioms Center.Native.Complex.FixedCarrier.constructedCenterProjection
#check @Center.Native.Complex.FixedCarrier.constructed_projection_holomorphic
#print axioms Center.Native.Complex.FixedCarrier.constructed_projection_holomorphic
/-! ## `Center.Native.Complex.NativeRealization` (C6-N19) -/
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.analyticRealization
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.analyticRealization
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.analyticRealization_atlas
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.analyticRealization_atlas
#check @Center.Native.Complex.FixedCarrier.constructedAnalyticRealization
#print axioms Center.Native.Complex.FixedCarrier.constructedAnalyticRealization
#check @Center.Native.Complex.FixedCarrier.constructedAnalyticRealization_atlas
#print axioms Center.Native.Complex.FixedCarrier.constructedAnalyticRealization_atlas
#check @Center.Native.Complex.FixedCarrier.nativeAnalyticRealization
#print axioms Center.Native.Complex.FixedCarrier.nativeAnalyticRealization
#check @Center.Native.Complex.FixedCarrier.nativeAnalyticRealization_eq
#print axioms Center.Native.Complex.FixedCarrier.nativeAnalyticRealization_eq
/-! ## `Center.Native.Complex.SmoothObstruction` (C6-N21) -/
#check @Center.Native.Complex.FixedCarrier.AnalyticCenterData.native_smooth_criterion
#print axioms Center.Native.Complex.FixedCarrier.AnalyticCenterData.native_smooth_criterion
#check @Center.Native.Complex.FixedCarrier.literal_collar_not_holomorphic
#print axioms Center.Native.Complex.FixedCarrier.literal_collar_not_holomorphic
#check @Center.Native.Complex.FixedCarrier.native_height_smooth
#print axioms Center.Native.Complex.FixedCarrier.native_height_smooth
#check @Center.Native.Complex.FixedCarrier.native_height_rank_obstruction
#print axioms Center.Native.Complex.FixedCarrier.native_height_rank_obstruction
#check @Center.Native.Complex.FixedCarrier.native_literal_height_not_holomorphic
#print axioms Center.Native.Complex.FixedCarrier.native_literal_height_not_holomorphic
#check @Center.Native.Complex.FixedCarrier.native_stratum_comparison_obstruction
#print axioms Center.Native.Complex.FixedCarrier.native_stratum_comparison_obstruction
#check @Center.Native.Complex.FixedCarrier.shearedCollar_zero
#print axioms Center.Native.Complex.FixedCarrier.shearedCollar_zero
/-! ## `Center.Native.ForwardPageGeometry` (forward-page N03) -/
#check @Center.Native.ForwardPage.ProjectionTopology
#print axioms Center.Native.ForwardPage.ProjectionTopology
#check @Center.Native.ForwardPage.projection_topology
#print axioms Center.Native.ForwardPage.projection_topology
#check @Center.Native.ForwardPage.directImage
#print axioms Center.Native.ForwardPage.directImage
/-! ## `Center.Native.ForwardPageGeometry` (forward-page N03a) -/
#check @Center.Native.ForwardPage.piece
#print axioms Center.Native.ForwardPage.piece
#check @Center.Native.ForwardPage.pieceInclusion
#print axioms Center.Native.ForwardPage.pieceInclusion
#check @Center.Native.ForwardPage.literalInclusionSquares
#print axioms Center.Native.ForwardPage.literalInclusionSquares
#check @Center.Native.ForwardPage.pieceProjection
#print axioms Center.Native.ForwardPage.pieceProjection
/-! ## `Center.Native.ForwardPageGeometry` (forward-page N03b) -/
#check @Center.Native.ForwardPage.basedInclusionSquares
#print axioms Center.Native.ForwardPage.basedInclusionSquares
#check @Center.Native.ForwardPage.capLatticeRelations
#print axioms Center.Native.ForwardPage.capLatticeRelations
#check @Center.Native.ForwardPage.capLattice
#print axioms Center.Native.ForwardPage.capLattice
#check @Center.Native.ForwardPage.capLatticeQuotient
#print axioms Center.Native.ForwardPage.capLatticeQuotient
#check @Center.Native.ForwardPage.literalMarkedGroupValues
#print axioms Center.Native.ForwardPage.literalMarkedGroupValues
/-! ## `Center.Native.ForwardPageGeometry` (forward-page N03c) -/
#check @Center.Native.ForwardPage.inverseImage_pathConnected
#print axioms Center.Native.ForwardPage.inverseImage_pathConnected
/-! ## `Center.Native.ForwardPageGeometry` (forward-page N03d) -/
#check @Center.Native.ForwardPage.degreeZeroUnit
#print axioms Center.Native.ForwardPage.degreeZeroUnit
#check @Center.Native.ForwardPage.degreeZeroUnit_stalk_isIso
#print axioms Center.Native.ForwardPage.degreeZeroUnit_stalk_isIso
#check @Center.Native.ForwardPage.degreeZeroUnit_isIso
#print axioms Center.Native.ForwardPage.degreeZeroUnit_isIso
/-! ## `Center.Native.LatticeTableHigher` (forward-page N06) -/
#check @Center.Native.ForwardLattice.oneInvariants
#print axioms Center.Native.ForwardLattice.oneInvariants
#check @Center.Native.ForwardLattice.oneCoefficient_bijective
#print axioms Center.Native.ForwardLattice.oneCoefficient_bijective
#check @Center.Native.ForwardLattice.oneCoefficient_inverse
#print axioms Center.Native.ForwardLattice.oneCoefficient_inverse
#check @Center.Native.ForwardLattice.twoInvariants
#print axioms Center.Native.ForwardLattice.twoInvariants
#check @Center.Native.ForwardLattice.twoCoefficient_bijective
#print axioms Center.Native.ForwardLattice.twoCoefficient_bijective
#check @Center.Native.ForwardLattice.twoCoefficient_inverse
#print axioms Center.Native.ForwardLattice.twoCoefficient_inverse
#check @Center.Native.ForwardLattice.threeInvariants
#print axioms Center.Native.ForwardLattice.threeInvariants
#check @Center.Native.ForwardLattice.threeCoefficient_bijective
#print axioms Center.Native.ForwardLattice.threeCoefficient_bijective
#check @Center.Native.ForwardLattice.threeCoefficient_inverse
#print axioms Center.Native.ForwardLattice.threeCoefficient_inverse
#check @Center.Native.ForwardLattice.oneCoinvariantRelations
#print axioms Center.Native.ForwardLattice.oneCoinvariantRelations
#check @Center.Native.ForwardLattice.twoCoinvariantRelations
#print axioms Center.Native.ForwardLattice.twoCoinvariantRelations
#check @Center.Native.ForwardLattice.oneCoinvariantEquiv
#print axioms Center.Native.ForwardLattice.oneCoinvariantEquiv
#check @Center.Native.ForwardLattice.oneCoinvariantEquiv_mk
#print axioms Center.Native.ForwardLattice.oneCoinvariantEquiv_mk
#check @Center.Native.ForwardLattice.oneCoinvariantEquiv_symm
#print axioms Center.Native.ForwardLattice.oneCoinvariantEquiv_symm
#check @Center.Native.ForwardLattice.twoCoinvariantEquiv
#print axioms Center.Native.ForwardLattice.twoCoinvariantEquiv
#check @Center.Native.ForwardLattice.twoCoinvariantEquiv_mk
#print axioms Center.Native.ForwardLattice.twoCoinvariantEquiv_mk
#check @Center.Native.ForwardLattice.twoCoinvariantEquiv_symm
#print axioms Center.Native.ForwardLattice.twoCoinvariantEquiv_symm
/-! ## `Center.Native.LatticeTableHigher` (forward-page N06a) -/
#check @Center.Native.ForwardLattice.volumeRelations
#print axioms Center.Native.ForwardLattice.volumeRelations
#check @Center.Native.ForwardLattice.volumeRelations_eq_bot
#print axioms Center.Native.ForwardLattice.volumeRelations_eq_bot
#check @Center.Native.ForwardLattice.volumeCoinvariantEquiv
#print axioms Center.Native.ForwardLattice.volumeCoinvariantEquiv
#check @Center.Native.ForwardLattice.volumeCoinvariantEquiv_mk
#print axioms Center.Native.ForwardLattice.volumeCoinvariantEquiv_mk
#check @Center.Native.ForwardLattice.volumeCoinvariantEquiv_symm
#print axioms Center.Native.ForwardLattice.volumeCoinvariantEquiv_symm
/-! ## `Center.Native.FinitePointSpecialization` (N14) -/
#check @Center.Native.FinitePoint.Specialization.directImage
#print axioms Center.Native.FinitePoint.Specialization.directImage
#check @Center.Native.FinitePoint.Specialization.Stalk
#print axioms Center.Native.FinitePoint.Specialization.Stalk
#check @Center.Native.FinitePoint.Specialization.cofinal_evaluation
#print axioms Center.Native.FinitePoint.Specialization.cofinal_evaluation
#check @Center.Native.FinitePoint.Specialization.positive_evaluation_isIso
#print axioms Center.Native.FinitePoint.Specialization.positive_evaluation_isIso
#check @Center.Native.FinitePoint.Specialization.zero_evaluation_isIso
#print axioms Center.Native.FinitePoint.Specialization.zero_evaluation_isIso
#check @Center.Native.FinitePoint.Specialization.integerCoefficients
#print axioms Center.Native.FinitePoint.Specialization.integerCoefficients
#check @Center.Native.FinitePoint.Specialization.integerCohomology
#print axioms Center.Native.FinitePoint.Specialization.integerCohomology
#check @Center.Native.FinitePoint.Specialization.integerCohomology_apply
#print axioms Center.Native.FinitePoint.Specialization.integerCohomology_apply
#check @Center.Native.FinitePoint.Specialization.epsilon
#print axioms Center.Native.FinitePoint.Specialization.epsilon
#check @Center.Native.FinitePoint.Specialization.epsilon_apply
#print axioms Center.Native.FinitePoint.Specialization.epsilon_apply
/-! ## `Center.Native.FinitePointSpecialization` (N15) -/
#check @Center.Native.FinitePoint.Specialization.puncture
#print axioms Center.Native.FinitePoint.Specialization.puncture
#check @Center.Native.FinitePoint.Specialization.puncture_le
#print axioms Center.Native.FinitePoint.Specialization.puncture_le
#check @Center.Native.FinitePoint.Specialization.puncture_mono
#print axioms Center.Native.FinitePoint.Specialization.puncture_mono
#check @Center.Native.FinitePoint.Specialization.PuncturedSections
#print axioms Center.Native.FinitePoint.Specialization.PuncturedSections
#check @Center.Native.FinitePoint.Specialization.nu
#print axioms Center.Native.FinitePoint.Specialization.nu
#check @Center.Native.FinitePoint.Specialization.nu_fibre_evaluation
#print axioms Center.Native.FinitePoint.Specialization.nu_fibre_evaluation
#check @Center.Native.FinitePoint.Specialization.nu_restrict
#print axioms Center.Native.FinitePoint.Specialization.nu_restrict
#check @Center.Native.FinitePoint.Specialization.nearbyPresheaf
#print axioms Center.Native.FinitePoint.Specialization.nearbyPresheaf
#check @Center.Native.FinitePoint.Specialization.nearbyUnit
#print axioms Center.Native.FinitePoint.Specialization.nearbyUnit
#check @Center.Native.FinitePoint.Specialization.nearbyCoordinates
#print axioms Center.Native.FinitePoint.Specialization.nearbyCoordinates
#check @Center.Native.FinitePoint.Specialization.nearbyCoordinates_germ
#print axioms Center.Native.FinitePoint.Specialization.nearbyCoordinates_germ
#check @Center.Native.FinitePoint.Specialization.specialization
#print axioms Center.Native.FinitePoint.Specialization.specialization
#check @Center.Native.FinitePoint.Specialization.specialization_square
#print axioms Center.Native.FinitePoint.Specialization.specialization_square
#check @Center.Native.FinitePoint.Specialization.specialization_unique
#print axioms Center.Native.FinitePoint.Specialization.specialization_unique
#check @Center.Native.FinitePoint.Specialization.sliceEvaluation
#print axioms Center.Native.FinitePoint.Specialization.sliceEvaluation
#check @Center.Native.FinitePoint.Specialization.sliceEvaluation_nu
#print axioms Center.Native.FinitePoint.Specialization.sliceEvaluation_nu
#check @Center.Native.FinitePoint.Specialization.sliceEvaluation_change
#print axioms Center.Native.FinitePoint.Specialization.sliceEvaluation_change
/-! ## `Center.Native.FinitePointSpecialization` (N16) -/
#check @Center.Native.FinitePoint.Specialization.specialization_injective
#print axioms Center.Native.FinitePoint.Specialization.specialization_injective
#check @Center.Native.FinitePoint.Specialization.specialization_range
#print axioms Center.Native.FinitePoint.Specialization.specialization_range
/-! ## `Center.Native.FinitePointSpecialization` (N18) -/
#check @Center.Native.FinitePoint.Specialization.regularGenerator
#print axioms Center.Native.FinitePoint.Specialization.regularGenerator
#check @Center.Native.FinitePoint.Specialization.regularGenerator_one
#print axioms Center.Native.FinitePoint.Specialization.regularGenerator_one
#check @Center.Native.FinitePoint.Specialization.regularGenerator_two
#print axioms Center.Native.FinitePoint.Specialization.regularGenerator_two
#check @Center.Native.FinitePoint.Specialization.regularGenerator_three
#print axioms Center.Native.FinitePoint.Specialization.regularGenerator_three
#check @Center.Native.FinitePoint.Specialization.tau
#print axioms Center.Native.FinitePoint.Specialization.tau
#check @Center.Native.FinitePoint.Specialization.tau_regularEvaluation
#print axioms Center.Native.FinitePoint.Specialization.tau_regularEvaluation
#check @Center.Native.FinitePoint.Specialization.extensionSubgroup
#print axioms Center.Native.FinitePoint.Specialization.extensionSubgroup
#check @Center.Native.FinitePoint.Specialization.regularRestriction
#print axioms Center.Native.FinitePoint.Specialization.regularRestriction
#check @Center.Native.FinitePoint.Specialization.regularRestriction_square
#print axioms Center.Native.FinitePoint.Specialization.regularRestriction_square
/-! ## `Center.Native.FinitePointSpecialization` (N19) -/
#check @Center.Native.FinitePoint.Specialization.extends_iff
#print axioms Center.Native.FinitePoint.Specialization.extends_iff
#check @Center.Native.FinitePoint.Specialization.both_finite_conditions_1
#print axioms Center.Native.FinitePoint.Specialization.both_finite_conditions_1
#check @Center.Native.FinitePoint.Specialization.both_finite_conditions_2
#print axioms Center.Native.FinitePoint.Specialization.both_finite_conditions_2
#check @Center.Native.FinitePoint.Specialization.both_finite_conditions_3
#print axioms Center.Native.FinitePoint.Specialization.both_finite_conditions_3
/-! ## `Center.Native.HomologyTopology` (homology receipts N01) -/
#check @Center.Native.Homology.nativeTopology_zero
#print axioms Center.Native.Homology.nativeTopology_zero
/-! ## `Center.Native.HomologyTopology` (homology receipts N01a) -/
#check @Center.Native.Homology.isConnected_fibre_zero
#print axioms Center.Native.Homology.isConnected_fibre_zero
#check @Center.Native.Homology.projectionTopology_zero
#print axioms Center.Native.Homology.projectionTopology_zero
/-! ## `Center.Native.HomologyApplication` (homology receipts N09aa) -/
#check @Center.Native.Homology.nativeMarkingBasepoint
#print axioms Center.Native.Homology.nativeMarkingBasepoint
/-! ## `Center.Native.HomologyApplication` (homology receipts N09aba) -/
#check @Center.Native.Homology.nativePuncturedBaseData
#print axioms Center.Native.Homology.nativePuncturedBaseData
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ad) -/
#check @Center.Native.Homology.zeroInverseImageOpen
#print axioms Center.Native.Homology.zeroInverseImageOpen
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ae) -/
#check @Center.Native.Homology.zeroInverseImageOpen_coe
#print axioms Center.Native.Homology.zeroInverseImageOpen_coe
/-! ## `Center.Native.HomologyApplication` (homology receipts N09af) -/
#check @Center.Native.Homology.zeroInverseImage_restriction_square
#print axioms Center.Native.Homology.zeroInverseImage_restriction_square
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ag) -/
#check @Center.Native.Homology.nativeTraversalMarking
#print axioms Center.Native.Homology.nativeTraversalMarking
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ah) -/
#check @Center.Native.Homology.nativeParabolicEndpoint
#print axioms Center.Native.Homology.nativeParabolicEndpoint
/-! ## `Center.Native.HomologyApplication` (homology receipts N09aha) -/
#check @Center.Native.Homology.nativeParabolicEndpoint_surjective
#print axioms Center.Native.Homology.nativeParabolicEndpoint_surjective
/-! ## `Center.Native.HomologyApplication` (homology receipts N09aj) -/
#check @Center.Native.Homology.NativeParabolicCover
#print axioms Center.Native.Homology.NativeParabolicCover
#check @Center.Native.Homology.nativeParabolicDeckAction
#print axioms Center.Native.Homology.nativeParabolicDeckAction
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ak) -/
#check @Center.Native.Homology.nativeParabolicProjection
#print axioms Center.Native.Homology.nativeParabolicProjection
#check @Center.Native.Homology.nativeParabolicCovering
#print axioms Center.Native.Homology.nativeParabolicCovering
#check @Center.Native.Homology.nativeParabolicBasepoint
#print axioms Center.Native.Homology.nativeParabolicBasepoint
/-! ## `Center.Native.HomologyApplication` (homology receipts N09al) -/
#check @Center.Native.Homology.nativeIntermediate_equivariant
#print axioms Center.Native.Homology.nativeIntermediate_equivariant
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ala) -/
#check @Center.Native.Homology.nativeIntermediate_over
#print axioms Center.Native.Homology.nativeIntermediate_over
/-! ## `Center.Native.HomologyApplication` (homology receipts N09alb) -/
#check @Center.Native.Homology.nativeParabolicBasepoint_eq
#print axioms Center.Native.Homology.nativeParabolicBasepoint_eq
/-! ## `Center.Native.HomologyApplication` (homology receipts N09an) -/
#check @Center.Native.Homology.nativeFundamentalMarking
#print axioms Center.Native.Homology.nativeFundamentalMarking
/-! ## `Center.Native.HomologyApplication` (homology receipts N09aq) -/
#check @Center.Native.Homology.nativeParabolicCoefficientAction
#print axioms Center.Native.Homology.nativeParabolicCoefficientAction
/-! ## `Center.Native.HomologyApplication` (homology receipts N09aab) -/
#check @Center.Native.Homology.nativeFiniteCoordinate
#print axioms Center.Native.Homology.nativeFiniteCoordinate
#check @Center.Native.Homology.nativeTwoOpenParabolicGeometry
#print axioms Center.Native.Homology.nativeTwoOpenParabolicGeometry
#check @Center.Native.Homology.nativeTwoOpenParabolicGeometry_piece
#print axioms Center.Native.Homology.nativeTwoOpenParabolicGeometry_piece
#check @Center.Native.Homology.nativeTwoOpenParabolicGeometry_points
#print axioms Center.Native.Homology.nativeTwoOpenParabolicGeometry_points
/-! ## `Center.Native.HomologyApplication` (homology receipts N09aac) -/
#check @Center.Native.Homology.nativeParabolicOneCoordinate
#print axioms Center.Native.Homology.nativeParabolicOneCoordinate
#check @Center.Native.Homology.nativeParabolicTwoCoordinate
#print axioms Center.Native.Homology.nativeParabolicTwoCoordinate
#check @Center.Native.Homology.nativeParabolicOneAction
#print axioms Center.Native.Homology.nativeParabolicOneAction
#check @Center.Native.Homology.nativeParabolicTwoAction
#print axioms Center.Native.Homology.nativeParabolicTwoAction
#check @Center.Native.Homology.nativeTwoOpenParabolicCoefficients
#print axioms Center.Native.Homology.nativeTwoOpenParabolicCoefficients
#check @Center.Native.Homology.nativeParabolicOneAction_matrix
#print axioms Center.Native.Homology.nativeParabolicOneAction_matrix
#check @Center.Native.Homology.nativeParabolicTwoAction_matrix
#print axioms Center.Native.Homology.nativeParabolicTwoAction_matrix
/-! ## `Center.Native.HomologyApplication` (homology receipts N09aaa) -/
#check @Center.Native.Homology.nativeParabolicFiniteCoverData
#print axioms Center.Native.Homology.nativeParabolicFiniteCoverData
/-! ## Supplier registration of the parabolic vanishing criterion (homology receipts N18b) -/
#check @AddEquiv.Parabolic.difference
#print axioms AddEquiv.Parabolic.difference
#check @AddEquiv.Parabolic.punctureLoop
#print axioms AddEquiv.Parabolic.punctureLoop
#check @AddEquiv.Parabolic.parabolicCocycles
#print axioms AddEquiv.Parabolic.parabolicCocycles
#check @AddEquiv.Parabolic.principalCocycle
#print axioms AddEquiv.Parabolic.principalCocycle
#check @AddEquiv.Parabolic.parabolicQuotient
#print axioms AddEquiv.Parabolic.parabolicQuotient
#check @TopCat.Sheaf.Parabolic.puncturedDiscOpen
#print axioms TopCat.Sheaf.Parabolic.puncturedDiscOpen
#check @TopCat.Sheaf.Parabolic.puncturedDiscInclusion
#print axioms TopCat.Sheaf.Parabolic.puncturedDiscInclusion
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking
#check @TopCat.Sheaf.Parabolic.coverLoopMonodromy
#print axioms TopCat.Sheaf.Parabolic.coverLoopMonodromy
#check @groupCohomology.H1
#print axioms groupCohomology.H1
#check @TopCat.Sheaf.Parabolic.cohomologyOne_subsingleton_of_parabolicQuotient
#print axioms TopCat.Sheaf.Parabolic.cohomologyOne_subsingleton_of_parabolicQuotient
#check @TopCat.Sheaf.Parabolic.TwoOpenParabolicData
#print axioms TopCat.Sheaf.Parabolic.TwoOpenParabolicData
#check @TopCat.Sheaf.Parabolic.TwoOpenParabolicData.mk
#print axioms TopCat.Sheaf.Parabolic.TwoOpenParabolicData.mk
#check @TopCat.Sheaf.Parabolic.TwoOpenParabolicData.geometry
#print axioms TopCat.Sheaf.Parabolic.TwoOpenParabolicData.geometry
#check @TopCat.Sheaf.Parabolic.TwoOpenParabolicData.coefficients
#print axioms TopCat.Sheaf.Parabolic.TwoOpenParabolicData.coefficients
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.mk
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.mk
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.sphere
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.sphere
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.points
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.points
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.points_injective
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.points_injective
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.complement
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.complement
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.disc
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.disc
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.point_mem
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.point_mem
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.disjoint
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.disjoint
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.chart
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.chart
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.chart_point
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.chart_point
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.annulusPoint
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.annulusPoint
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.paths
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.paths
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.peripheralCoordinate
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.peripheralCoordinate
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.fundamentalMarking
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.fundamentalMarking
#check @TopCat.Sheaf.Parabolic.ThreePunctureMarking.peripheral_marking
#print axioms TopCat.Sheaf.Parabolic.ThreePunctureMarking.peripheral_marking
#check @TopCat.Sheaf.Parabolic.coverLoopMonodromy_lift
#print axioms TopCat.Sheaf.Parabolic.coverLoopMonodromy_lift
/-! ## `Center.Native.HomologyReceipts` (homology receipts N22) -/
#check @Center.Native.Homology.totalCohomologyAddEquiv_zero
#print axioms Center.Native.Homology.totalCohomologyAddEquiv_zero
#check @Center.Native.Homology.totalCohomologyAddEquiv_zero_toEquiv
#print axioms Center.Native.Homology.totalCohomologyAddEquiv_zero_toEquiv
#check @Center.Native.Homology.independentLowTotal_zero
#print axioms Center.Native.Homology.independentLowTotal_zero
/-! ## `Center.Native.HomologyReceipts` (homology receipts N24b) -/
#check @Center.Native.Homology.nativeEuclideanChart
#print axioms Center.Native.Homology.nativeEuclideanChart
#check @Center.Native.Homology.nativeOrientation_zero
#print axioms Center.Native.Homology.nativeOrientation_zero
#check @Center.Native.Homology.nativeFourCapSurjections
#print axioms Center.Native.Homology.nativeFourCapSurjections
/-! ## Selected round trip, `Center.Native.Algebra.SelectedRoundTrip` (K9 N01) -/
#check @Center.Native.Algebra.SelectedRoundTrip.rationalFormInverse
#print axioms Center.Native.Algebra.SelectedRoundTrip.rationalFormInverse
/-! ## Selected round trip, `Center.Native.Algebra.SelectedRoundTrip` (K9 N04) -/
#check @Center.Native.Algebra.SelectedRoundTrip.canonicalNativeCoordinates
#print axioms Center.Native.Algebra.SelectedRoundTrip.canonicalNativeCoordinates
/-! ## Selected round trip, `Center.Native.Algebra.SelectedRoundTrip` (K9 N11-N13) -/
#check @Center.Native.Algebra.SelectedRoundTrip.Datum
#print axioms Center.Native.Algebra.SelectedRoundTrip.Datum
#check @Center.Native.Algebra.SelectedRoundTrip.nativeDatum
#print axioms Center.Native.Algebra.SelectedRoundTrip.nativeDatum
#check @Center.Native.Algebra.SelectedRoundTrip.shiftedSecond_condition
#print axioms Center.Native.Algebra.SelectedRoundTrip.shiftedSecond_condition
#check @Center.Native.Algebra.SelectedRoundTrip.datumPeriod
#print axioms Center.Native.Algebra.SelectedRoundTrip.datumPeriod
#check @Center.Native.Algebra.SelectedRoundTrip.datumOpenAtlas
#print axioms Center.Native.Algebra.SelectedRoundTrip.datumOpenAtlas
#check @Center.Native.Algebra.SelectedRoundTrip.datumCuspReceipt
#print axioms Center.Native.Algebra.SelectedRoundTrip.datumCuspReceipt
#check @Center.Native.Algebra.SelectedRoundTrip.datumCuspCorrection_constant
#print axioms Center.Native.Algebra.SelectedRoundTrip.datumCuspCorrection_constant
#check @Center.Native.Algebra.SelectedRoundTrip.zStar
#print axioms Center.Native.Algebra.SelectedRoundTrip.zStar
#check @Center.Native.Algebra.SelectedRoundTrip.recoveredParameter
#print axioms Center.Native.Algebra.SelectedRoundTrip.recoveredParameter
#check @Center.Native.Algebra.SelectedRoundTrip.parameterRecovery
#print axioms Center.Native.Algebra.SelectedRoundTrip.parameterRecovery
#check @Center.Native.Algebra.SelectedRoundTrip.selectedPlane_injective
#print axioms Center.Native.Algebra.SelectedRoundTrip.selectedPlane_injective
#check @Center.Native.Algebra.SelectedRoundTrip.intrinsicSelectedPlane
#print axioms Center.Native.Algebra.SelectedRoundTrip.intrinsicSelectedPlane
/-! ## Selected round trip, `Center.Native.Algebra.SelectedRoundTrip` (K9 N15-N16) -/
#check @Center.Native.Algebra.SelectedRoundTrip.datumComparison
#print axioms Center.Native.Algebra.SelectedRoundTrip.datumComparison
#check @Center.Native.Algebra.SelectedRoundTrip.datumComparison_zeroDefect
#print axioms Center.Native.Algebra.SelectedRoundTrip.datumComparison_zeroDefect
#check @Center.Native.Algebra.SelectedRoundTrip.datumCenterData
#print axioms Center.Native.Algebra.SelectedRoundTrip.datumCenterData
#check @Center.Native.Algebra.SelectedRoundTrip.datumCenterData_spec
#print axioms Center.Native.Algebra.SelectedRoundTrip.datumCenterData_spec
#check @Center.Native.Algebra.SelectedRoundTrip.datumProjection_equations
#print axioms Center.Native.Algebra.SelectedRoundTrip.datumProjection_equations
/-! ## Selected round trip, `Center.Native.Algebra.SelectedRoundTrip` (K9 N18-N19) -/
#check @Center.Native.Algebra.SelectedRoundTrip.CarrierSystem
#print axioms Center.Native.Algebra.SelectedRoundTrip.CarrierSystem
#check @Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.mk
#print axioms Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.mk
#check @Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.Index
#print axioms Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.Index
#check @Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.carrier
#print axioms Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.carrier
#check @Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.topology
#print axioms Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.topology
#check @Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.canonicalIndex
#print axioms Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.canonicalIndex
#check @Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.canonicalIdentification
#print axioms Center.Native.Algebra.SelectedRoundTrip.CarrierSystem.canonicalIdentification
#check @Center.Native.Algebra.SelectedRoundTrip.nativeCarrierSystem
#print axioms Center.Native.Algebra.SelectedRoundTrip.nativeCarrierSystem
#check @Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation
#print axioms Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation
#check @Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.mk
#print axioms Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.mk
#check @Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.datum
#print axioms Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.datum
#check @Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.index
#print axioms Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.index
#check @Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.identification
#print axioms Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.identification
#check @Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.charts
#print axioms Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.charts
#check @Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.alpha
#print axioms Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.alpha
#check @Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.beta
#print axioms Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.beta
#check @Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.projection
#print axioms Center.Native.Algebra.SelectedRoundTrip.SelectedPresentation.projection
#check @Center.Native.Algebra.SelectedRoundTrip.PresentationEquivalent
#print axioms Center.Native.Algebra.SelectedRoundTrip.PresentationEquivalent
#check @Center.Native.Algebra.SelectedRoundTrip.presentationEquivalent_iff
#print axioms Center.Native.Algebra.SelectedRoundTrip.presentationEquivalent_iff
#check @Center.Native.Algebra.SelectedRoundTrip.presentation_comparison
#print axioms Center.Native.Algebra.SelectedRoundTrip.presentation_comparison
#check @Center.Native.Algebra.SelectedRoundTrip.presentation_comparison_cap
#print axioms Center.Native.Algebra.SelectedRoundTrip.presentation_comparison_cap
#check @Center.Native.Algebra.SelectedRoundTrip.presentation_comparison_unique
#print axioms Center.Native.Algebra.SelectedRoundTrip.presentation_comparison_unique
#check @Center.Native.Algebra.SelectedRoundTrip.canonicalPresentation
#print axioms Center.Native.Algebra.SelectedRoundTrip.canonicalPresentation
#check @Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay
#print axioms Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay
#check @Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.mk
#print axioms Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.mk
#check @Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.t
#print axioms Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.t
#check @Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.u
#print axioms Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.u
#check @Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.v
#print axioms Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.v
#check @Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.scalar
#print axioms Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.scalar
#check @Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.first
#print axioms Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.first
#check @Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.second
#print axioms Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.second
#check @Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.parameter
#print axioms Center.Native.Algebra.SelectedRoundTrip.PeriodDisplay.parameter
#check @Center.Native.Algebra.SelectedRoundTrip.canonicalPeriodDisplay
#print axioms Center.Native.Algebra.SelectedRoundTrip.canonicalPeriodDisplay
#check @Center.Native.Algebra.SelectedRoundTrip.periodDisplay_unique
#print axioms Center.Native.Algebra.SelectedRoundTrip.periodDisplay_unique
#check @Center.Native.Algebra.SelectedRoundTrip.Splitting
#print axioms Center.Native.Algebra.SelectedRoundTrip.Splitting
#check @Center.Native.Algebra.SelectedRoundTrip.canonicalSplitting
#print axioms Center.Native.Algebra.SelectedRoundTrip.canonicalSplitting
#check @Center.Native.Algebra.SelectedRoundTrip.Representative
#print axioms Center.Native.Algebra.SelectedRoundTrip.Representative
#check @Center.Native.Algebra.SelectedRoundTrip.Representative.mk
#print axioms Center.Native.Algebra.SelectedRoundTrip.Representative.mk
#check @Center.Native.Algebra.SelectedRoundTrip.Representative.presentation
#print axioms Center.Native.Algebra.SelectedRoundTrip.Representative.presentation
#check @Center.Native.Algebra.SelectedRoundTrip.Representative.splitting
#print axioms Center.Native.Algebra.SelectedRoundTrip.Representative.splitting
#check @Center.Native.Algebra.SelectedRoundTrip.Representative.period
#print axioms Center.Native.Algebra.SelectedRoundTrip.Representative.period
#check @Center.Native.Algebra.SelectedRoundTrip.Representative.datum
#print axioms Center.Native.Algebra.SelectedRoundTrip.Representative.datum
#check @Center.Native.Algebra.SelectedRoundTrip.RepresentativeEquivalent
#print axioms Center.Native.Algebra.SelectedRoundTrip.RepresentativeEquivalent
#check @Center.Native.Algebra.SelectedRoundTrip.representativeEquivalent_iff
#print axioms Center.Native.Algebra.SelectedRoundTrip.representativeEquivalent_iff
#check @Center.Native.Algebra.SelectedRoundTrip.representativeEquivalent_equivalence
#print axioms Center.Native.Algebra.SelectedRoundTrip.representativeEquivalent_equivalence
#check @Center.Native.Algebra.SelectedRoundTrip.representativeSetoid
#print axioms Center.Native.Algebra.SelectedRoundTrip.representativeSetoid
#check @Center.Native.Algebra.SelectedRoundTrip.Selected
#print axioms Center.Native.Algebra.SelectedRoundTrip.Selected
#check @Center.Native.Algebra.SelectedRoundTrip.canonicalRepresentative
#print axioms Center.Native.Algebra.SelectedRoundTrip.canonicalRepresentative
#check @Center.Native.Algebra.SelectedRoundTrip.q
#print axioms Center.Native.Algebra.SelectedRoundTrip.q
#check @Center.Native.Algebra.SelectedRoundTrip.parameter_wellDefined
#print axioms Center.Native.Algebra.SelectedRoundTrip.parameter_wellDefined
#check @Center.Native.Algebra.SelectedRoundTrip.parameter
#print axioms Center.Native.Algebra.SelectedRoundTrip.parameter
#check @Center.Native.Algebra.SelectedRoundTrip.q_parameter
#print axioms Center.Native.Algebra.SelectedRoundTrip.q_parameter
#check @Center.Native.Algebra.SelectedRoundTrip.parameter_q
#print axioms Center.Native.Algebra.SelectedRoundTrip.parameter_q
#check @Center.Native.Algebra.SelectedRoundTrip.nu
#print axioms Center.Native.Algebra.SelectedRoundTrip.nu
#check @Center.Native.Algebra.SelectedRoundTrip.nu_mk
#print axioms Center.Native.Algebra.SelectedRoundTrip.nu_mk
#check @Center.Native.Algebra.SelectedRoundTrip.selectedNormalForm
#print axioms Center.Native.Algebra.SelectedRoundTrip.selectedNormalForm
#check @Center.Native.Algebra.SelectedRoundTrip.W4Selected
#print axioms Center.Native.Algebra.SelectedRoundTrip.W4Selected
#check @Center.Native.Algebra.SelectedRoundTrip.W5Selected
#print axioms Center.Native.Algebra.SelectedRoundTrip.W5Selected
#check @Center.Native.Algebra.SelectedRoundTrip.W6Selected
#print axioms Center.Native.Algebra.SelectedRoundTrip.W6Selected
#check @Center.Native.Algebra.SelectedRoundTrip.W7Selected
#print axioms Center.Native.Algebra.SelectedRoundTrip.W7Selected
#check @Center.Native.Algebra.SelectedRoundTrip.nu4
#print axioms Center.Native.Algebra.SelectedRoundTrip.nu4
#check @Center.Native.Algebra.SelectedRoundTrip.nu5
#print axioms Center.Native.Algebra.SelectedRoundTrip.nu5
#check @Center.Native.Algebra.SelectedRoundTrip.nu6
#print axioms Center.Native.Algebra.SelectedRoundTrip.nu6
#check @Center.Native.Algebra.SelectedRoundTrip.nu7
#print axioms Center.Native.Algebra.SelectedRoundTrip.nu7
/-! ## Selected round trip, `Center.Native.Algebra.SelectedRoundTrip` (K9 N20-N23) -/
#check @Center.Native.Algebra.SelectedRoundTrip.interpretation
#print axioms Center.Native.Algebra.SelectedRoundTrip.interpretation
#check @Center.Native.Algebra.SelectedRoundTrip.f45
#print axioms Center.Native.Algebra.SelectedRoundTrip.f45
#check @Center.Native.Algebra.SelectedRoundTrip.f54
#print axioms Center.Native.Algebra.SelectedRoundTrip.f54
#check @Center.Native.Algebra.SelectedRoundTrip.f56
#print axioms Center.Native.Algebra.SelectedRoundTrip.f56
#check @Center.Native.Algebra.SelectedRoundTrip.f65
#print axioms Center.Native.Algebra.SelectedRoundTrip.f65
#check @Center.Native.Algebra.SelectedRoundTrip.f67
#print axioms Center.Native.Algebra.SelectedRoundTrip.f67
#check @Center.Native.Algebra.SelectedRoundTrip.f76
#print axioms Center.Native.Algebra.SelectedRoundTrip.f76
#check @Center.Native.Algebra.SelectedRoundTrip.f45_reconstruct
#print axioms Center.Native.Algebra.SelectedRoundTrip.f45_reconstruct
#check @Center.Native.Algebra.SelectedRoundTrip.f54_extract_canonical
#print axioms Center.Native.Algebra.SelectedRoundTrip.f54_extract_canonical
#check @Center.Native.Algebra.SelectedRoundTrip.extraction_anySplitting
#print axioms Center.Native.Algebra.SelectedRoundTrip.extraction_anySplitting
#check @Center.Native.Algebra.SelectedRoundTrip.f56_selectPeriod
#print axioms Center.Native.Algebra.SelectedRoundTrip.f56_selectPeriod
#check @Center.Native.Algebra.SelectedRoundTrip.f65_forgetPeriod
#print axioms Center.Native.Algebra.SelectedRoundTrip.f65_forgetPeriod
#check @Center.Native.Algebra.SelectedRoundTrip.f67_graphRealize
#print axioms Center.Native.Algebra.SelectedRoundTrip.f67_graphRealize
#check @Center.Native.Algebra.SelectedRoundTrip.f76_kernel
#print axioms Center.Native.Algebra.SelectedRoundTrip.f76_kernel
#check @Center.Native.Algebra.SelectedRoundTrip.selected_parameter_preserved
#print axioms Center.Native.Algebra.SelectedRoundTrip.selected_parameter_preserved
#check @Center.Native.Algebra.SelectedRoundTrip.selected_retainedData_preserved
#print axioms Center.Native.Algebra.SelectedRoundTrip.selected_retainedData_preserved
#check @Center.Native.Algebra.SelectedRoundTrip.selected_round_trip
#print axioms Center.Native.Algebra.SelectedRoundTrip.selected_round_trip
#check @Center.Native.Algebra.SelectedRoundTrip.selected_fibre_singleton
#print axioms Center.Native.Algebra.SelectedRoundTrip.selected_fibre_singleton
/-! ## Selected round trip, `Center.Native.Algebra.SelectedRoundTrip` (K9 N24-N25) -/
#check @Center.Native.Algebra.SelectedRoundTrip.roundTrip_classTransport
#print axioms Center.Native.Algebra.SelectedRoundTrip.roundTrip_classTransport
#check @Center.Native.Algebra.SelectedRoundTrip.roundTrip_transport
#print axioms Center.Native.Algebra.SelectedRoundTrip.roundTrip_transport
#check @Center.Native.Algebra.SelectedRoundTrip.sameTarget_transition
#print axioms Center.Native.Algebra.SelectedRoundTrip.sameTarget_transition
/-! ## Selected round trip, `Center.Native.Algebra.SelectedRoundTrip` (K9 N26) -/
#check @Center.Native.Algebra.SelectedRoundTrip.forgetDatum
#print axioms Center.Native.Algebra.SelectedRoundTrip.forgetDatum
#check @Center.Native.Algebra.SelectedRoundTrip.forgetSelected
#print axioms Center.Native.Algebra.SelectedRoundTrip.forgetSelected
#check @Center.Native.Algebra.SelectedRoundTrip.forgetSelected_canonical
#print axioms Center.Native.Algebra.SelectedRoundTrip.forgetSelected_canonical
#check @Center.Native.Algebra.SelectedRoundTrip.forgetDatum_atlas
#print axioms Center.Native.Algebra.SelectedRoundTrip.forgetDatum_atlas
/-! ## Selected round trip, `Center.Native.Algebra.SelectedRoundTrip` (K9 N27) -/
#check @Center.Native.Algebra.SelectedRoundTrip.UpperSelected
#print axioms Center.Native.Algebra.SelectedRoundTrip.UpperSelected
#check @Center.Native.Algebra.SelectedRoundTrip.conventionEquiv
#print axioms Center.Native.Algebra.SelectedRoundTrip.conventionEquiv
#check @Center.Native.Algebra.SelectedRoundTrip.upperInterpretation
#print axioms Center.Native.Algebra.SelectedRoundTrip.upperInterpretation
#check @Center.Native.Algebra.SelectedRoundTrip.selected_round_trip_upper
#print axioms Center.Native.Algebra.SelectedRoundTrip.selected_round_trip_upper
#check @Center.Native.Algebra.SelectedRoundTrip.selected_convention_dictionary
#print axioms Center.Native.Algebra.SelectedRoundTrip.selected_convention_dictionary
/-! ## Selected round trip, `Center.Native.Algebra.SelectedRoundTrip` (K9 N28) -/
#check @Center.Native.Algebra.SelectedRoundTrip.datumShear_admissible
#print axioms Center.Native.Algebra.SelectedRoundTrip.datumShear_admissible
/-! ## Cusp-fibre Stage 6, seat `stage6-cusp-stalk`: N48 (native cusp stalk) -/
#check @Center.Native.CuspFibre.nativeDirectImage
#print axioms Center.Native.CuspFibre.nativeDirectImage
#check @Center.Native.CuspFibre.nativeStalkEvaluation
#print axioms Center.Native.CuspFibre.nativeStalkEvaluation
#check @Center.Native.CuspFibre.nativeStalkEquivAll
#print axioms Center.Native.CuspFibre.nativeStalkEquivAll
#check @Center.Native.CuspFibre.nativeStalkEquivAll_evaluation
#print axioms Center.Native.CuspFibre.nativeStalkEquivAll_evaluation
#check @Center.Native.CuspFibre.nativeStalkEquivAll_succ
#print axioms Center.Native.CuspFibre.nativeStalkEquivAll_succ
#print axioms Center.Native.CuspFibre.nativeStalkEvaluation_isIso
/-! ## Cusp-fibre Stage 6, seat `stage6-cusp-stalk-2`: N52 (native sheaf unit) -/
#check @Center.Native.CuspFibre.nativePuncturedBase
#print axioms Center.Native.CuspFibre.nativePuncturedBase
#check @Center.Native.CuspFibre.nativeNearbyCoordinates
#print axioms Center.Native.CuspFibre.nativeNearbyCoordinates
#check @Center.Native.CuspFibre.nativeNearbyUnit_eq_specialization
#print axioms Center.Native.CuspFibre.nativeNearbyUnit_eq_specialization
#check @Center.Native.CuspFibre.nativeNearbyUnitIso
#print axioms Center.Native.CuspFibre.nativeNearbyUnitIso
#check @Center.Native.CuspFibre.nativeNearbyUnitIso_hom
#print axioms Center.Native.CuspFibre.nativeNearbyUnitIso_hom
#check @Center.Native.CuspFibre.nativeNearbyPoint
#print axioms Center.Native.CuspFibre.nativeNearbyPoint
#check @Center.Native.CuspFibre.nativeNearbyFibreHomeo
#print axioms Center.Native.CuspFibre.nativeNearbyFibreHomeo
#check @Center.Native.CuspFibre.nativeNearbyFibreHomeo_val
#print axioms Center.Native.CuspFibre.nativeNearbyFibreHomeo_val
#check @Center.Native.CuspFibre.nativeNearbyCofinalRetractions
#print axioms Center.Native.CuspFibre.nativeNearbyCofinalRetractions
#check @Center.Native.CuspFibre.nativeNearbyFibreEvaluation
#print axioms Center.Native.CuspFibre.nativeNearbyFibreEvaluation
#check @Center.Native.CuspFibre.nativePuncturedSectionGerm
#print axioms Center.Native.CuspFibre.nativePuncturedSectionGerm
#check @Center.Native.CuspFibre.nativeNearbyCoordinates_evaluation
#print axioms Center.Native.CuspFibre.nativeNearbyCoordinates_evaluation
-- helpers
#print axioms Center.Native.CuspFibre.polarPoint
#print axioms Center.Native.CuspFibre.discBase
#print axioms Center.Native.CuspFibre.capProjection_eq_discBase
#print axioms Center.Native.CuspFibre.discBase_injOn
#print axioms Center.Native.CuspFibre.discBase_image
#print axioms Center.Native.CuspFibre.cuspPreimageHomeo
#print axioms Center.Native.CuspFibre.cuspBase_isOpenEmbedding
#print axioms Center.Native.CuspFibre.cuspChart
#print axioms Center.Native.CuspFibre.nativeSectorFibreHomeo
#print axioms Center.Native.CuspFibre.nativeSectorCofinal
#print axioms Center.Native.CuspFibre.nativeSectorEvaluation
#print axioms Center.Native.CuspFibre.nativeSectorEvaluation_isIso
#print axioms Center.Native.CuspFibre.nativeSectorSection
#print axioms Center.Native.CuspFibre.nativeSectorEvaluation_section
#print axioms Center.Native.CuspFibre.nativeSectorValue_isLocallyConstant
#print axioms Center.Native.CuspFibre.nativeSectorEvaluation_overlap
#print axioms Center.Native.CuspFibre.nativePuncturedValue_invariant
#print axioms Center.Native.CuspFibre.nativePuncturedSection
#print axioms Center.Native.CuspFibre.nativePuncturedCoordinates
#print axioms Center.Native.CuspFibre.nativePuncturedCoordinates_evaluation
#print axioms Center.Native.CuspFibre.nativePuncturedCoordinates_restrict
#print axioms Center.Native.CuspFibre.nativeRealEvaluation
#print axioms Center.Native.CuspFibre.nativeSectorEvaluation_slit_real
#print axioms Center.Native.CuspFibre.nativeCuspOpen_inf_eq
#print axioms Center.Native.CuspFibre.discBase_real
#print axioms Center.Native.CuspFibre.nativeNearbyFibreEvaluation_germ
#print axioms Center.Native.CuspFibre.nativeNearbyEvaluation
#print axioms Center.Native.CuspFibre.modelTubeHomeo
#print axioms Center.Native.CuspFibre.nativeClemensToW
#print axioms Center.Native.CuspFibre.cuspClassGerm
#print axioms Center.Native.CuspFibre.nativeStalkEquivAll_cuspClassGerm
#print axioms Center.Native.CuspFibre.nativeClemensToW_nearby
#print axioms Center.Native.CuspFibre.nativeNearbyCoordinates_unit_cuspClassGerm
#print axioms Center.Native.CuspFibre.nativePuncturedBase_compl
#print axioms Center.Native.CuspFibre.nativeNearbyStalkUnit_isIso
#print axioms Center.Native.CuspFibre.monodromy_eq
#print axioms Center.Native.CuspFibre.invariantsTransfer
#print axioms Center.Native.CuspFibre.nativeCapEquiv_marking
/-! ## Cusp-fibre Stage 6, seat `stage6-cusp-stalk-2`: N50 (model unit, amended placement) -/
#check @Geometry.Toric.A2.nearbyUnit_eq_specialization
#print axioms Geometry.Toric.A2.nearbyUnit_eq_specialization
#print axioms Geometry.Toric.A2.clemensToW_nearby
/-! ## `Center.Native.ForwardStalks` (forward-page N04) -/
#check @Center.Native.ForwardPage.restrictionUnit
#print axioms Center.Native.ForwardPage.restrictionUnit
#check @Center.Native.ForwardPage.stalkUnit
#print axioms Center.Native.ForwardPage.stalkUnit
#check @Center.Native.ForwardPage.finiteEvaluation_bijective
#print axioms Center.Native.ForwardPage.finiteEvaluation_bijective
#check @Center.Native.ForwardPage.literalFibreCohomology
#print axioms Center.Native.ForwardPage.literalFibreCohomology
#check @Center.Native.ForwardPage.literalFibreEvaluationPositive
#print axioms Center.Native.ForwardPage.literalFibreEvaluationPositive
#check @Center.Native.ForwardPage.literalFibreNeighborhoodGermPositive
#print axioms Center.Native.ForwardPage.literalFibreNeighborhoodGermPositive
#check @Center.Native.ForwardPage.literalFibreOpenEvaluation
#print axioms Center.Native.ForwardPage.literalFibreOpenEvaluation
#check @Center.Native.ForwardPage.literalFibreEvaluationPositive_germ
#print axioms Center.Native.ForwardPage.literalFibreEvaluationPositive_germ
#check @Center.Native.ForwardPage.literalFibreEvaluationPositive_bijective
#print axioms Center.Native.ForwardPage.literalFibreEvaluationPositive_bijective
#check @Center.Native.ForwardPage.literalFibreEvaluationZero
#print axioms Center.Native.ForwardPage.literalFibreEvaluationZero
#check @Center.Native.ForwardPage.literalFibreEvaluation
#print axioms Center.Native.ForwardPage.literalFibreEvaluation
#check @Center.Native.ForwardPage.literalFibreEvaluation_zero
#print axioms Center.Native.ForwardPage.literalFibreEvaluation_zero
#check @Center.Native.ForwardPage.literalFibreEvaluation_succ
#print axioms Center.Native.ForwardPage.literalFibreEvaluation_succ
#check @Center.Native.ForwardPage.literalFibreEvaluationZero_bijective
#print axioms Center.Native.ForwardPage.literalFibreEvaluationZero_bijective
#check @Center.Native.ForwardPage.literalFibreEvaluation_bijective
#print axioms Center.Native.ForwardPage.literalFibreEvaluation_bijective
#check @Center.Native.ForwardPage.fibreModelPullback
#print axioms Center.Native.ForwardPage.fibreModelPullback
#check @Center.Native.ForwardPage.fibreModelPullback_bijective
#print axioms Center.Native.ForwardPage.fibreModelPullback_bijective
#check @Center.Native.ForwardPage.finiteModelEvaluation
#print axioms Center.Native.ForwardPage.finiteModelEvaluation
#check @Center.Native.ForwardPage.finiteModelEvaluation_bijective
#print axioms Center.Native.ForwardPage.finiteModelEvaluation_bijective
#check @Center.Native.ForwardPage.finiteModelEvaluation_succ_germ
#print axioms Center.Native.ForwardPage.finiteModelEvaluation_succ_germ
#check @Center.Native.ForwardPage.literalFibreNeighborhoodGermZero
#print axioms Center.Native.ForwardPage.literalFibreNeighborhoodGermZero
#check @Center.Native.ForwardPage.literalFibreEvaluationZero_germ
#print axioms Center.Native.ForwardPage.literalFibreEvaluationZero_germ
#check @Center.Native.ForwardPage.literalFibreNeighborhoodGerm
#print axioms Center.Native.ForwardPage.literalFibreNeighborhoodGerm
#check @Center.Native.ForwardPage.literalFibreEvaluation_germ
#print axioms Center.Native.ForwardPage.literalFibreEvaluation_germ
#check @Center.Native.ForwardPage.finiteModelEvaluation_germ
#print axioms Center.Native.ForwardPage.finiteModelEvaluation_germ
/-! ## `Center.Native.ForwardStalks` (forward-page N04a) -/
#check @Center.Native.ForwardPage.finiteUnit_square
#print axioms Center.Native.ForwardPage.finiteUnit_square
#check @Center.Native.ForwardPage.monodromyInvariants
#print axioms Center.Native.ForwardPage.monodromyInvariants
#check @Center.Native.ForwardPage.singularModelCohomology
#print axioms Center.Native.ForwardPage.singularModelCohomology
#check @Center.Native.ForwardPage.markedSpecialization
#print axioms Center.Native.ForwardPage.markedSpecialization
#check @Center.Native.ForwardPage.markedSpecialization_val
#print axioms Center.Native.ForwardPage.markedSpecialization_val
#check @Center.Native.ForwardPage.finiteMonodromy
#print axioms Center.Native.ForwardPage.finiteMonodromy
#check @Center.Native.ForwardPage.finiteSpecialization
#print axioms Center.Native.ForwardPage.finiteSpecialization
#check @Center.Native.ForwardPage.modelSingularEvaluationPositive
#print axioms Center.Native.ForwardPage.modelSingularEvaluationPositive
#check @Center.Native.ForwardPage.finiteMarkedUnit_square
#print axioms Center.Native.ForwardPage.finiteMarkedUnit_square
#check @Center.Native.ForwardPage.modelSingularEvaluationZero
#print axioms Center.Native.ForwardPage.modelSingularEvaluationZero
#check @Center.Native.ForwardPage.modelSingularEvaluationZero_bijective
#print axioms Center.Native.ForwardPage.modelSingularEvaluationZero_bijective
#check @Center.Native.ForwardPage.modelSingularEvaluation
#print axioms Center.Native.ForwardPage.modelSingularEvaluation
#check @Center.Native.ForwardPage.modelSingularEvaluation_succ
#print axioms Center.Native.ForwardPage.modelSingularEvaluation_succ
#check @Center.Native.ForwardPage.finiteMarkedUnit_all_degrees
#print axioms Center.Native.ForwardPage.finiteMarkedUnit_all_degrees
/-! ## `Center.Native.ForwardStalks` (forward-page N04b) -/
#check @Center.Native.ForwardPage.finitePullback_kernel
#print axioms Center.Native.ForwardPage.finitePullback_kernel
#check @Center.Native.ForwardPage.finiteSpecialization_kernel
#print axioms Center.Native.ForwardPage.finiteSpecialization_kernel
/-! ## `Center.Native.ForwardStalks` (forward-page N04c) -/
#check @Center.Native.ForwardPage.finitePullback_cokernel_card
#print axioms Center.Native.ForwardPage.finitePullback_cokernel_card
#check @Center.Native.ForwardPage.finiteSpecialization_cokernel_card
#print axioms Center.Native.ForwardPage.finiteSpecialization_cokernel_card
/-! ## `Center.Native.ForwardStalks` (forward-page N04d) -/
#check @Center.Native.ForwardPage.finitePullback_common_line
#print axioms Center.Native.ForwardPage.finitePullback_common_line
#check @Center.Native.ForwardPage.finiteCommonGenerator
#print axioms Center.Native.ForwardPage.finiteCommonGenerator
#check @Center.Native.ForwardPage.finiteSpecialization_common_line
#print axioms Center.Native.ForwardPage.finiteSpecialization_common_line
/-! ## `Center.Native.ForwardStalks` (forward-page N05) -/
#check @Center.Native.ForwardPage.cuspEvaluation_bijective
#print axioms Center.Native.ForwardPage.cuspEvaluation_bijective
#check @Center.Native.ForwardPage.literalCuspEvaluationPositive_bijective
#print axioms Center.Native.ForwardPage.literalCuspEvaluationPositive_bijective
#check @Center.Native.ForwardPage.cuspModelEvaluation
#print axioms Center.Native.ForwardPage.cuspModelEvaluation
#check @Center.Native.ForwardPage.cuspModelEvaluation_bijective
#print axioms Center.Native.ForwardPage.cuspModelEvaluation_bijective
/-! ## `Center.Native.ForwardPageGeometry` (forward-page N03e) -/
#check @Center.Native.ForwardPage.directImage_isZero_above_four
#print axioms Center.Native.ForwardPage.directImage_isZero_above_four
/-! ## `Center.Native.ForwardStalks` (forward-page N03e) -/
#check @Center.Native.ForwardPage.directImage_isZero_above_four_of_evaluation
#print axioms Center.Native.ForwardPage.directImage_isZero_above_four_of_evaluation
#check @Center.Native.ForwardPage.literalFibre_isZero_of_model
#print axioms Center.Native.ForwardPage.literalFibre_isZero_of_model
/-! ## `Center.Native.ForwardStalks` (forward-page N05a) -/
#check @Center.Native.ForwardPage.cuspPullback_bijective
#print axioms Center.Native.ForwardPage.cuspPullback_bijective
#check @Center.Native.ForwardPage.cuspSpecialization
#print axioms Center.Native.ForwardPage.cuspSpecialization
#check @Center.Native.ForwardPage.cuspSpecialization_bijective
#print axioms Center.Native.ForwardPage.cuspSpecialization_bijective
/-! ## `Center.Native.ForwardStalks` (forward-page N05b) -/
#check @Center.Native.ForwardPage.cuspUnit_square
#print axioms Center.Native.ForwardPage.cuspUnit_square
#check @Center.Native.ForwardPage.cuspMarkedUnit_square
#print axioms Center.Native.ForwardPage.cuspMarkedUnit_square
#check @Center.Native.ForwardPage.cuspMarkedUnit_all_degrees
#print axioms Center.Native.ForwardPage.cuspMarkedUnit_all_degrees
/-! ## `Center.Native.ForwardSections` (forward-page N10) -/
#check @Center.Native.ForwardPage.regularRestriction
#print axioms Center.Native.ForwardPage.regularRestriction
#check @Center.Native.ForwardPage.regularRestriction_injective
#print axioms Center.Native.ForwardPage.regularRestriction_injective
#check @Center.Native.ForwardPage.nearbyGlobalCoordinate
#print axioms Center.Native.ForwardPage.nearbyGlobalCoordinate
#check @Center.Native.ForwardPage.nearbyGlobalCoordinate_unit
#print axioms Center.Native.ForwardPage.nearbyGlobalCoordinate_unit
#check @Center.Native.ForwardPage.nearbyIntegerGerm
#print axioms Center.Native.ForwardPage.nearbyIntegerGerm
#check @Center.Native.ForwardPage.finiteBasePoint
#print axioms Center.Native.ForwardPage.finiteBasePoint
#check @Center.Native.ForwardPage.finiteBasePoint_injective
#print axioms Center.Native.ForwardPage.finiteBasePoint_injective
#check @Center.Native.ForwardPage.regularOpen_complement
#print axioms Center.Native.ForwardPage.regularOpen_complement
#check @Center.Native.ForwardPage.stalkUnit_injective_from_fibre_squares
#print axioms Center.Native.ForwardPage.stalkUnit_injective_from_fibre_squares
#check @Center.Native.ForwardPage.regularRestriction_injective_from_fibre_squares
#print axioms Center.Native.ForwardPage.regularRestriction_injective_from_fibre_squares
#check @Center.Native.ForwardPage.singularBasePoint
#print axioms Center.Native.ForwardPage.singularBasePoint
#check @Center.Native.ForwardPage.singularMonodromy
#print axioms Center.Native.ForwardPage.singularMonodromy
#check @Center.Native.ForwardPage.singularCommonGenerator
#print axioms Center.Native.ForwardPage.singularCommonGenerator
#check @Center.Native.ForwardPage.singularCommonGenerator_infinite
#print axioms Center.Native.ForwardPage.singularCommonGenerator_infinite
#check @Center.Native.ForwardPage.regularRestriction_injective_from_models
#print axioms Center.Native.ForwardPage.regularRestriction_injective_from_models
/-! ## `Center.Native.ForwardSections` (forward-page N10a) -/
#check @Center.Native.ForwardPage.regularRestriction_range
#print axioms Center.Native.ForwardPage.regularRestriction_range
#check @Center.Native.ForwardPage.nearbyIntegerGerm_mem_range
#print axioms Center.Native.ForwardPage.nearbyIntegerGerm_mem_range
#check @Center.Native.ForwardPage.regularRestriction_range_from_fibre_squares
#print axioms Center.Native.ForwardPage.regularRestriction_range_from_fibre_squares
#check @Center.Native.ForwardPage.regularRestriction_range_from_models
#print axioms Center.Native.ForwardPage.regularRestriction_range_from_models
#check @Center.Native.ForwardPage.nearbyIntegerGerm_marked
#print axioms Center.Native.ForwardPage.nearbyIntegerGerm_marked
/-! ## `Center.Native.ForwardSections` (forward-page N10b) -/
#check @Center.Native.ForwardPage.sourceCoordinate
#print axioms Center.Native.ForwardPage.sourceCoordinate
#check @Center.Native.ForwardPage.sourceCoordinate_mul
#print axioms Center.Native.ForwardPage.sourceCoordinate_mul
#check @Center.Native.ForwardPage.sourceCoordinate_symm
#print axioms Center.Native.ForwardPage.sourceCoordinate_symm
#check @Center.Native.ForwardPage.sourceLerayCoordinate
#print axioms Center.Native.ForwardPage.sourceLerayCoordinate
#check @Center.Native.ForwardPage.sourceLerayCoordinate_normalization
#print axioms Center.Native.ForwardPage.sourceLerayCoordinate_normalization
#check @Center.Native.ForwardPage.sourcePageClass
#print axioms Center.Native.ForwardPage.sourcePageClass
#check @Center.Native.ForwardPage.sectionsAtZero
#print axioms Center.Native.ForwardPage.sectionsAtZero
/-! ## `Center.Native.ForwardMiddle` (forward-page N13) -/
#check @Center.Native.ForwardPage.quotientSectionMap
#print axioms Center.Native.ForwardPage.quotientSectionMap
#check @Center.Native.ForwardPage.fullFiniteQuotient_surjective
#print axioms Center.Native.ForwardPage.fullFiniteQuotient_surjective
#check @Center.Native.ForwardPage.finiteCokernelStalk
#print axioms Center.Native.ForwardPage.finiteCokernelStalk
#check @Center.Native.ForwardPage.finiteCokernelGenerator
#print axioms Center.Native.ForwardPage.finiteCokernelGenerator
#check @Center.Native.ForwardPage.finiteCokernelOrder
#print axioms Center.Native.ForwardPage.finiteCokernelOrder
#check @Center.Native.ForwardPage.finiteCokernelGenerator_generates
#print axioms Center.Native.ForwardPage.finiteCokernelGenerator_generates
#check @Center.Native.ForwardPage.finiteCokernelCoordinate
#print axioms Center.Native.ForwardPage.finiteCokernelCoordinate
#check @Center.Native.ForwardPage.finiteCokernelCoordinate_generator
#print axioms Center.Native.ForwardPage.finiteCokernelCoordinate_generator
#check @Center.Native.ForwardPage.finiteCokernel_supported
#print axioms Center.Native.ForwardPage.finiteCokernel_supported
#check @Center.Native.ForwardPage.fullFiniteCokernelCoordinate
#print axioms Center.Native.ForwardPage.fullFiniteCokernelCoordinate
#check @Center.Native.ForwardPage.fullFiniteCokernelCoordinate_value
#print axioms Center.Native.ForwardPage.fullFiniteCokernelCoordinate_value
#check @Center.Native.ForwardPage.quotientSectionMap_surjective_from_stalks
#print axioms Center.Native.ForwardPage.quotientSectionMap_surjective_from_stalks
#check @Center.Native.ForwardPage.fullDegreeTwoCokernelCoordinate
#print axioms Center.Native.ForwardPage.fullDegreeTwoCokernelCoordinate
#check @Center.Native.ForwardPage.finiteCokernelModelEquiv
#print axioms Center.Native.ForwardPage.finiteCokernelModelEquiv
#check @Center.Native.ForwardPage.finiteCokernelModelEquiv_generator
#print axioms Center.Native.ForwardPage.finiteCokernelModelEquiv_generator
#check @Center.Native.ForwardPage.finiteCokernel_card_order_from_model
#print axioms Center.Native.ForwardPage.finiteCokernel_card_order_from_model
/-! ## `Center.Native.LatticeTableHigher` (forward-page N13a) -/
#check @Center.Native.ForwardLattice.oneParabolic_numerator
#print axioms Center.Native.ForwardLattice.oneParabolic_numerator
#check @Center.Native.ForwardLattice.oneParabolic_denominator
#print axioms Center.Native.ForwardLattice.oneParabolic_denominator
/-! ## `Center.Native.LatticeTableHigher` (forward-page N13b) -/
#check @Center.Native.ForwardLattice.twoParabolic_numerator
#print axioms Center.Native.ForwardLattice.twoParabolic_numerator
#check @Center.Native.ForwardLattice.twoParabolic_denominator
#print axioms Center.Native.ForwardLattice.twoParabolic_denominator
/-! ## `Center.Native.ForwardMiddleColumn` (forward-page N13c) -/
#check @Center.Native.ForwardPage.nearbyMiddleCohomology
#print axioms Center.Native.ForwardPage.nearbyMiddleCohomology
#check @Center.Native.ForwardPage.middleColumn_subsingleton
#print axioms Center.Native.ForwardPage.middleColumn_subsingleton
/-! ## `Center.Native.ForwardTorusMarking` (forward-page N06b; coordinates_1–3 re-indexed by `Fin.rev`) -/
#check @Center.Native.ForwardPage.torusCoefficientEquiv
#print axioms Center.Native.ForwardPage.torusCoefficientEquiv
#check @Center.Native.ForwardPage.markedExteriorCohomology
#print axioms Center.Native.ForwardPage.markedExteriorCohomology
#check @Center.Native.ForwardPage.markedTorusEvaluation
#print axioms Center.Native.ForwardPage.markedTorusEvaluation
#check @Center.Native.ForwardPage.markedTorusEvaluation_cup
#print axioms Center.Native.ForwardPage.markedTorusEvaluation_cup
#check @Center.Native.ForwardPage.markedTorusEvaluation_subtorus
#print axioms Center.Native.ForwardPage.markedTorusEvaluation_subtorus
#check @Center.Native.ForwardPage.markedTorusVector
#print axioms Center.Native.ForwardPage.markedTorusVector
#check @Center.Native.ForwardPage.markedTorusEvaluation_coordinates_1
#print axioms Center.Native.ForwardPage.markedTorusEvaluation_coordinates_1
#check @Center.Native.ForwardPage.markedTorusEvaluation_coordinates_2
#print axioms Center.Native.ForwardPage.markedTorusEvaluation_coordinates_2
#check @Center.Native.ForwardPage.markedTorusEvaluation_coordinates_3
#print axioms Center.Native.ForwardPage.markedTorusEvaluation_coordinates_3
/-! ## `Center.Native.ForwardClutching` (forward-page N22) -/
#check @Center.Native.ForwardPage.markedCharacterClasses
#print axioms Center.Native.ForwardPage.markedCharacterClasses
#check @Center.Native.ForwardPage.capCharacterAdd
#print axioms Center.Native.ForwardPage.capCharacterAdd
#check @Center.Native.ForwardPage.capCharacter
#print axioms Center.Native.ForwardPage.capCharacter
#check @Center.Native.ForwardPage.capCharacter_quotient
#print axioms Center.Native.ForwardPage.capCharacter_quotient
#check @Center.Native.ForwardPage.markedCapCharacter
#print axioms Center.Native.ForwardPage.markedCapCharacter
#check @Center.Native.ForwardPage.markedCharacterClassesFromCap
#print axioms Center.Native.ForwardPage.markedCharacterClassesFromCap
/-! ## `Center.Native.ForwardClutching` (forward-page N22b) -/
#check @Center.Native.ForwardPage.overlapCharacter_equation
#print axioms Center.Native.ForwardPage.overlapCharacter_equation
#check @Center.Native.ForwardPage.overlapCohomology_equation
#print axioms Center.Native.ForwardPage.overlapCohomology_equation
#check @Center.Native.ForwardPage.markedOverlapCharacter_equation
#print axioms Center.Native.ForwardPage.markedOverlapCharacter_equation
#check @Center.Native.ForwardPage.markedOverlapCohomology_equation
#print axioms Center.Native.ForwardPage.markedOverlapCohomology_equation
/-! ## `Center.Native.ForwardClutching` (forward-page N22a, B-N22a-1) -/
#check @Center.Native.ForwardPage.localSingularEdge
#print axioms Center.Native.ForwardPage.localSingularEdge
#check @Center.Native.ForwardPage.localSingularEdge_restriction
#print axioms Center.Native.ForwardPage.localSingularEdge_restriction
#check @Center.Native.ForwardPage.regularFibreInPiece
#print axioms Center.Native.ForwardPage.regularFibreInPiece
#check @Center.Native.ForwardPage.markedOpenCharacter_fibrePeriod
#print axioms Center.Native.ForwardPage.markedOpenCharacter_fibrePeriod
#check @Center.Native.ForwardPage.markedCapCharacter_fibrePeriod
#print axioms Center.Native.ForwardPage.markedCapCharacter_fibrePeriod
/-! ## `Center.Native.ForwardClutching` (forward-page N22a, B-N22a-stalk, ζ identification) -/
#check @Center.Native.ForwardPage.regularSectionsEquivInvariants_stalkMap
#print axioms Center.Native.ForwardPage.regularSectionsEquivInvariants_stalkMap
#check @Center.Native.ForwardPage.regularSectionsEquivInt_stalkMap
#print axioms Center.Native.ForwardPage.regularSectionsEquivInt_stalkMap
#check @Center.Native.ForwardPage.localSingularEdge_stalkMap_degree
#print axioms Center.Native.ForwardPage.localSingularEdge_stalkMap_degree
#check @Center.Native.ForwardPage.localSingularEdge_stalkMap
#print axioms Center.Native.ForwardPage.localSingularEdge_stalkMap
#check @Center.Native.ForwardPage.regularStalk_sheafCup
#print axioms Center.Native.ForwardPage.regularStalk_sheafCup
/-! ## `Center.Native.ForwardProducts` (forward-page N23) -/
#check @Center.Native.ForwardPage.pageProduct
#print axioms Center.Native.ForwardPage.pageProduct
#check @Center.Native.ForwardPage.source_one_cup_two
#print axioms Center.Native.ForwardPage.source_one_cup_two
/-! ## `Center.Native.ForwardProducts` (forward-page N23a) -/
#check @Center.Native.ForwardPage.degree_five_product_zero
#print axioms Center.Native.ForwardPage.degree_five_product_zero
/-! ## `Center.Native.ForwardProducts` (forward-page N23b) -/
#check @Center.Native.ForwardPage.target_zero_cup_source_two_geometric
#print axioms Center.Native.ForwardPage.target_zero_cup_source_two_geometric
/-! ## `Center.Native.ForwardProducts` (forward-page N23c) -/
#check @Center.Native.ForwardPage.source_one_cup_target_one_geometric
#print axioms Center.Native.ForwardPage.source_one_cup_target_one_geometric
/-! ## `Center.Native.ForwardProducts` (forward-page N23e) -/
#check @Center.Native.ForwardPage.source_two_cup_target_two_geometric
#print axioms Center.Native.ForwardPage.source_two_cup_target_two_geometric
/-! ## `Center.Native.ForwardProducts` (forward-page N23d) -/
#check @Center.Native.ForwardPage.target_one_cup_source_three_geometric
#print axioms Center.Native.ForwardPage.target_one_cup_source_three_geometric
/-! ## `Center.Native.Realization.Integral` (realization functor B04) -/
#check @RealizationFunctor.Native.AssemblyDatum
#print axioms RealizationFunctor.Native.AssemblyDatum
#check @RealizationFunctor.Native.AssemblyDatum.mk
#print axioms RealizationFunctor.Native.AssemblyDatum.mk
#check @RealizationFunctor.Native.AssemblyDatum.cusp
#print axioms RealizationFunctor.Native.AssemblyDatum.cusp
#check @RealizationFunctor.Native.AssemblyDatum.order_eq
#print axioms RealizationFunctor.Native.AssemblyDatum.order_eq
#check @RealizationFunctor.Native.baseRepresentation
#print axioms RealizationFunctor.Native.baseRepresentation
#check @RealizationFunctor.Native.baseRepresentation_generators
#print axioms RealizationFunctor.Native.baseRepresentation_generators
#check @RealizationFunctor.Native.OpenAssembly
#print axioms RealizationFunctor.Native.OpenAssembly
#check @RealizationFunctor.Native.openMk
#print axioms RealizationFunctor.Native.openMk
#check @RealizationFunctor.Native.integralEnd
#print axioms RealizationFunctor.Native.integralEnd
#check @RealizationFunctor.Native.integralEnd_mk
#print axioms RealizationFunctor.Native.integralEnd_mk
#check @RealizationFunctor.Native.integralAttachment
#print axioms RealizationFunctor.Native.integralAttachment
#check @RealizationFunctor.Native.IntegralAssembly
#print axioms RealizationFunctor.Native.IntegralAssembly
#check @RealizationFunctor.Native.integralOpenProjection
#print axioms RealizationFunctor.Native.integralOpenProjection
#check @RealizationFunctor.Native.integralOpenProjection_mk
#print axioms RealizationFunctor.Native.integralOpenProjection_mk
#check @RealizationFunctor.Native.integralCapProjection
#print axioms RealizationFunctor.Native.integralCapProjection
#check @RealizationFunctor.Native.integralProjection_overlap
#print axioms RealizationFunctor.Native.integralProjection_overlap
#check @RealizationFunctor.Native.integralProjection
#print axioms RealizationFunctor.Native.integralProjection
#check @RealizationFunctor.Native.integralCharts
#print axioms RealizationFunctor.Native.integralCharts
#check @RealizationFunctor.Native.integralAssembly_properties
#print axioms RealizationFunctor.Native.integralAssembly_properties
#check @RealizationFunctor.Native.integralGeometry
#print axioms RealizationFunctor.Native.integralGeometry
#check @RealizationFunctor.Native.integralGeometry_values
#print axioms RealizationFunctor.Native.integralGeometry_values
#check @RealizationFunctor.Native.integralOpenCharts
#print axioms RealizationFunctor.Native.integralOpenCharts
#check @RealizationFunctor.Native.integralCharts_local
#print axioms RealizationFunctor.Native.integralCharts_local
#check @RealizationFunctor.Native.integralMap
#print axioms RealizationFunctor.Native.integralMap
#check @RealizationFunctor.Native.integralMap_values
#print axioms RealizationFunctor.Native.integralMap_values
#check @RealizationFunctor.Native.integralMap_identity
#print axioms RealizationFunctor.Native.integralMap_identity
#check @RealizationFunctor.Native.integralMap_composition
#print axioms RealizationFunctor.Native.integralMap_composition
#check @RealizationFunctor.Native.integralOpenCharts_quotient
#print axioms RealizationFunctor.Native.integralOpenCharts_quotient
#check @RealizationFunctor.Native.nativeDatum
#print axioms RealizationFunctor.Native.nativeDatum
#check @RealizationFunctor.Native.nativeDatum_spec
#print axioms RealizationFunctor.Native.nativeDatum_spec
#check @RealizationFunctor.Native.nativeAssemblyDatum
#print axioms RealizationFunctor.Native.nativeAssemblyDatum
#check @RealizationFunctor.Native.nativeAssemblyDatum_cusp
#print axioms RealizationFunctor.Native.nativeAssemblyDatum_cusp
#check @RealizationFunctor.Native.nativeOpenEvaluation
#print axioms RealizationFunctor.Native.nativeOpenEvaluation
#check @RealizationFunctor.Native.nativeOpenEvaluation_mk
#print axioms RealizationFunctor.Native.nativeOpenEvaluation_mk
#check @RealizationFunctor.Native.nativeCapEvaluation
#print axioms RealizationFunctor.Native.nativeCapEvaluation
#check @RealizationFunctor.Native.nativeIntegralEvaluation
#print axioms RealizationFunctor.Native.nativeIntegralEvaluation
#check @RealizationFunctor.Native.nativeIntegralEvaluation_values
#print axioms RealizationFunctor.Native.nativeIntegralEvaluation_values
#check @RealizationFunctor.Native.nativeCapEvaluation_dense
#print axioms RealizationFunctor.Native.nativeCapEvaluation_dense
#check @RealizationFunctor.Native.nativeBoundaryEvaluation
#print axioms RealizationFunctor.Native.nativeBoundaryEvaluation
#check @RealizationFunctor.Native.nativeEvaluation_collar_squares
#print axioms RealizationFunctor.Native.nativeEvaluation_collar_squares
#check @RealizationFunctor.Native.nativeIntegralEvaluation_smooth
#print axioms RealizationFunctor.Native.nativeIntegralEvaluation_smooth
#check @RealizationFunctor.Native.splittingEvaluation
#print axioms RealizationFunctor.Native.splittingEvaluation
#check @RealizationFunctor.Native.splittingEvaluation_coherence
#print axioms RealizationFunctor.Native.splittingEvaluation_coherence
#check @RealizationFunctor.Native.splittingEvaluation_smooth
#print axioms RealizationFunctor.Native.splittingEvaluation_smooth
/-! ## `Center.Native.Realization.PeriodConvention`, `Center.Native.Realization.CanonicalCap`, `Center.Native.Realization.Analytic` (realization functor B06) -/
#check @RealizationFunctor.Native.native_label_inversion
#print axioms RealizationFunctor.Native.native_label_inversion
#check @RealizationFunctor.Native.CanonicalRadius
#print axioms RealizationFunctor.Native.CanonicalRadius
#check @RealizationFunctor.Native.CanonicalRadius.mk
#print axioms RealizationFunctor.Native.CanonicalRadius.mk
#check @RealizationFunctor.Native.CanonicalRadius.radius
#print axioms RealizationFunctor.Native.CanonicalRadius.radius
#check @RealizationFunctor.Native.CanonicalRadius.positive
#print axioms RealizationFunctor.Native.CanonicalRadius.positive
#check @RealizationFunctor.Native.CanonicalRadius.smaller
#print axioms RealizationFunctor.Native.CanonicalRadius.smaller
#check @RealizationFunctor.Native.CanonicalRadius.less_one
#print axioms RealizationFunctor.Native.CanonicalRadius.less_one
#check @RealizationFunctor.Native.CanonicalRadius.physical_small
#print axioms RealizationFunctor.Native.CanonicalRadius.physical_small
#check @RealizationFunctor.Native.CanonicalRadius.free
#print axioms RealizationFunctor.Native.CanonicalRadius.free
#check @RealizationFunctor.Native.CanonicalRadius.proper
#print axioms RealizationFunctor.Native.CanonicalRadius.proper
#check @RealizationFunctor.Native.RadiusCap
#print axioms RealizationFunctor.Native.RadiusCap
#check @RealizationFunctor.Native.radiusHeight_invariant
#print axioms RealizationFunctor.Native.radiusHeight_invariant
#check @RealizationFunctor.Native.radiusCapHeight
#print axioms RealizationFunctor.Native.radiusCapHeight
#check @RealizationFunctor.Native.radiusCapAtlas
#print axioms RealizationFunctor.Native.radiusCapAtlas
#check @RealizationFunctor.Native.radiusCapAtlas_local
#print axioms RealizationFunctor.Native.radiusCapAtlas_local
#check @RealizationFunctor.Native.radiusCapPuncture
#print axioms RealizationFunctor.Native.radiusCapPuncture
#check @RealizationFunctor.Native.radiusCapHeight_mk
#print axioms RealizationFunctor.Native.radiusCapHeight_mk
#check @RealizationFunctor.Native.radiusCapPuncture_mk
#print axioms RealizationFunctor.Native.radiusCapPuncture_mk
#check @RealizationFunctor.Native.IntrinsicCap
#print axioms RealizationFunctor.Native.IntrinsicCap
#check @RealizationFunctor.Native.intrinsicHeight
#print axioms RealizationFunctor.Native.intrinsicHeight
#check @RealizationFunctor.Native.intrinsicHeight_mk
#print axioms RealizationFunctor.Native.intrinsicHeight_mk
#check @RealizationFunctor.Native.intrinsicCapAtlas
#print axioms RealizationFunctor.Native.intrinsicCapAtlas
#check @RealizationFunctor.Native.intrinsicAttachment
#print axioms RealizationFunctor.Native.intrinsicAttachment
#check @RealizationFunctor.Native.intrinsicAttachment_exponential
#print axioms RealizationFunctor.Native.intrinsicAttachment_exponential
#check @RealizationFunctor.Native.IntrinsicAssembly
#print axioms RealizationFunctor.Native.IntrinsicAssembly
#check @RealizationFunctor.Native.intrinsicAtlas
#print axioms RealizationFunctor.Native.intrinsicAtlas
#check @RealizationFunctor.Native.intrinsicCapProjection
#print axioms RealizationFunctor.Native.intrinsicCapProjection
#check @RealizationFunctor.Native.intrinsicCapProjection_values
#print axioms RealizationFunctor.Native.intrinsicCapProjection_values
#check @RealizationFunctor.Native.intrinsicProjection
#print axioms RealizationFunctor.Native.intrinsicProjection
#check @RealizationFunctor.Native.intrinsicAssembly_properties
#print axioms RealizationFunctor.Native.intrinsicAssembly_properties
#check @RealizationFunctor.Native.intrinsicShrinking
#print axioms RealizationFunctor.Native.intrinsicShrinking
#check @RealizationFunctor.Native.intrinsicShrinking_values
#print axioms RealizationFunctor.Native.intrinsicShrinking_values
#check @RealizationFunctor.Native.intrinsicShrinking_coherence
#print axioms RealizationFunctor.Native.intrinsicShrinking_coherence
#check @RealizationFunctor.Native.intrinsicAtlas_local
#print axioms RealizationFunctor.Native.intrinsicAtlas_local
#check @RealizationFunctor.Native.intrinsicCapInclusion
#print axioms RealizationFunctor.Native.intrinsicCapInclusion
#check @RealizationFunctor.Native.intrinsicCapInclusion_mk
#print axioms RealizationFunctor.Native.intrinsicCapInclusion_mk
#check @RealizationFunctor.Native.intrinsicShrinking_cap
#print axioms RealizationFunctor.Native.intrinsicShrinking_cap
#check @RealizationFunctor.Native.intrinsicPuncture
#print axioms RealizationFunctor.Native.intrinsicPuncture
#check @RealizationFunctor.Native.intrinsicPuncture_mk
#print axioms RealizationFunctor.Native.intrinsicPuncture_mk
#check @RealizationFunctor.Native.analyticBase
#print axioms RealizationFunctor.Native.analyticBase
#check @RealizationFunctor.Native.analyticBase_values
#print axioms RealizationFunctor.Native.analyticBase_values
#check @RealizationFunctor.Native.complexMarking
#print axioms RealizationFunctor.Native.complexMarking
#check @RealizationFunctor.Native.complexMarking_apply
#print axioms RealizationFunctor.Native.complexMarking_apply
#check @RealizationFunctor.Native.analyticInput
#print axioms RealizationFunctor.Native.analyticInput
#check @RealizationFunctor.Native.analyticInput_values
#print axioms RealizationFunctor.Native.analyticInput_values
#check @RealizationFunctor.Native.radiusOfGeneral
#print axioms RealizationFunctor.Native.radiusOfGeneral
#check @RealizationFunctor.Native.generalOpenEvaluation
#print axioms RealizationFunctor.Native.generalOpenEvaluation
#check @RealizationFunctor.Native.generalOpenEvaluation_mk
#print axioms RealizationFunctor.Native.generalOpenEvaluation_mk
#check @RealizationFunctor.Native.generalAssemblyEvaluation
#print axioms RealizationFunctor.Native.generalAssemblyEvaluation
#check @RealizationFunctor.Native.generalAssemblyEvaluation_values
#print axioms RealizationFunctor.Native.generalAssemblyEvaluation_values
#check @RealizationFunctor.Native.intrinsicRadiusComparison
#print axioms RealizationFunctor.Native.intrinsicRadiusComparison
#check @RealizationFunctor.Native.intrinsicRadiusComparison_values
#print axioms RealizationFunctor.Native.intrinsicRadiusComparison_values
/-! ## `Center.Native.Realization.Analytic` (realization functor B07) -/
#check @RealizationFunctor.Native.canonicalFilling
#print axioms RealizationFunctor.Native.canonicalFilling
#check @RealizationFunctor.Native.canonicalAttachment
#print axioms RealizationFunctor.Native.canonicalAttachment
#check @RealizationFunctor.Native.CanonicalRelativeChoice
#print axioms RealizationFunctor.Native.CanonicalRelativeChoice
#check @RealizationFunctor.Native.CanonicalRelativeChoice.mk
#print axioms RealizationFunctor.Native.CanonicalRelativeChoice.mk
#check @RealizationFunctor.Native.CanonicalRelativeChoice.annulus
#print axioms RealizationFunctor.Native.CanonicalRelativeChoice.annulus
#check @RealizationFunctor.Native.CanonicalRelativeChoice.native_radius
#print axioms RealizationFunctor.Native.CanonicalRelativeChoice.native_radius
#check @RealizationFunctor.Native.CanonicalRelativeChoice.annulus_inside
#print axioms RealizationFunctor.Native.CanonicalRelativeChoice.annulus_inside
#check @RealizationFunctor.Native.CanonicalRelativeChoice.comparison
#print axioms RealizationFunctor.Native.CanonicalRelativeChoice.comparison
#check @RealizationFunctor.Native.CanonicalRelativeChoice.height
#print axioms RealizationFunctor.Native.CanonicalRelativeChoice.height
#check @RealizationFunctor.Native.CanonicalRelativeChoice.smooth
#print axioms RealizationFunctor.Native.CanonicalRelativeChoice.smooth
#check @RealizationFunctor.Native.CanonicalRelativeChoice.smooth_symm
#print axioms RealizationFunctor.Native.CanonicalRelativeChoice.smooth_symm
#check @RealizationFunctor.Native.CanonicalRelativeChoice.strata
#print axioms RealizationFunctor.Native.CanonicalRelativeChoice.strata
#check @RealizationFunctor.Native.CanonicalRelativeChoice.annular_formula
#print axioms RealizationFunctor.Native.CanonicalRelativeChoice.annular_formula
#check @RealizationFunctor.Native.canonicalRelativeChoice_exists
#print axioms RealizationFunctor.Native.canonicalRelativeChoice_exists
#check @RealizationFunctor.Native.canonicalRelativeComparison
#print axioms RealizationFunctor.Native.canonicalRelativeComparison
#check @RealizationFunctor.Native.canonicalRelativeComparison_fixed
#print axioms RealizationFunctor.Native.canonicalRelativeComparison_fixed
#check @RealizationFunctor.Native.PunctureCompatible
#print axioms RealizationFunctor.Native.PunctureCompatible
#check @RealizationFunctor.Native.native_filled_comparison_puncture_exists
#print axioms RealizationFunctor.Native.native_filled_comparison_puncture_exists
#check @RealizationFunctor.Native.canonicalFilling_punctureCompatible
#print axioms RealizationFunctor.Native.canonicalFilling_punctureCompatible
/-! ## `Center.Native.Realization.Analytic` (realization functor B09) -/
#check @RealizationFunctor.Native.CanonicalCap
#print axioms RealizationFunctor.Native.CanonicalCap
#check @RealizationFunctor.Native.canonicalCapAtlas
#print axioms RealizationFunctor.Native.canonicalCapAtlas
#check @RealizationFunctor.Native.canonicalCapAtlas_local
#print axioms RealizationFunctor.Native.canonicalCapAtlas_local
#check @RealizationFunctor.Native.canonicalPresentation_bihol
#print axioms RealizationFunctor.Native.canonicalPresentation_bihol
#check @RealizationFunctor.Native.canonicalHeight
#print axioms RealizationFunctor.Native.canonicalHeight
#check @RealizationFunctor.Native.canonicalHeight_mk
#print axioms RealizationFunctor.Native.canonicalHeight_mk
#check @RealizationFunctor.Native.canonicalPuncture
#print axioms RealizationFunctor.Native.canonicalPuncture
#check @RealizationFunctor.Native.canonicalPuncture_mk
#print axioms RealizationFunctor.Native.canonicalPuncture_mk
#check @RealizationFunctor.Native.canonicalPresentation_height
#print axioms RealizationFunctor.Native.canonicalPresentation_height
#check @RealizationFunctor.Native.canonicalPresentation_inverse_puncture
#print axioms RealizationFunctor.Native.canonicalPresentation_inverse_puncture
#check @RealizationFunctor.Native.restrictedComparison_embedding_bihol
#print axioms RealizationFunctor.Native.restrictedComparison_embedding_bihol
#check @RealizationFunctor.Native.restrictedEmbedding
#print axioms RealizationFunctor.Native.restrictedEmbedding
#check @RealizationFunctor.Native.restrictedSublevel
#print axioms RealizationFunctor.Native.restrictedSublevel
#check @RealizationFunctor.Native.restrictedEmbeddingHomeo
#print axioms RealizationFunctor.Native.restrictedEmbeddingHomeo
#check @RealizationFunctor.Native.restrictedEmbeddingHomeo_values
#print axioms RealizationFunctor.Native.restrictedEmbeddingHomeo_values
#check @RealizationFunctor.Native.restrictedEmbedding_inverse_formula
#print axioms RealizationFunctor.Native.restrictedEmbedding_inverse_formula
#check @RealizationFunctor.Native.restrictedRadius
#print axioms RealizationFunctor.Native.restrictedRadius
#check @RealizationFunctor.Native.restrictedRadius_value
#print axioms RealizationFunctor.Native.restrictedRadius_value
#check @RealizationFunctor.Native.restrictedCanonicalComparison
#print axioms RealizationFunctor.Native.restrictedCanonicalComparison
#check @RealizationFunctor.Native.restrictedCanonicalComparison_bihol
#print axioms RealizationFunctor.Native.restrictedCanonicalComparison_bihol
#check @RealizationFunctor.Native.restrictedCanonicalComparison_attachment
#print axioms RealizationFunctor.Native.restrictedCanonicalComparison_attachment
#check @RealizationFunctor.Native.restrictedCanonicalComparison_projection
#print axioms RealizationFunctor.Native.restrictedCanonicalComparison_projection
#check @RealizationFunctor.Native.restrictedCanonicalInclusion
#print axioms RealizationFunctor.Native.restrictedCanonicalInclusion
#check @RealizationFunctor.Native.restrictedCanonicalInclusion_mk
#print axioms RealizationFunctor.Native.restrictedCanonicalInclusion_mk
#check @RealizationFunctor.Native.restrictedCanonicalComparison_definition
#print axioms RealizationFunctor.Native.restrictedCanonicalComparison_definition
#check @RealizationFunctor.Native.restrictedCanonicalComparison_puncture
#print axioms RealizationFunctor.Native.restrictedCanonicalComparison_puncture
/-! ## `Center.Native.Realization.BoundaryComparison` (realization functor B10) -/
#check @RealizationFunctor.Native.positiveDiscrepancy
#print axioms RealizationFunctor.Native.positiveDiscrepancy
#check @RealizationFunctor.Native.positiveDiscrepancy_formula
#print axioms RealizationFunctor.Native.positiveDiscrepancy_formula
#check @RealizationFunctor.Native.actual_discrepancy
#print axioms RealizationFunctor.Native.actual_discrepancy
/-! ## `Center.Native.Realization.Analytic` (realization functor B10) -/
#check @RealizationFunctor.Native.supported_canonical_square
#print axioms RealizationFunctor.Native.supported_canonical_square
/-! ## `Center.Native.Realization.Analytic` (realization functor B11) -/
#check @RealizationFunctor.Native.intrinsicEvaluation
#print axioms RealizationFunctor.Native.intrinsicEvaluation
#check @RealizationFunctor.Native.intrinsicEvaluation_bihol
#print axioms RealizationFunctor.Native.intrinsicEvaluation_bihol
#check @RealizationFunctor.Native.intrinsicEvaluation_values
#print axioms RealizationFunctor.Native.intrinsicEvaluation_values
#check @RealizationFunctor.Native.selectedPunctureCompatible
#print axioms RealizationFunctor.Native.selectedPunctureCompatible
#check @RealizationFunctor.Native.selectedEvaluation
#print axioms RealizationFunctor.Native.selectedEvaluation
#check @RealizationFunctor.Native.selectedEvaluation_native
#print axioms RealizationFunctor.Native.selectedEvaluation_native
#check @RealizationFunctor.Native.generalSelectedEvaluation
#print axioms RealizationFunctor.Native.generalSelectedEvaluation
#check @RealizationFunctor.Native.generalSelectedEvaluation_native
#print axioms RealizationFunctor.Native.generalSelectedEvaluation_native
#check @RealizationFunctor.Native.actualProjection_ne_literal
#print axioms RealizationFunctor.Native.actualProjection_ne_literal
#check @RealizationFunctor.Native.evaluationFromCommonRadius
#print axioms RealizationFunctor.Native.evaluationFromCommonRadius
#check @RealizationFunctor.Native.compatibleComparison
#print axioms RealizationFunctor.Native.compatibleComparison
#check @RealizationFunctor.Native.compatibleComparison_properties
#print axioms RealizationFunctor.Native.compatibleComparison_properties
#check @RealizationFunctor.Native.compatibleComparison_composition
#print axioms RealizationFunctor.Native.compatibleComparison_composition
#check @RealizationFunctor.Native.commonRadius
#print axioms RealizationFunctor.Native.commonRadius
#check @RealizationFunctor.Native.commonRadius_value
#print axioms RealizationFunctor.Native.commonRadius_value
#check @RealizationFunctor.Native.compatibleComparison_radius_independent
#print axioms RealizationFunctor.Native.compatibleComparison_radius_independent
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ai) -/
#check @Center.Native.Homology.nativeParabolicEndpoint_puncture
#print axioms Center.Native.Homology.nativeParabolicEndpoint_puncture
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ao) -/
#check @Center.Native.Homology.nativeThreePunctureMarking
#print axioms Center.Native.Homology.nativeThreePunctureMarking
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ap) -/
#check @Center.Native.Homology.nativeParabolicMonodromy_eq
#print axioms Center.Native.Homology.nativeParabolicMonodromy_eq
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ar) -/
#check @Center.Native.Homology.nativeParabolicCoefficientAction_eq
#print axioms Center.Native.Homology.nativeParabolicCoefficientAction_eq
/-! ## `Center.Native.HomologyApplication` (homology receipts N09at) -/
#check @Center.Native.Homology.nativeParabolicComparisonData
#print axioms Center.Native.Homology.nativeParabolicComparisonData
#check @Center.Native.Homology.nativeParabolicSheafIso
#print axioms Center.Native.Homology.nativeParabolicSheafIso
/-! ## `Center.Native.HomologyApplication` (homology receipts N09au) -/
#check @Center.Native.Homology.nativeParabolicSheafIso_stalk
#print axioms Center.Native.Homology.nativeParabolicSheafIso_stalk
/-! ## `Center.Native.HomologyApplication` (homology receipts N09av) -/
#check @Center.Native.Homology.nativeParabolicSheafIso_restrict
#print axioms Center.Native.Homology.nativeParabolicSheafIso_restrict
/-! ## `Center.Native.HomologyApplication` (homology receipts N09aw) -/
#check @Center.Native.Homology.nativeParabolicPuncturePoints
#print axioms Center.Native.Homology.nativeParabolicPuncturePoints
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ax) -/
#check @Center.Native.Homology.nativePunctureOpen
#print axioms Center.Native.Homology.nativePunctureOpen
#check @Center.Native.Homology.nativePunctureFixed
#print axioms Center.Native.Homology.nativePunctureFixed
#check @Center.Native.Homology.nativePunctureLift
#print axioms Center.Native.Homology.nativePunctureLift
#check @Center.Native.Homology.nativeParabolicPunctureEvaluation
#print axioms Center.Native.Homology.nativeParabolicPunctureEvaluation
/-! ## `Center.Native.HomologyApplication` (homology receipts N09ay) -/
#check @Center.Native.Homology.nativeRadialDisc
#print axioms Center.Native.Homology.nativeRadialDisc
#check @Center.Native.Homology.nativeRadialDisc_le
#print axioms Center.Native.Homology.nativeRadialDisc_le
#check @Center.Native.Homology.nativeRadialDisc_point_mem
#print axioms Center.Native.Homology.nativeRadialDisc_point_mem
#check @Center.Native.Homology.nativePunctureTransportLift
#print axioms Center.Native.Homology.nativePunctureTransportLift
#check @Center.Native.Homology.nativeParabolicPunctureStalkEvaluation
#print axioms Center.Native.Homology.nativeParabolicPunctureStalkEvaluation
#check @Center.Native.Homology.nativeParabolicPunctureStalkEvaluation_germ
#print axioms Center.Native.Homology.nativeParabolicPunctureStalkEvaluation_germ
#check @Center.Native.Homology.nativeParabolicPunctureUnit_square
#print axioms Center.Native.Homology.nativeParabolicPunctureUnit_square
/-! ## `Center.Native.HomologyApplication` (homology receipts N09az) -/
#check @Center.Native.Homology.nativeParabolicPeriod
#print axioms Center.Native.Homology.nativeParabolicPeriod
#check @Center.Native.Homology.nativeParabolicPeriod_eq
#print axioms Center.Native.Homology.nativeParabolicPeriod_eq
/-! ## `Center.Native.HomologyApplication` (homology receipts N13a) -/
#check @Center.Native.Homology.finiteEvaluation_zero
#print axioms Center.Native.Homology.finiteEvaluation_zero
#check @Center.Native.Homology.finiteNearbyStalkEquiv_zero
#print axioms Center.Native.Homology.finiteNearbyStalkEquiv_zero
#check @Center.Native.Homology.finiteNearbyStalkEquiv_zero_unit
#print axioms Center.Native.Homology.finiteNearbyStalkEquiv_zero_unit
#check @Center.Native.Homology.finiteNearby_zero
#print axioms Center.Native.Homology.finiteNearby_zero
#check @Center.Native.Homology.finiteUnitSquare_zero
#print axioms Center.Native.Homology.finiteUnitSquare_zero
#check @Center.Native.Homology.finiteUnit_zero_injective
#print axioms Center.Native.Homology.finiteUnit_zero_injective
#check @Center.Native.Homology.finiteUnit_zero_cokernel
#print axioms Center.Native.Homology.finiteUnit_zero_cokernel
#check @Center.Native.Homology.finiteIntegerGerm_zero
#print axioms Center.Native.Homology.finiteIntegerGerm_zero
#check @Center.Native.Homology.finiteCokernelCoordinate_zero
#print axioms Center.Native.Homology.finiteCokernelCoordinate_zero
#check @Center.Native.Homology.finiteCokernelCoordinate_zero_germ
#print axioms Center.Native.Homology.finiteCokernelCoordinate_zero_germ
#check @Center.Native.Homology.finiteLineImage_zero
#print axioms Center.Native.Homology.finiteLineImage_zero
#check @Center.Native.Homology.finiteStalk_zero_above_four
#print axioms Center.Native.Homology.finiteStalk_zero_above_four
/-! ## `Center.Native.HomologyApplication` (homology receipts N14a) -/
#check @Center.Native.Homology.cuspEvaluation_zero
#print axioms Center.Native.Homology.cuspEvaluation_zero
#check @Center.Native.Homology.cuspNearbyStalkEquiv_zero
#print axioms Center.Native.Homology.cuspNearbyStalkEquiv_zero
#check @Center.Native.Homology.cuspNearbyStalkEquiv_zero_unit
#print axioms Center.Native.Homology.cuspNearbyStalkEquiv_zero_unit
#check @Center.Native.Homology.cuspNearby_zero
#print axioms Center.Native.Homology.cuspNearby_zero
#check @Center.Native.Homology.cuspUnitSquare_zero
#print axioms Center.Native.Homology.cuspUnitSquare_zero
#check @Center.Native.Homology.cuspUnit_zero_bijective
#print axioms Center.Native.Homology.cuspUnit_zero_bijective
#check @Center.Native.Homology.cuspStalk_zero_above_four
#print axioms Center.Native.Homology.cuspStalk_zero_above_four
#check @Center.Native.Homology.cuspIntegerGerm_zero
#print axioms Center.Native.Homology.cuspIntegerGerm_zero
#check @Center.Native.Homology.cuspIntegerGerm_zero_injective
#print axioms Center.Native.Homology.cuspIntegerGerm_zero_injective
/-! ## `Center.Native.HomologyReceipts` (homology receipts N15) -/
#check @Center.Native.Homology.degreeZeroUnit_zero_isIso
#print axioms Center.Native.Homology.degreeZeroUnit_zero_isIso
#check @Center.Native.Homology.directImage_zero_isZero_above_four
#print axioms Center.Native.Homology.directImage_zero_isZero_above_four
#check @Center.Native.Homology.middleZero_zero
#print axioms Center.Native.Homology.middleZero_zero
/-! ## `Center.Native.HomologyReceipts` (homology receipts N16a, N16b) -/
#check @Center.Native.Homology.regularRestriction_zero_injective
#print axioms Center.Native.Homology.regularRestriction_zero_injective
#check @Center.Native.Homology.regularRestriction_zero_range
#print axioms Center.Native.Homology.regularRestriction_zero_range
#check @Center.Native.Homology.sourceCoordinates_zero
#print axioms Center.Native.Homology.sourceCoordinates_zero
#check @Center.Native.Homology.sourceGenerator_zero
#print axioms Center.Native.Homology.sourceGenerator_zero
/-! ## `Center.Native.HomologyReceipts` (homology receipts N19) -/
#check @Center.Native.Homology.middleColumn_zero_positive
#print axioms Center.Native.Homology.middleColumn_zero_positive
/-! ## `Center.Native.HomologyReceipts` (homology receipts N19a) -/
#check @Center.Native.Homology.middleColumn_zero_allThree
#print axioms Center.Native.Homology.middleColumn_zero_allThree
/-! ## `Center.Native.HomologyReceipts` (homology receipts N20a) -/
#check @Center.Native.Homology.literalEdgeLeibniz_zero_1_2
#print axioms Center.Native.Homology.literalEdgeLeibniz_zero_1_2
#check @Center.Native.Homology.literalEdgeLeibniz_zero_2_3
#print axioms Center.Native.Homology.literalEdgeLeibniz_zero_2_3
/-! ## `Center.Native.ForwardTargets` (forward-page N11, boundary B-N11) -/
#check @Center.Native.ForwardPage.nearbyTargetCohomology
#print axioms Center.Native.ForwardPage.nearbyTargetCohomology
#check @Center.Native.ForwardPage.targetDegree
#print axioms Center.Native.ForwardPage.targetDegree
#check @Center.Native.ForwardPage.targetCoinvariant
#print axioms Center.Native.ForwardPage.targetCoinvariant
#check @Center.Native.ForwardPage.targetLatticeCoordinate
#print axioms Center.Native.ForwardPage.targetLatticeCoordinate
#check @Center.Native.ForwardPage.targetComparison
#print axioms Center.Native.ForwardPage.targetComparison
#check @Center.Native.ForwardPage.targetComparison_bijective
#print axioms Center.Native.ForwardPage.targetComparison_bijective
#check @Center.Native.ForwardPage.targetCoordinate
#print axioms Center.Native.ForwardPage.targetCoordinate
#check @Center.Native.ForwardPage.zeroRegularMarkedIso
#print axioms Center.Native.ForwardPage.zeroRegularMarkedIso
#check @Center.Native.ForwardPage.regularMarkedIso
#print axioms Center.Native.ForwardPage.regularMarkedIso
#check @Center.Native.ForwardPage.torusZeroCoordinate
#print axioms Center.Native.ForwardPage.torusZeroCoordinate
#check @Center.Native.ForwardPage.torusZeroCoordinate_constant
#print axioms Center.Native.ForwardPage.torusZeroCoordinate_constant
#check @Center.Native.ForwardPage.torusZero_smul
#print axioms Center.Native.ForwardPage.torusZero_smul
#check @Center.Native.ForwardPage.torusTop_smul
#print axioms Center.Native.ForwardPage.torusTop_smul
#check @Center.Native.ForwardPage.nativeCoefficientClass
#print axioms Center.Native.ForwardPage.nativeCoefficientClass
#check @Center.Native.ForwardPage.nativeCoefficientClass_monodromy
#print axioms Center.Native.ForwardPage.nativeCoefficientClass_monodromy
#check @Center.Native.ForwardPage.nativeCoinvariantMap
#print axioms Center.Native.ForwardPage.nativeCoinvariantMap
#check @Center.Native.ForwardPage.nativeCoinvariantMap_bijective
#print axioms Center.Native.ForwardPage.nativeCoinvariantMap_bijective
#check @Center.Native.ForwardPage.nativeCoinvariantMarking
#print axioms Center.Native.ForwardPage.nativeCoinvariantMarking
#check @Center.Native.ForwardPage.nativeCoinvariantMarking_mk
#print axioms Center.Native.ForwardPage.nativeCoinvariantMarking_mk
#check @Center.Native.ForwardPage.singularPointFinset
#print axioms Center.Native.ForwardPage.singularPointFinset
#check @Center.Native.ForwardPage.regularOpen_complement_finset
#print axioms Center.Native.ForwardPage.regularOpen_complement_finset
#check @Center.Native.ForwardPage.restrictionUnitH2_bijective
#print axioms Center.Native.ForwardPage.restrictionUnitH2_bijective
#check @Center.Native.ForwardPage.nativeTopComparison
#print axioms Center.Native.ForwardPage.nativeTopComparison
#check @Center.Native.ForwardPage.nativeTargetCoordinate
#print axioms Center.Native.ForwardPage.nativeTargetCoordinate
#check @Center.Native.ForwardPage.nativeH2Family
#print axioms Center.Native.ForwardPage.nativeH2Family
/-! ## `Center.Native.HomologyApplication` (homology-receipts N09ab, boundary H09-N09ab) -/
#check @Center.Native.Homology.nativeSurfaceCut
#print axioms Center.Native.Homology.nativeSurfaceCut
/-! ## `Center.Native.HomologyReceipts` (homology-receipts N09ac, boundary H09-N09ac) -/
#check @Center.Native.Homology.nativeCutPaths
#print axioms Center.Native.Homology.nativeCutPaths
/-! ## `Center.Native.HomologyReceipts` (homology-receipts N17a, boundary H14) -/
#check @Center.Native.Homology.restrictionUnit_H2_zero_bijective
#print axioms Center.Native.Homology.restrictionUnit_H2_zero_bijective
/-! ## `Center.Native.HomologyReceipts` (homology-receipts N18, boundary H15) -/
#check @Center.Native.Homology.commonOrientationTargets_zero
#print axioms Center.Native.Homology.commonOrientationTargets_zero
#check @Center.Native.Homology.targetCoordinates_zero
#print axioms Center.Native.Homology.targetCoordinates_zero
#check @Center.Native.Homology.targetGenerator_zero
#print axioms Center.Native.Homology.targetGenerator_zero
#check @Center.Native.Homology.mixedProductIdentities_zero
#print axioms Center.Native.Homology.mixedProductIdentities_zero
/-! ## `Center.Native.HomologyReceipts` (homology-receipts N18a) -/
#check @Center.Native.Homology.nearbyTargets_zero
#print axioms Center.Native.Homology.nearbyTargets_zero
/-! ## `Center.Native.HomologyReceipts` (homology-receipts N21) -/
#check @Center.Native.Homology.sixProductIdentities_zero
#print axioms Center.Native.Homology.sixProductIdentities_zero
/-! ## `Center.Native.HomologyReceipts` (homology-receipts N23) -/
#check @Center.Native.Homology.commonUnit_exists_zero
#print axioms Center.Native.Homology.commonUnit_exists_zero
#check @Center.Native.Homology.commonUnit_zero
#print axioms Center.Native.Homology.commonUnit_zero
#check @Center.Native.Homology.commonUnit_zero_spec
#print axioms Center.Native.Homology.commonUnit_zero_spec
#check @Center.Native.Homology.lowerDifferentials_zero_bijective
#print axioms Center.Native.Homology.lowerDifferentials_zero_bijective
#check @Center.Native.Homology.lowSheafCohomology_zero
#print axioms Center.Native.Homology.lowSheafCohomology_zero
/-! ## `Center.Native.HomologyReceipts` (homology-receipts N24a) -/
#check @Center.Native.Homology.singularLowCohomology_zero
#print axioms Center.Native.Homology.singularLowCohomology_zero
/-! ## `Center.Native.HomologyReceipts` (homology-receipts N25) -/
#check @Center.Native.Homology.homologyTwoToFive_zero
#print axioms Center.Native.Homology.homologyTwoToFive_zero
/-! ## `Center.Native.HomologyReceipts` (homology-receipts N26) -/
#check @Center.Native.closedCenter_homologyReceipts
#print axioms Center.Native.closedCenter_homologyReceipts
/-! ## `Center.Native.Complex.ConifoldEdge` -/
#check @Center.Native.Complex.ConifoldEdge.signedAction
#print axioms Center.Native.Complex.ConifoldEdge.signedAction
#check @Center.Native.Complex.ConifoldEdge.correctedAction_hypotheses
#print axioms Center.Native.Complex.ConifoldEdge.correctedAction_hypotheses
#check @Center.Native.Complex.ConifoldEdge.signedAction_units
#print axioms Center.Native.Complex.ConifoldEdge.signedAction_units
#check @Center.Native.Complex.ConifoldEdge.signedAction_label
#print axioms Center.Native.Complex.ConifoldEdge.signedAction_label
#check @Center.Native.Complex.ConifoldEdge.signedAction_original
#print axioms Center.Native.Complex.ConifoldEdge.signedAction_original
/-! ## `Center.Native.Complex.ConifoldEdge` -/
#check @Center.Native.Complex.ConifoldEdge.nativeTwoConeData
#print axioms Center.Native.Complex.ConifoldEdge.nativeTwoConeData
#check @Center.Native.Complex.ConifoldEdge.nativeTwoConeData_basis
#print axioms Center.Native.Complex.ConifoldEdge.nativeTwoConeData_basis
#check @Center.Native.Complex.ConifoldEdge.nativeTwoConeMap
#print axioms Center.Native.Complex.ConifoldEdge.nativeTwoConeMap
#check @Center.Native.Complex.ConifoldEdge.nativeTwoConeMap_spec
#print axioms Center.Native.Complex.ConifoldEdge.nativeTwoConeMap_spec
#check @Center.Native.Complex.ConifoldEdge.nativeDiagonalCone
#print axioms Center.Native.Complex.ConifoldEdge.nativeDiagonalCone
#check @Center.Native.Complex.ConifoldEdge.nativeDiagonalCurve
#print axioms Center.Native.Complex.ConifoldEdge.nativeDiagonalCurve
#check @Center.Native.Complex.ConifoldEdge.nativeDiagonalCurve_zero
#print axioms Center.Native.Complex.ConifoldEdge.nativeDiagonalCurve_zero
#check @Center.Native.Complex.ConifoldEdge.nativeDiagonalCurve_height
#print axioms Center.Native.Complex.ConifoldEdge.nativeDiagonalCurve_height
#check @Center.Native.Complex.ConifoldEdge.nativeDiagonal_noCommonCone
#print axioms Center.Native.Complex.ConifoldEdge.nativeDiagonal_noCommonCone
#check @Center.Native.Complex.ConifoldEdge.nativeDiagonal_translate
#print axioms Center.Native.Complex.ConifoldEdge.nativeDiagonal_translate
#check @Center.Native.Complex.ConifoldEdge.nativeDiagonal_disjoint
#print axioms Center.Native.Complex.ConifoldEdge.nativeDiagonal_disjoint
/-! ## `Center.Native.Complex.ConifoldEdge` -/
#check @Center.Native.Complex.ConifoldEdge.NativeTube
#print axioms Center.Native.Complex.ConifoldEdge.NativeTube
#check @Center.Native.Complex.ConifoldEdge.nativeIncidenceMap
#print axioms Center.Native.Complex.ConifoldEdge.nativeIncidenceMap
#check @Center.Native.Complex.ConifoldEdge.FillingSheet
#print axioms Center.Native.Complex.ConifoldEdge.FillingSheet
#check @Center.Native.Complex.ConifoldEdge.fillingSheet
#print axioms Center.Native.Complex.ConifoldEdge.fillingSheet
#check @Center.Native.Complex.ConifoldEdge.FillingSheet.mk
#print axioms Center.Native.Complex.ConifoldEdge.FillingSheet.mk
#check @Center.Native.Complex.ConifoldEdge.FillingSheet.W
#print axioms Center.Native.Complex.ConifoldEdge.FillingSheet.W
#check @Center.Native.Complex.ConifoldEdge.FillingSheet.contains
#print axioms Center.Native.Complex.ConifoldEdge.FillingSheet.contains
#check @Center.Native.Complex.ConifoldEdge.FillingSheet.inside
#print axioms Center.Native.Complex.ConifoldEdge.FillingSheet.inside
#check @Center.Native.Complex.ConifoldEdge.FillingSheet.disjoint
#print axioms Center.Native.Complex.ConifoldEdge.FillingSheet.disjoint
#check @Center.Native.Complex.ConifoldEdge.sheetDomain
#print axioms Center.Native.Complex.ConifoldEdge.sheetDomain
#check @Center.Native.Complex.ConifoldEdge.sheetRadius
#print axioms Center.Native.Complex.ConifoldEdge.sheetRadius
#check @Center.Native.Complex.ConifoldEdge.fillingQuotient
#print axioms Center.Native.Complex.ConifoldEdge.fillingQuotient
#check @Center.Native.Complex.ConifoldEdge.sheetLift
#print axioms Center.Native.Complex.ConifoldEdge.sheetLift
#check @Center.Native.Complex.ConifoldEdge.fillingImage
#print axioms Center.Native.Complex.ConifoldEdge.fillingImage
#check @Center.Native.Complex.ConifoldEdge.fillingSheetIso
#print axioms Center.Native.Complex.ConifoldEdge.fillingSheetIso
#check @Center.Native.Complex.ConifoldEdge.fillingNeighborhoodMap
#print axioms Center.Native.Complex.ConifoldEdge.fillingNeighborhoodMap
#check @Center.Native.Complex.ConifoldEdge.fillingNeighborhoodMap_spec
#print axioms Center.Native.Complex.ConifoldEdge.fillingNeighborhoodMap_spec
#check @Center.Native.Complex.ConifoldEdge.sheetClosedImage
#print axioms Center.Native.Complex.ConifoldEdge.sheetClosedImage
#check @Center.Native.Complex.ConifoldEdge.sheetClosedImage_compact
#print axioms Center.Native.Complex.ConifoldEdge.sheetClosedImage_compact
#check @Center.Native.Complex.ConifoldEdge.smallerDisc_in_sheet
#print axioms Center.Native.Complex.ConifoldEdge.smallerDisc_in_sheet
#check @Center.Native.Complex.ConifoldEdge.fillingTwoChartDomain
#print axioms Center.Native.Complex.ConifoldEdge.fillingTwoChartDomain
#check @Center.Native.Complex.ConifoldEdge.fillingTwoChartMap
#print axioms Center.Native.Complex.ConifoldEdge.fillingTwoChartMap
#check @Center.Native.Complex.ConifoldEdge.fillingNormalIso
#print axioms Center.Native.Complex.ConifoldEdge.fillingNormalIso
#check @Center.Native.Complex.ConifoldEdge.fillingNeighborhood_height
#print axioms Center.Native.Complex.ConifoldEdge.fillingNeighborhood_height
/-! ## `Center.Native.Complex.ConifoldEdge` -/
#check @Center.Native.Complex.ConifoldEdge.selectedCapMap
#print axioms Center.Native.Complex.ConifoldEdge.selectedCapMap
#check @Center.Native.Complex.ConifoldEdge.capImage
#print axioms Center.Native.Complex.ConifoldEdge.capImage
#check @Center.Native.Complex.ConifoldEdge.selectedCapIso
#print axioms Center.Native.Complex.ConifoldEdge.selectedCapIso
#check @Center.Native.Complex.ConifoldEdge.selectedCapMap_equations
#print axioms Center.Native.Complex.ConifoldEdge.selectedCapMap_equations
#check @Center.Native.Complex.ConifoldEdge.capSheetDomain
#print axioms Center.Native.Complex.ConifoldEdge.capSheetDomain
#check @Center.Native.Complex.ConifoldEdge.capSheetRadius
#print axioms Center.Native.Complex.ConifoldEdge.capSheetRadius
#check @Center.Native.Complex.ConifoldEdge.capSheetMap
#print axioms Center.Native.Complex.ConifoldEdge.capSheetMap
#check @Center.Native.Complex.ConifoldEdge.capSheetMap_spec
#print axioms Center.Native.Complex.ConifoldEdge.capSheetMap_spec
#check @Center.Native.Complex.ConifoldEdge.capNeighborhoodMap
#print axioms Center.Native.Complex.ConifoldEdge.capNeighborhoodMap
#check @Center.Native.Complex.ConifoldEdge.selectedRestrictionSquare
#print axioms Center.Native.Complex.ConifoldEdge.selectedRestrictionSquare
/-! ## `Center.Native.Complex.ConifoldEdge` -/
#check @Center.Native.Complex.ConifoldEdge.fixedCarrierAtlas
#print axioms Center.Native.Complex.ConifoldEdge.fixedCarrierAtlas
#check @Center.Native.Complex.ConifoldEdge.nativeSheetMap
#print axioms Center.Native.Complex.ConifoldEdge.nativeSheetMap
#check @Center.Native.Complex.ConifoldEdge.nativeSheetMap_spec
#print axioms Center.Native.Complex.ConifoldEdge.nativeSheetMap_spec
#check @Center.Native.Complex.ConifoldEdge.nativeNeighborhoodMap
#print axioms Center.Native.Complex.ConifoldEdge.nativeNeighborhoodMap
#check @Center.Native.Complex.ConifoldEdge.nativeClosedImage_compact
#print axioms Center.Native.Complex.ConifoldEdge.nativeClosedImage_compact
#check @Center.Native.Complex.ConifoldEdge.nativeProjectionSquare
#print axioms Center.Native.Complex.ConifoldEdge.nativeProjectionSquare
#check @Center.Native.Complex.ConifoldEdge.markedCuspCoordinate
#print axioms Center.Native.Complex.ConifoldEdge.markedCuspCoordinate
#check @Center.Native.Complex.ConifoldEdge.nativeChartRadius
#print axioms Center.Native.Complex.ConifoldEdge.nativeChartRadius
/-! ## `Center.Native.Complex.ConifoldEdge` -/
#check @Center.Native.Complex.ConifoldEdge.selectedComparison
#print axioms Center.Native.Complex.ConifoldEdge.selectedComparison
#check @Center.Native.Complex.ConifoldEdge.selectedSheet
#print axioms Center.Native.Complex.ConifoldEdge.selectedSheet
#check @Center.Native.Complex.ConifoldEdge.selectedCapRadius
#print axioms Center.Native.Complex.ConifoldEdge.selectedCapRadius
#check @Center.Native.Complex.ConifoldEdge.selectedRadius
#print axioms Center.Native.Complex.ConifoldEdge.selectedRadius
#check @Center.Native.Complex.ConifoldEdge.nativeNeighborhood
#print axioms Center.Native.Complex.ConifoldEdge.nativeNeighborhood
#check @Center.Native.Complex.ConifoldEdge.nativeCurve
#print axioms Center.Native.Complex.ConifoldEdge.nativeCurve
#check @Center.Native.Complex.ConifoldEdge.nativeCurve_spec
#print axioms Center.Native.Complex.ConifoldEdge.nativeCurve_spec
#check @Center.Native.Complex.ConifoldEdge.nativeNormalDomain
#print axioms Center.Native.Complex.ConifoldEdge.nativeNormalDomain
#check @Center.Native.Complex.ConifoldEdge.nativeNormalMap
#print axioms Center.Native.Complex.ConifoldEdge.nativeNormalMap
#check @Center.Native.Complex.ConifoldEdge.nativeNormalSection
#print axioms Center.Native.Complex.ConifoldEdge.nativeNormalSection
#check @Center.Native.Complex.ConifoldEdge.nativeNormalIso
#print axioms Center.Native.Complex.ConifoldEdge.nativeNormalIso
#check @Center.Native.Complex.ConifoldEdge.NativeCollapse
#print axioms Center.Native.Complex.ConifoldEdge.NativeCollapse
#check @Center.Native.Complex.ConifoldEdge.nativeCollapse
#print axioms Center.Native.Complex.ConifoldEdge.nativeCollapse
#check @Center.Native.Complex.ConifoldEdge.nativeCollapseEvaluated
#print axioms Center.Native.Complex.ConifoldEdge.nativeCollapseEvaluated
#check @Center.Native.Complex.ConifoldEdge.nativeCollapseHolomorphic
#print axioms Center.Native.Complex.ConifoldEdge.nativeCollapseHolomorphic
#check @Center.Native.Complex.ConifoldEdge.nativeCollapse_spec
#print axioms Center.Native.Complex.ConifoldEdge.nativeCollapse_spec
#check @Center.Native.Complex.ConifoldEdge.nativeRadii
#print axioms Center.Native.Complex.ConifoldEdge.nativeRadii
#check @Center.Native.Complex.ConifoldEdge.nativeOriginalReconstruction
#print axioms Center.Native.Complex.ConifoldEdge.nativeOriginalReconstruction
#check @Center.Native.Complex.ConifoldEdge.nativeOriginalReconstruction_spec
#print axioms Center.Native.Complex.ConifoldEdge.nativeOriginalReconstruction_spec
#check @Center.Native.Complex.ConifoldEdge.nativeTargetReconstruction
#print axioms Center.Native.Complex.ConifoldEdge.nativeTargetReconstruction
#check @Center.Native.Complex.ConifoldEdge.nativeTargetReconstruction_spec
#print axioms Center.Native.Complex.ConifoldEdge.nativeTargetReconstruction_spec
#check @Center.Native.Complex.ConifoldEdge.NativeOpposite
#print axioms Center.Native.Complex.ConifoldEdge.NativeOpposite
#check @Center.Native.Complex.ConifoldEdge.nativeOppositeCollapse
#print axioms Center.Native.Complex.ConifoldEdge.nativeOppositeCollapse
#check @Center.Native.Complex.ConifoldEdge.nativeOppositeHolomorphic
#print axioms Center.Native.Complex.ConifoldEdge.nativeOppositeHolomorphic
#check @Center.Native.Complex.ConifoldEdge.nativeOpposite_spec
#print axioms Center.Native.Complex.ConifoldEdge.nativeOpposite_spec
#check @Center.Native.Complex.ConifoldEdge.nativeBaseData
#print axioms Center.Native.Complex.ConifoldEdge.nativeBaseData
#check @Center.Native.Complex.ConifoldEdge.nativeCollapsedBase
#print axioms Center.Native.Complex.ConifoldEdge.nativeCollapsedBase
#check @Center.Native.Complex.ConifoldEdge.nativeOppositeBase
#print axioms Center.Native.Complex.ConifoldEdge.nativeOppositeBase
#check @Center.Native.Complex.ConifoldEdge.nativeBase_square
#print axioms Center.Native.Complex.ConifoldEdge.nativeBase_square
/-! ## `Center.Native.Complex.ConifoldCenter` -/
#check @Center.Native.Complex.ConifoldEdge.nativeCore_matrices
#print axioms Center.Native.Complex.ConifoldEdge.nativeCore_matrices
#check @Center.Native.Complex.ConifoldEdge.nativeCore_operators
#print axioms Center.Native.Complex.ConifoldEdge.nativeCore_operators
#check @Center.Native.Complex.ConifoldEdge.nativeCore_orientation
#print axioms Center.Native.Complex.ConifoldEdge.nativeCore_orientation
/-! ## `Center.Native.Complex.ConifoldCenter` -/
#check @Center.Native.Complex.ConifoldEdge.CoreSpinor
#print axioms Center.Native.Complex.ConifoldEdge.CoreSpinor
#check @Center.Native.Complex.ConifoldEdge.coreComplexModule
#print axioms Center.Native.Complex.ConifoldEdge.coreComplexModule
#check @Center.Native.Complex.ConifoldEdge.coreCoordinates
#print axioms Center.Native.Complex.ConifoldEdge.coreCoordinates
#check @Center.Native.Complex.ConifoldEdge.coreBasis
#print axioms Center.Native.Complex.ConifoldEdge.coreBasis
#check @Center.Native.Complex.ConifoldEdge.coreCoordinates_tmul
#print axioms Center.Native.Complex.ConifoldEdge.coreCoordinates_tmul
#check @Center.Native.Complex.ConifoldEdge.coreCoordinates_inverse
#print axioms Center.Native.Complex.ConifoldEdge.coreCoordinates_inverse
#check @Center.Native.Complex.ConifoldEdge.coreBasis_tmul
#print axioms Center.Native.Complex.ConifoldEdge.coreBasis_tmul
#check @Center.Native.Complex.ConifoldEdge.coreScalar_tmul
#print axioms Center.Native.Complex.ConifoldEdge.coreScalar_tmul
#check @Center.Native.Complex.ConifoldEdge.coreEuclidean
#print axioms Center.Native.Complex.ConifoldEdge.coreEuclidean
#check @Center.Native.Complex.ConifoldEdge.coreNormedGroup
#print axioms Center.Native.Complex.ConifoldEdge.coreNormedGroup
#check @Center.Native.Complex.ConifoldEdge.coreNormedSpace
#print axioms Center.Native.Complex.ConifoldEdge.coreNormedSpace
#check @Center.Native.Complex.ConifoldEdge.coreFiniteDimensional
#print axioms Center.Native.Complex.ConifoldEdge.coreFiniteDimensional
#check @Center.Native.Complex.ConifoldEdge.coreComplexModule_transfer
#print axioms Center.Native.Complex.ConifoldEdge.coreComplexModule_transfer
#check @Center.Native.Complex.ConifoldEdge.coreBasis_specialization
#print axioms Center.Native.Complex.ConifoldEdge.coreBasis_specialization
#check @Center.Native.Complex.ConifoldEdge.CoreIntegralDual
#print axioms Center.Native.Complex.ConifoldEdge.CoreIntegralDual
#check @Center.Native.Complex.ConifoldEdge.CoreExtendedDual
#print axioms Center.Native.Complex.ConifoldEdge.CoreExtendedDual
#check @Center.Native.Complex.ConifoldEdge.coreExtendedDualModule
#print axioms Center.Native.Complex.ConifoldEdge.coreExtendedDualModule
#check @Center.Native.Complex.ConifoldEdge.coreDualExtension
#print axioms Center.Native.Complex.ConifoldEdge.coreDualExtension
#check @Center.Native.Complex.ConifoldEdge.coreDualExtension_tmul
#print axioms Center.Native.Complex.ConifoldEdge.coreDualExtension_tmul
#check @Center.Native.Complex.ConifoldEdge.coreDualExtension_basis
#print axioms Center.Native.Complex.ConifoldEdge.coreDualExtension_basis
#check @Center.Native.Complex.ConifoldEdge.coreExtendedDualModule_transfer
#print axioms Center.Native.Complex.ConifoldEdge.coreExtendedDualModule_transfer
#check @Center.Native.Complex.ConifoldEdge.coreTensorEvaluation
#print axioms Center.Native.Complex.ConifoldEdge.coreTensorEvaluation
#check @Center.Native.Complex.ConifoldEdge.coreMatrix
#print axioms Center.Native.Complex.ConifoldEdge.coreMatrix
#check @Center.Native.Complex.ConifoldEdge.coreTensorEvaluation_tmul
#print axioms Center.Native.Complex.ConifoldEdge.coreTensorEvaluation_tmul
#check @Center.Native.Complex.ConifoldEdge.coreMatrix_basis
#print axioms Center.Native.Complex.ConifoldEdge.coreMatrix_basis
#check @Center.Native.Complex.ConifoldEdge.coreMatrix_conjugation
#print axioms Center.Native.Complex.ConifoldEdge.coreMatrix_conjugation
#check @Center.Native.Complex.ConifoldEdge.coreTensor_north
#print axioms Center.Native.Complex.ConifoldEdge.coreTensor_north
#check @Center.Native.Complex.ConifoldEdge.coreTensor_south
#print axioms Center.Native.Complex.ConifoldEdge.coreTensor_south
#check @Center.Native.Complex.ConifoldEdge.coreEndNormedGroup
#print axioms Center.Native.Complex.ConifoldEdge.coreEndNormedGroup
#check @Center.Native.Complex.ConifoldEdge.coreEndNormedSpace
#print axioms Center.Native.Complex.ConifoldEdge.coreEndNormedSpace
#check @Center.Native.Complex.ConifoldEdge.CoreNode
#print axioms Center.Native.Complex.ConifoldEdge.CoreNode
#check @Center.Native.Complex.ConifoldEdge.CoreLine
#print axioms Center.Native.Complex.ConifoldEdge.CoreLine
#check @Center.Native.Complex.ConifoldEdge.coreLineTopology
#print axioms Center.Native.Complex.ConifoldEdge.coreLineTopology
#check @Center.Native.Complex.ConifoldEdge.CoreColumn
#print axioms Center.Native.Complex.ConifoldEdge.CoreColumn
#check @Center.Native.Complex.ConifoldEdge.coreLineMap
#print axioms Center.Native.Complex.ConifoldEdge.coreLineMap
#check @Center.Native.Complex.ConifoldEdge.coreNodeMap
#print axioms Center.Native.Complex.ConifoldEdge.coreNodeMap
#check @Center.Native.Complex.ConifoldEdge.coreIncidenceMap
#print axioms Center.Native.Complex.ConifoldEdge.coreIncidenceMap
#check @Center.Native.Complex.ConifoldEdge.coreColumnAtlas
#print axioms Center.Native.Complex.ConifoldEdge.coreColumnAtlas
#check @Center.Native.Complex.ConifoldEdge.coreIncidenceIso
#print axioms Center.Native.Complex.ConifoldEdge.coreIncidenceIso
#check @Center.Native.Complex.ConifoldEdge.coreDisc
#print axioms Center.Native.Complex.ConifoldEdge.coreDisc
#check @Center.Native.Complex.ConifoldEdge.decoratedNeighborhoodMap
#print axioms Center.Native.Complex.ConifoldEdge.decoratedNeighborhoodMap
#check @Center.Native.Complex.ConifoldEdge.decoratedNeighborhoodMap_spec
#print axioms Center.Native.Complex.ConifoldEdge.decoratedNeighborhoodMap_spec
#check @Center.Native.Complex.ConifoldEdge.coreHilbertSchmidt_norm
#print axioms Center.Native.Complex.ConifoldEdge.coreHilbertSchmidt_norm
#check @Center.Native.Complex.ConifoldEdge.coreNode_norm
#print axioms Center.Native.Complex.ConifoldEdge.coreNode_norm
#check @Center.Native.Complex.ConifoldEdge.coreHeight
#print axioms Center.Native.Complex.ConifoldEdge.coreHeight
#check @Center.Native.Complex.ConifoldEdge.decoratedHeight_square
#print axioms Center.Native.Complex.ConifoldEdge.decoratedHeight_square
#check @Center.Native.Complex.ConifoldEdge.coreAnnulus
#print axioms Center.Native.Complex.ConifoldEdge.coreAnnulus
#check @Center.Native.Complex.ConifoldEdge.decoratedAttachingMap
#print axioms Center.Native.Complex.ConifoldEdge.decoratedAttachingMap
#check @Center.Native.Complex.ConifoldEdge.decoratedAnnulus_square
#print axioms Center.Native.Complex.ConifoldEdge.decoratedAnnulus_square
#check @Center.Native.Complex.ConifoldEdge.integralCoreEmbedding
#print axioms Center.Native.Complex.ConifoldEdge.integralCoreEmbedding
#check @Center.Native.Complex.ConifoldEdge.coreIntegerLattice
#print axioms Center.Native.Complex.ConifoldEdge.coreIntegerLattice
#check @Center.Native.Complex.ConifoldEdge.coreIntegralIso
#print axioms Center.Native.Complex.ConifoldEdge.coreIntegralIso
#check @Center.Native.Complex.ConifoldEdge.coreIntegralIso_value
#print axioms Center.Native.Complex.ConifoldEdge.coreIntegralIso_value
#check @Center.Native.Complex.ConifoldEdge.coreIntegralIso_basis
#print axioms Center.Native.Complex.ConifoldEdge.coreIntegralIso_basis
#check @Center.Native.Complex.ConifoldEdge.coreRealModule
#print axioms Center.Native.Complex.ConifoldEdge.coreRealModule
#check @Center.Native.Complex.ConifoldEdge.coreRealPlane
#print axioms Center.Native.Complex.ConifoldEdge.coreRealPlane
#check @Center.Native.Complex.ConifoldEdge.integralRealEmbedding
#print axioms Center.Native.Complex.ConifoldEdge.integralRealEmbedding
#check @Center.Native.Complex.ConifoldEdge.coreIntegral_discrete
#print axioms Center.Native.Complex.ConifoldEdge.coreIntegral_discrete
/-! ## `Center.Native.Complex.ConifoldCenter` -/
#check @Center.Native.Complex.ConifoldEdge.nativeCoreRepresentation
#print axioms Center.Native.Complex.ConifoldEdge.nativeCoreRepresentation
#check @Center.Native.Complex.ConifoldEdge.nativeCoreAction
#print axioms Center.Native.Complex.ConifoldEdge.nativeCoreAction
#check @Center.Native.Complex.ConifoldEdge.nativeV0Action
#print axioms Center.Native.Complex.ConifoldEdge.nativeV0Action
#check @Center.Native.Complex.ConifoldEdge.nativeGammaInvariant
#print axioms Center.Native.Complex.ConifoldEdge.nativeGammaInvariant
#check @Center.Native.Complex.ConifoldEdge.nativeGammaAction
#print axioms Center.Native.Complex.ConifoldEdge.nativeGammaAction
#check @Center.Native.Complex.ConifoldEdge.nativeFlagInclusion
#print axioms Center.Native.Complex.ConifoldEdge.nativeFlagInclusion
#check @Center.Native.Complex.ConifoldEdge.nativeFlagInclusion_value
#print axioms Center.Native.Complex.ConifoldEdge.nativeFlagInclusion_value
#check @Center.Native.Complex.ConifoldEdge.nativeCoreFree
#print axioms Center.Native.Complex.ConifoldEdge.nativeCoreFree
#check @Center.Native.Complex.ConifoldEdge.nativeCoreFinite
#print axioms Center.Native.Complex.ConifoldEdge.nativeCoreFinite
#check @Center.Native.Complex.ConifoldEdge.nativeCoreSheaf
#print axioms Center.Native.Complex.ConifoldEdge.nativeCoreSheaf
#check @Center.Native.Complex.ConifoldEdge.nativeQuotientHom
#print axioms Center.Native.Complex.ConifoldEdge.nativeQuotientHom
#check @Center.Native.Complex.ConifoldEdge.nativeQuotientIso
#print axioms Center.Native.Complex.ConifoldEdge.nativeQuotientIso
#check @Center.Native.Complex.ConifoldEdge.nativeQuotientIso_square
#print axioms Center.Native.Complex.ConifoldEdge.nativeQuotientIso_square
#check @Center.Native.Complex.ConifoldEdge.nativeQuotientHom_value
#print axioms Center.Native.Complex.ConifoldEdge.nativeQuotientHom_value
#check @Center.Native.Complex.ConifoldEdge.nativeReference
#print axioms Center.Native.Complex.ConifoldEdge.nativeReference
#check @Center.Native.Complex.ConifoldEdge.nativeReference_quotientGerm
#print axioms Center.Native.Complex.ConifoldEdge.nativeReference_quotientGerm
#check @Center.Native.Complex.ConifoldEdge.nativeTransport
#print axioms Center.Native.Complex.ConifoldEdge.nativeTransport
#check @Center.Native.Complex.ConifoldEdge.nativeTransport_value
#print axioms Center.Native.Complex.ConifoldEdge.nativeTransport_value
#check @Center.Native.Complex.ConifoldEdge.core_g3_u
#print axioms Center.Native.Complex.ConifoldEdge.core_g3_u
#check @Center.Native.Complex.ConifoldEdge.core_g3_w
#print axioms Center.Native.Complex.ConifoldEdge.core_g3_w
#check @Center.Native.Complex.ConifoldEdge.core_g4_u
#print axioms Center.Native.Complex.ConifoldEdge.core_g4_u
#check @Center.Native.Complex.ConifoldEdge.core_g4_w
#print axioms Center.Native.Complex.ConifoldEdge.core_g4_w
#check @Center.Native.Complex.ConifoldEdge.nativeRowSheaf
#print axioms Center.Native.Complex.ConifoldEdge.nativeRowSheaf
#check @Center.Native.Complex.ConifoldEdge.nativeComplexRowSheaf
#print axioms Center.Native.Complex.ConifoldEdge.nativeComplexRowSheaf
#check @Center.Native.Complex.ConifoldEdge.nativeRowExtension
#print axioms Center.Native.Complex.ConifoldEdge.nativeRowExtension
#check @Center.Native.Complex.ConifoldEdge.nativeRowExtension_value
#print axioms Center.Native.Complex.ConifoldEdge.nativeRowExtension_value
#check @Center.Native.Complex.ConifoldEdge.nativeRowTransport_value
#print axioms Center.Native.Complex.ConifoldEdge.nativeRowTransport_value
/-! ## `Center.Native.Complex.ConifoldCenter` -/
#check @Center.Native.Complex.ConifoldEdge.nativeIntegralComparison
#print axioms Center.Native.Complex.ConifoldEdge.nativeIntegralComparison
#check @Center.Native.Complex.ConifoldEdge.nativeIntegralComparison_value
#print axioms Center.Native.Complex.ConifoldEdge.nativeIntegralComparison_value
#check @Center.Native.Complex.ConifoldEdge.nativeComplexSheaf
#print axioms Center.Native.Complex.ConifoldEdge.nativeComplexSheaf
#check @Center.Native.Complex.ConifoldEdge.nativeComplexComparison
#print axioms Center.Native.Complex.ConifoldEdge.nativeComplexComparison
#check @Center.Native.Complex.ConifoldEdge.nativeReferenceComplexComparison
#print axioms Center.Native.Complex.ConifoldEdge.nativeReferenceComplexComparison
#check @Center.Native.Complex.ConifoldEdge.nativeComplexComparison_value
#print axioms Center.Native.Complex.ConifoldEdge.nativeComplexComparison_value
#check @Center.Native.Complex.ConifoldEdge.nativeComplexComparison_basis
#print axioms Center.Native.Complex.ConifoldEdge.nativeComplexComparison_basis
#check @Center.Native.Complex.ConifoldEdge.nativeDualComparison
#print axioms Center.Native.Complex.ConifoldEdge.nativeDualComparison
#check @Center.Native.Complex.ConifoldEdge.nativeReferenceDualComparison
#print axioms Center.Native.Complex.ConifoldEdge.nativeReferenceDualComparison
#check @Center.Native.Complex.ConifoldEdge.nativeDualComparison_value
#print axioms Center.Native.Complex.ConifoldEdge.nativeDualComparison_value
#check @Center.Native.Complex.ConifoldEdge.nativeDualComparison_basis
#print axioms Center.Native.Complex.ConifoldEdge.nativeDualComparison_basis
#check @Center.Native.Complex.ConifoldEdge.nativeReferenceComparison
#print axioms Center.Native.Complex.ConifoldEdge.nativeReferenceComparison
#check @Center.Native.Complex.ConifoldEdge.nativeReferenceComparison_square
#print axioms Center.Native.Complex.ConifoldEdge.nativeReferenceComparison_square
#check @Center.Native.Complex.ConifoldEdge.nativeComparison_transport
#print axioms Center.Native.Complex.ConifoldEdge.nativeComparison_transport
#check @Center.Native.Complex.ConifoldEdge.nativePrimitiveLines_preserved
#print axioms Center.Native.Complex.ConifoldEdge.nativePrimitiveLines_preserved
#check @Center.Native.Complex.ConifoldEdge.nativeOrientationValue
#print axioms Center.Native.Complex.ConifoldEdge.nativeOrientationValue
#check @Center.Native.Complex.ConifoldEdge.nativeOrientation_preserved
#print axioms Center.Native.Complex.ConifoldEdge.nativeOrientation_preserved
#check @Center.Native.Complex.ConifoldEdge.nativeSelectedOperators_square
#print axioms Center.Native.Complex.ConifoldEdge.nativeSelectedOperators_square
#check @Center.Native.Complex.ConifoldEdge.coreEndComplexification
#print axioms Center.Native.Complex.ConifoldEdge.coreEndComplexification
#check @Center.Native.Complex.ConifoldEdge.coreCoordinateMap
#print axioms Center.Native.Complex.ConifoldEdge.coreCoordinateMap
#check @Center.Native.Complex.ConifoldEdge.coreCoordinateMap_formula
#print axioms Center.Native.Complex.ConifoldEdge.coreCoordinateMap_formula
#check @Center.Native.Complex.ConifoldEdge.coreCoordinateMap_inverse
#print axioms Center.Native.Complex.ConifoldEdge.coreCoordinateMap_inverse
#check @Center.Native.Complex.ConifoldEdge.nativeDeterminantCoordinates_preserved
#print axioms Center.Native.Complex.ConifoldEdge.nativeDeterminantCoordinates_preserved
#check @Center.Native.Complex.ConifoldEdge.coreComparison_equivariant
#print axioms Center.Native.Complex.ConifoldEdge.coreComparison_equivariant
#check @Center.Native.Complex.ConifoldEdge.nativeIntegralRowComparison
#print axioms Center.Native.Complex.ConifoldEdge.nativeIntegralRowComparison
#check @Center.Native.Complex.ConifoldEdge.nativeLambdaComparison
#print axioms Center.Native.Complex.ConifoldEdge.nativeLambdaComparison
#check @Center.Native.Complex.ConifoldEdge.nativePairing_square
#print axioms Center.Native.Complex.ConifoldEdge.nativePairing_square
/-! ## `Center.Native.Complex.ConifoldCenter` -/
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.mk
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.mk
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.selected_data
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.selected_data
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.radius_positive
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.radius_positive
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.neighborhood_embedding
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.neighborhood_embedding
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.neighborhood_holomorphic
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.neighborhood_holomorphic
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.selected_neighborhood
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.selected_neighborhood
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.curve_embedding
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.curve_embedding
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.curve_holomorphic
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.curve_holomorphic
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.curve_value
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.curve_value
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.curve_compact
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.curve_compact
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.normal_section
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.normal_section
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.normal_holomorphic
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.normal_holomorphic
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.normal_derivative
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.normal_derivative
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.collapse_equivalence
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.collapse_equivalence
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.node_chart
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.node_chart
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.sheaf_representation
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.sheaf_representation
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.analytic
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.analytic
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.contraction_value
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.contraction_value
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.contraction_surjective
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.contraction_surjective
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.contraction_proper
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.contraction_proper
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.singular
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.singular
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.ordinary_node
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.ordinary_node
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.radii
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.radii
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.exterior_compact
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.exterior_compact
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.exterior_manifold
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.exterior_manifold
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.exterior_boundary
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.exterior_boundary
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.collar
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.collar
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.attaching
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.attaching
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.original_reconstruction
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.original_reconstruction
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.original_exterior
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.original_exterior
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.original_incidence
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.original_incidence
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.target_exterior
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.target_exterior
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.target_node
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.target_node
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.collapse_square
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.collapse_square
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_compact
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_compact
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_hausdorff
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_hausdorff
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_secondCountable
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_secondCountable
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_reconstruction
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_reconstruction
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_proper
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_proper
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_holomorphic
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_holomorphic
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_exterior
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_exterior
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_incidence
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_incidence
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.base
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.base
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_base
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.opposite_base
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.link
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.link
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.boundary_link
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.boundary_link
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.spinor_basis
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.spinor_basis
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.integral_embedding
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.integral_embedding
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.integral_discrete
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.integral_discrete
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.dual
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.dual
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.tensor
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.tensor
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.incidence
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.incidence
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.norm_square
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.norm_square
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.height_square
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.height_square
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.annulus_square
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.annulus_square
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.integral_system
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.integral_system
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.reference
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.reference
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.transport
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.transport
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.generators
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.generators
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.row
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.row
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.comparison
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.comparison
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.scalar_comparison
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.scalar_comparison
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.dual_comparison
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.dual_comparison
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.reference_marking
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.reference_marking
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.primitive_lines
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.primitive_lines
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.reference_operators
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.reference_operators
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.pairing_square
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.pairing_square
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.operators
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.operators
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.determinant
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.determinant
#check @Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.determinant_inverse
#print axioms Center.Native.Complex.ConifoldEdge.NativeConifoldCertificate.determinant_inverse
#check @Center.Native.Complex.ConifoldEdge.nativeConifoldCertificate
#print axioms Center.Native.Complex.ConifoldEdge.nativeConifoldCertificate
/-! ## `Center.Native.ForwardFundamentalGroup` (forward-page N28a, boundary B-N28a-1) -/
#check @Center.Native.ForwardFundamentalGroup.openRelations
#print axioms Center.Native.ForwardFundamentalGroup.openRelations
#check @Center.Native.ForwardFundamentalGroup.openPresentationMap
#print axioms Center.Native.ForwardFundamentalGroup.openPresentationMap
#check @Center.Native.ForwardFundamentalGroup.openPresentationMap_translation
#print axioms Center.Native.ForwardFundamentalGroup.openPresentationMap_translation
#check @Center.Native.ForwardFundamentalGroup.openPresentationMap_lifts
#print axioms Center.Native.ForwardFundamentalGroup.openPresentationMap_lifts
#check @Center.Native.ForwardFundamentalGroup.reducedRelations
#print axioms Center.Native.ForwardFundamentalGroup.reducedRelations
#check @Center.Native.ForwardFundamentalGroup.ReducedGroup
#print axioms Center.Native.ForwardFundamentalGroup.ReducedGroup
#check @Center.Native.ForwardFundamentalGroup.deckInclusion
#print axioms Center.Native.ForwardFundamentalGroup.deckInclusion
#check @Center.Native.ForwardFundamentalGroup.deckInclusion_surjective
#print axioms Center.Native.ForwardFundamentalGroup.deckInclusion_surjective
#check @Center.Native.ForwardFundamentalGroup.deckInclusion_kernel
#print axioms Center.Native.ForwardFundamentalGroup.deckInclusion_kernel
#check @Center.Native.ForwardFundamentalGroup.fundamentalGroupDeckQuotientEquiv
#print axioms Center.Native.ForwardFundamentalGroup.fundamentalGroupDeckQuotientEquiv
#check @Center.Native.ForwardFundamentalGroup.reducedPresentationToDeckQuotient
#print axioms Center.Native.ForwardFundamentalGroup.reducedPresentationToDeckQuotient
#check @Center.Native.ForwardFundamentalGroup.reducedPresentationToDeckQuotient_bijective
#print axioms Center.Native.ForwardFundamentalGroup.reducedPresentationToDeckQuotient_bijective
#check @Center.Native.ForwardFundamentalGroup.fundamentalGroupPresentation
#print axioms Center.Native.ForwardFundamentalGroup.fundamentalGroupPresentation
#check @Center.Native.ForwardFundamentalGroup.fundamentalGroupPresentation_translation
#print axioms Center.Native.ForwardFundamentalGroup.fundamentalGroupPresentation_translation
#check @Center.Native.ForwardFundamentalGroup.fundamentalGroupPresentation_firstLift
#print axioms Center.Native.ForwardFundamentalGroup.fundamentalGroupPresentation_firstLift
#check @Center.Native.ForwardFundamentalGroup.fundamentalGroupPresentation_secondLift
#print axioms Center.Native.ForwardFundamentalGroup.fundamentalGroupPresentation_secondLift
#check @Center.Native.ForwardFundamentalGroup.fundamentalGroupPresentation_deckInclusion
#print axioms Center.Native.ForwardFundamentalGroup.fundamentalGroupPresentation_deckInclusion
/-! ## `Center.Native.FundamentalGroupPresentation` (forward-page N28a, boundary B-N28a-2) -/
#check @Center.Native.ForwardFundamentalGroup.reducedPresentationToFundamentalGroup
#print axioms Center.Native.ForwardFundamentalGroup.reducedPresentationToFundamentalGroup
#check @Center.Native.ForwardFundamentalGroup.reducedPresentationToFundamentalGroup_bijective
#print axioms Center.Native.ForwardFundamentalGroup.reducedPresentationToFundamentalGroup_bijective
/-! ## `Center.Native.ForwardFundamentalGroup` (forward-page N28b, boundary B-N28b) -/
#check @Center.Native.ForwardFundamentalGroup.cyclicCharacter
#print axioms Center.Native.ForwardFundamentalGroup.cyclicCharacter
#check @Center.Native.ForwardFundamentalGroup.cyclicCharacter_generators
#print axioms Center.Native.ForwardFundamentalGroup.cyclicCharacter_generators
#check @Center.Native.ForwardFundamentalGroup.cyclicCharacter_bijective
#print axioms Center.Native.ForwardFundamentalGroup.cyclicCharacter_bijective
#check @Center.Native.ForwardFundamentalGroup.cyclicCoordinate
#print axioms Center.Native.ForwardFundamentalGroup.cyclicCoordinate
#check @Center.Native.ForwardFundamentalGroup.cyclicCoordinate_symm_one
#print axioms Center.Native.ForwardFundamentalGroup.cyclicCoordinate_symm_one
#check @Center.Native.ForwardFundamentalGroup.fundamentalGroupCyclicCoordinate
#print axioms Center.Native.ForwardFundamentalGroup.fundamentalGroupCyclicCoordinate
#check @Center.Native.ForwardFundamentalGroup.fundamentalGroupCyclicCoordinate_symm_one
#print axioms Center.Native.ForwardFundamentalGroup.fundamentalGroupCyclicCoordinate_symm_one
/-! ## `Center.Native.ForwardTargets` (forward-page N11a, boundary B-N11a-raw) -/
#check @Center.Native.ForwardPage.targetClass
#print axioms Center.Native.ForwardPage.targetClass
#check @Center.Native.ForwardPage.targetClass_coordinate
#print axioms Center.Native.ForwardPage.targetClass_coordinate
#check @Center.Native.ForwardPage.targetCoordinate_symm
#print axioms Center.Native.ForwardPage.targetCoordinate_symm
#check @Center.Native.ForwardPage.targetPageClass
#print axioms Center.Native.ForwardPage.targetPageClass
#check @Center.Native.ForwardPage.lowerTargetCoordinate
#print axioms Center.Native.ForwardPage.lowerTargetCoordinate
/-! ## `Center.Native.ForwardDifferentials` (forward-page N25b, boundary B-N25b-coordinate) -/
#check @Center.Native.ForwardPage.literalLowerTargetCoordinate
#print axioms Center.Native.ForwardPage.literalLowerTargetCoordinate
