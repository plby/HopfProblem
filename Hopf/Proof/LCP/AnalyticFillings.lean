/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

This file is a formalization of the claim that the six-sphere admits a complex
manifold structure compatible with its standard topology.

The mathematical content is drawn from "A compact complex threefold fibred by
tori over the projective line, and the six-sphere" (https://alpo.ge/s6.pdf),
originally shared by Levent Alpöge on X:
https://x.com/__alpoge__/status/2091639597193368014

The majority of the Lean code in this formalization is written by Codex.

The statement of the final result is adapted from the Formal Conjectures
formalization of MathOverflow question 1973:
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Mathoverflow/1973.lean

Parts of the complex-analysis development, including the Riemann mapping
theorem, Hurwitz's theorem, analytic factorization, normal-family arguments,
and unit-disc automorphisms, were adapted from Yury Kudryashov's Mathlib work:
https://github.com/leanprover-community/mathlib4/pull/33505
Source commit: d43061d911b1aeae0788591da437a3b115098962
Upstream files:
  Mathlib/Analysis/Complex/RiemannMapping.lean
  Mathlib/Analysis/Complex/UnitDisc/Shift.lean

Additional preliminary Riemann-mapping lemmas were adapted from
Mathlib/Analysis/Complex/RiemannMapping.lean in Mathlib v4.33.0:
https://github.com/leanprover-community/mathlib4/blob/v4.33.0/Mathlib/Analysis/Complex/RiemannMapping.lean

Parts of the topology development, including simple connectedness of spheres,
the path-factorization portion of the van Kampen development, and associated
compatibility lemmas, were adapted from Sebastian Kumar's Mathlib work:
https://github.com/leanprover-community/mathlib4/pull/28246
Source commit: 037ad801e1e5a5b7aa1750957c07f7769812effc
Upstream files:
  Mathlib/AlgebraicTopology/FundamentalGroupoid/SimplyConnectedSphere.lean
  Mathlib/AlgebraicTopology/FundamentalGroupoid/VanKampen.lean
  Mathlib/Topology/Path.lean
  Mathlib/Logic/Equiv/PartialEquiv.lean

The reused upstream materials were released under the Apache License,
Version 2.0. They were modified, reorganized, and adapted for this
formalization; some results were also strengthened. Their copyright
and author notices are retained below.

Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Authors: Yury Kudryashov

Copyright (c) 2026 Sebastian Kumar. All rights reserved.
Authors: Sebastian Kumar

Copyright 2025 The Formal Conjectures Authors.
-/

/-
Move-only extraction from HopfProblem Solution.lean at 9ac8a456b526527837d7082ff775213ca8bc9809.
Original source lines 168789--182554; see PROVENANCE.md.
-/

import Shared.Proof.LibShims
import Hopf.Proof.LCP.PeriodConstruction
import Lib.Geometry.Manifold.Morse.Handle
import Lib.Geometry.Manifold.Flow.Compact
import Lib.Geometry.Manifold.RegularLevel
import Lib.Geometry.Manifold.Morse.HandleAttachment
import Lib.Analysis.ODE.SmoothFlow
import Lib.Geometry.Manifold.WhitneyEmbedding
import Lib.Geometry.Manifold.VectorBundle.ProjectionBundle
import Lib.Geometry.Manifold.Transversality.Basic
import Mathlib
import Lib.Topology.Homotopy.HandleRetraction
import Lib.Algebra.Homology.MayerVietorisShortExact
import Lib.AlgebraicTopology.SingularHomology.Chains
import Lib.AlgebraicTopology.SingularHomology.ModuleHomology
import Lib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Lib.AlgebraicTopology.SingularHomology.LocalDegree
import Lib.AlgebraicTopology.SingularHomology.LinearSphereAction
import Lib.Topology.Homotopy.LoopSubdivision
import Lib.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedSphere
import Lib.Geometry.Manifold.Whitney.BigonModel
import Lib.Geometry.Manifold.Morse.Recognition.MinimalSystem
import Lib.Topology.Homotopy.Suspension
import Lib.AlgebraicTopology.SingularHomology.Sphere
import Lib.AlgebraicTopology.SingularHomology.Suspension
import Lib.AlgebraicTopology.SingularHomology.Sum
import Lib.AlgebraicTopology.SingularHomology.CircleProduct
import Lib.AlgebraicTopology.SingularHomology.SphereHomology
import Lib.AlgebraicTopology.SingularHomology.Coproduct
import Lib.Algebra.Module.IntegerPresentation
import Lib.AlgebraicTopology.SingularHomology.LocalContributions
import Lib.Topology.OnePointCollapse
import Lib.AlgebraicTopology.SingularHomology.Naturality
import Lib.Geometry.Manifold.Morse.SublevelSets
import Lib.Geometry.Manifold.Morse.Index
import Lib.Geometry.Manifold.Morse.RearrangementTheorem
import Lib.Geometry.Manifold.Morse.Birth
import Lib.Geometry.Manifold.Morse.CellStructure
import Lib.Geometry.Manifold.Morse.Reeb
import Lib.AlgebraicTopology.SingularHomology.CrossInsert
import Lib.AlgebraicTopology.Hurewicz.SimplexCube
import Lib.AlgebraicTopology.Hurewicz.HomotopyExtension
import Lib.AlgebraicTopology.Hurewicz.CubeTriangulation
import Lib.AlgebraicTopology.Hurewicz.CubeGluing
import Lib.AlgebraicTopology.Hurewicz.Degree
import Lib.AlgebraicTopology.Hurewicz.HopfDegree
import Lib.AlgebraicTopology.FundamentalGroup.SimplyConnectedCover
import Lib.AlgebraicTopology.FundamentalGroup.TwoSimplyConnectedCover
import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Surjectivity
import Lib.Topology.Homeomorph.DiskCube
import Lib.LinearAlgebra.SquareZero
import Lib.Topology.MappingTorus.Basic
import Lib.Topology.Covering.Quotient
import Lib.Topology.Homotopy.SublevelRetraction
import Lib.AlgebraicTopology.SingularHomology.PathClass
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.Topology.Homotopy.LocalCollapse
import Lib.Topology.Covering.InvariantSubset
import Lib.AlgebraicTopology.SingularHomology.Pontryagin
import Lib.LinearAlgebra.ExteriorPower.MinorCoordinates
import Lib.Topology.Algebra.FreeActionLocus
import Lib.Geometry.Manifold.Quotient.LocalOrbit
import Lib.Geometry.Manifold.Quotient.Atlas
import Lib.Analysis.Complex.Cousin
import Lib.Analysis.Complex.SquareRoot
import Lib.Geometry.Manifold.Instances.RiemannSphere
import Lib.Analysis.Complex.Mobius
import Lib.Analysis.Complex.SchwarzReflection
import Lib.Analysis.Complex.RiemannMapping.ConformalExtension
import Lib.Analysis.Complex.RiemannMapping.DiscCompactification
import Lib.Analysis.Complex.RiemannMapping.Existence
import Shared.Proof.Analysis.Complex.RiemannMapping.DiscTriangle
import Shared.Proof.Analysis.Complex.RiemannMapping.CornerRoots
import Lib.Analysis.Complex.RiemannMapping.Steps
import Lib.Geometry.Manifold.Complex.Biholomorph
import Lib.Topology.Covering.DiagonalQuotient
import Shared.Proof.LCP.AnalyticFillings

set_option maxSynthPendingDepth 3

open Set Function Filter Manifold Topology

open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane

universe u v

noncomputable section

local infixr:80 " ≫ₚ " => Path.trans

local notation:100 f " ∣[" k "] " a:100 => SlashAction.map k a f


attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.BaseCover.fillingPatch_eq_inverse_image
    (C : SpecialPeriods.Threefold.BaseCover) (i : SpecialPeriods.Threefold.Puncture) :
    (C.fillingPatch i : Set SpecialPeriods.TriangleCompactifiedOrbitSpace) =
      (SpecialPeriods.Threefold.punctureChart i).symm '' Metric.ball 0 (C.radius i) :=
  SpecialPeriods.Threefold.coordinateDisc_eq_symm_image (SpecialPeriods.Threefold.punctureChart i)
    (C.coordinateBall_subset_target i)


theorem SpecialPeriods.Threefold.BaseCover.patch_iUnion (C : SpecialPeriods.Threefold.BaseCover) :
    ⋃ i : SpecialPeriods.Threefold.Index,
        (C.patch i : Set SpecialPeriods.TriangleCompactifiedOrbitSpace) =
      Set.univ :=
  C.isOpenCover.iSup_set_eq_univ


attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace in
@[simp]
theorem SpecialPeriods.Threefold.BaseCover.punctureChart_fillingEmbedding
    (C : SpecialPeriods.Threefold.BaseCover) (i : SpecialPeriods.Threefold.Puncture)
    (z : SpecialPeriods.Threefold.coordinateBall (C.radius i)) :
    SpecialPeriods.Threefold.punctureChart i (C.fillingEmbedding i z) = (z : ℂ) :=
  (SpecialPeriods.Threefold.punctureChart i).right_inv
    (C.coordinateBall_subset_target i z.property)


attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.BaseCover.fillingEmbedding_eq_point_iff
    (C : SpecialPeriods.Threefold.BaseCover) (i : SpecialPeriods.Threefold.Puncture)
    (z : SpecialPeriods.Threefold.coordinateBall (C.radius i)) :
    C.fillingEmbedding i z = SpecialPeriods.Threefold.puncturePoint i ↔ (z : ℂ) = 0 := by
  constructor
  · intro h
    have he := congrArg (SpecialPeriods.Threefold.punctureChart i) h
    simpa only [C.punctureChart_fillingEmbedding,
      SpecialPeriods.Threefold.punctureChart_point] using he
  · intro h
    change
      (SpecialPeriods.Threefold.punctureChart i).symm (z : ℂ) =
        SpecialPeriods.Threefold.puncturePoint i
    rw [h, SpecialPeriods.Threefold.punctureChart_symm_zero]


def PeriodFamily.matrixRight (M : Matrix (Fin 2) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i k => M i (![2, 3] k)


theorem SpecialPeriods.triangleTorusHomeomorph_add (g : TriangleGroup) (x y : RealTorus₄) :
    triangleTorusHomeomorph g (x + y) =
      triangleTorusHomeomorph g x + triangleTorusHomeomorph g y :=
  (triangleTorusLinearEquiv g).map_add x y


theorem SpecialPeriods.triangleTorusHomeomorph_mul (g h : TriangleGroup) :
    triangleTorusHomeomorph (g * h) =
      (triangleTorusHomeomorph h).trans (triangleTorusHomeomorph g) := by
  apply Homeomorph.ext
  exact triangleTorusHomeomorph_mul_apply g h

@[simp]
theorem SpecialPeriods.triangleTorusHomeomorph_inv (g : TriangleGroup) :
    triangleTorusHomeomorph g⁻¹ = (triangleTorusHomeomorph g).symm := by
  apply Homeomorph.ext
  intro x
  apply (triangleTorusHomeomorph g).injective
  rw [← triangleTorusHomeomorph_mul_apply, mul_inv_cancel, triangleTorusHomeomorph_one_apply,
    Homeomorph.apply_symm_apply]


theorem SpecialPeriods.triangleTorusAction_mkQ (g : TriangleGroup) (x : RealPlane₄) :
    letI := triangleTorusAction
    g • standardLattice.mkQ x =
      standardLattice.mkQ
        ((triangleDualRepresentation g : LatticeMatrix).map (Int.castRingHom ℝ) *ᵥ x) := by
  change triangleTorusHomeomorph g (standardLattice.mkQ x) = _
  rw [triangleTorusHomeomorph_mkQ, triangleRealEquiv_apply]

@[simp]
theorem SpecialPeriods.triangleTorusAction_zero (g : TriangleGroup) :
    letI := triangleTorusAction
    g • (0 : RealTorus₄) = 0 :=
  triangleTorusHomeomorph_zero g


theorem SpecialPeriods.triangleTorusAction_generator₁_mkQ (x : RealPlane₄) :
    letI := triangleTorusAction
    triangleGenerator₁ • standardLattice.mkQ x =
      standardLattice.mkQ (Elliptic.flatLinear .three x) := by
  let := triangleTorusAction
  rw [triangleTorusAction_mkQ, triangleDualRepresentation_generator₁_matrix]
  rfl

theorem SpecialPeriods.triangleTorusAction_generator₂_mkQ (x : RealPlane₄) :
    letI := triangleTorusAction
    triangleGenerator₂ • standardLattice.mkQ x =
      standardLattice.mkQ (Elliptic.flatLinear .four x) := by
  let := triangleTorusAction
  rw [triangleTorusAction_mkQ, triangleDualRepresentation_generator₂_matrix]
  rfl


@[simp]
theorem PeriodFamily.Data.projection_quotient {V B : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace V B]
    [MulAction SpecialPeriods.TriangleGroup B] (D : PeriodFamily.Data V B) (x : D.TotalSpace) :
    D.projection (D.quotient x) = D.baseQuotient (D.periods.projection x) :=
  rfl


theorem PeriodFamily.Data.quotient_continuous {V B : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace V B]
    [MulAction SpecialPeriods.TriangleGroup B] (D : PeriodFamily.Data V B) :
    Continuous D.quotient := by
  let := SpecialPeriods.triangleTorusAction
  exact DiagonalQuotient.quotient_continuous SpecialPeriods.TriangleGroup B RealTorus₄


theorem PeriodFamily.Data.quotient_isQuotientMap {V B : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace V B]
    [MulAction SpecialPeriods.TriangleGroup B] (D : PeriodFamily.Data V B) :
    Topology.IsQuotientMap D.quotient := by
  let := SpecialPeriods.triangleTorusAction
  exact DiagonalQuotient.quotient_isQuotientMap SpecialPeriods.TriangleGroup B RealTorus₄


theorem PeriodFamily.Data.spaceSecondCountable {V B : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace V B]
    [MulAction SpecialPeriods.TriangleGroup B] (D : PeriodFamily.Data V B)
    (hq : IsQuotientCoveringMap D.baseQuotient SpecialPeriods.TriangleGroup)
    [SecondCountableTopology B] : SecondCountableTopology D.Space := by
  let := SpecialPeriods.triangleTorusAction
  let := SpecialPeriods.triangleTorusAction_continuous
  exact DiagonalQuotient.spaceSecondCountable (F := RealTorus₄) hq


theorem PeriodFamily.Data.quotient_holomorphic {V B : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace V B]
    [MulAction SpecialPeriods.TriangleGroup B] (D : PeriodFamily.Data V B)
    (hq : IsQuotientCoveringMap D.baseQuotient SpecialPeriods.TriangleGroup)
    [IsManifold (modelWithCornersSelf ℂ V) ω B] :
    letI := D.periods.totalChartedSpace
    letI := D.chartedSpace hq
    ContMDiff (modelWithCornersSelf ℂ (V × ComplexPlane₂))
      (modelWithCornersSelf ℂ (V × ComplexPlane₂)) ω D.quotient := by
  let := D.periods.totalChartedSpace
  let := D.periods.totalSpace_isManifold
  let := D.totalAction
  exact CoveringQuotient.contMDiff_project (D.quotientCoveringMap hq) ω D.totalAction_holomorphic

def PeriodFamily.Data.fibreHomeomorph {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace B] [ChartedSpace V B] [MulAction SpecialPeriods.TriangleGroup B]
    (D : PeriodFamily.Data V B)
    (hq : IsQuotientCoveringMap D.baseQuotient SpecialPeriods.TriangleGroup) (b : B) :
    (D.periods.point b).Torus ≃ₜ (D.projection ⁻¹' {D.baseQuotient b}) := by
  let := SpecialPeriods.triangleTorusAction
  let := SpecialPeriods.triangleTorusAction_continuous
  exact
    (D.periods.torusHomeomorph b).symm.trans
      (DiagonalQuotient.fibreHomeomorphOver (F := RealTorus₄) hq b).symm


@[simp]
theorem PeriodFamily.Data.zeroSection_baseQuotient {V B : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace V B]
    [MulAction SpecialPeriods.TriangleGroup B] (D : PeriodFamily.Data V B) (b : B) :
    D.zeroSection (D.baseQuotient b) = D.quotient (D.periods.zeroSection b) :=
  rfl

@[simp]
theorem PeriodFamily.Data.projection_zeroSection {V B : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace V B]
    [MulAction SpecialPeriods.TriangleGroup B] (D : PeriodFamily.Data V B) (b : D.BaseSpace) :
    D.projection (D.zeroSection b) = b := by
  induction b using Quotient.inductionOn with
  | h b => rfl

theorem PeriodFamily.Data.zeroSection_continuous {V B : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace V B]
    [MulAction SpecialPeriods.TriangleGroup B] (D : PeriodFamily.Data V B) :
    Continuous D.zeroSection := by
  exact
    isQuotientMap_quotient_mk'.continuous_iff.mpr
      (D.quotient_continuous.comp (continuous_id.prodMk continuous_const))


attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
    SpecialPeriods.triangleOrbitChartedSpace SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.regularFamily_secondCountable (P : HolomorphicPeriodMap ℂ ℍ)
    (h₁ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorOneSL • z) = (P.point z).step₁)
    (h₂ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorTwoSL • z) = (P.point z).step₂) :
    SecondCountableTopology (RegularFamily P h₁ h₂) :=
  (regularFamilyData P h₁ h₂).spaceSecondCountable (PeriodFamily.regularCovering P h₁ h₂)


attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
    SpecialPeriods.triangleOrbitChartedSpace SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.regularFamilyZeroSection_continuous
    (P : HolomorphicPeriodMap ℂ ℍ)
    (h₁ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorOneSL • z) = (P.point z).step₁)
    (h₂ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorTwoSL • z) = (P.point z).step₂) :
    Continuous (regularFamilyZeroSection P h₁ h₂) :=
  (regularFamilyData P h₁ h₂).zeroSection_continuous.comp regularBiholomorph.symm.continuous


theorem RiemannMapping.halfFordNormalizationHomeomorph_boundary_iff
    (z : SpecialPeriods.Triangle.halfFordRegion) :
    (halfFordNormalizationHomeomorph z : ℂ).im = 0 ↔
      (z : ℍ) ∉ SpecialPeriods.Triangle.halfFordInterior := by
  constructor
  · intro hz hin
    have h := (halfFordNormalizationHomeomorph_strict_iff z).mpr hin
    simp only [hz, MulZeroClass.mul_zero, lt_self_iff_false] at h
  · intro hz
    have hn : ¬0 < normalizationOrientation * (halfFordNormalizationHomeomorph z : ℂ).im :=
      fun h => hz ((halfFordNormalizationHomeomorph_strict_iff z).mp h)
    have he : normalizationOrientation * (halfFordNormalizationHomeomorph z : ℂ).im = 0 :=
      le_antisymm (le_of_not_gt hn) (halfFordNormalizationHomeomorph z).property
    exact (mul_eq_zero.mp he).resolve_left normalizationOrientation_ne_zero


attribute [local instance] SpecialPeriods.triangleOrbitChartedSpace in
attribute [local instance] TriangleUniformizationGluing.instIsManifold1 in
theorem TriangleUniformizationGluing.SignedHalfPlaneMap.quotientHomeomorph_holomorphic
    (D : TriangleUniformizationGluing.SignedHalfPlaneMap)
    (hlocal : IsProperMap (fun z : SpecialPeriods.Triangle.halfFordRegion => D.toFun z))
    (hup : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω D.upstairsMap) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (D.quotientHomeomorph hlocal) :=
  D.quotientMap_holomorphic hup


attribute [local instance] SpecialPeriods.triangleOrbitChartedSpace
    SpecialPeriods.triangleCompactifiedChartedSpace in
attribute [local instance] TriangleUniformizationGluing.instIsManifold3
    TriangleUniformizationGluing.instIsManifold4 in
def TriangleUniformizationGluing.SignedHalfPlaneMap.quotientBiholomorph
    (D : TriangleUniformizationGluing.SignedHalfPlaneMap)
    (hlocal : IsProperMap (fun z : SpecialPeriods.Triangle.halfFordRegion => D.toFun z))
    (hd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (D.toFun : ℍ → ℂ) SpecialPeriods.Triangle.halfFordInterior) :
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) SpecialPeriods.TriangleOrbitSpace ℂ ω :=
  TriangleUniformizationGluing.biholomorphOfHomeomorph (D.quotientHomeomorph hlocal)
    (D.quotientHomeomorph_holomorphic hlocal (D.upstairsMap_holomorphic hd))


attribute [local instance] SpecialPeriods.triangleOrbitChartedSpace
    SpecialPeriods.triangleCompactifiedChartedSpace in
attribute [local instance] TriangleUniformizationGluing.instIsManifold3
    TriangleUniformizationGluing.instIsManifold4 in
@[simp]
theorem TriangleUniformizationGluing.SignedHalfPlaneMap.quotientBiholomorph_toHomeomorph
    (D : TriangleUniformizationGluing.SignedHalfPlaneMap)
    (hlocal : IsProperMap (fun z : SpecialPeriods.Triangle.halfFordRegion => D.toFun z))
    (hd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (D.toFun : ℍ → ℂ) SpecialPeriods.Triangle.halfFordInterior) :
    (D.quotientBiholomorph hlocal hd).toHomeomorph = D.quotientHomeomorph hlocal :=
  TriangleUniformizationGluing.biholomorphOfHomeomorph_toHomeomorph _ _

attribute [local instance] SpecialPeriods.triangleOrbitChartedSpace
    SpecialPeriods.triangleCompactifiedChartedSpace in
def SpecialPeriods.Triangle.trianglePlaneUniformization :
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) SpecialPeriods.TriangleOrbitSpace ℂ ω :=
  RiemannMapping.triangleSignedHalfPlaneMap.quotientBiholomorph
    RiemannMapping.triangleSignedHalfPlaneMap_isProperMap
    RiemannMapping.triangleSignedHalfPlaneMap_holomorphicOn


attribute [local instance] SpecialPeriods.triangleOrbitChartedSpace
    SpecialPeriods.triangleCompactifiedChartedSpace in
@[simp]
theorem SpecialPeriods.Triangle.trianglePlaneUniformization_toHomeomorph :
    trianglePlaneUniformization.toHomeomorph = trianglePlaneUniformizationHomeomorph :=
  RiemannMapping.triangleSignedHalfPlaneMap.quotientBiholomorph_toHomeomorph
    RiemannMapping.triangleSignedHalfPlaneMap_isProperMap
    RiemannMapping.triangleSignedHalfPlaneMap_holomorphicOn


attribute [local instance] SpecialPeriods.triangleOrbitChartedSpace
    SpecialPeriods.triangleCompactifiedChartedSpace in
@[simp]
theorem SpecialPeriods.Triangle.triangleSphereUniformization_openInclusion
    (q : SpecialPeriods.TriangleOrbitSpace) :
    triangleSphereUniformization (SpecialPeriods.triangleOpenInclusion q) =
      ((trianglePlaneUniformization q : ℂ) : RiemannSphere) :=
  rfl

attribute [local instance] SpecialPeriods.triangleOrbitChartedSpace
    SpecialPeriods.triangleCompactifiedChartedSpace in
@[simp]
theorem SpecialPeriods.Triangle.trianglePlaneUniformization_centerOne :
    trianglePlaneUniformization SpecialPeriods.triangleOrbitCenterOne = 0 :=
  trianglePlaneUniformizationHomeomorph_centerOne

attribute [local instance] SpecialPeriods.triangleOrbitChartedSpace
    SpecialPeriods.triangleCompactifiedChartedSpace in
@[simp]
theorem SpecialPeriods.Triangle.trianglePlaneUniformization_centerTwo :
    trianglePlaneUniformization SpecialPeriods.triangleOrbitCenterTwo = 1 :=
  trianglePlaneUniformizationHomeomorph_centerTwo


attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.specialRegularFamily_secondCountable :
    SecondCountableTopology SpecialRegularFamily :=
  regularFamily_secondCountable SpecialPeriods.specialPeriodMap
    SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂


@[simp]
theorem Elliptic.Equivariant.Data.permutation_apply {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (x : D.TotalSpace) :
    D.permutation v x = (Elliptic.familyRotation j x.1, Elliptic.flatTorusAffine j v x.2) :=
  rfl


def Elliptic.Equivariant.Data.centralPeriod {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) : Elliptic.FixedPeriod j :=
  ⟨D.periods.point SpecialPeriods.discZero,
    (D.covariance SpecialPeriods.discZero).symm.trans
      (congrArg D.periods.point (Elliptic.familyRotation_zero j))⟩


theorem Elliptic.Equivariant.Data.periodEquiv_eq_periodEquiv {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (z : SpecialPeriods.Disc) (x : Elliptic.RealCoordinates) :
    D.periods.periodEquiv z x = Elliptic.periodEquiv (D.periods.point z) x := by
  rw [D.periodEquiv_matrix, Elliptic.periodEquiv_matrix]


attribute [local instance] Elliptic.Equivariant.Data.discLocallyCompact in
theorem Elliptic.Equivariant.Data.quotient_surjective {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v) :
    Function.Surjective (D.quotient v hv) :=
  Quotient.mk_surjective

attribute [local instance] Elliptic.Equivariant.Data.discLocallyCompact in
theorem Elliptic.Equivariant.Data.quotient_continuous {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v) :
    Continuous (D.quotient v hv) := by
  let := D.action v hv.1
  exact Elliptic.FiniteQuotient.project_continuous (Elliptic.CyclicGroup j) D.TotalSpace

attribute [local instance] Elliptic.Equivariant.Data.discLocallyCompact in
theorem Elliptic.Equivariant.Data.quotient_eq_iff_mem_orbit {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v)
    (x y : D.TotalSpace) :
    letI := D.action v hv.1
    D.quotient v hv x = D.quotient v hv y ↔ x ∈ MulAction.orbit (Elliptic.CyclicGroup j) y := by
  let := D.action v hv.1
  exact Elliptic.FiniteQuotient.project_eq_iff_mem_orbit (Elliptic.CyclicGroup j) D.TotalSpace x y

attribute [local instance] Elliptic.Equivariant.Data.discLocallyCompact in
@[simp]
theorem Elliptic.Equivariant.Data.quotient_smul {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v)
    (g : Elliptic.CyclicGroup j) (x : D.TotalSpace) :
    letI := D.action v hv.1
    D.quotient v hv (g • x) = D.quotient v hv x := by
  let := D.action v hv.1
  exact Elliptic.FiniteQuotient.project_smul (Elliptic.CyclicGroup j) D.TotalSpace g x


attribute [local instance] Elliptic.Equivariant.Data.discLocallyCompact in
theorem Elliptic.Equivariant.Data.quotient_isCoveringMap {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v) :
    IsCoveringMap (D.quotient v hv) := by
  let := D.action v hv.1
  exact (D.quotientCoveringMap v hv).isCoveringMap


attribute [local instance] Elliptic.Equivariant.Data.discLocallyCompact in
theorem Elliptic.Equivariant.Data.quotient_holomorphic {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v) :
    letI := D.periods.totalChartedSpace
    letI := D.chartedSpace v hv
    ContMDiff (modelWithCornersSelf ℂ Elliptic.FamilyModel)
      (modelWithCornersSelf ℂ Elliptic.FamilyModel) ω (D.quotient v hv) := by
  let := D.periods.totalChartedSpace
  let := D.periods.totalSpace_isManifold
  let := D.action v hv.1
  exact
    CoveringQuotient.contMDiff_project (D.quotientCoveringMap v hv) ω
      (D.action_holomorphic v hv.1)

attribute [local instance] Elliptic.Equivariant.Data.discLocallyCompact in
theorem Elliptic.Equivariant.Data.quotient_fibre_card {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v)
    (y : D.Space v hv) : Nat.card (D.quotient v hv ⁻¹' { y }) = j.order := by
  let := D.action v hv.1
  let := D.action_continuous v hv.1
  let := D.action_free v hv
  calc
    _ = Nat.card (Elliptic.CyclicGroup j) :=
      Elliptic.FiniteQuotient.fibre_card (Elliptic.CyclicGroup j) D.TotalSpace y
    _ = j.order := by simp [Elliptic.CyclicGroup, Nat.card_eq_fintype_card, ZMod.card]


attribute [local instance] Elliptic.Equivariant.Data.discLocallyCompact in
theorem Elliptic.Equivariant.Data.projection_central_fibre {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v) :
    D.projection v hv ⁻¹' { Elliptic.discZero } =
      D.quotient v hv '' {x : D.TotalSpace | x.1 = Elliptic.discZero} := by
  let := D.action v hv.1
  change
    Elliptic.FiniteQuotient.descend D.upstairsProjection
          (D.upstairsProjection_invariant v hv.1) ⁻¹'
        { Elliptic.discZero } =
      _
  rw [Elliptic.FiniteQuotient.descend_preimage_eq_image]
  congr 1
  ext x
  exact Elliptic.discPower_eq_zero_iff j.order j.order_pos x.1


attribute [local instance] SpecialPeriods.triangleGeometricAction in
@[simp]
theorem SpecialPeriods.EllipticFilling.localData_periods (P : HolomorphicPeriodMap ℂ ℍ)
    (h₁ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorOneSL • z) = (P.point z).step₁)
    (h₂ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorTwoSL • z) = (P.point z).step₂)
    (j : Elliptic.Kind) : (localData P h₁ h₂ j).periods = localPeriods P j :=
  rfl


attribute [local instance] SpecialPeriods.triangleGeometricAction in
def SpecialPeriods.EllipticFilling.fillingQuotient (P : HolomorphicPeriodMap ℂ ℍ)
    (h₁ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorOneSL • z) = (P.point z).step₁)
    (h₂ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorTwoSL • z) = (P.point z).step₂)
    (j : Elliptic.Kind) : (localPeriods P j).TotalSpace → fillingSpace P h₁ h₂ j :=
  (localData P h₁ h₂ j).quotient j.twist (Elliptic.mainTwist_admissible j)


attribute [local instance] SpecialPeriods.triangleGeometricAction in
theorem SpecialPeriods.EllipticFilling.fillingQuotient_isCoveringMap
    (P : HolomorphicPeriodMap ℂ ℍ)
    (h₁ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorOneSL • z) = (P.point z).step₁)
    (h₂ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorTwoSL • z) = (P.point z).step₂)
    (j : Elliptic.Kind) : IsCoveringMap (fillingQuotient P h₁ h₂ j) :=
  (localData P h₁ h₂ j).quotient_isCoveringMap j.twist (Elliptic.mainTwist_admissible j)

attribute [local instance] SpecialPeriods.triangleGeometricAction in
theorem SpecialPeriods.EllipticFilling.fillingQuotient_surjective (P : HolomorphicPeriodMap ℂ ℍ)
    (h₁ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorOneSL • z) = (P.point z).step₁)
    (h₂ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorTwoSL • z) = (P.point z).step₂)
    (j : Elliptic.Kind) : Function.Surjective (fillingQuotient P h₁ h₂ j) :=
  (localData P h₁ h₂ j).quotient_surjective j.twist (Elliptic.mainTwist_admissible j)


attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.EllipticFilling.piece_secondCountable (P : HolomorphicPeriodMap ℂ ℍ)
    (h₁ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorOneSL • z) = (P.point z).step₁)
    (h₂ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorTwoSL • z) = (P.point z).step₂)
    (C : SpecialPeriods.Threefold.BaseCover) (j : Elliptic.Kind) :
    SecondCountableTopology (Piece P h₁ h₂ C j) :=
  inferInstance


attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.specialEllipticPiece_secondCountable (j : Elliptic.Kind) :
    SecondCountableTopology (SpecialEllipticPiece j) :=
  SpecialPeriods.EllipticFilling.piece_secondCountable SpecialPeriods.specialPeriodMap
    SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂
    specialBaseCover j


theorem SpecialPeriods.CuspFamily.logBaseToRegular_holomorphic (r : ℝ)
    (hrcap : r ≤ SpecialPeriods.Triangle.cuspRadius SpecialPeriods.Triangle.width) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (logBaseToRegular r hrcap) :=
  (logBaseToRegular_isLocalDiffeomorph r hrcap).contMDiff


attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.CuspPiece.space_secondCountable
    (D : SpecialPeriods.CuspFamily.Data) (C : SpecialPeriods.Threefold.BaseCover)
    (hcap : C.radius Option.none ≤ D.radius) : SecondCountableTopology (Space D C) :=
  CuspQuotient.quotient_secondCountable D.correction (C.radius Option.none)
    (C.radius_pos Option.none) (restrictedData D C hcap).radius_lt_one
    (restrictedData D C hcap).holomorphic (restrictedData D C hcap).smallDrift


attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace in
@[simp]
theorem SpecialPeriods.Threefold.CuspPiece.projectionToBase_apply
    (D : SpecialPeriods.CuspFamily.Data) (C : SpecialPeriods.Threefold.BaseCover)
    (x : Space D C) :
    projectionToBase D C x =
      (SpecialPeriods.Threefold.punctureChart Option.none).symm
        (CuspQuotient.projection D.correction (C.radius Option.none) x) :=
  rfl


end
