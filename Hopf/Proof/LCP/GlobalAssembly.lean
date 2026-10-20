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
Original source lines 182555--187882; see PROVENANCE.md.
-/

import Shared.Proof.LibShims
import Hopf.Proof.LCP.AnalyticFillings
import Lib.Geometry.Manifold.Gluing.OverBase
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
import Lib.Geometry.Manifold.Instances.RiemannSphere
import Lib.Analysis.Complex.Cousin
import Lib.Analysis.Complex.SquareRoot
import Lib.Analysis.Complex.Mobius
import Lib.Analysis.Complex.SchwarzReflection
import Lib.Analysis.Complex.RiemannMapping.Steps
import Lib.Geometry.Manifold.Complex.Biholomorph
import Lib.Topology.Covering.DiagonalQuotient
import Shared.Proof.LCP.GlobalAssembly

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


theorem ThreefoldGluing.Data.contMDiffOn_of_comp_inclusion {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) [∀ i, Nonempty (D.piece i)] {E : Type*} [NormedAddCommGroup E]
    [∀ i, ChartedSpace E (D.piece i)] [NormedSpace ℂ E]
    [∀ i, IsManifold (modelWithCornersSelf ℂ E) ω (D.piece i)] {F H N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace H] [TopologicalSpace N]
    [ChartedSpace H N] (I : ModelWithCorners ℂ F H) (f : D.Space → N) {U : Set D.Space}
    (hU : IsOpen U)
    (hf :
      ∀ i, ContMDiffOn (modelWithCornersSelf ℂ E) I ω (f ∘ D.inclusion i) (D.inclusion i ⁻¹' U)) :
    letI := D.chartedSpace (E := E)
    ContMDiffOn (modelWithCornersSelf ℂ E) I ω f U := by
  have hparam (i : D.J) (z : D.piece i) : D.parametrization i z = D.inclusion i z := rfl
  let := D.chartedSpace (E := E)
  intro x hxU
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source]
  have hx : x ∈ (D.gluedChart (E := E) (D.representative x).1 (D.representative x).2).source :=
    mem_chart_source E x
  have hre :
    D.inclusion (D.representative x).1 ((D.parametrization (D.representative x).1).symm x) = x :=
    (D.parametrization (D.representative x).1).right_inv hx.1
  have hpre :
    (D.parametrization (D.representative x).1).symm x ∈
      D.inclusion (D.representative x).1 ⁻¹' U := by
    change D.inclusion _ _ ∈ U
    rwa [hre]
  have hlocal :=
    (hf (D.representative x).1).contMDiffAt
      ((hU.preimage (D.inclusion_openEmbedding _).continuous).mem_nhds hpre)
  have hsrc :=
    (contMDiffAt_iff_source_of_mem_source (I := modelWithCornersSelf ℂ E) (I' := I) hx.2).mp
      hlocal
  have hchart : chartAt E x = D.gluedChart (D.representative x).1 (D.representative x).2 := rfl
  simpa [hparam, extChartAt, OpenPartialHomeomorph.extend, hchart, gluedChart,
    Function.comp_def] using hsrc

theorem ThreefoldGluing.Data.gluedChart_transition_holomorphic {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) [∀ i, Nonempty (D.piece i)] {E : Type*} [NormedAddCommGroup E]
    [∀ i, ChartedSpace E (D.piece i)] [NormedSpace ℂ E]
    [∀ i, IsManifold (modelWithCornersSelf ℂ E) ω (D.piece i)]
    (hhol :
      ∀ i j,
        ContMDiffOn (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω (D.transition i j)
          (D.transition i j).source)
    (i j : D.J) (x : D.piece i) (y : D.piece j) :
    ContDiffOn ℂ ω ((D.gluedChart (E := E) i x).symm.trans (D.gluedChart (E := E) j y))
      ((D.gluedChart (E := E) i x).symm.trans (D.gluedChart (E := E) j y)).source := by
  intro z hz
  have hza : z ∈ (chartAt E x).target := hz.1.1
  have hinc : D.inclusion i ((chartAt E x).symm z) ∈ (D.gluedChart (E := E) j y).source := hz.2
  have hrange : D.inclusion i ((chartAt E x).symm z) ∈ Set.range (D.inclusion j) := by
    simpa only [OpenPartialHomeomorph.symm_symm, parametrization_target] using hinc.1
  obtain ⟨htr, he⟩ := D.parametrization_transition i j hrange
  have ha := (chartAt E x).map_target hza
  have hb : D.transition i j ((chartAt E x).symm z) ∈ (chartAt E y).source := by
    rw [← he]
    exact hinc.2
  have hmid := (hhol i j).contMDiffAt ((D.transition i j).open_source.mem_nhds htr)
  have hc := ((contMDiffAt_iff_of_mem_source ha hb).mp hmid).2
  have hc' : ContDiffAt ℂ ω (chartAt E y ∘ D.transition i j ∘ (chartAt E x).symm) z := by
    simpa [extChartAt, OpenPartialHomeomorph.extend, contDiffWithinAt_univ,
      (chartAt E x).right_inv hza] using hc
  apply hc'.contDiffWithinAt.congr_of_mem ?_ hz
  intro w hw
  exact D.gluedChart_transition_apply i j x y hw

theorem ThreefoldGluing.Data.isManifold {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) [∀ i, Nonempty (D.piece i)] {E : Type*} [NormedAddCommGroup E]
    [∀ i, ChartedSpace E (D.piece i)] [NormedSpace ℂ E]
    [∀ i, IsManifold (modelWithCornersSelf ℂ E) ω (D.piece i)]
    (hhol :
      ∀ i j,
        ContMDiffOn (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω (D.transition i j)
          (D.transition i j).source) :
    letI := D.chartedSpace (E := E)
    IsManifold (modelWithCornersSelf ℂ E) ω D.Space := by
  let := D.chartedSpace (E := E)
  apply isManifold_of_contDiffOn
  rintro e e' ⟨⟨i, x⟩, rfl⟩ ⟨⟨j, y⟩, rfl⟩
  simpa using D.gluedChart_transition_holomorphic hhol i j x y

theorem ThreefoldGluing.Data.inclusion_holomorphic {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) [∀ i, Nonempty (D.piece i)] {E : Type*} [NormedAddCommGroup E]
    [∀ i, ChartedSpace E (D.piece i)] [NormedSpace ℂ E]
    [∀ i, IsManifold (modelWithCornersSelf ℂ E) ω (D.piece i)]
    (hhol :
      ∀ i j,
        ContMDiffOn (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω (D.transition i j)
          (D.transition i j).source)
    (i : D.J) :
    letI := D.chartedSpace (E := E)
    ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω (D.inclusion i) := by
  let := D.chartedSpace (E := E)
  let := D.isManifold hhol
  intro x
  have he :=
    IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ E) (n := ω)
      (D.gluedChart_mem_atlas i x)
  have ht : chartAt E x x ∈ (D.gluedChart (E := E) i x).target := by
    simpa only [gluedChart_inclusion] using
      (D.gluedChart (E := E) i x).map_source (D.gluedChart_inclusion_mem_source i x)
  have hsymm := contMDiffAt_symm_of_mem_maximalAtlas he ht
  have hc : ContMDiffAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω (chartAt E x) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  apply (hsymm.comp x hc).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  change D.inclusion i y = (D.gluedChart (E := E) i x).symm (chartAt E x y)
  rw [gluedChart_symm, Function.comp_apply, (chartAt E x).left_inv hy]

theorem ThreefoldGluing.Data.parametrization_symm_holomorphic {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) [∀ i, Nonempty (D.piece i)] {E : Type*} [NormedAddCommGroup E]
    [∀ i, ChartedSpace E (D.piece i)] [NormedSpace ℂ E]
    [∀ i, IsManifold (modelWithCornersSelf ℂ E) ω (D.piece i)]
    (hhol :
      ∀ i j,
        ContMDiffOn (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω (D.transition i j)
          (D.transition i j).source)
    (i : D.J) :
    letI := D.chartedSpace (E := E)
    ContMDiffOn (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω (D.parametrization i).symm
      (D.parametrization i).target := by
  let := D.chartedSpace (E := E)
  rw [parametrization_target]
  apply
    D.contMDiffOn_of_comp_inclusion (modelWithCornersSelf ℂ E) (D.parametrization i).symm
      (D.inclusion_openEmbedding i).isOpen_range
  intro j
  exact
    ((hhol j i).mono (fun x hx => (D.parametrization_transition j i hx).1)).congr
      (fun x hx => (D.parametrization_transition j i hx).2)


attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.specialCuspPiece_secondCountable :
    SecondCountableTopology SpecialCuspPiece :=
  CuspPiece.space_secondCountable SpecialPeriods.specialCuspData specialBaseCover
    specialCuspRadius_le


attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace in
attribute [local instance] SpecialPeriods.Threefold.localPieceChartedSpace in
theorem SpecialPeriods.Threefold.localPiece_secondCountable (i : Index) :
    SecondCountableTopology (localPiece i) := by
  cases i with
  | none => exact specialRegularFamily_secondCountable
  | some i =>
    cases i with
    | none => exact specialCuspPiece_secondCountable
    | some j => exact specialEllipticPiece_secondCountable j


attribute [local instance] HolomorphicPeriodMap.periodPullbackCoveringChartedSpace
    HolomorphicPeriodMap.periodPullbackCoveringManifold in
theorem HolomorphicPeriodMap.quotientMap_isLocalDiffeomorph {V B : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace V B]
    [IsManifold (modelWithCornersSelf ℂ V) ω B] (P : HolomorphicPeriodMap V B) :
    letI := P.totalChartedSpace
    IsLocalDiffeomorph (modelWithCornersSelf ℂ (V × ComplexPlane₂))
      (modelWithCornersSelf ℂ (V × ComplexPlane₂)) ω P.quotientMap := by
  let := P.coveringAction
  let := P.totalChartedSpace
  exact
    CoveringQuotient.project_isLocalDiffeomorph P.quotientCoveringMap P.coveringAction_holomorphic


attribute [local instance] HolomorphicPeriodMap.periodPullbackCoveringChartedSpace
    HolomorphicPeriodMap.periodPullbackCoveringManifold in
def HolomorphicPeriodMap.periodPullbackVectorMap {B C : Type*} (f : B → C) :
    (B × ComplexPlane₂) → (C × ComplexPlane₂) := fun x => (f x.1, x.2)

attribute [local instance] HolomorphicPeriodMap.periodPullbackCoveringChartedSpace
    HolomorphicPeriodMap.periodPullbackCoveringManifold in
theorem HolomorphicPeriodMap.periodEquiv_pullback_eq {B C : Type*} [TopologicalSpace B]
    [ChartedSpace ℂ B] [TopologicalSpace C] [ChartedSpace ℂ C] (P : HolomorphicPeriodMap ℂ B)
    (Q : HolomorphicPeriodMap ℂ C) (f : B → C) (hpoint : ∀ b, Q.point (f b) = P.point b) (b : B) :
    Q.periodEquiv (f b) = P.periodEquiv b := by simp only [periodEquiv, hpoint b]

attribute [local instance] HolomorphicPeriodMap.periodPullbackCoveringChartedSpace
    HolomorphicPeriodMap.periodPullbackCoveringManifold in
theorem HolomorphicPeriodMap.periodPullbackMap_quotientMap {B C : Type*} [TopologicalSpace B]
    [ChartedSpace ℂ B] [TopologicalSpace C] [ChartedSpace ℂ C] (P : HolomorphicPeriodMap ℂ B)
    (Q : HolomorphicPeriodMap ℂ C) (f : B → C) (hpoint : ∀ b, Q.point (f b) = P.point b)
    (x : B × ComplexPlane₂) :
    periodPullbackMap P Q f (P.quotientMap x) = Q.quotientMap (periodPullbackVectorMap f x) := by
  change
    (f x.1, standardLattice.mkQ ((P.periodEquiv x.1).symm x.2)) =
      (f x.1, standardLattice.mkQ ((Q.periodEquiv (f x.1)).symm x.2))
  rw [periodEquiv_pullback_eq P Q f hpoint]


@[simp]
theorem SpecialPeriods.CuspGlobalOverlap.familyMap_quotient (C : SpecialPeriods.CuspFamily.Data)
    (D : PeriodFamily.Data ℂ SpecialPeriods.TriangleRegularPoint)
    (hrcap : C.radius ≤ SpecialPeriods.Triangle.cuspRadius SpecialPeriods.Triangle.width)
    (x : C.TotalSpace) :
    familyMap C D hrcap (C.quotient x) =
      D.quotient (SpecialPeriods.CuspFamily.logBaseToRegular C.radius hrcap x.1, x.2) :=
  rfl


theorem SpecialPeriods.CuspGlobalOverlap.puncturedBiholomorph_cover
    (C : SpecialPeriods.CuspFamily.Data)
    (D : PeriodFamily.Data ℂ SpecialPeriods.TriangleRegularPoint)
    (hrcap : C.radius ≤ SpecialPeriods.Triangle.cuspRadius SpecialPeriods.Triangle.width)
    (hperiod :
      ∀ s : SpecialPeriods.CuspFamily.LogBase C.radius,
        D.periods.point (SpecialPeriods.CuspFamily.logBaseToRegular C.radius hrcap s) =
          C.periods.point s)
    (x : CuspUniformization.LogCover C.radius) :
    letI :=
      CuspQuotient.chartedSpace C.correction C.radius C.radius_pos C.radius_lt_one C.holomorphic
        C.smallDrift
    letI := D.chartedSpace (familyCovering D)
    (puncturedBiholomorph C D hrcap hperiod
          (CuspUniformization.puncturedCuspCover C.correction C.radius x) :
        D.Space) =
      familyMap C D hrcap (C.iteratedCover x) := by
  let := C.chartedSpace
  let :=
    CuspQuotient.chartedSpace C.correction C.radius C.radius_pos C.radius_lt_one C.holomorphic
      C.smallDrift
  let := D.chartedSpace (familyCovering D)
  change
    familyMap C D hrcap
        (C.puncturedFamilyBiholomorph.symm
          (CuspUniformization.puncturedCuspCover C.correction C.radius x)) =
      _
  rw [← C.puncturedFamilyBiholomorph_iteratedCover, Diffeomorph.symm_apply_apply]


def Elliptic.LogGauge.zeroSection (P : HolomorphicPeriodMap ℂ SpecialPeriods.Disc)
    (z : BaseStar) : FamilyStar P :=
  ⟨(z.1, 0), z.2⟩

def Elliptic.LogGauge.sectionMap (P : HolomorphicPeriodMap ℂ SpecialPeriods.Disc) (v : PeriodLattice) :
    BaseStar → FamilyStar P :=
  gaugeMap P v ∘ zeroSection P

theorem Elliptic.LogGauge.sectionMap_formula (P : HolomorphicPeriodMap ℂ SpecialPeriods.Disc)
    (v : PeriodLattice) (z : BaseStar) :
    (sectionMap P v z : P.TotalSpace) =
      P.quotientMap (z.1, CuspUniformization.logarithm z.1 • periodVector P v z.1) := by
  apply Prod.ext
  · rfl
  · exact zero_add _


attribute [local instance] SpecialPeriods.triangleGeometricAction in
theorem SpecialPeriods.EllipticFilling.localBase_holomorphic (j : Elliptic.Kind) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (localBase j) :=
  (localBase_isLocalDiffeomorph j).contMDiff

attribute [local instance] SpecialPeriods.triangleGeometricAction in
theorem SpecialPeriods.EllipticFilling.localBase_continuous (j : Elliptic.Kind) :
    Continuous (localBase j) :=
  (localBase_holomorphic j).continuous


attribute [local instance] Elliptic.LogGauge.gaugeCoveringChartedSpace
    Elliptic.LogGauge.gaugeCoveringManifold in
theorem Elliptic.LogGauge.gaugeMap_continuous (P : HolomorphicPeriodMap ℂ SpecialPeriods.Disc)
    (v : PeriodLattice) : Continuous (gaugeMap P v) := by
  let := P.totalChartedSpace
  exact (gaugeMap_holomorphic P v).continuous


attribute [local instance] Elliptic.LogGauge.discLocallyCompact
    Elliptic.LogGauge.familyStarLocallyCompact in
@[simp]
theorem Elliptic.LogGauge.fillingToTautologicalBiholomorph_project {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v)
    (x : FamilyStar D.periods) :
    fillingToTautologicalBiholomorph D v hv (fillingStarProject D v hv x) =
      starProject D 0 (Matrix.mulVec_zero j.matrix) (gaugeMap D.periods v x) :=
  rfl


theorem Elliptic.LogGauge.sectionMap_formula_of_exponential
    (P : HolomorphicPeriodMap ℂ SpecialPeriods.Disc) (v : PeriodLattice) (z : BaseStar) (s : ℂ)
    (hs : CuspUniformization.exponential s = (z.1 : ℂ)) :
    (sectionMap P v z : P.TotalSpace) = P.quotientMap (z.1, s • periodVector P v z.1) := by
  rw [sectionMap_formula]
  have hlogs : ∃ n : ℤ, CuspUniformization.logarithm (z.1 : ℂ) = s + n :=
    (CuspUniformization.exponential_eq_iff _ _).mp
      ((CuspUniformization.exponential_logarithm z.2).trans hs.symm)
  simpa only [zero_add] using quotientMap_eq_of_scalar_int P v z.1 0 hlogs

theorem Elliptic.LogGauge.gaugeMap_project_of_exponential
    (P : HolomorphicPeriodMap ℂ SpecialPeriods.Disc) (v : PeriodLattice) (x : CoverStar) (s : ℂ)
    (hs : CuspUniformization.exponential s = (x.1.1 : ℂ)) :
    (gaugeMap P v (project P x) : P.TotalSpace) =
      P.quotientMap (x.1.1, x.1.2 + s • periodVector P v x.1.1) := by
  rw [gaugeMap_project]
  exact
    quotientMap_eq_of_scalar_int P v x.1.1 x.1.2
      ((CuspUniformization.exponential_eq_iff _ _).mp
        ((CuspUniformization.exponential_logarithm x.2).trans hs.symm))


@[simp]
theorem SpecialPeriods.EllipticFilling.tautologicalOverlapBiholomorph_project
    (P : HolomorphicPeriodMap ℂ ℍ) (j : Elliptic.Kind)
    (h₁ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorOneSL • z) = (P.point z).step₁)
    (h₂ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorTwoSL • z) = (P.point z).step₂)
    (x : Elliptic.LogGauge.FamilyStar (localPeriods P j)) :
    tautologicalOverlapBiholomorph P j h₁ h₂
        (Elliptic.LogGauge.starProject (localData P h₁ h₂ j) 0 (Matrix.mulVec_zero j.matrix) x) =
      regularMapToOverlap P j h₁ h₂ x :=
  rfl


theorem SpecialPeriods.EllipticFilling.smallOverlap_apply_mainStar (P : HolomorphicPeriodMap ℂ ℍ)
    (h₁ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorOneSL • z) = (P.point z).step₁)
    (h₂ : ∀ z : ℍ, P.point (SpecialPeriods.Triangle.generatorTwoSL • z) = (P.point z).step₂)
    (C : SpecialPeriods.Threefold.BaseCover) (j : Elliptic.Kind) (x : Piece P h₁ h₂ C j)
    (hx : (fillingProjection P h₁ h₂ j x.val : ℂ) ≠ 0) :
    smallOverlap P h₁ h₂ C j x =
      (puncturedFillingBiholomorph P j h₁ h₂ (⟨x.val, hx⟩ : MainFillingStar P j h₁ h₂)).val :=
  puncturedFillingPartial_apply P h₁ h₂ j ⟨x.val, hx⟩


attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace in
theorem SpecialPeriods.Threefold.gluingData_localProjection_proper (i : Index) :
    IsProperMap (gluingData.localProjection i) :=
  localProjection_proper i

theorem ThreefoldGluing.Data.restrictedProjection_eq {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) (i : D.J) :
    (D.patch i : Set B).restrictPreimage D.projection =
      D.localProjection i ∘ (D.patchHomeomorph i).symm := by
  funext x
  simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using
    D.patchHomeomorph_projection i ((D.patchHomeomorph i).symm x)

theorem ThreefoldGluing.Data.restrictedProjection_proper {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) (i : D.J) (hi : IsProperMap (D.localProjection i)) :
    IsProperMap ((D.patch i : Set B).restrictPreimage D.projection) := by
  rw [D.restrictedProjection_eq]
  exact hi.comp (D.patchHomeomorph i).symm.isProperMap

theorem ThreefoldGluing.Data.projection_fibre_eq_localImage {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) (i : D.J) (b : D.patch i) :
    D.projection ⁻¹' {(b : B)} = D.inclusion i '' (D.localProjection i ⁻¹' { b }) := by
  ext x
  constructor
  · intro hx
    change D.projection x = (b : B) at hx
    have hi : x ∈ Set.range (D.inclusion i) := by
      rw [D.inclusion_range]
      change D.projection x ∈ D.patch i
      rw [hx]
      exact b.property
    obtain ⟨z, rfl⟩ := hi
    refine ⟨z, ?_, rfl⟩
    change D.localProjection i z = b
    apply Subtype.ext
    exact (D.projection_inclusion i z).symm.trans hx
  · rintro ⟨z, hz, rfl⟩
    change D.localProjection i z = b at hz
    change D.projection (D.inclusion i z) = (b : B)
    exact (D.projection_inclusion i z).trans (congrArg Subtype.val hz)

theorem ThreefoldGluing.Data.projection_fibre_compact {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) (hproper : ∀ i : D.J, IsProperMap (D.localProjection i))
    (b : B) : IsCompact (D.projection ⁻¹' { b }) := by
  obtain ⟨i, hi⟩ := D.cover.exists_mem b
  rw [D.projection_fibre_eq_localImage i ⟨b, hi⟩]
  exact
    ((hproper i).isCompact_preimage isCompact_singleton).image
      (D.inclusion_openEmbedding i).continuous

theorem ThreefoldGluing.Data.projection_proper {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) (hproper : ∀ i : D.J, IsProperMap (D.localProjection i)) :
    IsProperMap D.projection := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨D.projection_continuous, ?_, D.projection_fibre_compact hproper⟩
  apply D.cover.isClosedMap_iff_restrictPreimage.mpr
  intro i
  exact (D.restrictedProjection_proper i (hproper i)).isClosedMap

theorem ThreefoldGluing.Data.compactSpace {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) [CompactSpace B]
    (hproper : ∀ i : D.J, IsProperMap (D.localProjection i)) : CompactSpace D.Space := by
  constructor
  simpa only [Set.preimage_univ] using
    (D.projection_proper hproper).isCompact_preimage
      (isCompact_univ : IsCompact (Set.univ : Set B))

theorem ThreefoldGluing.Data.secondCountableSpace_of_compactBase {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) [CompactSpace B] [∀ i, SecondCountableTopology (D.piece i)] :
    SecondCountableTopology D.Space := by
  classical
  obtain ⟨s, hs⟩ := D.cover.exists_finite_of_compactSpace
  let : ∀ i : s, SecondCountableTopology (Set.range (D.inclusion i.val)) := fun i =>
    (D.inclusion_openEmbedding i.val).isEmbedding.toHomeomorph.symm.secondCountableTopology
  apply
    TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun i : s =>
      Set.range (D.inclusion i.val)) (fun i => (D.inclusion_openEmbedding i.val).isOpen_range)
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := hs.exists_mem (D.projection x)
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  rw [D.inclusion_range]
  exact hi

def ThreefoldGluing.Data.Compatible {B : Type u} [TopologicalSpace B] (D : ThreefoldGluing.Data B)
    {Y : Type*} (f : ∀ i, D.piece i → Y) : Prop :=
  ∀ i j x, x ∈ (D.transition i j).source → f j (D.transition i j x) = f i x

def ThreefoldGluing.Data.descend {B : Type u} [TopologicalSpace B] (D : ThreefoldGluing.Data B)
    {Y : Type*} (f : ∀ i, D.piece i → Y) (_hf : D.Compatible f) (x : D.Space) : Y :=
  f (D.representative x).1 (D.representative x).2

@[simp]
theorem ThreefoldGluing.Data.descend_inclusion {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) {Y : Type*} (f : ∀ i, D.piece i → Y) (hf : D.Compatible f)
    (i : D.J) (x : D.piece i) : D.descend f hf (D.inclusion i x) = f i x := by
  let r := D.representative (D.inclusion i x)
  have h := (D.inclusion_eq_iff r.1 i r.2 x).mp (D.inclusion_representative _)
  change f r.1 r.2 = f i x
  rw [← h.2]
  exact (hf r.1 i r.2 h.1).symm

def ThreefoldGluing.Data.liftedPatch {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) (i : D.J) : TopologicalSpace.Opens D.Space :=
  ⟨D.projection ⁻¹' (D.patch i : Set B), (D.patch i).isOpen.preimage D.projection_continuous⟩

theorem ThreefoldGluing.Data.patchHomeomorph_symm_eq_parametrization {B : Type u}
    [TopologicalSpace B] (D : ThreefoldGluing.Data B) [∀ i, Nonempty (D.piece i)] (i : D.J)
    (x : D.liftedPatch i) : (D.patchHomeomorph i).symm x = (D.parametrization i).symm x.val := by
  have hx : D.inclusion i ((D.patchHomeomorph i).symm x) = x.val :=
    congrArg Subtype.val ((D.patchHomeomorph i).apply_symm_apply x)
  rw [← hx, D.parametrization_symm_inclusion]

def ThreefoldGluing.Data.patchBiholomorph {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) [∀ i, Nonempty (D.piece i)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [∀ i, ChartedSpace E (D.piece i)]
    [∀ i, IsManifold (modelWithCornersSelf ℂ E) ω (D.piece i)]
    (hhol :
      ∀ i j,
        ContMDiffOn (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω (D.transition i j)
          (D.transition i j).source)
    (i : D.J) :
    letI := D.chartedSpace (E := E)
    Diffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) (D.piece i)
      (D.liftedPatch i) ω := by
  letI := D.chartedSpace (E := E)
  let e : D.piece i ≃ₜ D.liftedPatch i := D.patchHomeomorph i
  refine
    { toEquiv := e.toEquiv
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro x
    have he :
      ContMDiffAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω
          (fun z : D.piece i => ((e z).val : D.Space)) x ↔
        ContMDiffAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω e x :=
      ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..
    exact he.mp ((D.inclusion_holomorphic hhol i) x)
  · intro x
    have hx : x.val ∈ (D.parametrization i).target := by
      rw [D.parametrization_target, D.inclusion_range]
      exact x.property
    have h :=
      ((D.parametrization_symm_holomorphic hhol i).contMDiffAt
            ((D.parametrization i).open_target.mem_nhds hx)).comp
        x contMDiff_subtype_val.contMDiffAt
    convert h using 1
    funext y
    exact D.patchHomeomorph_symm_eq_parametrization i y

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
abbrev SpecialPeriods.Threefold.Space :=
  gluingData.Space

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
@[instance_reducible]
def SpecialPeriods.Threefold.chartedSpace : ChartedSpace (ℂ × ComplexPlane₂) Space :=
  gluingData.chartedSpace

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
abbrev SpecialPeriods.Threefold.projection :
    Space → SpecialPeriods.TriangleCompactifiedOrbitSpace :=
  gluingData.projection

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.projection_proper : IsProperMap projection :=
  gluingData.projection_proper gluingData_localProjection_proper

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.space_compact : CompactSpace Space :=
  gluingData.compactSpace gluingData_localProjection_proper

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.space_t2Space : T2Space Space :=
  gluingData.spaceT2

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.space_secondCountable : SecondCountableTopology Space :=
  gluingData.secondCountableSpace_of_compactBase

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.space_isManifold :
    IsManifold (modelWithCornersSelf ℂ (ℂ × ComplexPlane₂)) ω Space :=
  gluingData.isManifold gluingData_transition_holomorphic

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.space_nonempty : Nonempty Space :=
  ⟨gluingData.inclusion Option.none specialRegularFamilyPoint⟩

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
def SpecialPeriods.Threefold.projectionSphere : Space → RiemannSphere :=
  SpecialPeriods.Triangle.triangleSphereUniformization ∘ projection

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
abbrev SpecialPeriods.Threefold.inclusion (i : Index) : localPiece i → Space :=
  gluingData.inclusion i

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.inclusion_openEmbedding (i : Index) :
    Topology.IsOpenEmbedding (SpecialPeriods.Threefold.inclusion i) :=
  gluingData.inclusion_openEmbedding i

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.inclusion_holomorphic (i : Index) :
    ContMDiff (modelWithCornersSelf ℂ (ℂ × ComplexPlane₂))
      (modelWithCornersSelf ℂ (ℂ × ComplexPlane₂)) ω (SpecialPeriods.Threefold.inclusion i) :=
  gluingData.inclusion_holomorphic gluingData_transition_holomorphic i

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
@[simp]
theorem SpecialPeriods.Threefold.projection_inclusion (i : Index) (x : localPiece i) :
    projection (SpecialPeriods.Threefold.inclusion i x) = localProjectionToBase i x :=
  gluingData.projection_inclusion i x

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.inclusion_range (i : Index) :
    Set.range (SpecialPeriods.Threefold.inclusion i) =
      projection ⁻¹'
        (specialBaseCover.patch i : Set SpecialPeriods.TriangleCompactifiedOrbitSpace) :=
  gluingData.inclusion_range i

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
abbrev SpecialPeriods.Threefold.liftedPatch (i : Index) : TopologicalSpace.Opens Space :=
  gluingData.liftedPatch i

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
    SpecialPeriods.Threefold.localPiece_t2Space
    SpecialPeriods.Threefold.localPiece_secondCountable
    SpecialPeriods.Threefold.localPiece_isManifold in
attribute [local instance] SpecialPeriods.Threefold.chartedSpace in
def SpecialPeriods.Threefold.patchBiholomorph (i : Index) :
    Diffeomorph (modelWithCornersSelf ℂ (ℂ × ComplexPlane₂))
      (modelWithCornersSelf ℂ (ℂ × ComplexPlane₂)) (localPiece i) (liftedPatch i) ω :=
  gluingData.patchBiholomorph gluingData_transition_holomorphic i

theorem retraction_leftInverse {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (i : C(A, X)) (r : C(X, A)) (hir : r.comp i = ContinuousMap.id A) :
    Function.LeftInverse r i := fun a => congrArg (fun f : C(A, A) => f a) hir

def retractionHomotopyEquiv {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] (i : C(A, X))
    (r : C(X, A)) (hir : r.comp i = ContinuousMap.id A)
    (H : (ContinuousMap.id X).HomotopyRel (i.comp r) (Set.range i)) :
    ContinuousMap.HomotopyEquiv A X where
  toFun := i
  invFun := r
  left_inv := by rw [hir]
  right_inv := ⟨H.toHomotopy.symm⟩

def Elliptic.discRadial (t : unitInterval) (z : SpecialPeriods.Disc) : SpecialPeriods.Disc :=
  ⟨(1 - (t : ℝ)) • (z : ℂ),
    by
    have ha : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    have ha1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.property.1]
    have hn : ‖(1 - (t : ℝ)) • (z : ℂ)‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      exact
        (mul_le_of_le_one_left (norm_nonneg _) ha1).trans_lt (SpecialPeriods.disc_norm_lt_one z)
    simpa [SpecialPeriods.unitDisc] using hn⟩

theorem Elliptic.discRadial_continuous :
    Continuous (fun p : unitInterval × SpecialPeriods.Disc => discRadial p.1 p.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk
    _

@[simp]
theorem Elliptic.discRadial_zero (z : SpecialPeriods.Disc) : discRadial 0 z = z := by
  apply Subtype.ext
  simp [discRadial]

@[simp]
theorem Elliptic.discRadial_one (z : SpecialPeriods.Disc) : discRadial 1 z = discZero := by
  apply Subtype.ext
  simp [discRadial, discZero]

@[simp]
theorem Elliptic.discRadial_discZero (t : unitInterval) : discRadial t discZero = discZero := by
  apply Subtype.ext
  simp [discRadial, discZero]

theorem Elliptic.discRadial_familyRotation (j : Kind) (t : unitInterval)
    (z : SpecialPeriods.Disc) :
    discRadial t (familyRotation j z) = familyRotation j (discRadial t z) := by
  cases j <;> apply Subtype.ext
  · change
      (1 - (t : ℝ)) • (-SpecialPeriods.rho * (z : ℂ)) =
        -SpecialPeriods.rho * ((1 - (t : ℝ)) • (z : ℂ))
    simp only [Complex.real_smul]
    ring
  · change (1 - (t : ℝ)) • (-Complex.I * (z : ℂ)) = -Complex.I * ((1 - (t : ℝ)) • (z : ℂ))
    simp only [Complex.real_smul]
    ring

theorem Elliptic.discRadial_familyRotation_iterate (j : Kind) (t : unitInterval) (n : ℕ)
    (z : SpecialPeriods.Disc) :
    discRadial t ((familyRotation j)^[n] z) = (familyRotation j)^[n] (discRadial t z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', discRadial_familyRotation, ih]

def Elliptic.familyRadial (j : Kind) (t : unitInterval) (x : Family j) : Family j :=
  (discRadial t x.1, x.2)

theorem Elliptic.familyRadial_continuous (j : Kind) :
    Continuous (fun p : unitInterval × Family j => familyRadial j p.1 p.2) :=
  (discRadial_continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

@[simp]
theorem Elliptic.familyRadial_zero (j : Kind) (x : Family j) : familyRadial j 0 x = x := by
  exact Prod.ext (discRadial_zero x.1) rfl

@[simp]
theorem Elliptic.familyRadial_one (j : Kind) (x : Family j) :
    familyRadial j 1 x = (discZero, x.2) := by exact Prod.ext (discRadial_one x.1) rfl

theorem Elliptic.familyRadial_fixed (j : Kind) (t : unitInterval) (x : Family j)
    (hx : x.1 = discZero) : familyRadial j t x = x := by
  exact Prod.ext (by change discRadial t x.1 = x.1; rw [hx, discRadial_discZero]) rfl

theorem Elliptic.familyRadial_equivariant (j : Kind) (v : PeriodLattice) (hv : j.matrix *ᵥ v = v)
    (g : CyclicGroup j) (t : unitInterval) (x : Family j) :
    letI := familyAction j v hv
    familyRadial j t (g • x) = g • familyRadial j t x := by
  let := familyAction j v hv
  rw [familyAction_apply, familyAction_apply]
  exact Prod.ext (discRadial_familyRotation_iterate j t g.toAdd.val x.1) rfl

def Elliptic.fillingRadial (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v)
    (t : unitInterval) : Filling j v hv → Filling j v hv := by
  letI := familyAction j v hv.1
  exact
    FiniteQuotient.descend (fun x => fillingQuotient j v hv (familyRadial j t x))
      (fun g x => by
        rw [familyRadial_equivariant]
        exact FiniteQuotient.project_smul (CyclicGroup j) (Family j) g _)

@[simp]
theorem Elliptic.fillingRadial_fillingQuotient (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v)
    (t : unitInterval) (x : Family j) :
    fillingRadial j v hv t (fillingQuotient j v hv x) =
      fillingQuotient j v hv (familyRadial j t x) :=
  rfl

theorem Elliptic.fillingRadial_continuous (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v) :
    Continuous (fun p : unitInterval × Filling j v hv => fillingRadial j v hv p.1 p.2) := by
  have hq : Topology.IsQuotientMap (fillingQuotient j v hv) := isQuotientMap_quotient_mk'
  apply hq.continuous_lift_prod_right
  exact (fillingQuotient_continuous j v hv).comp (familyRadial_continuous j)

@[simp]
theorem Elliptic.fillingRadial_zero (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v)
    (x : Filling j v hv) : fillingRadial j v hv 0 x = x := by
  obtain ⟨y, rfl⟩ := fillingQuotient_surjective j v hv x
  rw [fillingRadial_fillingQuotient, familyRadial_zero]

theorem Elliptic.fillingRadial_one_mem_central (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v)
    (x : Filling j v hv) : fillingRadial j v hv 1 x ∈ fillingProjection j v hv ⁻¹' { discZero } :=
  by
  obtain ⟨y, rfl⟩ := fillingQuotient_surjective j v hv x
  rw [fillingRadial_fillingQuotient, familyRadial_one]
  exact (discPower_eq_zero_iff j.order j.order_pos discZero).mpr rfl

theorem Elliptic.fillingRadial_fixed (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v)
    (t : unitInterval) (x : Filling j v hv) (hx : fillingProjection j v hv x = discZero) :
    fillingRadial j v hv t x = x := by
  obtain ⟨y, rfl⟩ := fillingQuotient_surjective j v hv x
  change discPower j.order j.order_pos y.1 = discZero at hx
  rw [fillingRadial_fillingQuotient,
    familyRadial_fixed j t y ((discPower_eq_zero_iff j.order j.order_pos y.1).mp hx)]

def Elliptic.fillingCentralSubtypeInclusion (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v) :
    ContinuousMap (fillingProjection j v hv ⁻¹' { discZero }) (Filling j v hv) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def Elliptic.fillingCentralRetraction (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v) :
    ContinuousMap (Filling j v hv) (fillingProjection j v hv ⁻¹' { discZero }) :=
  ⟨fun x => ⟨fillingRadial j v hv 1 x, fillingRadial_one_mem_central j v hv x⟩,
    ((fillingRadial_continuous j v hv).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

def Elliptic.torusFibreMap (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v)
    (z : SpecialPeriods.Disc) : ((familyPeriods j).point z).Torus → Filling j v hv :=
  fillingQuotient j v hv ∘ (familyPeriods j).fibreInclusion z

theorem Elliptic.torusFibreMap_holomorphic (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v)
    (z : SpecialPeriods.Disc) :
    ContMDiff (modelWithCornersSelf ℂ ComplexPlane₂) (modelWithCornersSelf ℂ Elliptic.FamilyModel)
      ω (torusFibreMap j v hv z) := by
  let := (familyPeriods j).totalChartedSpace
  exact (fillingQuotient_holomorphic j v hv).comp ((familyPeriods j).fibreInclusion_holomorphic z)

theorem Elliptic.torusFibreMap_continuous (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v)
    (z : SpecialPeriods.Disc) : Continuous (torusFibreMap j v hv z) :=
  (torusFibreMap_holomorphic j v hv z).continuous

@[simp]
theorem Elliptic.fillingProjection_torusFibreMap (j : Kind) (v : PeriodLattice)
    (hv : AdmissibleTwist j v) (z : SpecialPeriods.Disc) (x : ((familyPeriods j).point z).Torus) :
    fillingProjection j v hv (torusFibreMap j v hv z x) = discPower j.order j.order_pos z :=
  rfl

theorem Elliptic.range_torusFibreMap (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v)
    (z : SpecialPeriods.Disc) :
    Set.range (torusFibreMap j v hv z) =
      fillingProjection j v hv ⁻¹' {discPower j.order j.order_pos z} := by
  let := familyAction j v hv.1
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact fillingProjection_torusFibreMap j v hv z x
  · intro hq
    obtain ⟨x, rfl⟩ := fillingQuotient_surjective j v hv q
    have hp : discPower j.order j.order_pos x.1 = discPower j.order j.order_pos z := hq
    obtain ⟨r, hr, hrot⟩ := (discPower_eq_iff_familyRotation j z x.1).mp hp.symm
    let g : CyclicGroup j := Multiplicative.ofAdd (r : ZMod j.order)
    have hg : g.toAdd.val = r := ZMod.val_natCast_of_lt hr
    have hbase : (g • x).1 = z := by
      rw [familyAction_apply, hg]
      exact hrot
    have hx : g • x ∈ Set.range ((familyPeriods j).fibreInclusion z) := by
      rw [(familyPeriods j).range_fibreInclusion]
      exact hbase
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, ?_⟩
    change fillingQuotient j v hv ((familyPeriods j).fibreInclusion z y) = _
    rw [hy]
    exact FiniteQuotient.project_smul (CyclicGroup j) (Family j) g x

theorem Elliptic.fillingProjection_fibre_connected (j : Kind) (v : PeriodLattice)
    (hv : AdmissibleTwist j v) (b : SpecialPeriods.Disc) :
    IsConnected (fillingProjection j v hv ⁻¹' { b }) := by
  obtain ⟨z, rfl⟩ := discPower_surjective j.order j.order_pos b
  rw [← range_torusFibreMap j v hv z]
  exact isConnected_range (torusFibreMap_continuous j v hv z)

def Elliptic.Equivariant.Data.fillingHomeomorph {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v) :
    D.Space v hv ≃ₜ Elliptic.Filling j v hv :=
  Homeomorph.refl _

theorem Elliptic.Equivariant.Data.projection_fibre_isConnected {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v)
    (b : SpecialPeriods.Disc) : IsConnected (D.projection v hv ⁻¹' { b }) :=
  Elliptic.fillingProjection_fibre_connected j v hv b

def Elliptic.Equivariant.Data.fillingRadial {j : Elliptic.Kind} (D : Elliptic.Equivariant.Data j)
    (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v) (t : unitInterval) :
    D.Space v hv → D.Space v hv :=
  Elliptic.fillingRadial j v hv t

@[simp]
theorem Elliptic.Equivariant.Data.fillingRadial_quotient {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v)
    (t : unitInterval) (x : D.TotalSpace) :
    D.fillingRadial v hv t (D.quotient v hv x) =
      D.quotient v hv (Elliptic.discRadial t x.1, x.2) :=
  rfl

theorem Elliptic.Equivariant.Data.fillingRadial_continuous {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v) :
    Continuous (fun p : unitInterval × D.Space v hv => D.fillingRadial v hv p.1 p.2) :=
  Elliptic.fillingRadial_continuous j v hv

@[simp]
theorem Elliptic.Equivariant.Data.fillingRadial_zero {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v)
    (x : D.Space v hv) : D.fillingRadial v hv 0 x = x :=
  Elliptic.fillingRadial_zero j v hv x

theorem Elliptic.Equivariant.Data.fillingRadial_fixed {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v)
    (t : unitInterval) (x : D.Space v hv) (hx : D.projection v hv x = Elliptic.discZero) :
    D.fillingRadial v hv t x = x :=
  Elliptic.fillingRadial_fixed j v hv t x hx

def Elliptic.Equivariant.Data.fillingCentralSubtypeInclusion {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v) :
    ContinuousMap (D.projection v hv ⁻¹' { Elliptic.discZero }) (D.Space v hv) :=
  Elliptic.fillingCentralSubtypeInclusion j v hv

def Elliptic.Equivariant.Data.fillingCentralRetraction {j : Elliptic.Kind}
    (D : Elliptic.Equivariant.Data j) (v : PeriodLattice) (hv : Elliptic.AdmissibleTwist j v) :
    ContinuousMap (D.Space v hv) (D.projection v hv ⁻¹' { Elliptic.discZero }) :=
  Elliptic.fillingCentralRetraction j v hv

def FibreTopology.restrictPreimageFibreHomeomorph {X Y : Type*} [TopologicalSpace X] (f : X → Y)
    (S : Set Y) (b : S) : (S.restrictPreimage f ⁻¹' { b }) ≃ₜ (f ⁻¹' {(b : Y)}) := by
  let forward : (S.restrictPreimage f ⁻¹' { b }) → (f ⁻¹' {(b : Y)}) := fun x =>
    ⟨x.val.val, congrArg (fun y : S => (y : Y)) x.property⟩
  let backward : (f ⁻¹' {(b : Y)}) → (S.restrictPreimage f ⁻¹' { b }) := fun x =>
    ⟨⟨x.val, by
        change f x.val ∈ S
        rw [show f x.val = b.val from x.property]
        exact b.property⟩,
      Subtype.ext x.property⟩
  refine
    { toFun := forward
      invFun := backward
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

theorem FibreTopology.restrictPreimage_fibre_isConnected {X Y : Type*} [TopologicalSpace X]
    (f : X → Y) (S : Set Y) (b : S) (h : IsConnected (f ⁻¹' {(b : Y)})) :
    IsConnected (S.restrictPreimage f ⁻¹' { b }) :=
  isConnected_iff_connectedSpace.mpr
    ((restrictPreimageFibreHomeomorph f S b).connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp h))

theorem FibreTopology.preimage_singleton_comp_injective {X Y Z : Type*} (f : X → Y) (g : Y → Z)
    (hg : Function.Injective g) (b : Y) : (g ∘ f) ⁻¹' {g b} = f ⁻¹' { b } := by
  ext x
  exact hg.eq_iff

theorem FibreTopology.fibre_isConnected_comp_injective {X Y Z : Type*} [TopologicalSpace X]
    (f : X → Y) (g : Y → Z) (hg : Function.Injective g) (b : Y) (h : IsConnected (f ⁻¹' { b })) :
    IsConnected ((g ∘ f) ⁻¹' {g b}) := by
  rw [preimage_singleton_comp_injective f g hg b]
  exact h

theorem FibreTopology.fibre_isConnected_comp_homeomorph {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : X → Y) (e : Y ≃ₜ Z) (b : Z)
    (h : IsConnected (f ⁻¹' {e.symm b})) : IsConnected ((e ∘ f) ⁻¹' { b }) := by
  have he := fibre_isConnected_comp_injective f e e.injective (e.symm b) h
  simpa only [e.apply_symm_apply] using he

attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
    SpecialPeriods.triangleOrbitChartedSpace SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.specialRegularFamilyProjection_fibre_isConnected
    (b : regularPatch) : IsConnected (specialRegularFamilyProjection ⁻¹' { b }) := by
  let D :=
    regularFamilyData SpecialPeriods.specialPeriodMap SpecialPeriods.specialPeriodMap_generator₁
      SpecialPeriods.specialPeriodMap_generator₂
  have hf (q : SpecialPeriods.TriangleRegularQuotient) : IsConnected (D.projection ⁻¹' { q }) := by
    obtain ⟨z, rfl⟩ :=
      (PeriodFamily.regularCovering SpecialPeriods.specialPeriodMap
            SpecialPeriods.specialPeriodMap_generator₁
            SpecialPeriods.specialPeriodMap_generator₂).surjective
        q
    apply isConnected_iff_connectedSpace.mpr
    exact
      (D.fibreHomeomorph
            (PeriodFamily.regularCovering SpecialPeriods.specialPeriodMap
              SpecialPeriods.specialPeriodMap_generator₁
              SpecialPeriods.specialPeriodMap_generator₂)
            z).connectedSpace_iff.mp
        inferInstance
  change IsConnected ((regularBiholomorph.toHomeomorph ∘ D.projection) ⁻¹' { b })
  exact
    FibreTopology.fibre_isConnected_comp_homeomorph D.projection regularBiholomorph.toHomeomorph b
      (hf (regularBiholomorph.symm b))

attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
    SpecialPeriods.triangleOrbitChartedSpace SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.specialCuspPieceCoordinate_fibre_isConnected
    (b : coordinateBall (specialBaseCover.radius Option.none)) :
    IsConnected
      (CuspPiece.coordinate SpecialPeriods.specialCuspData specialBaseCover ⁻¹' { b }) := by
  let D :=
    CuspPiece.restrictedData SpecialPeriods.specialCuspData specialBaseCover specialCuspRadius_le
  have he :
    CuspPiece.coordinate SpecialPeriods.specialCuspData specialBaseCover ⁻¹' { b } =
      CuspQuotient.projection SpecialPeriods.specialCuspData.correction
          (specialBaseCover.radius Option.none) ⁻¹'
        {(b : ℂ)} := by
    ext x
    exact Subtype.ext_iff
  rw [he]
  exact
    CuspUniformization.fibre_connected SpecialPeriods.specialCuspData.correction
      (specialBaseCover.radius Option.none) (specialBaseCover.radius_pos Option.none)
      D.radius_lt_one D.holomorphic D.smallDrift b

attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
    SpecialPeriods.triangleOrbitChartedSpace SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.specialCuspPieceProjection_fibre_isConnected
    (b : specialBaseCover.fillingPatch Option.none) :
    IsConnected (specialCuspPieceProjection ⁻¹' { b }) := by
  change
    IsConnected
      ((((specialBaseCover.fillingChart Option.none).symm.toHomeomorph) ∘
          CuspPiece.coordinate SpecialPeriods.specialCuspData specialBaseCover) ⁻¹'
        { b })
  exact
    FibreTopology.fibre_isConnected_comp_homeomorph
      (CuspPiece.coordinate SpecialPeriods.specialCuspData specialBaseCover)
      (specialBaseCover.fillingChart Option.none).symm.toHomeomorph b
      (specialCuspPieceCoordinate_fibre_isConnected (specialBaseCover.fillingChart Option.none b))

attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
    SpecialPeriods.triangleOrbitChartedSpace SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.specialEllipticPieceCoordinate_fibre_isConnected
    (j : Elliptic.Kind) (b : coordinateBall (specialBaseCover.radius (Option.some j))) :
    IsConnected
      (SpecialPeriods.EllipticFilling.pieceCoordinate SpecialPeriods.specialPeriodMap
          SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂
          specialBaseCover j ⁻¹'
        { b }) := by
  let f :=
    SpecialPeriods.EllipticFilling.fillingProjection SpecialPeriods.specialPeriodMap
      SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂ j
  let S : Set SpecialPeriods.Disc :=
    SpecialPeriods.EllipticFilling.smallDisc (specialBaseCover.radius (Option.some j))
  let e :=
    SpecialPeriods.EllipticFilling.smallDiscHomeomorph (specialBaseCover.radius (Option.some j))
      (specialBaseCover.radius_lt_chart (Option.some j))
  have hf (q : SpecialPeriods.Disc) : IsConnected (f ⁻¹' { q }) :=
    (SpecialPeriods.EllipticFilling.localData SpecialPeriods.specialPeriodMap
          SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂
          j).projection_fibre_isConnected
      j.twist (Elliptic.mainTwist_admissible j) q
  change IsConnected ((e ∘ S.restrictPreimage f) ⁻¹' { b })
  exact
    FibreTopology.fibre_isConnected_comp_homeomorph (S.restrictPreimage f) e b
      (FibreTopology.restrictPreimage_fibre_isConnected f S (e.symm b) (hf (e.symm b).val))

attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
    SpecialPeriods.triangleOrbitChartedSpace SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.specialEllipticPieceProjection_fibre_isConnected
    (j : Elliptic.Kind) (b : specialBaseCover.fillingPatch (Option.some j)) :
    IsConnected (specialEllipticPieceProjection j ⁻¹' { b }) := by
  change
    IsConnected
      ((((specialBaseCover.fillingChart (Option.some j)).symm.toHomeomorph) ∘
          SpecialPeriods.EllipticFilling.pieceCoordinate SpecialPeriods.specialPeriodMap
            SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂
            specialBaseCover j) ⁻¹'
        { b })
  exact
    FibreTopology.fibre_isConnected_comp_homeomorph
      (SpecialPeriods.EllipticFilling.pieceCoordinate SpecialPeriods.specialPeriodMap
        SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂
        specialBaseCover j)
      (specialBaseCover.fillingChart (Option.some j)).symm.toHomeomorph b
      (specialEllipticPieceCoordinate_fibre_isConnected j
        (specialBaseCover.fillingChart (Option.some j) b))

attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
    SpecialPeriods.triangleOrbitChartedSpace SpecialPeriods.triangleCompactifiedChartedSpace in
theorem SpecialPeriods.Threefold.localProjection_fibre_isConnected (i : Index)
    (b : specialBaseCover.patch i) : IsConnected (localProjection i ⁻¹' { b }) := by
  cases i with
  | none => exact specialRegularFamilyProjection_fibre_isConnected b
  | some i =>
    cases i with
    | none => exact specialCuspPieceProjection_fibre_isConnected b
    | some j => exact specialEllipticPieceProjection_fibre_isConnected j b

theorem ThreefoldGluing.Data.projection_fibre_isConnected {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B)
    (hlocal : ∀ i (b : D.patch i), IsConnected (D.localProjection i ⁻¹' { b })) (b : B) :
    IsConnected (D.projection ⁻¹' { b }) := by
  obtain ⟨i, hi⟩ := D.cover.exists_mem b
  rw [D.projection_fibre_eq_localImage i ⟨b, hi⟩]
  exact
    (hlocal i ⟨b, hi⟩).image (D.inclusion i) (D.inclusion_openEmbedding i).continuous.continuousOn

theorem ThreefoldGluing.Data.projection_surjective_of_connected_fibres {B : Type u}
    [TopologicalSpace B] (D : ThreefoldGluing.Data B)
    (hlocal : ∀ i (b : D.patch i), IsConnected (D.localProjection i ⁻¹' { b })) :
    Function.Surjective D.projection := by
  intro b
  obtain ⟨x, hx⟩ := (D.projection_fibre_isConnected hlocal b).nonempty
  exact ⟨x, hx⟩

theorem ThreefoldGluing.Data.connectedSpace {B : Type u} [TopologicalSpace B]
    (D : ThreefoldGluing.Data B) [ConnectedSpace B]
    (hproper : ∀ i : D.J, IsProperMap (D.localProjection i))
    (hlocal : ∀ i (b : D.patch i), IsConnected (D.localProjection i ⁻¹' { b })) :
    ConnectedSpace D.Space := by
  have hq : Topology.IsQuotientMap D.projection :=
    (D.projection_proper hproper).isClosedMap.isQuotientMap D.projection_continuous
      (D.projection_surjective_of_connected_fibres hlocal)
  apply connectedSpace_iff_univ.mpr
  simpa only [Set.preimage_univ] using
    hq.isCoinducing.isConnected_preimage_of_isClosed (D.projection_fibre_isConnected hlocal)
      isClosed_univ (isConnected_univ : IsConnected (Set.univ : Set B))

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.gluingData_localProjection_fibre_isConnected (i : Index)
    (b : specialBaseCover.patch i) : IsConnected (gluingData.localProjection i ⁻¹' { b }) :=
  localProjection_fibre_isConnected i b

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.projection_fibre_isConnected
    (b : SpecialPeriods.TriangleCompactifiedOrbitSpace) : IsConnected (projection ⁻¹' { b }) :=
  gluingData.projection_fibre_isConnected gluingData_localProjection_fibre_isConnected b

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
    SpecialPeriods.Threefold.chartedSpace in
theorem SpecialPeriods.Threefold.space_connected : ConnectedSpace Space :=
  gluingData.connectedSpace gluingData_localProjection_proper
    gluingData_localProjection_fibre_isConnected


end
