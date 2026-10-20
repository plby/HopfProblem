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
Original source lines 105222--115134; see PROVENANCE.md.
-/

import Shared.Proof.LibShims
import Shared.Proof.Shortcuts
import Hopf.Proof.FiniteCore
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
import Shared.Proof.LCP.LocalModels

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


instance PeriodDomain.lattice_isZLattice (p : PeriodDomain) : IsZLattice ℝ p.lattice := by
  constructor
  rw [lattice_eq_span_basis]
  exact ZSpan.span_top p.basis

instance PeriodDomain.lattice_addSubgroup_discrete (p : PeriodDomain) :
    DiscreteTopology p.lattice.toAddSubgroup :=
  inferInstanceAs (DiscreteTopology p.lattice)

instance PeriodDomain.lattice_isClosed (p : PeriodDomain) :
    IsClosed (p.lattice : Set ComplexPlane₂) := by
  change IsClosed (p.lattice.toAddSubgroup : Set ComplexPlane₂)
  exact AddSubgroup.isClosed_of_discrete (H := p.lattice.toAddSubgroup)


instance PeriodDomain.torus_pathConnected (p : PeriodDomain) : PathConnectedSpace p.Torus :=
  p.lattice.mkQ_surjective.pathConnectedSpace p.lattice.continuous_mkQ

instance PeriodDomain.torus_compact (p : PeriodDomain) : CompactSpace p.Torus := by
  let f := p.lattice.mkQ
  have hf : Continuous f := p.lattice.continuous_mkQ
  have hper : ∀ z w, w ∈ p.lattice → f (z + w) = f z := by
    intro z w hw
    have hw' : f w = 0 := (Submodule.Quotient.mk_eq_zero p.lattice).mpr hw
    rw [map_add, hw', add_zero]
  have hc := IsZLattice.isCompact_range_of_periodic p.lattice f hf hper
  have hs : Function.Surjective f := Submodule.Quotient.mk_surjective p.lattice
  exact ⟨by simpa only [Set.range_eq_univ.mpr hs] using hc⟩


instance FullPeriodMatrix.lattice_discrete (p : FullPeriodMatrix) : DiscreteTopology p.lattice := by
  unfold lattice; infer_instance

instance FullPeriodMatrix.lattice_isZLattice (p : FullPeriodMatrix) : IsZLattice ℝ p.lattice :=
  ⟨ZSpan.span_top p.basis⟩

abbrev FullPeriodMatrix.Torus (p : FullPeriodMatrix) :=
  ComplexPlane₂ ⧸ p.lattice

instance FullPeriodMatrix.torus_pathConnected (p : FullPeriodMatrix) :
    PathConnectedSpace p.Torus :=
  p.lattice.mkQ_surjective.pathConnectedSpace p.lattice.continuous_mkQ

instance FullPeriodMatrix.torus_compact (p : FullPeriodMatrix) : CompactSpace p.Torus := by
  have hper : ∀ z w, w ∈ p.lattice → p.lattice.mkQ (z + w) = p.lattice.mkQ z := by
    intro z w hw
    have hw' : p.lattice.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero p.lattice).mpr hw
    rw [map_add, hw', add_zero]
  have hc :=
    IsZLattice.isCompact_range_of_periodic p.lattice p.lattice.mkQ p.lattice.continuous_mkQ hper
  exact ⟨by simpa only [Set.range_eq_univ.mpr p.lattice.mkQ_surjective] using hc⟩


theorem ToricCharts.changeOfCoordinates_symm_holomorphic {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    ContDiffOn ℂ ω (changeOfCoordinates A B hAB hBA).symm
      (changeOfCoordinates A B hAB hBA).target :=
  (monomial_contDiffOn B ω).mono Set.inter_subset_left


instance ToricFan.instLocal1 : Countable Triangle := by
  apply Function.Injective.countable (f := fun s : Triangle => (s.a, s.b, s.upper))
  intro s t h
  simpa only [Prod.mk.injEq, Triangle.ext_iff, and_assoc] using h


theorem ToricFan.Triangle.rays_det (s : ToricFan.Triangle) :
    s.rays.det = if s.upper then -1 else 1 := by
  cases h : s.upper <;> simp [rays, h, Matrix.det_fin_three] <;> ring


theorem ToricFan.Triangle.central_fibre (z : ToricCharts.CoordinateSpace 3) :
    time z = 0 ↔ z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0 := by simp [time, mul_eq_zero, or_assoc]


instance ToricSpace.secondCountableTopology : SecondCountableTopology Space := by
  let U : ToricFan.Triangle → Set Space := fun s => Set.range (ToricSpace.inclusion s)
  let (s : ToricFan.Triangle) : SecondCountableTopology (U s) :=
    (inclusion_openEmbedding s).isEmbedding.toHomeomorph.symm.secondCountableTopology
  apply
    TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
      (fun s => (inclusion_openEmbedding s).isOpen_range)
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨s, z, rfl⟩ := inclusion_jointly_surjective x
  exact Set.mem_iUnion.mpr ⟨s, Set.mem_range_self z⟩


def ToricSpace.translationHomeomorph (v : Fin 2 → ℤ) : Space ≃ₜ Space
    where
  toFun := ToricSpace.translate v
  invFun := ToricSpace.translate (-v)
  left_inv x := by rw [ToricSpace.translate_add]; simp
  right_inv x := by rw [ToricSpace.translate_add]; simp
  continuous_toFun := (translate_holomorphic v).continuous
  continuous_invFun := (translate_holomorphic (-v)).continuous


theorem ToricSpace.scale_holomorphic (s : ToricFan.Triangle) (u : ActingTorus) :
    ContDiff ℂ ω (scale s u) := by
  apply contDiff_pi.mpr
  intro j
  exact contDiff_const.mul (contDiff_apply ℂ ℂ j)


theorem ToricSpace.torusAction_holomorphic (u : ActingTorus) :
    ContMDiff (modelWithCornersSelf ℂ (ToricCharts.CoordinateSpace 3))
      (modelWithCornersSelf ℂ (ToricCharts.CoordinateSpace 3)) ω (torusAction u) :=
  descend_holomorphic _ _ (action_compatible u)
    (fun s => (inclusion_holomorphic s).comp (scale_holomorphic s u).contMDiff)


def ToricSpace.torusHomeomorph (u : ActingTorus) : Space ≃ₜ Space
    where
  toFun := torusAction u
  invFun := torusAction u⁻¹
  left_inv x := by rw [torusAction_mul]; simp
  right_inv x := by rw [torusAction_mul]; simp
  continuous_toFun := (torusAction_holomorphic u).continuous
  continuous_invFun := (torusAction_holomorphic u⁻¹).continuous


theorem CuspQuotient.quotientMap_holomorphic (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 ε))
    (hR : ToricSpace.SmallDrift C ε) :
    letI := chartedSpace C ε hε hε1 hC hR
    ContMDiff (modelWithCornersSelf ℂ (ToricCharts.CoordinateSpace 3))
      (modelWithCornersSelf ℂ (ToricCharts.CoordinateSpace 3)) ω (quotientMap C ε) := by
  let := ToricSpace.tubeAction C (disc ε)
  exact
    CoveringQuotient.contMDiff_project (E := ToricCharts.CoordinateSpace 3)
      (quotientMap_covering C ε hε hε1 hC hR) ω
      (fun v => ToricSpace.tubeTranslate_holomorphic C (disc ε) v.toAdd hC)


@[simp]
theorem CuspUniformization.exponential_zero : exponential 0 = 1 := by simp [exponential]


theorem CuspUniformization.exponentialCoordinates_holomorphic (t : ℂ) :
    ContDiff ℂ ω (exponentialCoordinates t) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact exponential_holomorphic.comp (contDiff_apply ℂ ℂ 0)
  · exact exponential_holomorphic.comp (contDiff_apply ℂ ℂ 1)
  · exact contDiff_const


theorem CuspUniformization.exponentialPoint_holomorphic {t : ℂ} (ht : t ≠ 0) :
    ContMDiff (modelWithCornersSelf ℂ ComplexPlane₂)
      (modelWithCornersSelf ℂ (ToricCharts.CoordinateSpace 3)) ω (exponentialPoint t) := by
  apply (ToricSpace.inclusion_holomorphic ToricSpace.referenceTriangle).comp
  apply ContDiff.contMDiff
  apply contDiffOn_univ.mp
  exact
    (ToricCharts.monomial_contDiffOn ToricSpace.referenceTriangle.dual ω).comp
      (exponentialCoordinates_holomorphic t).contDiffOn
      (fun z _ => ToricCharts.torus_subset_domain _ (exponentialCoordinates_mem ht z))


theorem CuspQuotient.quotient_secondCountable (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 ε))
    (hR : ToricSpace.SmallDrift C ε) : SecondCountableTopology (QuotientSpace C ε) := by
  let := ToricSpace.tubeAction C (disc ε)
  have hq := quotientMap_covering C ε hε hε1 hC hR
  exact hq.toIsQuotientMap.secondCountableTopology hq.isCoveringMap.isOpenMap

def CuspQuotient.centralAffine : Set (ToricCharts.CoordinateSpace 3) :=
  {z | ToricFan.Triangle.time z = 0}

def CuspQuotient.centralOrigin : centralAffine :=
  ⟨0, by simp [centralAffine, ToricFan.Triangle.time]⟩

theorem CuspQuotient.centralAffine_starConvex : StarConvex ℝ 0 centralAffine := by
  intro z hz a b _ _ _
  simp only [smul_zero, zero_add]
  change ToricFan.Triangle.time (b • z) = 0
  obtain h | h | h := (ToricFan.Triangle.central_fibre z).mp hz
  all_goals simp [ToricFan.Triangle.time, Pi.smul_apply, h]

instance CuspQuotient.centralAffine_connected : ConnectedSpace centralAffine :=
  isConnected_iff_connectedSpace.mp
    ((centralAffine_starConvex.isPathConnected centralOrigin.2).isConnected)

def CuspQuotient.centralLift (ε : ℝ) (hε : 0 < ε) (s : ToricFan.Triangle) (z : centralAffine) :
    ToricSpace.Tube (disc ε) :=
  ⟨ToricSpace.inclusion s z,
    by
    change ToricSpace.time (ToricSpace.inclusion s z) ∈ Metric.ball 0 ε
    rw [ToricSpace.time_inclusion, z.2]
    simpa using hε⟩

theorem CuspQuotient.centralLift_continuous (ε : ℝ) (hε : 0 < ε) (s : ToricFan.Triangle) :
    Continuous (centralLift ε hε s) :=
  ((ToricSpace.inclusion_openEmbedding s).continuous.comp continuous_subtype_val).subtype_mk _

def CuspQuotient.centralChartMap (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (hε : 0 < ε)
    (s : ToricFan.Triangle) : centralAffine → QuotientSpace C ε :=
  quotientMap C ε ∘ centralLift ε hε s

theorem CuspQuotient.centralChartMap_continuous (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) (s : ToricFan.Triangle) : Continuous (centralChartMap C ε hε s) :=
  (quotientMap_continuous C ε).comp (centralLift_continuous ε hε s)

theorem CuspQuotient.centralChartMap_range_connected (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) (s : ToricFan.Triangle) : IsConnected (Set.range (centralChartMap C ε hε s)) :=
  isConnected_range (centralChartMap_continuous C ε hε s)

@[simp]
theorem CuspQuotient.projection_centralChartMap (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) (s : ToricFan.Triangle) (z : centralAffine) :
    projection C ε (centralChartMap C ε hε s z) = 0 := by
  change ToricSpace.time (ToricSpace.inclusion s z) = 0
  rw [ToricSpace.time_inclusion, z.2]

theorem CuspQuotient.centralChartMap_origin_shift (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) (s : ToricFan.Triangle) (v : Fin 2 → ℤ) :
    centralChartMap C ε hε (s.shift (ToricSpace.cuspVector v)) centralOrigin =
      centralChartMap C ε hε s centralOrigin := by
  have he :
    ToricSpace.tubeTranslate C (disc ε) v (centralLift ε hε s centralOrigin) =
      centralLift ε hε (s.shift (ToricSpace.cuspVector v)) centralOrigin := by
    apply Subtype.ext
    simp [ToricSpace.tubeTranslate, centralLift, centralOrigin, ToricSpace.twistedTranslate,
      ToricSpace.variableMultiplier, ToricSpace.translate_inclusion,
      ToricSpace.torusAction_inclusion, ToricSpace.scale]
  exact
    (congrArg (quotientMap C ε) he).symm.trans
      (quotientMap_translate C ε v (centralLift ε hε s centralOrigin))

theorem CuspQuotient.centralChartMap_origin_reference (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) (s : ToricFan.Triangle) :
    centralChartMap C ε hε s centralOrigin =
      centralChartMap C ε hε ⟨0, 0, s.upper⟩ centralOrigin := by
  let v : Fin 2 → ℤ := ![-s.b, s.a]
  have he : (⟨0, 0, s.upper⟩ : ToricFan.Triangle).shift (ToricSpace.cuspVector v) = s := by
    ext <;> simp [ToricFan.Triangle.shift, ToricSpace.cuspVector, v]
  simpa only [he] using centralChartMap_origin_shift C ε hε ⟨0, 0, s.upper⟩ v

theorem CuspQuotient.reference_central_overlap :
    ToricSpace.inclusion (⟨0, 0, Bool.false⟩ : ToricFan.Triangle) ![1, 0, 0] =
      ToricSpace.inclusion (⟨0, 0, Bool.true⟩ : ToricFan.Triangle) ![0, 0, 1] := by
  have hA :
    ToricFan.Triangle.transition ⟨0, 0, Bool.false⟩ ⟨0, 0, Bool.true⟩ =
      !![1, 1, 0; 1, 0, 1; -1, 0, 0] := by decide
  apply (ToricSpace.inclusion_eq_iff _ _ _ _).mpr
  constructor
  · rw [ToricFan.Triangle.chartChange_source]
    intro i j hij
    rw [hA] at hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    norm_num
  · change ToricCharts.monomial (ToricFan.Triangle.transition _ _) _ = _
    rw [hA]
    ext i
    fin_cases i <;> norm_num [ToricCharts.monomial, Fin.prod_univ_succ]

theorem CuspQuotient.reference_centralChartMap_overlap (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) :
    (Set.range (centralChartMap C ε hε ⟨0, 0, Bool.false⟩) ∩
        Set.range (centralChartMap C ε hε ⟨0, 0, Bool.true⟩)).Nonempty := by
  let z : centralAffine := ⟨![1, 0, 0], by simp [centralAffine, ToricFan.Triangle.time]⟩
  let w : centralAffine := ⟨![0, 0, 1], by simp [centralAffine, ToricFan.Triangle.time]⟩
  refine ⟨centralChartMap C ε hε ⟨0, 0, Bool.false⟩ z, Set.mem_range_self z, w, ?_⟩
  apply congrArg (quotientMap C ε)
  exact Subtype.ext reference_central_overlap.symm

theorem CuspQuotient.central_fibre_eq_union (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) :
    projection C ε ⁻¹' {0} = ⋃ s : ToricFan.Triangle, Set.range (centralChartMap C ε hε s) := by
  ext q
  constructor
  · induction q using Quotient.inductionOn with
    | h x =>
      intro hx
      have hx0 : ToricSpace.time (x : ToricSpace.Space) = 0 := hx
      obtain ⟨s, z, he⟩ := ToricSpace.inclusion_jointly_surjective (x : ToricSpace.Space)
      have hz : z ∈ centralAffine := by
        change ToricFan.Triangle.time z = 0
        rw [← ToricSpace.time_inclusion s z, he, hx0]
      refine Set.mem_iUnion.mpr ⟨s, ⟨z, hz⟩, ?_⟩
      apply congrArg (quotientMap C ε)
      exact Subtype.ext he
  · intro hq
    obtain ⟨s, z, rfl⟩ := Set.mem_iUnion.mp hq
    exact projection_centralChartMap C ε hε s z

theorem CuspQuotient.central_fibre_connected (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) : IsConnected (projection C ε ⁻¹' {0}) := by
  let U := fun s : ToricFan.Triangle => Set.range (centralChartMap C ε hε s)
  let R := U ⟨0, 0, Bool.false⟩ ∪ U ⟨0, 0, Bool.true⟩
  have hU (s : ToricFan.Triangle) : IsPreconnected (U s) :=
    (centralChartMap_range_connected C ε hε s).isPreconnected
  have hR : IsPreconnected R :=
    IsPreconnected.union' (reference_centralChartMap_overlap C ε hε) (hU _) (hU _)
  have horigin (s : ToricFan.Triangle) : centralChartMap C ε hε s centralOrigin ∈ R := by
    rw [centralChartMap_origin_reference]
    cases hs : s.upper
    · exact Or.inl (Set.mem_range_self _)
    · exact Or.inr (Set.mem_range_self _)
  have hcommon : (⋂ s : ToricFan.Triangle, R ∪ U s).Nonempty := by
    refine
      ⟨centralChartMap C ε hε ⟨0, 0, Bool.false⟩ centralOrigin, Set.mem_iInter.mpr fun s => ?_⟩
    exact Or.inl (Or.inl (Set.mem_range_self _))
  have hpre : IsPreconnected (⋃ s : ToricFan.Triangle, R ∪ U s) :=
    isPreconnected_iUnion hcommon
      (fun s =>
        IsPreconnected.union'
          ⟨centralChartMap C ε hε s centralOrigin, horigin s, Set.mem_range_self _⟩ hR (hU s))
  have he : (⋃ s : ToricFan.Triangle, R ∪ U s) = ⋃ s : ToricFan.Triangle, U s := by
    apply subset_antisymm
    · intro q hq
      obtain ⟨s, hq⟩ := Set.mem_iUnion.mp hq
      rcases hq with (hq | hq) | hq
      · exact Set.mem_iUnion.mpr ⟨⟨0, 0, Bool.false⟩, hq⟩
      · exact Set.mem_iUnion.mpr ⟨⟨0, 0, Bool.true⟩, hq⟩
      · exact Set.mem_iUnion.mpr ⟨s, hq⟩
    · intro q hq
      obtain ⟨s, hq⟩ := Set.mem_iUnion.mp hq
      exact Set.mem_iUnion.mpr ⟨s, Or.inr hq⟩
  rw [he] at hpre
  rw [central_fibre_eq_union C ε hε]
  exact
    ⟨⟨centralChartMap C ε hε ⟨0, 0, Bool.false⟩ centralOrigin,
        Set.mem_iUnion.mpr ⟨⟨0, 0, Bool.false⟩, Set.mem_range_self _⟩⟩,
      hpre⟩

def CuspUniformization.exponentialLift (ε : ℝ) (s : ℂ) (hs : ‖exponential s‖ < ε)
    (z : ComplexPlane₂) : ToricSpace.Tube (CuspQuotient.disc ε) :=
  ⟨exponentialPoint (exponential s) z,
    by
    change ToricSpace.time (exponentialPoint (exponential s) z) ∈ Metric.ball 0 ε
    simpa only [time_exponentialPoint (exponential_ne_zero s), Metric.mem_ball,
      dist_zero_right] using hs⟩

theorem CuspUniformization.exponentialLift_continuous (ε : ℝ) (s : ℂ) (hs : ‖exponential s‖ < ε) :
    Continuous (exponentialLift ε s hs) :=
  (exponentialPoint_holomorphic (exponential_ne_zero s)).continuous.subtype_mk _

theorem CuspUniformization.exponentialLift_holomorphic (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) :
    ContMDiff (modelWithCornersSelf ℂ ComplexPlane₂)
      (modelWithCornersSelf ℂ (ToricCharts.CoordinateSpace 3)) ω (exponentialLift ε s hs) := by
  intro z
  have he :
    ContMDiffAt (modelWithCornersSelf ℂ ComplexPlane₂)
        (modelWithCornersSelf ℂ (ToricCharts.CoordinateSpace 3)) ω
        (fun w => (exponentialLift ε s hs w : ToricSpace.Space)) z ↔
      ContMDiffAt (modelWithCornersSelf ℂ ComplexPlane₂)
        (modelWithCornersSelf ℂ (ToricCharts.CoordinateSpace 3)) ω (exponentialLift ε s hs) z :=
    ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..
  exact he.mp (exponentialPoint_holomorphic (exponential_ne_zero s) z)

def CuspUniformization.fibreCover (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) : ComplexPlane₂ → CuspQuotient.QuotientSpace C ε :=
  CuspQuotient.quotientMap C ε ∘ exponentialLift ε s hs

theorem CuspUniformization.fibreCover_continuous (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (s : ℂ) (hs : ‖exponential s‖ < ε) : Continuous (fibreCover C ε s hs) :=
  (CuspQuotient.quotientMap_continuous C ε).comp (exponentialLift_continuous ε s hs)

@[simp]
theorem CuspUniformization.projection_fibreCover (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (s : ℂ) (hs : ‖exponential s‖ < ε) (z : ComplexPlane₂) :
    CuspQuotient.projection C ε (fibreCover C ε s hs z) = exponential s :=
  time_exponentialPoint (exponential_ne_zero s) z

theorem CuspUniformization.fibreCover_eq_iff (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) (hlog : Real.log ‖exponential s‖ < 0)
    (hRp :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (exponential s)) ≤
        -Real.log ‖exponential s‖ / 4)
    (z w : ComplexPlane₂) :
    fibreCover C ε s hs z = fibreCover C ε s hs w ↔ z - w ∈ (periodData C s hlog hRp).lattice := by
  let := ToricSpace.tubeAction C (CuspQuotient.disc ε)
  constructor
  · intro he
    have horb := Quotient.exact he
    change
      exponentialLift ε s hs z ∈
        MulAction.orbit CuspQuotient.LatticeGroup (exponentialLift ε s hs w) at horb
    obtain ⟨g, hg⟩ := horb
    have hp :
      exponentialPoint (exponential s) z =
        exponentialPoint (exponential s)
          (w + logarithmicPeriod C s *ᵥ (fun j => (g.toAdd j : ℂ))) :=
      (congrArg Subtype.val hg).symm.trans (twistedTranslate_exponentialPoint C s g.toAdd w)
    obtain ⟨m, hm⟩ := (exponentialPoint_eq_iff (exponential_ne_zero s) _ _).mp hp
    apply (FullPeriodMatrix.mem_lattice_iff _ _).mpr
    refine ⟨m, g.toAdd, ?_⟩
    change z - w = (fun i => (m i : ℂ)) + logarithmicPeriod C s *ᵥ (fun j => (g.toAdd j : ℂ))
    rw [hm]
    abel
  · intro he
    obtain ⟨m, n, hmn⟩ := (FullPeriodMatrix.mem_lattice_iff _ _).mp he
    have hp :
      exponentialPoint (exponential s) z =
        exponentialPoint (exponential s) (w + logarithmicPeriod C s *ᵥ (fun j => (n j : ℂ))) := by
      apply (exponentialPoint_eq_iff (exponential_ne_zero s) _ _).mpr
      refine ⟨m, ?_⟩
      have he := sub_eq_iff_eq_add.mp hmn
      change z = (fun i => (m i : ℂ)) + logarithmicPeriod C s *ᵥ (fun j => (n j : ℂ)) + w at he
      rw [he]
      abel
    have hl :
      exponentialLift ε s hs z =
        ToricSpace.tubeTranslate C (CuspQuotient.disc ε) n (exponentialLift ε s hs w) :=
      Subtype.ext (hp.trans (twistedTranslate_exponentialPoint C s n w).symm)
    change
      CuspQuotient.quotientMap C ε (exponentialLift ε s hs z) =
        CuspQuotient.quotientMap C ε (exponentialLift ε s hs w)
    rw [hl, CuspQuotient.quotientMap_translate]

def CuspUniformization.fibreMap (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) (hlog : Real.log ‖exponential s‖ < 0)
    (hRp :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (exponential s)) ≤
        -Real.log ‖exponential s‖ / 4) :
    (periodData C s hlog hRp).Torus → CuspQuotient.QuotientSpace C ε :=
  Quotient.lift (fibreCover C ε s hs)
    (by
      intro z w hzw
      apply (fibreCover_eq_iff C ε s hs hlog hRp z w).mpr
      exact (Submodule.Quotient.eq _).mp (Quotient.sound hzw))

theorem CuspUniformization.fibreMap_injective (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) (hlog : Real.log ‖exponential s‖ < 0)
    (hRp :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (exponential s)) ≤
        -Real.log ‖exponential s‖ / 4) :
    Function.Injective (fibreMap C ε s hs hlog hRp) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h z =>
    induction y using Quotient.inductionOn with
    | h w =>
      intro he
      exact (Submodule.Quotient.eq _).mpr ((fibreCover_eq_iff C ε s hs hlog hRp z w).mp he)

theorem CuspUniformization.fibreMap_continuous (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) (hlog : Real.log ‖exponential s‖ < 0)
    (hRp :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (exponential s)) ≤
        -Real.log ‖exponential s‖ / 4) :
    Continuous (fibreMap C ε s hs hlog hRp) :=
  (fibreCover_continuous C ε s hs).quotient_lift _

@[simp]
theorem CuspUniformization.projection_fibreMap (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) (hlog : Real.log ‖exponential s‖ < 0)
    (hRp :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (exponential s)) ≤
        -Real.log ‖exponential s‖ / 4)
    (x : (periodData C s hlog hRp).Torus) :
    CuspQuotient.projection C ε (fibreMap C ε s hs hlog hRp x) = exponential s := by
  induction x using Quotient.inductionOn with
  | h z => exact projection_fibreCover C ε s hs z

theorem CuspUniformization.fibreMap_range (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) (hlog : Real.log ‖exponential s‖ < 0)
    (hRp :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (exponential s)) ≤
        -Real.log ‖exponential s‖ / 4) :
    Set.range (fibreMap C ε s hs hlog hRp) = CuspQuotient.projection C ε ⁻¹' {exponential s} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact projection_fibreMap C ε s hs hlog hRp x
  · induction q using Quotient.inductionOn with
    | h x =>
      intro hx
      have ht : ToricSpace.time (x : ToricSpace.Space) = exponential s := hx
      obtain ⟨z, hz⟩ := exponentialPoint_surjective_fibre (exponential_ne_zero s) ht
      refine ⟨(periodData C s hlog hRp).lattice.mkQ z, ?_⟩
      apply congrArg (CuspQuotient.quotientMap C ε)
      exact Subtype.ext hz

theorem CuspUniformization.fibreMap_holomorphic (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) (hlog : Real.log ‖exponential s‖ < 0)
    (hRp :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (exponential s)) ≤
        -Real.log ‖exponential s‖ / 4)
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 ε))
    (hR : ToricSpace.SmallDrift C ε) :
    letI := CuspQuotient.chartedSpace C ε hε hε1 hC hR
    ContMDiff (modelWithCornersSelf ℂ ComplexPlane₂)
      (modelWithCornersSelf ℂ (ToricCharts.CoordinateSpace 3)) ω (fibreMap C ε s hs hlog hRp) := by
  let := CuspQuotient.chartedSpace C ε hε hε1 hC hR
  apply DiscreteQuotient.contMDiff_of_comp_mkQ
  exact
    (CuspQuotient.quotientMap_holomorphic C ε hε hε1 hC hR).comp
      (exponentialLift_holomorphic ε s hs)

def CuspUniformization.fibreMapToFibre (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) (hlog : Real.log ‖exponential s‖ < 0)
    (hRp :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (exponential s)) ≤
        -Real.log ‖exponential s‖ / 4)
    (x : (periodData C s hlog hRp).Torus) : CuspQuotient.projection C ε ⁻¹' {exponential s} :=
  ⟨fibreMap C ε s hs hlog hRp x, projection_fibreMap C ε s hs hlog hRp x⟩

theorem CuspUniformization.fibreMapToFibre_bijective (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (s : ℂ) (hs : ‖exponential s‖ < ε) (hlog : Real.log ‖exponential s‖ < 0)
    (hRp :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (exponential s)) ≤
        -Real.log ‖exponential s‖ / 4) :
    Function.Bijective (fibreMapToFibre C ε s hs hlog hRp) := by
  constructor
  · intro x y he
    exact fibreMap_injective C ε s hs hlog hRp (congrArg Subtype.val he)
  · intro q
    have hq : (q : CuspQuotient.QuotientSpace C ε) ∈ Set.range (fibreMap C ε s hs hlog hRp) := by
      rw [fibreMap_range]
      exact q.2
    obtain ⟨x, hx⟩ := hq
    exact ⟨x, Subtype.ext hx⟩

def CuspUniformization.fibreHomeomorph (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) (hlog : Real.log ‖exponential s‖ < 0)
    (hRp :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (exponential s)) ≤
        -Real.log ‖exponential s‖ / 4)
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 ε))
    (hR : ToricSpace.SmallDrift C ε) :
    (periodData C s hlog hRp).Torus ≃ₜ CuspQuotient.projection C ε ⁻¹' {exponential s} := by
  let := CuspQuotient.quotient_t2Space C ε hε hε1 hC hR
  let e :=
    Equiv.ofBijective (fibreMapToFibre C ε s hs hlog hRp)
      (fibreMapToFibre_bijective C ε s hs hlog hRp)
  exact
    Continuous.homeoOfEquivCompactToT2 (f := e)
      ((fibreMap_continuous C ε s hs hlog hRp).subtype_mk _)

theorem CuspUniformization.fibreMap_isEmbedding (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (s : ℂ)
    (hs : ‖exponential s‖ < ε) (hlog : Real.log ‖exponential s‖ < 0)
    (hRp :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (exponential s)) ≤
        -Real.log ‖exponential s‖ / 4)
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 ε))
    (hR : ToricSpace.SmallDrift C ε) : Topology.IsEmbedding (fibreMap C ε s hs hlog hRp) := by
  exact
    Topology.IsEmbedding.subtypeVal.comp
      (fibreHomeomorph C ε s hs hlog hRp hε hε1 hC hR).isEmbedding

theorem CuspUniformization.nonzero_fibre_torus (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 ε))
    (hR : ToricSpace.SmallDrift C ε) {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < ε) :
    letI := CuspQuotient.chartedSpace C ε hε hε1 hC hR
    ∃ p : FullPeriodMatrix,
      ∃ f : p.Torus → CuspQuotient.QuotientSpace C ε,
        ContMDiff (modelWithCornersSelf ℂ ComplexPlane₂)
            (modelWithCornersSelf ℂ (ToricCharts.CoordinateSpace 3)) ω f ∧
          Topology.IsEmbedding f ∧ Set.range f = CuspQuotient.projection C ε ⁻¹' { t } := by
  let := CuspQuotient.chartedSpace C ε hε hε1 hC hR
  let s := logarithm t
  have hst : exponential s = t := exponential_logarithm ht0
  have hs : ‖exponential s‖ < ε := by simpa only [hst] using ht
  have hpos : 0 < ‖exponential s‖ := norm_pos_iff.mpr (exponential_ne_zero s)
  have hlog := Real.log_neg hpos (hs.trans hε1)
  have hRp := hR _ hpos hs
  refine
    ⟨periodData C s hlog hRp, fibreMap C ε s hs hlog hRp,
      fibreMap_holomorphic C ε s hs hlog hRp hε hε1 hC hR,
      fibreMap_isEmbedding C ε s hs hlog hRp hε hε1 hC hR, ?_⟩
  simpa only [hst] using fibreMap_range C ε s hs hlog hRp

theorem CuspUniformization.nonzero_fibre_pathConnected (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 ε))
    (hR : ToricSpace.SmallDrift C ε) {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < ε) :
    IsPathConnected (CuspQuotient.projection C ε ⁻¹' { t }) := by
  let := CuspQuotient.chartedSpace C ε hε hε1 hC hR
  obtain ⟨p, f, hf, _, he⟩ := nonzero_fibre_torus C ε hε hε1 hC hR ht0 ht
  rw [← he]
  exact isPathConnected_range hf.continuous

theorem CuspUniformization.fibre_connected (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 ε))
    (hR : ToricSpace.SmallDrift C ε) (t : CuspQuotient.disc ε) :
    IsConnected (CuspQuotient.projection C ε ⁻¹' {(t : ℂ)}) := by
  by_cases ht0 : (t : ℂ) = 0
  · rw [ht0]
    exact CuspQuotient.central_fibre_connected C ε hε
  · have ht : ‖(t : ℂ)‖ < ε := by
      have htball : (t : ℂ) ∈ Metric.ball 0 ε := t.2
      simpa only [Metric.mem_ball, dist_zero_right] using htball
    exact (nonzero_fibre_pathConnected C ε hε hε1 hC hR ht0 ht).isConnected


instance realTorus_secondCountable : SecondCountableTopology RealTorus₄ :=
  standardLattice.isQuotientMap_mkQ.secondCountableTopology standardLattice.isOpenMap_mkQ

instance realTorus_pathConnected : PathConnectedSpace RealTorus₄ :=
  standardLattice.mkQ_surjective.pathConnectedSpace standardLattice.continuous_mkQ


attribute [local instance] HolomorphicPeriodMap.coveringChartedSpace
    HolomorphicPeriodMap.coveringManifold in
theorem HolomorphicPeriodMap.range_fibreInclusion {V B : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace V B] (P : HolomorphicPeriodMap V B)
    (b : B) : Set.range (P.fibreInclusion b) = P.projection ⁻¹' { b } := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · intro hz
    have hb : z.1 = b := hz
    refine ⟨P.torusHomeomorph b z.2, ?_⟩
    simp only [fibreInclusion, Homeomorph.symm_apply_apply, ← hb, Prod.mk.eta]

attribute [local instance] HolomorphicPeriodMap.coveringChartedSpace
    HolomorphicPeriodMap.coveringManifold in
theorem HolomorphicPeriodMap.fibreInclusion_holomorphic {V B : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace V B] (P : HolomorphicPeriodMap V B)
    [IsManifold (modelWithCornersSelf ℂ V) ω B] (b : B) :
    letI := P.totalChartedSpace
    ContMDiff (modelWithCornersSelf ℂ ComplexPlane₂) (modelWithCornersSelf ℂ (V × ComplexPlane₂))
      ω (P.fibreInclusion b) := by
  let := P.totalChartedSpace
  apply DiscreteQuotient.contMDiff_of_comp_mkQ (P.point b).lattice
  have h :
    ContMDiff (modelWithCornersSelf ℂ ComplexPlane₂) (modelWithCornersSelf ℂ (V × ComplexPlane₂))
      ω (fun z : ComplexPlane₂ => (b, z)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  exact P.quotientMap_holomorphic.comp h


@[simp]
theorem SpecialPeriods.CuspFamily.Data.periods_point (D : SpecialPeriods.CuspFamily.Data)
    (s : SpecialPeriods.CuspFamily.LogBase D.radius) : D.periods.point s = D.point s :=
  rfl

theorem SpecialPeriods.CuspFamily.Data.point_leftBlock (D : SpecialPeriods.CuspFamily.Data)
    (s : SpecialPeriods.CuspFamily.LogBase D.radius) :
    (D.point s).val.leftBlock = CuspUniformization.logarithmicPeriod D.correction (s : ℂ) :=
  SpecialPeriods.cuspPeriodPoint_leftBlock D.μ D.b D.h s


theorem Elliptic.flatProjection_continuous (p : PeriodDomain) : Continuous (flatProjection p) :=
  p.lattice.continuous_mkQ.comp (periodEquiv p).continuous

theorem Elliptic.flatProjection_surjective (p : PeriodDomain) :
    Function.Surjective (flatProjection p) :=
  p.lattice.mkQ_surjective.comp (periodEquiv p).surjective

theorem Elliptic.flatProjection_eq_iff (p : PeriodDomain) (x y : RealCoordinates) :
    flatProjection p x = flatProjection p y ↔ FlatCongruent x y := by
  change
    (Submodule.Quotient.mk (periodEquiv p x) : p.Torus) =
        Submodule.Quotient.mk (periodEquiv p y) ↔
      _
  rw [Submodule.Quotient.eq, ← map_sub, periodEquiv_mem_lattice_iff]
  rfl


@[simp]
theorem Elliptic.flatProjection_realCast (p : PeriodDomain) (v : PeriodLattice) :
    flatProjection p (realCast v) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero p.lattice).mpr
  exact (periodEquiv_mem_lattice_iff p _).mpr ⟨v, rfl⟩


theorem Elliptic.affineBiholomorph_iterate_flatProjection (j : Kind) (p : FixedPeriod j)
    (v : PeriodLattice) (r : ℕ) (x : RealCoordinates) :
    (affineBiholomorph j p v)^[r] (flatProjection p.val x) =
      flatProjection p.val ((flatAffine j v)^[r] x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      affineBiholomorph_flatProjection]

def Elliptic.affinePermutation (j : Kind) (p : FixedPeriod j) (v : PeriodLattice) :
    Equiv.Perm p.val.Torus :=
  (affineBiholomorph j p v).toEquiv

theorem Elliptic.affinePermutation_pow_flatProjection (j : Kind) (p : FixedPeriod j) (v : PeriodLattice)
    (r : ℕ) (x : RealCoordinates) :
    (affinePermutation j p v ^ r) (flatProjection p.val x) =
      flatProjection p.val ((flatAffine j v)^[r] x) := by
  rw [Equiv.Perm.coe_pow]
  exact affineBiholomorph_iterate_flatProjection j p v r x

theorem Elliptic.affinePermutation_pow_order (j : Kind) (p : FixedPeriod j) (v : PeriodLattice)
    (hv : j.matrix *ᵥ v = v) : affinePermutation j p v ^ j.order = 1 := by
  apply Equiv.ext
  intro y
  obtain ⟨x, rfl⟩ := flatProjection_surjective p.val y
  change (affinePermutation j p v ^ j.order) (flatProjection p.val x) = flatProjection p.val x
  rw [affinePermutation_pow_flatProjection]
  exact (flatProjection_eq_iff p.val _ _).mpr (flatAffine_iterate_order_congruent j v hv x)

theorem Elliptic.affinePermutation_pow_ne (j : Kind) (p : FixedPeriod j) (v : PeriodLattice)
    (hv : AdmissibleTwist j v) (r : ℕ) (hr : 0 < r) (hrm : r < j.order) (y : p.val.Torus) :
    (affinePermutation j p v ^ r) y ≠ y := by
  obtain ⟨x, rfl⟩ := flatProjection_surjective p.val y
  rw [affinePermutation_pow_flatProjection]
  exact fun h =>
    flatAffine_iterate_not_congruent j v hv r hr hrm x ((flatProjection_eq_iff p.val _ _).mp h)

theorem Elliptic.affinePermutation_free_iff (j : Kind) (p : FixedPeriod j) (v : PeriodLattice)
    (hv : j.matrix *ᵥ v = v) :
    (∀ r, 0 < r → r < j.order → ∀ y : p.val.Torus, (affinePermutation j p v ^ r) y ≠ y) ↔
      AdmissibleTwist j v := by
  constructor
  · intro h
    apply (flatAffine_free_iff j v hv).mp
    intro r hr hrm x hx
    apply h r hr hrm (flatProjection p.val x)
    rw [affinePermutation_pow_flatProjection]
    exact (flatProjection_eq_iff p.val _ _).mpr hx
  · intro ha
    exact affinePermutation_pow_ne j p v ha


theorem Elliptic.flatTorusAffine_periodHomeomorph (j : Kind) (p : FixedPeriod j) (v : PeriodLattice)
    (y : RealTorus₄) :
    flatTorusPeriodHomeomorph p.val (flatTorusAffine j v y) =
      affineBiholomorph j p v (flatTorusPeriodHomeomorph p.val y) := by
  obtain ⟨x, rfl⟩ := standardLattice.mkQ_surjective y
  rw [flatTorusAffine_mkQ, flatTorusPeriodHomeomorph_mkQ, flatTorusPeriodHomeomorph_mkQ,
    affineBiholomorph_flatProjection]


theorem Elliptic.flatTorusPermutation_pow_order (j : Kind) (v : PeriodLattice)
    (hv : j.matrix *ᵥ v = v) : flatTorusPermutation j v ^ j.order = 1 := by
  apply Equiv.ext
  intro y
  rw [Equiv.Perm.coe_pow]
  exact flatTorusAffine_iterate_order j v hv y


theorem ThreefoldOverlapMappingTorus.Cusp.logPoint_translate (r : ℝ) (hr : 0 < r) (k : ℤ) (t : ℝ)
    (h : Height r) :
    SpecialPeriods.CuspFamily.logBaseTranslate r k (logPoint r hr t h) =
      logPoint r hr (t - (k : ℝ)) h := by
  apply Subtype.ext
  change (t : ℂ) + (h : ℝ) * Complex.I - (k : ℂ) = ((t - (k : ℝ) : ℝ) : ℂ) + (h : ℝ) * Complex.I
  push_cast
  ring


def CuspHoneycombHexagon.CommonFibres.homeomorph {A X Y : Type*} (f : A → X) (g : A → Y)
    (hf : Function.Surjective f) [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace A] [T2Space X] [T2Space Y] (hfc : Continuous f) (hgc : Continuous g)
    (hg : Function.Surjective g) (hfg : ∀ a b, f a = f b ↔ g a = g b) : X ≃ₜ Y := by
  have hX : IsCompact (Set.univ : Set X) := by
    rw [← Set.range_eq_univ.mpr hf]
    exact isCompact_range hfc
  letI : CompactSpace X := ⟨hX⟩
  have hd : Continuous (descend f g hf) :=
    descend_continuous f g hf (hfc.isClosedMap.isQuotientMap hfc hf) hgc (fun a b => (hfg a b).mp)
  let e : X ≃ Y :=
    Equiv.ofBijective (descend f g hf)
      ⟨descend_injective f g hf (fun a b => (hfg a b).mpr),
        descend_surjective f g hf (fun a b => (hfg a b).mp) hg⟩
  exact Equiv.toHomeomorphOfContinuousClosed e hd hd.isClosedMap

@[simp]
theorem CuspHoneycombHexagon.CommonFibres.homeomorph_apply {A X Y : Type*} (f : A → X) (g : A → Y)
    (hf : Function.Surjective f) [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace A] [T2Space X] [T2Space Y] (hfc : Continuous f) (hgc : Continuous g)
    (hg : Function.Surjective g) (hfg : ∀ a b, f a = f b ↔ g a = g b) (a : A) :
    homeomorph f g hf hfc hgc hg hfg (f a) = g a :=
  descend_apply f g hf (fun a b => (hfg a b).mp) a


@[simp]
theorem ThreefoldOverlapMappingTorus.Cusp.puncturedFamilyHomeomorph_iteratedCover
    (D : SpecialPeriods.CuspFamily.Data) (p : CuspUniformization.LogCover D.radius) :
    puncturedFamilyHomeomorph D (D.iteratedCover p) =
      CuspUniformization.puncturedCuspCover D.correction D.radius p := by
  let := D.chartedSpace
  let :=
    CuspQuotient.chartedSpace D.correction D.radius D.radius_pos D.radius_lt_one D.holomorphic
      D.smallDrift
  exact D.puncturedFamilyBiholomorph_iteratedCover p


theorem ThreefoldOverlapMappingTorus.Cusp.puncturedFamilyHomeomorph_realCoordinates
    (D : SpecialPeriods.CuspFamily.Data) (s : SpecialPeriods.CuspFamily.LogBase D.radius)
    (x : RealPlane₄) :
    puncturedFamilyHomeomorph D (D.quotient (s, standardLattice.mkQ x)) =
      CuspUniformization.puncturedCuspCover D.correction D.radius
        ⟨((s : ℂ), D.periods.periodEquiv s x), s.property⟩ := by
  have he :
    D.iteratedCover ⟨((s : ℂ), D.periods.periodEquiv s x), s.property⟩ =
      D.quotient (s, standardLattice.mkQ x) := by
    change
      D.quotient
          (s, standardLattice.mkQ ((D.periods.periodEquiv s).symm (D.periods.periodEquiv s x))) =
        _
    rw [LinearEquiv.symm_apply_apply]
  rw [← he, puncturedFamilyHomeomorph_iteratedCover]


def ThreefoldOverlapMappingTorus.Cusp.boundaryInclusion (D : SpecialPeriods.CuspFamily.Data)
    (h : Height D.radius) :
    C(Boundary, CuspUniformization.PuncturedQuotient D.correction D.radius) :=
  (puncturedMappingTorusHomotopyEquiv D h).invFun

def ThreefoldOverlapMappingTorus.Cusp.boundaryCylinder (D : SpecialPeriods.CuspFamily.Data)
    (h : Height D.radius) :
    C(ℝ × RealTorus₄, CuspUniformization.PuncturedQuotient D.correction D.radius) :=
  (boundaryInclusion D h).comp ⟨MappingTorus.mk monodromy, MappingTorus.mk_continuous monodromy⟩

theorem ThreefoldOverlapMappingTorus.Cusp.boundaryCylinder_apply
    (D : SpecialPeriods.CuspFamily.Data) (h : Height D.radius) (t : ℝ) (x : RealTorus₄) :
    boundaryCylinder D h (t, x) =
      puncturedFamilyHomeomorph D (D.quotient (logPoint D.radius D.radius_pos t h, x)) := by
  change
    puncturedFamilyHomeomorph D
        ((familyProductHomeomorph D).symm (h, MappingTorus.mk monodromy (t, x))) =
      _
  rw [familyProductHomeomorph_symm_mk]

theorem ThreefoldOverlapMappingTorus.Cusp.boundaryCylinder_realCoordinates
    (D : SpecialPeriods.CuspFamily.Data) (h : Height D.radius) (t : ℝ) (x : RealPlane₄) :
    boundaryCylinder D h (t, standardLattice.mkQ x) =
      CuspUniformization.puncturedCuspCover D.correction D.radius
        ⟨((logPoint D.radius D.radius_pos t h : ℂ),
            D.periods.periodEquiv (logPoint D.radius D.radius_pos t h) x),
          (logPoint D.radius D.radius_pos t h).property⟩ := by
  rw [boundaryCylinder_apply, puncturedFamilyHomeomorph_realCoordinates]

theorem ThreefoldOverlapMappingTorus.Cusp.boundaryCylinder_base
    (D : SpecialPeriods.CuspFamily.Data) (h : Height D.radius) (t : ℝ) (x : RealTorus₄) :
    CuspQuotient.projection D.correction D.radius (boundaryCylinder D h (t, x)) =
      CuspUniformization.exponential ((t : ℂ) + (h : ℝ) * Complex.I) := by
  rw [boundaryCylinder_apply, puncturedFamilyHomeomorph_base, D.projection_quotient]
  rfl

def ThreefoldOverlapMappingTorus.Cusp.fibreToPunctured (D : SpecialPeriods.CuspFamily.Data)
    (h : Height D.radius) :
    C(RealTorus₄, CuspUniformization.PuncturedQuotient D.correction D.radius) :=
  (boundaryInclusion D h).comp (MappingTorus.HomologyCover.fibreInclusion monodromy)

theorem ThreefoldOverlapMappingTorus.Cusp.fibreToPunctured_realCoordinates
    (D : SpecialPeriods.CuspFamily.Data) (h : Height D.radius) (x : RealPlane₄) :
    fibreToPunctured D h (standardLattice.mkQ x) =
      CuspUniformization.puncturedCuspCover D.correction D.radius
        ⟨((logPoint D.radius D.radius_pos 0 h : ℂ),
            D.periods.periodEquiv (logPoint D.radius D.radius_pos 0 h) x),
          (logPoint D.radius D.radius_pos 0 h).property⟩ :=
  boundaryCylinder_realCoordinates D h 0 x

abbrev ThreefoldHomologyFinitenessCusp.FullSpace (D : SpecialPeriods.CuspFamily.Data) :=
  CuspQuotient.QuotientSpace D.correction D.radius

def ThreefoldHomologyFinitenessCusp.parameterNorm (D : SpecialPeriods.CuspFamily.Data) :
    C(FullSpace D, ℝ) :=
  ⟨fun x => ‖CuspQuotient.projection D.correction D.radius x‖,
    (CuspQuotient.projection_continuous D.correction D.radius).norm⟩

private theorem ThreefoldHomologyFinitenessCusp.exponential_norm_mo1973_10230 (s : ℂ) :
    ‖CuspUniformization.exponential s‖ = Real.exp (-2 * Real.pi * s.im) :=
  (Real.exp_log (norm_pos_iff.mpr (CuspUniformization.exponential_ne_zero s))).symm.trans
    (congrArg Real.exp (CuspUniformization.log_norm_exponential s))

theorem ThreefoldHomologyFinitenessCusp.parameterNorm_product_symm
    (D : SpecialPeriods.CuspFamily.Data)
    (p :
      ThreefoldOverlapMappingTorus.Cusp.Height D.radius ×
        ThreefoldOverlapMappingTorus.Cusp.Boundary) :
    parameterNorm D ((ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D).symm p) =
      Real.exp (-2 * Real.pi * (p.1 : ℝ)) := by
  rcases p with ⟨h, y⟩
  obtain ⟨⟨t, x⟩, rfl⟩ := MappingTorus.mk_surjective ThreefoldOverlapMappingTorus.Cusp.monodromy y
  change
    ‖CuspQuotient.projection D.correction D.radius
          (ThreefoldOverlapMappingTorus.Cusp.puncturedFamilyHomeomorph D
            ((ThreefoldOverlapMappingTorus.Cusp.familyProductHomeomorph D).symm
              (h, MappingTorus.mk ThreefoldOverlapMappingTorus.Cusp.monodromy (t, x))))‖ =
      _
  rw [ThreefoldOverlapMappingTorus.Cusp.familyProductHomeomorph_symm_mk,
    ThreefoldOverlapMappingTorus.Cusp.puncturedFamilyHomeomorph_base, D.projection_quotient]
  change
    ‖CuspUniformization.exponential
          (ThreefoldOverlapMappingTorus.Cusp.logPoint D.radius D.radius_pos t h)‖ =
      _
  rw [exponential_norm_mo1973_10230, ThreefoldOverlapMappingTorus.Cusp.logPoint_im]

theorem ThreefoldHomologyFinitenessCusp.parameterNorm_punctured
    (D : SpecialPeriods.CuspFamily.Data)
    (x : CuspUniformization.PuncturedQuotient D.correction D.radius) :
    parameterNorm D x =
      Real.exp
        (-2 * Real.pi *
          ((ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D x).1 : ℝ)) := by
  have h :=
    parameterNorm_product_symm D
      (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D x)
  rwa [Homeomorph.symm_apply_apply] at h

def ThreefoldHomologyFinitenessCusp.heightCutoff (r H : ℝ) :
    C(unitInterval × ThreefoldOverlapMappingTorus.Cusp.Height r,
      ThreefoldOverlapMappingTorus.Cusp.Height r)
    where
  toFun
    p :=
    ⟨(p.2 : ℝ) + (p.1 : ℝ) * (Max.max (p.2 : ℝ) H - (p.2 : ℝ)),
      lt_of_lt_of_le p.2.property
        (le_add_of_nonneg_right (mul_nonneg p.1.property.1 (sub_nonneg.mpr (le_max_left _ _))))⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_snd).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (((continuous_subtype_val.comp continuous_snd).max continuous_const).sub
              (continuous_subtype_val.comp continuous_snd)))).subtype_mk
      _

@[simp]
theorem ThreefoldHomologyFinitenessCusp.heightCutoff_zero (r H : ℝ)
    (h : ThreefoldOverlapMappingTorus.Cusp.Height r) : heightCutoff r H (0, h) = h := by
  apply Subtype.ext
  change (h : ℝ) + 0 * (Max.max (h : ℝ) H - (h : ℝ)) = (h : ℝ)
  simp

theorem ThreefoldHomologyFinitenessCusp.heightCutoff_one (r H : ℝ)
    (h : ThreefoldOverlapMappingTorus.Cusp.Height r) :
    (heightCutoff r H (1, h) : ℝ) = Max.max (h : ℝ) H := by
  change (h : ℝ) + 1 * (Max.max (h : ℝ) H - (h : ℝ)) = _
  ring

theorem ThreefoldHomologyFinitenessCusp.heightCutoff_ge (r H : ℝ) (t : unitInterval)
    (h : ThreefoldOverlapMappingTorus.Cusp.Height r) : (h : ℝ) ≤ (heightCutoff r H (t, h) : ℝ) :=
  le_add_of_nonneg_right (mul_nonneg t.property.1 (sub_nonneg.mpr (le_max_left _ _)))

theorem ThreefoldHomologyFinitenessCusp.heightCutoff_fixed (r H : ℝ) (t : unitInterval)
    (h : ThreefoldOverlapMappingTorus.Cusp.Height r) (hh : H ≤ (h : ℝ)) :
    heightCutoff r H (t, h) = h := by
  apply Subtype.ext
  change (h : ℝ) + (t : ℝ) * (Max.max (h : ℝ) H - (h : ℝ)) = (h : ℝ)
  rw [max_eq_left hh, sub_self, MulZeroClass.mul_zero, add_zero]

def ThreefoldHomologyFinitenessCusp.puncturedHeightCutoff (D : SpecialPeriods.CuspFamily.Data)
    (H : ℝ) :
    C(unitInterval × CuspUniformization.PuncturedQuotient D.correction D.radius,
      CuspUniformization.PuncturedQuotient D.correction D.radius)
    where
  toFun
    p :=
    (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D).symm
      (heightCutoff D.radius H
          (p.1, (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D p.2).1),
        (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D p.2).2)
  continuous_toFun :=
    (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D).symm.continuous.comp
      (((heightCutoff D.radius H).continuous.comp
            (continuous_fst.prodMk
              (continuous_fst.comp
                ((ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D).continuous.comp
                  continuous_snd)))).prodMk
        (continuous_snd.comp
          ((ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D).continuous.comp
            continuous_snd)))

theorem ThreefoldHomologyFinitenessCusp.puncturedHeightCutoff_product
    (D : SpecialPeriods.CuspFamily.Data) (H : ℝ) (t : unitInterval)
    (x : CuspUniformization.PuncturedQuotient D.correction D.radius) :
    ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D
        (puncturedHeightCutoff D H (t, x)) =
      (heightCutoff D.radius H
          (t, (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D x).1),
        (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D x).2) :=
  (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D).apply_symm_apply _

@[simp]
theorem ThreefoldHomologyFinitenessCusp.puncturedHeightCutoff_zero
    (D : SpecialPeriods.CuspFamily.Data) (H : ℝ)
    (x : CuspUniformization.PuncturedQuotient D.correction D.radius) :
    puncturedHeightCutoff D H (0, x) = x := by
  apply (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D).injective
  rw [puncturedHeightCutoff_product, heightCutoff_zero]

theorem ThreefoldHomologyFinitenessCusp.puncturedHeightCutoff_parameterNorm
    (D : SpecialPeriods.CuspFamily.Data) (H : ℝ) (t : unitInterval)
    (x : CuspUniformization.PuncturedQuotient D.correction D.radius) :
    parameterNorm D (puncturedHeightCutoff D H (t, x)) =
      Real.exp
        (-2 * Real.pi *
          (heightCutoff D.radius H
              (t, (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D x).1) :
            ℝ)) := by exact parameterNorm_product_symm D _

theorem ThreefoldHomologyFinitenessCusp.puncturedHeightCutoff_norm_nonincrease
    (D : SpecialPeriods.CuspFamily.Data) (H : ℝ) (t : unitInterval)
    (x : CuspUniformization.PuncturedQuotient D.correction D.radius) :
    parameterNorm D (puncturedHeightCutoff D H (t, x)) ≤ parameterNorm D x := by
  rw [puncturedHeightCutoff_parameterNorm, parameterNorm_punctured]
  apply Real.exp_le_exp.mpr
  have hh :=
    heightCutoff_ge D.radius H t
      (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D x).1
  nlinarith [Real.pi_pos]

def ThreefoldHomologyFinitenessCusp.cutoffRadius (H : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * H)

theorem ThreefoldHomologyFinitenessCusp.cutoffRadius_pos (H : ℝ) : 0 < cutoffRadius H :=
  Real.exp_pos _

theorem ThreefoldHomologyFinitenessCusp.puncturedHeightCutoff_one_norm_le
    (D : SpecialPeriods.CuspFamily.Data) (H : ℝ)
    (x : CuspUniformization.PuncturedQuotient D.correction D.radius) :
    parameterNorm D (puncturedHeightCutoff D H (1, x)) ≤ cutoffRadius H := by
  rw [puncturedHeightCutoff_parameterNorm, heightCutoff_one]
  apply Real.exp_le_exp.mpr
  have hh :=
    le_max_right ((ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D x).1 : ℝ) H
  nlinarith [Real.pi_pos]

theorem ThreefoldHomologyFinitenessCusp.puncturedHeightCutoff_fixed
    (D : SpecialPeriods.CuspFamily.Data) (H : ℝ) (t : unitInterval)
    (x : CuspUniformization.PuncturedQuotient D.correction D.radius)
    (hx : parameterNorm D x < cutoffRadius H) : puncturedHeightCutoff D H (t, x) = x := by
  have hh : H ≤ ((ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D x).1 : ℝ) := by
    rw [parameterNorm_punctured] at hx
    have he := Real.exp_lt_exp.mp hx
    nlinarith [Real.pi_pos]
  apply (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph D).injective
  rw [puncturedHeightCutoff_product, heightCutoff_fixed D.radius H t _ hh]

theorem ThreefoldHomologyFinitenessCusp.cutoffRadius_threshold_lt {δ : ℝ} (hδ : 0 < δ) :
    cutoffRadius (ThreefoldOverlapMappingTorus.Cusp.heightThreshold δ + 1) < δ := by
  apply (Real.log_lt_log_iff (cutoffRadius_pos _) hδ).mp
  change
    Real.log
        (Real.exp (-2 * Real.pi * (ThreefoldOverlapMappingTorus.Cusp.heightThreshold δ + 1))) <
      Real.log δ
  rw [Real.log_exp]
  have ht : 2 * Real.pi * ThreefoldOverlapMappingTorus.Cusp.heightThreshold δ = -Real.log δ := by
    unfold ThreefoldOverlapMappingTorus.Cusp.heightThreshold
    exact mul_div_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) Real.pi_pos))
  nlinarith [Real.pi_pos]

theorem ToricSpace.factors_continuous (s : ToricFan.Triangle) : Continuous (factors s) := by
  apply continuous_pi
  intro i
  change Continuous (fun u : ActingTorus => ∏ j, (u j : ℂ) ^ s.dual i j)
  exact
    continuous_finsetProd _
      (fun j _ =>
        (Units.continuous_val.comp (continuous_apply j)).zpow₀ _ (fun u => Or.inl (u j).ne_zero))

theorem ToricSpace.torusAction_joint_continuous :
    Continuous (fun p : ActingTorus × Space => torusAction p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u, x⟩
  obtain ⟨s, z, rfl⟩ := inclusion_jointly_surjective x
  have hlocal :
    Continuous
      (fun p : ActingTorus × ToricCharts.CoordinateSpace 3 =>
        ToricSpace.inclusion s (scale s p.1 p.2)) :=
    (inclusion_openEmbedding s).continuous.comp
      (((factors_continuous s).comp continuous_fst).mul continuous_snd)
  apply
    (((Topology.IsOpenEmbedding.id (X := ActingTorus)).prodMap
            (inclusion_openEmbedding s)).continuousAt_iff
        (g := fun p : ActingTorus × Space => torusAction p.1 p.2) (x := (u, z))).mp
  change
    ContinuousAt
      (fun p : ActingTorus × ToricCharts.CoordinateSpace 3 =>
        torusAction p.1 (ToricSpace.inclusion s p.2))
      (u, z)
  simpa only [torusAction_inclusion] using hlocal.continuousAt (x := (u, z))

theorem ToricSpace.fibreMultiplier_continuous : Continuous fibreMultiplier := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_const

def CuspRetraction.realToComplex : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℂ)
    where
  toFun v i := (v i : ℂ)
  map_add' v w := by ext i; simp
  map_smul' a v := by ext i; simp [Complex.real_smul]

@[simp]
theorem CuspRetraction.realToComplex_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    realToComplex v i = (v i : ℂ) :=
  rfl

theorem CuspRetraction.realToComplex_continuous : Continuous realToComplex := by
  apply continuous_pi
  intro i
  exact Complex.continuous_ofReal.comp (continuous_apply i)

@[simp]
theorem CuspRetraction.norm_realToComplex (v : Fin 2 → ℝ) : ‖realToComplex v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [realToComplex_apply, Complex.norm_real] using norm_le_pi_norm v i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [realToComplex_apply, Complex.norm_real] using norm_le_pi_norm (realToComplex v) i

def CuspRetraction.expFibreUnits (a : Fin 2 → ℂ) : Fin 2 → ℂˣ := fun i =>
  Units.mk0 (CuspUniformization.exponential (a i)) (CuspUniformization.exponential_ne_zero _)

@[simp]
theorem CuspRetraction.expFibreUnits_coe (a : Fin 2 → ℂ) (i : Fin 2) :
    (expFibreUnits a i : ℂ) = CuspUniformization.exponential (a i) :=
  rfl

@[simp]
theorem CuspRetraction.expFibreUnits_zero : expFibreUnits 0 = 1 := by
  ext i
  simp [expFibreUnits]

theorem CuspRetraction.expFibreUnits_add (a b : Fin 2 → ℂ) :
    expFibreUnits (a + b) = expFibreUnits a * expFibreUnits b := by
  ext i
  simp [expFibreUnits, CuspUniformization.exponential_add]

theorem CuspRetraction.expFibreUnits_continuous : Continuous expFibreUnits := by
  apply continuous_pi
  intro i
  apply Units.continuous_iff.mpr
  have h : Continuous (fun a : Fin 2 → ℂ => CuspUniformization.exponential (a i)) :=
    CuspUniformization.exponential_holomorphic.continuous.comp (continuous_apply i)
  exact ⟨h, h.inv₀ (fun a => CuspUniformization.exponential_ne_zero (a i))⟩

def CuspRetraction.expFibreAction (a : Fin 2 → ℂ) (x : ToricSpace.Space) : ToricSpace.Space :=
  ToricSpace.torusAction (ToricSpace.fibreMultiplier (expFibreUnits a)) x

@[simp]
theorem CuspRetraction.expFibreAction_zero (x : ToricSpace.Space) : expFibreAction 0 x = x := by
  simp [expFibreAction]

theorem CuspRetraction.expFibreAction_add (a b : Fin 2 → ℂ) (x : ToricSpace.Space) :
    expFibreAction a (expFibreAction b x) = expFibreAction (a + b) x := by
  simp only [expFibreAction, ToricSpace.torusAction_mul, expFibreUnits_add,
    ToricSpace.fibreMultiplier_mul]

@[simp]
theorem CuspRetraction.time_expFibreAction (a : Fin 2 → ℂ) (x : ToricSpace.Space) :
    ToricSpace.time (expFibreAction a x) = ToricSpace.time x :=
  ToricSpace.time_fibreMultiplier _ _

theorem CuspRetraction.expFibreAction_continuous :
    Continuous (fun p : (Fin 2 → ℂ) × ToricSpace.Space => expFibreAction p.1 p.2) := by
  have h :
    Continuous
      (fun p : (Fin 2 → ℂ) × ToricSpace.Space =>
        (ToricSpace.fibreMultiplier (expFibreUnits p.1), p.2)) :=
    ((ToricSpace.fibreMultiplier_continuous.comp expFibreUnits_continuous).comp
          continuous_fst).prodMk
      continuous_snd
  change
    Continuous
      ((fun p : ToricSpace.ActingTorus × ToricSpace.Space => ToricSpace.torusAction p.1 p.2) ∘
        (fun p : (Fin 2 → ℂ) × ToricSpace.Space =>
          (ToricSpace.fibreMultiplier (expFibreUnits p.1), p.2)))
  exact Continuous.comp ToricSpace.torusAction_joint_continuous h

theorem CuspRetraction.expFibreAction_translate (a : Fin 2 → ℂ) (v : Fin 2 → ℤ)
    (x : ToricSpace.Space) :
    expFibreAction a (ToricSpace.translate v x) = ToricSpace.translate v (expFibreAction a x) :=
  ToricSpace.fibreMultiplier_translate _ _ _

theorem CuspRetraction.torusCoordinates_expFibreAction (a : Fin 2 → ℂ) {x : ToricSpace.Space}
    (hx : x ∈ ToricSpace.openTorus) (i : Fin 2) :
    ToricSpace.torusCoordinates (expFibreAction a x) i.castSucc =
      CuspUniformization.exponential (a i) * ToricSpace.torusCoordinates x i.castSucc := by
  rw [expFibreAction, ToricSpace.torusCoordinates_action _ hx]
  fin_cases i <;> rfl

theorem CuspRetraction.position_expFibreAction (a : Fin 2 → ℂ) {x : ToricSpace.Space}
    (hx : x ∈ ToricSpace.openTorus) :
    ToricSpace.position (expFibreAction a x) =
      ToricSpace.position x +
        (Real.log ‖ToricSpace.time x‖)⁻¹ • (fun i => -2 * Real.pi * (a i).im) := by
  ext i
  simp only [ToricSpace.position, time_expFibreAction, ToricSpace.logCoordinates,
    ToricSpace.logNorm, torusCoordinates_expFibreAction a hx, norm_mul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Real.log_mul (norm_ne_zero_iff.mpr (CuspUniformization.exponential_ne_zero _))
      (norm_ne_zero_iff.mpr (ToricSpace.torusCoordinates_nonzero hx _)),
    CuspUniformization.log_norm_exponential]
  ring

theorem CuspRetraction.twistedTranslate_eq_expFibreAction (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin 2 → ℤ) (x : ToricSpace.Space) :
    ToricSpace.twistedTranslate C v x =
      expFibreAction (C (ToricSpace.time x) *ᵥ (fun i => (v i : ℂ)))
        (ToricSpace.translate (ToricSpace.cuspVector v) x) := by
  unfold ToricSpace.twistedTranslate ToricSpace.variableMultiplier
  rw [ToricSpace.time_translate]
  rfl

@[simp]
theorem CuspRetraction.position_of_time_zero {x : ToricSpace.Space} (hx : ToricSpace.time x = 0) :
    ToricSpace.position x = 0 := by
  ext i
  simp [ToricSpace.position, hx]

def ToricSpace.displacementMatrix (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0] + (Real.log ‖t‖)⁻¹ • driftMatrix C t

theorem ToricSpace.displacementMatrix_mulVec (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ)
    (y : Fin 2 → ℝ) : displacementMatrix C t *ᵥ y = displacement C t y := by
  rw [displacementMatrix, Matrix.add_mulVec, Matrix.smul_mulVec]
  change
    !![(0 : ℝ), 1; -1, 0] *ᵥ y + (Real.log ‖t‖)⁻¹ • (driftMatrix C t *ᵥ y) =
      realCuspVector y + (Real.log ‖t‖)⁻¹ • (driftMatrix C t *ᵥ y)
  congr 1
  ext i
  fin_cases i <;> simp [realCuspVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def ToricSpace.inverseDisplacement (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  (displacementMatrix C t)⁻¹.mulVecLin

@[simp]
theorem ToricSpace.inverseDisplacement_add (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ)
    (y z : Fin 2 → ℝ) :
    inverseDisplacement C t (y + z) = inverseDisplacement C t y + inverseDisplacement C t z :=
  map_add _ _ _

theorem ToricSpace.displacementMatrix_isUnit (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {t : ℂ}
    (ht : Real.log ‖t‖ < 0) (hR : entryNorm (driftMatrix C t) ≤ -Real.log ‖t‖ / 4) :
    IsUnit (displacementMatrix C t) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  obtain ⟨z, hz⟩ := (displacement_bijective C ht hR).surjective y
  exact ⟨z, (displacementMatrix_mulVec C t z).trans hz⟩

theorem ToricSpace.displacementMatrix_det_ne_zero (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {t : ℂ}
    (ht : Real.log ‖t‖ < 0) (hR : entryNorm (driftMatrix C t) ≤ -Real.log ‖t‖ / 4) :
    (displacementMatrix C t).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (displacementMatrix_isUnit C ht hR))

theorem ToricSpace.inverseDisplacement_displacement (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {t : ℂ}
    (ht : Real.log ‖t‖ < 0) (hR : entryNorm (driftMatrix C t) ≤ -Real.log ‖t‖ / 4)
    (y : Fin 2 → ℝ) : inverseDisplacement C t (displacement C t y) = y := by
  change (displacementMatrix C t)⁻¹ *ᵥ displacement C t y = y
  rw [← displacementMatrix_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (displacementMatrix_det_ne_zero C ht hR)),
    Matrix.one_mulVec]

theorem ToricSpace.displacement_inverseDisplacement (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {t : ℂ}
    (ht : Real.log ‖t‖ < 0) (hR : entryNorm (driftMatrix C t) ≤ -Real.log ‖t‖ / 4)
    (y : Fin 2 → ℝ) : displacement C t (inverseDisplacement C t y) = y := by
  rw [← displacementMatrix_mulVec]
  change displacementMatrix C t *ᵥ ((displacementMatrix C t)⁻¹ *ᵥ y) = y
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (displacementMatrix_det_ne_zero C ht hR)),
    Matrix.one_mulVec]

theorem ToricSpace.inverseDisplacement_norm_le (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {t : ℂ}
    (ht : Real.log ‖t‖ < 0) (hR : entryNorm (driftMatrix C t) ≤ -Real.log ‖t‖ / 4)
    (y : Fin 2 → ℝ) : ‖inverseDisplacement C t y‖ ≤ 2 * ‖y‖ := by
  have h := displacement_lower_bound C ht hR (inverseDisplacement C t y)
  rwa [displacement_inverseDisplacement C ht hR y] at h

theorem ToricSpace.displacementMatrix_continuousAt (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {t : ℂ}
    (hC : ∀ i j, ContinuousAt (fun s => C s i j) t) (ht0 : t ≠ 0) (htlog : Real.log ‖t‖ ≠ 0) :
    ContinuousAt (displacementMatrix C) t := by
  have hlog : ContinuousAt (fun s : ℂ => (Real.log ‖s‖)⁻¹) t :=
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr ht0)).comp continuous_norm.continuousAt).inv₀
      htlog
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  change
    ContinuousAt
      (fun s : ℂ => !![(0 : ℝ), 1; -1, 0] i j + (Real.log ‖s‖)⁻¹ * (-2 * Real.pi * (C s i j).im))
      t
  exact
    continuousAt_const.add
      (hlog.mul (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp (hC i j))))

theorem ToricSpace.inverseDisplacement_continuousAt_of_det_ne_zero
    (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {t : ℂ} (hC : ∀ i j, ContinuousAt (fun s => C s i j) t)
    (ht0 : t ≠ 0) (htlog : Real.log ‖t‖ ≠ 0) (hdet : (displacementMatrix C t).det ≠ 0)
    (y : Fin 2 → ℝ) :
    ContinuousAt (fun p : ℂ × (Fin 2 → ℝ) => inverseDisplacement C p.1 p.2) (t, y) := by
  have hi : ContinuousAt (fun s : ℂ => (displacementMatrix C s)⁻¹) t :=
    (continuousAt_matrix_inv (displacementMatrix C t)
          (by simpa only [Ring.inverse_eq_inv'] using ContinuousInv₀.continuousAt_inv₀ hdet)).comp
      (displacementMatrix_continuousAt C hC ht0 htlog)
  have hm : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hp : ContinuousAt (fun p : ℂ × (Fin 2 → ℝ) => (displacementMatrix C p.1)⁻¹) (t, y) :=
    ContinuousAt.comp (f := fun p : ℂ × (Fin 2 → ℝ) => p.1) (g := fun s : ℂ =>
      (displacementMatrix C s)⁻¹) hi continuous_fst.continuousAt
  exact hm.continuousAt.comp (hp.prodMk continuous_snd.continuousAt)

theorem ToricSpace.inverseDisplacement_continuousAt (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {t : ℂ}
    (hC : ∀ i j, ContinuousAt (fun s => C s i j) t) (ht : Real.log ‖t‖ < 0)
    (hR : entryNorm (driftMatrix C t) ≤ -Real.log ‖t‖ / 4) (y : Fin 2 → ℝ) :
    ContinuousAt (fun p : ℂ × (Fin 2 → ℝ) => inverseDisplacement C p.1 p.2) (t, y) := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  exact
    inverseDisplacement_continuousAt_of_det_ne_zero C hC ht0 ht.ne
      (displacementMatrix_det_ne_zero C ht hR) y

def CuspRetraction.frozen (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (_t : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  C 0

def CuspRetraction.correction (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (x : ToricSpace.Space) :
    Fin 2 → ℂ :=
  (D (ToricSpace.time x) - C (ToricSpace.time x)) *ᵥ
    realToComplex (ToricSpace.inverseDisplacement C (ToricSpace.time x) (ToricSpace.position x))

def CuspRetraction.changeTwist (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (x : ToricSpace.Space) :
    ToricSpace.Space :=
  expFibreAction (correction C D x) x

@[simp]
theorem CuspRetraction.time_changeTwist (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (x : ToricSpace.Space) : ToricSpace.time (changeTwist C D x) = ToricSpace.time x :=
  time_expFibreAction _ _

@[simp]
theorem CuspRetraction.correction_of_time_zero (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {x : ToricSpace.Space} (hx : ToricSpace.time x = 0) : correction C D x = 0 := by
  rw [correction, position_of_time_zero hx, map_zero, map_zero, Matrix.mulVec_zero]

@[simp]
theorem CuspRetraction.changeTwist_of_time_zero (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {x : ToricSpace.Space} (hx : ToricSpace.time x = 0) : changeTwist C D x = x := by
  rw [changeTwist, correction_of_time_zero C D hx, expFibreAction_zero]

def CuspRetraction.tubeChangeTwist (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (x : ToricSpace.Tube (CuspQuotient.disc ε)) : ToricSpace.Tube (CuspQuotient.disc ε) :=
  ⟨changeTwist C D x,
    by
    change ToricSpace.time (changeTwist C D x) ∈ CuspQuotient.disc ε
    rw [time_changeTwist]
    exact x.2⟩

abbrev CuspRetraction.ClosedTube (η : ℝ) :=
  { x : ToricSpace.Space // ‖ToricSpace.time x‖ ≤ η }

def CuspRetraction.closedTubeChangeTwist (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (η : ℝ)
    (x : ClosedTube η) : ClosedTube η :=
  ⟨changeTwist C D x, by
    rw [time_changeTwist]
    exact x.2⟩

theorem ToricSpace.position_continuousAt {x : Space} (hx : time x ≠ 0)
    (hlog : Real.log ‖time x‖ ≠ 0) : ContinuousAt position x := by
  have hxT : x ∈ openTorus := (mem_openTorus_iff x).mpr hx
  have hc : ContinuousAt torusCoordinates x :=
    torusCoordinates_holomorphic.continuousOn.continuousAt (openTorus_isOpen.mem_nhds hxT)
  have ht : ContinuousAt (fun y : Space => Real.log ‖time y‖) x :=
    ContinuousAt.comp (f := fun y : Space => ‖time y‖) (g := Real.log)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hx))
      time_holomorphic.continuous.continuousAt.norm
  apply continuousAt_pi.mpr
  intro i
  have hi : ContinuousAt (fun y : Space => torusCoordinates y i.castSucc) x :=
    (continuous_apply i.castSucc).continuousAt.comp hc
  have hli : ContinuousAt (fun y : Space => Real.log ‖torusCoordinates y i.castSucc‖) x :=
    ContinuousAt.comp (f := fun y : Space => ‖torusCoordinates y i.castSucc‖) (g := Real.log)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr (torusCoordinates_nonzero hxT i.castSucc)))
      hi.norm
  exact hli.div ht hlog

theorem ToricSpace.position_norm_le_on_chartNeighbourhood {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {s : ToricFan.Triangle} {n : ℕ} {x : Space} (hx : x ∈ chartNeighbourhood s n ε) :
    ‖position x‖ ≤ Max.max 0 (positionBound s ((n : ℝ) + 2) ε) := by
  by_cases ht : time x = 0
  · have hp : position x = 0 := by
      ext i
      simp [position, ht]
    rw [hp, norm_zero]
    exact le_max_left _ _
  · obtain ⟨z, hz, rfl⟩ := hx
    have hzT : z ∈ ToricCharts.torus := by
      rw [← inclusion_preimage_openTorus s]
      exact (mem_openTorus_iff _).mpr ht
    have hS : (1 : ℝ) ≤ (n : ℝ) + 2 := by
      have hn := Nat.cast_nonneg (α := ℝ) n
      linarith
    exact
      (position_norm_bound s hzT hS hε hε1 hz.2 (fun j => (hz.1 j).le)).trans (le_max_right _ _)

theorem ToricSpace.position_locally_bounded {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {x : Space}
    (ht : ‖time x‖ < ε) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 x, ‖time y‖ < ε ∧ ‖position y‖ ≤ B := by
  obtain ⟨s, n, hx⟩ := chartNeighbourhood_cover ht
  refine ⟨Max.max 0 (positionBound s ((n : ℝ) + 2) ε), le_max_left _ _, ?_⟩
  filter_upwards [(chartNeighbourhood_open s n ε).mem_nhds hx] with y hy
  exact ⟨chartNeighbourhood_time hy, position_norm_le_on_chartNeighbourhood hε hε1 hy⟩

def CuspRetraction.complexEntryNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖fun i : Fin 2 => fun j : Fin 2 => A i j‖

theorem CuspRetraction.complexEntryNorm_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ complexEntryNorm A :=
  norm_nonneg _

theorem CuspRetraction.norm_complex_mulVec_le (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    ‖A *ᵥ v‖ ≤ 2 * complexEntryNorm A * ‖v‖ := by
  apply
    (pi_norm_le_iff_of_nonneg
        (by
          have := complexEntryNorm_nonneg A
          positivity)).mpr
  intro i
  calc
    ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j * v j‖ := by
      change ‖∑ j, A i j * v j‖ ≤ _
      exact norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, complexEntryNorm A * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact
        mul_le_mul
          ((norm_le_pi_norm (A i) j).trans
            (norm_le_pi_norm (fun k : Fin 2 => fun l : Fin 2 => A k l) i))
          (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    _ = 2 * complexEntryNorm A * ‖v‖ := by simp; ring

theorem CuspRetraction.correction_norm_le (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {x : ToricSpace.Space} (ht : Real.log ‖ToricSpace.time x‖ < 0)
    (hR :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (ToricSpace.time x)) ≤
        -Real.log ‖ToricSpace.time x‖ / 4) :
    ‖correction C D x‖ ≤
      4 * complexEntryNorm (D (ToricSpace.time x) - C (ToricSpace.time x)) *
        ‖ToricSpace.position x‖ := by
  have hA := complexEntryNorm_nonneg (D (ToricSpace.time x) - C (ToricSpace.time x))
  calc
    ‖correction C D x‖ ≤
        2 * complexEntryNorm (D (ToricSpace.time x) - C (ToricSpace.time x)) *
          ‖ToricSpace.inverseDisplacement C (ToricSpace.time x) (ToricSpace.position x)‖ := by
      simpa only [correction, norm_realToComplex] using
        norm_complex_mulVec_le (D (ToricSpace.time x) - C (ToricSpace.time x))
          (realToComplex
            (ToricSpace.inverseDisplacement C (ToricSpace.time x) (ToricSpace.position x)))
    _ ≤
        2 * complexEntryNorm (D (ToricSpace.time x) - C (ToricSpace.time x)) *
          (2 * ‖ToricSpace.position x‖) := by
      exact
        mul_le_mul_of_nonneg_left (ToricSpace.inverseDisplacement_norm_le C ht hR _)
          (by positivity)
    _ =
        4 * complexEntryNorm (D (ToricSpace.time x) - C (ToricSpace.time x)) *
          ‖ToricSpace.position x‖ := by ring

theorem CuspRetraction.correction_continuousAt_central (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContinuousAt (fun t => C t i j) 0)
    (hD : ∀ i j, ContinuousAt (fun t => D t i j) 0) (hzero : C 0 = D 0)
    (hR : ToricSpace.SmallDrift C ε) {x : ToricSpace.Space} (hx : ToricSpace.time x = 0) :
    ContinuousAt (correction C D) x := by
  obtain ⟨B, hB, hbound⟩ :=
    ToricSpace.position_locally_bounded hε hε1 (x := x) (by simpa only [hx, norm_zero] using hε)
  have htime : Filter.Tendsto ToricSpace.time (𝓝 x) (𝓝 0) := by
    simpa only [hx] using (ToricSpace.time_holomorphic.continuous.continuousAt (x := x)).tendsto
  have hdelta :
    ContinuousAt (fun t : ℂ => fun i : Fin 2 => fun j : Fin 2 => D t i j - C t i j) 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (hD i j).sub (hC i j)
  have hnorm :
    Filter.Tendsto
      (fun y : ToricSpace.Space =>
        complexEntryNorm (D (ToricSpace.time y) - C (ToricSpace.time y)))
      (𝓝 x) (𝓝 0) := by
    have hz : (fun i : Fin 2 => fun j : Fin 2 => D 0 i j - C 0 i j) = 0 := by
      ext i j
      simp only [hzero, sub_self, Pi.zero_apply]
    have h := hdelta.norm.tendsto.comp htime
    rw [hz, norm_zero] at h
    exact h
  have hlim :
    Filter.Tendsto
      (fun y : ToricSpace.Space =>
        4 * complexEntryNorm (D (ToricSpace.time y) - C (ToricSpace.time y)) * B)
      (𝓝 x) (𝓝 0) := by
    simpa only [MulZeroClass.mul_zero, MulZeroClass.zero_mul] using
      (tendsto_const_nhds.mul hnorm).mul (tendsto_const_nhds (x := B))
  have hb :
    ∀ᶠ y in 𝓝 x,
      ‖correction C D y‖ ≤
        4 * complexEntryNorm (D (ToricSpace.time y) - C (ToricSpace.time y)) * B := by
    filter_upwards [hbound] with y hy
    by_cases hy0 : ToricSpace.time y = 0
    · rw [correction_of_time_zero C D hy0, norm_zero]
      have := complexEntryNorm_nonneg (D (ToricSpace.time y) - C (ToricSpace.time y))
      positivity
    · have hn : 0 < ‖ToricSpace.time y‖ := norm_pos_iff.mpr hy0
      exact
        (correction_norm_le C D (Real.log_neg hn (hy.1.trans hε1)) (hR _ hn hy.1)).trans
          (mul_le_mul_of_nonneg_left hy.2
            (by
              have := complexEntryNorm_nonneg (D (ToricSpace.time y) - C (ToricSpace.time y))
              positivity))
  change Filter.Tendsto (correction C D) (𝓝 x) (𝓝 (correction C D x))
  rw [correction_of_time_zero C D hx]
  exact squeeze_zero_norm' hb hlim

theorem CuspRetraction.correction_continuousAt_of_time_ne_zero
    (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε : ℝ} (hε1 : ε < 1)
    (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε))
    (hR : ToricSpace.SmallDrift C ε) {x : ToricSpace.Space} (hx0 : ToricSpace.time x ≠ 0)
    (hxε : ‖ToricSpace.time x‖ < ε) : ContinuousAt (correction C D) x := by
  have hmem : ToricSpace.time x ∈ Metric.ball (0 : ℂ) ε := by
    simpa only [Metric.mem_ball, dist_zero_right] using hxε
  have hC' (i j) : ContinuousAt (fun t => C t i j) (ToricSpace.time x) :=
    (hC i j).continuousAt (Metric.isOpen_ball.mem_nhds hmem)
  have hD' (i j) : ContinuousAt (fun t => D t i j) (ToricSpace.time x) :=
    (hD i j).continuousAt (Metric.isOpen_ball.mem_nhds hmem)
  have hn : 0 < ‖ToricSpace.time x‖ := norm_pos_iff.mpr hx0
  have ht : Real.log ‖ToricSpace.time x‖ < 0 := Real.log_neg hn (hxε.trans hε1)
  have htime : ContinuousAt ToricSpace.time x :=
    ToricSpace.time_holomorphic.continuous.continuousAt
  have hi :
    ContinuousAt
      (fun y : ToricSpace.Space =>
        ToricSpace.inverseDisplacement C (ToricSpace.time y) (ToricSpace.position y))
      x := by
    exact
      ContinuousAt.comp (f := fun y : ToricSpace.Space =>
        (ToricSpace.time y, ToricSpace.position y)) (g := fun p : ℂ × (Fin 2 → ℝ) =>
        ToricSpace.inverseDisplacement C p.1 p.2)
        (ToricSpace.inverseDisplacement_continuousAt C hC' ht (hR _ hn hxε)
          (ToricSpace.position x))
        (htime.prodMk (ToricSpace.position_continuousAt hx0 ht.ne))
  have hv :
    ContinuousAt
      (fun y : ToricSpace.Space =>
        realToComplex
          (ToricSpace.inverseDisplacement C (ToricSpace.time y) (ToricSpace.position y)))
      x := by
    exact
      ContinuousAt.comp (f := fun y : ToricSpace.Space =>
        ToricSpace.inverseDisplacement C (ToricSpace.time y) (ToricSpace.position y)) (g :=
        fun u : Fin 2 → ℝ => realToComplex u) realToComplex_continuous.continuousAt hi
  have hm :
    ContinuousAt (fun y : ToricSpace.Space => D (ToricSpace.time y) - C (ToricSpace.time y)) x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact ((hD' i j).comp htime).sub ((hC' i j).comp htime)
  have hmul : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  change
    ContinuousAt
      ((fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) => p.1 *ᵥ p.2) ∘
        (fun y : ToricSpace.Space =>
          (D (ToricSpace.time y) - C (ToricSpace.time y),
            realToComplex
              (ToricSpace.inverseDisplacement C (ToricSpace.time y) (ToricSpace.position y)))))
      x
  exact ContinuousAt.comp hmul.continuousAt (hm.prodMk hv)

theorem CuspRetraction.correction_continuousAt (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε)) (hzero : C 0 = D 0)
    (hR : ToricSpace.SmallDrift C ε) {x : ToricSpace.Space} (hxε : ‖ToricSpace.time x‖ < ε) :
    ContinuousAt (correction C D) x := by
  by_cases hx0 : ToricSpace.time x = 0
  · have hmem : (0 : ℂ) ∈ Metric.ball 0 ε := by simpa using hε
    exact
      correction_continuousAt_central C D hε hε1
        (fun i j => (hC i j).continuousAt (Metric.isOpen_ball.mem_nhds hmem))
        (fun i j => (hD i j).continuousAt (Metric.isOpen_ball.mem_nhds hmem)) hzero hR hx0
  · exact correction_continuousAt_of_time_ne_zero C D hε1 hC hD hR hx0 hxε

theorem CuspRetraction.changeTwist_continuousAt (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε)) (hzero : C 0 = D 0)
    (hR : ToricSpace.SmallDrift C ε) {x : ToricSpace.Space} (hxε : ‖ToricSpace.time x‖ < ε) :
    ContinuousAt (changeTwist C D) x := by
  change
    ContinuousAt
      ((fun p : (Fin 2 → ℂ) × ToricSpace.Space => expFibreAction p.1 p.2) ∘
        (fun y : ToricSpace.Space => (correction C D y, y)))
      x
  exact
    ContinuousAt.comp expFibreAction_continuous.continuousAt
      ((correction_continuousAt C D hε hε1 hC hD hzero hR hxε).prodMk continuousAt_id)

theorem CuspRetraction.changeTwist_continuousOn (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε)) (hzero : C 0 = D 0)
    (hR : ToricSpace.SmallDrift C ε) :
    ContinuousOn (changeTwist C D) (ToricSpace.time ⁻¹' Metric.ball 0 ε) := by
  intro x hx
  have hxε : ‖ToricSpace.time x‖ < ε := by
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hx
  exact (changeTwist_continuousAt C D hε hε1 hC hD hzero hR hxε).continuousWithinAt

theorem CuspRetraction.tubeChangeTwist_continuous (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε)) (hzero : C 0 = D 0)
    (hR : ToricSpace.SmallDrift C ε) : Continuous (tubeChangeTwist C D ε) :=
  (changeTwist_continuousOn C D hε hε1 hC hD hzero hR).domRestrict.subtype_mk _

theorem CuspRetraction.displacement_change_matrix (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ)
    (u : Fin 2 → ℝ) :
    ToricSpace.displacement C t u +
        (fun i => (-2 * Real.pi) * (((D t - C t) *ᵥ (fun j => (u j : ℂ))) i).im / Real.log ‖t‖) =
      ToricSpace.displacement D t u := by
  ext i
  simp only [ToricSpace.displacement, LinearMap.add_apply, LinearMap.smul_apply,
    Matrix.mulVecLin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.sub_apply, Complex.add_im, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, MulZeroClass.mul_zero,
    ToricSpace.driftMatrix, div_eq_mul_inv]
  ring

theorem CuspRetraction.position_changeTwist (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {x : ToricSpace.Space} (hx : x ∈ ToricSpace.openTorus) (ht : Real.log ‖ToricSpace.time x‖ < 0)
    (hC :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (ToricSpace.time x)) ≤
        -Real.log ‖ToricSpace.time x‖ / 4) :
    ToricSpace.position (changeTwist C D x) =
      ToricSpace.displacement D (ToricSpace.time x)
        (ToricSpace.inverseDisplacement C (ToricSpace.time x) (ToricSpace.position x)) := by
  rw [changeTwist, position_expFibreAction _ hx]
  have h :=
    displacement_change_matrix C D (ToricSpace.time x)
      (ToricSpace.inverseDisplacement C (ToricSpace.time x) (ToricSpace.position x))
  rw [ToricSpace.displacement_inverseDisplacement C ht hC] at h
  convert h using 1
  congr 1
  ext i
  have hu :
    realToComplex (ToricSpace.inverseDisplacement C (ToricSpace.time x) (ToricSpace.position x)) =
      (fun j =>
        ((ToricSpace.inverseDisplacement C (ToricSpace.time x) (ToricSpace.position x)) j : ℂ)) :=
    by
    ext j
    rfl
  simp only [correction, hu, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem CuspRetraction.correction_reverse (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {x : ToricSpace.Space} (hx : x ∈ ToricSpace.openTorus) (ht : Real.log ‖ToricSpace.time x‖ < 0)
    (hC :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (ToricSpace.time x)) ≤
        -Real.log ‖ToricSpace.time x‖ / 4)
    (hD :
      ToricSpace.entryNorm (ToricSpace.driftMatrix D (ToricSpace.time x)) ≤
        -Real.log ‖ToricSpace.time x‖ / 4) :
    correction D C (changeTwist C D x) = -correction C D x := by
  unfold correction
  rw [time_changeTwist, position_changeTwist C D hx ht hC,
    ToricSpace.inverseDisplacement_displacement D ht hD]
  rw [show
      C (ToricSpace.time x) - D (ToricSpace.time x) =
        -(D (ToricSpace.time x) - C (ToricSpace.time x))
      by abel,
    Matrix.neg_mulVec]

theorem CuspRetraction.changeTwist_inverse_on_torus (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {x : ToricSpace.Space} (hx : x ∈ ToricSpace.openTorus) (ht : Real.log ‖ToricSpace.time x‖ < 0)
    (hC :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (ToricSpace.time x)) ≤
        -Real.log ‖ToricSpace.time x‖ / 4)
    (hD :
      ToricSpace.entryNorm (ToricSpace.driftMatrix D (ToricSpace.time x)) ≤
        -Real.log ‖ToricSpace.time x‖ / 4) :
    changeTwist D C (changeTwist C D x) = x := by
  change expFibreAction (correction D C (changeTwist C D x)) (changeTwist C D x) = x
  rw [correction_reverse C D hx ht hC hD]
  change expFibreAction (-correction C D x) (expFibreAction (correction C D x) x) = x
  rw [expFibreAction_add, neg_add_cancel, expFibreAction_zero]

theorem CuspRetraction.changeTwist_inverse_on_disc (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε : ℝ}
    (hε : ε < 1) (hC : ToricSpace.SmallDrift C ε) (hD : ToricSpace.SmallDrift D ε)
    {x : ToricSpace.Space} (hx : ‖ToricSpace.time x‖ < ε) :
    changeTwist D C (changeTwist C D x) = x := by
  by_cases hx0 : ToricSpace.time x = 0
  · rw [changeTwist_of_time_zero C D hx0, changeTwist_of_time_zero D C hx0]
  · have hp : 0 < ‖ToricSpace.time x‖ := norm_pos_iff.mpr hx0
    exact
      changeTwist_inverse_on_torus C D ((ToricSpace.mem_openTorus_iff x).mpr hx0)
        (Real.log_neg hp (hx.trans hε)) (hC _ hp hx) (hD _ hp hx)

theorem CuspRetraction.correction_twistedTranslate (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin 2 → ℤ) {x : ToricSpace.Space} (hx : x ∈ ToricSpace.openTorus)
    (ht : Real.log ‖ToricSpace.time x‖ < 0)
    (hC :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (ToricSpace.time x)) ≤
        -Real.log ‖ToricSpace.time x‖ / 4) :
    correction C D (ToricSpace.twistedTranslate C v x) =
      correction C D x +
        (D (ToricSpace.time x) - C (ToricSpace.time x)) *ᵥ (fun i => (v i : ℂ)) := by
  unfold correction
  rw [ToricSpace.time_twistedTranslate,
    ToricSpace.position_twistedTranslate_displacement C v hx ht.ne,
    ToricSpace.inverseDisplacement_add, ToricSpace.inverseDisplacement_displacement C ht hC,
    map_add, Matrix.mulVec_add]
  congr 2

theorem CuspRetraction.changeTwist_equivariant_on_torus (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin 2 → ℤ) {x : ToricSpace.Space} (hx : x ∈ ToricSpace.openTorus)
    (ht : Real.log ‖ToricSpace.time x‖ < 0)
    (hC :
      ToricSpace.entryNorm (ToricSpace.driftMatrix C (ToricSpace.time x)) ≤
        -Real.log ‖ToricSpace.time x‖ / 4) :
    changeTwist C D (ToricSpace.twistedTranslate C v x) =
      ToricSpace.twistedTranslate D v (changeTwist C D x) := by
  change
    expFibreAction (correction C D (ToricSpace.twistedTranslate C v x))
        (ToricSpace.twistedTranslate C v x) =
      ToricSpace.twistedTranslate D v (expFibreAction (correction C D x) x)
  rw [correction_twistedTranslate C D v hx ht hC, twistedTranslate_eq_expFibreAction C v x,
    twistedTranslate_eq_expFibreAction D v (expFibreAction (correction C D x) x),
    time_expFibreAction, ← expFibreAction_translate, expFibreAction_add, expFibreAction_add]
  congr 1
  rw [Matrix.sub_mulVec]
  abel

theorem CuspRetraction.changeTwist_equivariant_on_disc (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (h₀ : C 0 = D 0) {ε : ℝ} (hε : ε < 1) (hC : ToricSpace.SmallDrift C ε) (v : Fin 2 → ℤ)
    {x : ToricSpace.Space} (hx : ‖ToricSpace.time x‖ < ε) :
    changeTwist C D (ToricSpace.twistedTranslate C v x) =
      ToricSpace.twistedTranslate D v (changeTwist C D x) := by
  by_cases hx0 : ToricSpace.time x = 0
  · rw [changeTwist_of_time_zero C D (by simpa only [ToricSpace.time_twistedTranslate] using hx0),
      changeTwist_of_time_zero C D hx0, twistedTranslate_eq_expFibreAction C v x,
      twistedTranslate_eq_expFibreAction D v x, hx0, h₀]
  · have hp : 0 < ‖ToricSpace.time x‖ := norm_pos_iff.mpr hx0
    exact
      changeTwist_equivariant_on_torus C D v ((ToricSpace.mem_openTorus_iff x).mpr hx0)
        (Real.log_neg hp (hx.trans hε)) (hC _ hp hx)

theorem CuspRetraction.changeTwist_frozen_equivariant (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε : ℝ}
    (hε : ε < 1) (hC : ToricSpace.SmallDrift C ε) (v : Fin 2 → ℤ) {x : ToricSpace.Space}
    (hx : ‖ToricSpace.time x‖ < ε) :
    changeTwist C (frozen C) (ToricSpace.twistedTranslate C v x) =
      ToricSpace.twistedTranslate (frozen C) v (changeTwist C (frozen C) x) :=
  changeTwist_equivariant_on_disc C (frozen C) rfl hε hC v hx

theorem CuspRetraction.position_unit_fibreAction (u : Fin 2 → ℂˣ) (hu : ∀ i, ‖(u i : ℂ)‖ = 1)
    (x : ToricSpace.Space) :
    ToricSpace.position (ToricSpace.torusAction (ToricSpace.fibreMultiplier u) x) =
      ToricSpace.position x := by
  by_cases hx0 : ToricSpace.time x = 0
  · rw [position_of_time_zero (by simpa only [ToricSpace.time_fibreMultiplier] using hx0),
      position_of_time_zero hx0]
  · have hx := (ToricSpace.mem_openTorus_iff x).mpr hx0
    ext i
    simp only [ToricSpace.position, ToricSpace.time_fibreMultiplier, ToricSpace.logCoordinates,
      ToricSpace.logNorm, ToricSpace.torusCoordinates_action _ hx, Pi.mul_apply]
    fin_cases i <;> simp [ToricSpace.fibreMultiplier, hu]

theorem CuspRetraction.changeTwist_unit_fibreAction (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (u : Fin 2 → ℂˣ) (hu : ∀ i, ‖(u i : ℂ)‖ = 1) (x : ToricSpace.Space) :
    changeTwist C D (ToricSpace.torusAction (ToricSpace.fibreMultiplier u) x) =
      ToricSpace.torusAction (ToricSpace.fibreMultiplier u) (changeTwist C D x) := by
  have hc :
    correction C D (ToricSpace.torusAction (ToricSpace.fibreMultiplier u) x) = correction C D x :=
    by simp only [correction, ToricSpace.time_fibreMultiplier, position_unit_fibreAction u hu]
  simp only [changeTwist, hc, expFibreAction, ToricSpace.torusAction_mul]
  rw [mul_comm]

def CuspRetraction.tubeHomeomorph (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε)) (hzero : C 0 = D 0)
    (hRC : ToricSpace.SmallDrift C ε) (hRD : ToricSpace.SmallDrift D ε) :
    ToricSpace.Tube (CuspQuotient.disc ε) ≃ₜ ToricSpace.Tube (CuspQuotient.disc ε)
    where
  toFun := tubeChangeTwist C D ε
  invFun := tubeChangeTwist D C ε
  left_inv
    x := by
    apply Subtype.ext
    exact
      changeTwist_inverse_on_disc C D hε1 hRC hRD
        (by
          have hx : ToricSpace.time (x : ToricSpace.Space) ∈ Metric.ball 0 ε := x.2
          simpa only [Metric.mem_ball, dist_zero_right] using hx)
  right_inv
    x := by
    apply Subtype.ext
    exact
      changeTwist_inverse_on_disc D C hε1 hRD hRC
        (by
          have hx : ToricSpace.time (x : ToricSpace.Space) ∈ Metric.ball 0 ε := x.2
          simpa only [Metric.mem_ball, dist_zero_right] using hx)
  continuous_toFun := tubeChangeTwist_continuous C D hε hε1 hC hD hzero hRC
  continuous_invFun := tubeChangeTwist_continuous D C hε hε1 hD hC hzero.symm hRD

theorem CuspRetraction.closedTubeChangeTwist_continuous (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε)) (hzero : C 0 = D 0)
    (hR : ToricSpace.SmallDrift C ε) (hηε : η < ε) : Continuous (closedTubeChangeTwist C D η) := by
  have h : ContinuousOn (changeTwist C D) {x : ToricSpace.Space | ‖ToricSpace.time x‖ ≤ η} :=
    (changeTwist_continuousOn C D hε hε1 hC hD hzero hR).mono
      (fun x hx => by
        simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hx.trans_lt hηε)
  exact h.domRestrict.subtype_mk _

def CuspRetraction.closedTubeHomeomorph (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε η : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε)) (hzero : C 0 = D 0)
    (hRC : ToricSpace.SmallDrift C ε) (hRD : ToricSpace.SmallDrift D ε) (hηε : η < ε) :
    ClosedTube η ≃ₜ ClosedTube η
    where
  toFun := closedTubeChangeTwist C D η
  invFun := closedTubeChangeTwist D C η
  left_inv x := Subtype.ext (changeTwist_inverse_on_disc C D hε1 hRC hRD (x.2.trans_lt hηε))
  right_inv x := Subtype.ext (changeTwist_inverse_on_disc D C hε1 hRD hRC (x.2.trans_lt hηε))
  continuous_toFun := closedTubeChangeTwist_continuous C D hε hε1 hC hD hzero hRC hηε
  continuous_invFun := closedTubeChangeTwist_continuous D C hε hε1 hD hC hzero.symm hRD hηε

def CuspRetraction.closedTranslate (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (η : ℝ) (v : Fin 2 → ℤ)
    (x : ClosedTube η) : ClosedTube η :=
  ⟨ToricSpace.twistedTranslate C v x, by simpa only [ToricSpace.time_twistedTranslate] using x.2⟩

def CuspRetraction.closedFibreAction (η : ℝ) (u : Fin 2 → ℂˣ) (x : ClosedTube η) : ClosedTube η :=
  ⟨ToricSpace.torusAction (ToricSpace.fibreMultiplier u) x, by
    simpa only [ToricSpace.time_fibreMultiplier] using x.2⟩

theorem CuspRetraction.closedTubeHomeomorph_base (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε η : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε)) (hzero : C 0 = D 0)
    (hRC : ToricSpace.SmallDrift C ε) (hRD : ToricSpace.SmallDrift D ε) (hηε : η < ε)
    (x : ClosedTube η) :
    ToricSpace.time
        (closedTubeHomeomorph C D hε hε1 hC hD hzero hRC hRD hηε x : ToricSpace.Space) =
      ToricSpace.time x :=
  time_changeTwist C D x

theorem CuspRetraction.closedTubeHomeomorph_fixes_central (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε)) (hzero : C 0 = D 0)
    (hRC : ToricSpace.SmallDrift C ε) (hRD : ToricSpace.SmallDrift D ε) (hηε : η < ε)
    (x : ClosedTube η) (hx : ToricSpace.time (x : ToricSpace.Space) = 0) :
    closedTubeHomeomorph C D hε hε1 hC hD hzero hRC hRD hηε x = x :=
  Subtype.ext (changeTwist_of_time_zero C D hx)

theorem CuspRetraction.closedTubeHomeomorph_equivariant (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε)) (hzero : C 0 = D 0)
    (hRC : ToricSpace.SmallDrift C ε) (hRD : ToricSpace.SmallDrift D ε) (hηε : η < ε)
    (v : Fin 2 → ℤ) (x : ClosedTube η) :
    closedTubeHomeomorph C D hε hε1 hC hD hzero hRC hRD hηε (closedTranslate C η v x) =
      closedTranslate D η v (closedTubeHomeomorph C D hε hε1 hC hD hzero hRC hRD hηε x) :=
  Subtype.ext (changeTwist_equivariant_on_disc C D hzero hε1 hRC v (x.2.trans_lt hηε))

theorem CuspRetraction.closedTubeHomeomorph_fibre_torus (C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 ε))
    (hD : ∀ i j, ContinuousOn (fun t => D t i j) (Metric.ball 0 ε)) (hzero : C 0 = D 0)
    (hRC : ToricSpace.SmallDrift C ε) (hRD : ToricSpace.SmallDrift D ε) (hηε : η < ε)
    (u : Fin 2 → ℂˣ) (hu : ∀ i, ‖(u i : ℂ)‖ = 1) (x : ClosedTube η) :
    closedTubeHomeomorph C D hε hε1 hC hD hzero hRC hRD hηε (closedFibreAction η u x) =
      closedFibreAction η u (closedTubeHomeomorph C D hε hε1 hC hD hzero hRC hRD hηε x) :=
  Subtype.ext (changeTwist_unit_fibreAction C D u hu x)

theorem CuspRetraction.exists_common_frozen_radius (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {r : ℝ}
    (hr : 0 < r) (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Metric.ball 0 r)) :
    ∃ ε : ℝ,
      0 < ε ∧ ε < r ∧ ε < 1 ∧ ToricSpace.SmallDrift C ε ∧ ToricSpace.SmallDrift (frozen C) ε := by
  have hC0 (i j) : ContinuousAt (fun t => C t i j) 0 :=
    (hC i j).continuousAt (Metric.isOpen_ball.mem_nhds (by simpa using hr))
  obtain ⟨δ, hδ, hδ1, hRδ⟩ := ToricSpace.exists_smallDrift_radius C hC0
  obtain ⟨δ₀, hδ₀, _, hRδ₀⟩ :=
    ToricSpace.exists_smallDrift_radius (frozen C) (fun _ _ => continuousAt_const)
  refine
    ⟨Min.min (r / 2) (Min.min δ δ₀), lt_min (half_pos hr) (lt_min hδ hδ₀),
      (min_le_left _ _).trans_lt (half_lt_self hr),
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt hδ1,
      hRδ.mono ((min_le_right _ _).trans (min_le_left _ _)),
      hRδ₀.mono ((min_le_right _ _).trans (min_le_right _ _))⟩

abbrev CuspRetraction.ClosedQuotient (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε η : ℝ) :=
  { x : CuspQuotient.QuotientSpace C ε // ‖CuspQuotient.projection C ε x‖ ≤ η }

def CuspRetraction.closedQuotientMap (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε η : ℝ} (hηε : η < ε)
    (x : ClosedTube η) : ClosedQuotient C ε η :=
  ⟨CuspQuotient.quotientMap C ε
      ⟨x, by
        change ToricSpace.time (x : ToricSpace.Space) ∈ Metric.ball 0 ε
        simpa only [Metric.mem_ball, dist_zero_right] using x.2.trans_lt hηε⟩,
    x.2⟩

@[simp]
theorem CuspRetraction.closedQuotientMap_projection (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε η : ℝ}
    (hηε : η < ε) (x : ClosedTube η) :
    CuspQuotient.projection C ε (closedQuotientMap C hηε x) =
      ToricSpace.time (x : ToricSpace.Space) :=
  rfl

theorem CuspRetraction.closedQuotientMap_surjective (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε η : ℝ}
    (hηε : η < ε) : Function.Surjective (closedQuotientMap C hηε) := by
  rintro ⟨q, hq⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact ⟨⟨x, hq⟩, rfl⟩

private def CuspRetraction.closedTubePreimageHomeomorph_mo1973_10381
    (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε η : ℝ} (hηε : η < ε) :
    ClosedTube η ≃ₜ
      (CuspQuotient.quotientMap C ε ⁻¹'
        {q : CuspQuotient.QuotientSpace C ε | ‖CuspQuotient.projection C ε q‖ ≤ η})
    where
  toFun
    x :=
    ⟨⟨x, by
        change ToricSpace.time (x : ToricSpace.Space) ∈ Metric.ball 0 ε
        simpa only [Metric.mem_ball, dist_zero_right] using x.2.trans_lt hηε⟩,
      x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

theorem CuspRetraction.closedQuotientMap_isOpenQuotientMap (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {ε η : ℝ} (hηε : η < ε) (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 ε)) :
    IsOpenQuotientMap (closedQuotientMap C hηε) := by
  let := ToricSpace.tubeAction C (CuspQuotient.disc ε)
  let := CuspQuotient.continuous_action C ε hC
  have hq : IsOpenQuotientMap (CuspQuotient.quotientMap C ε) :=
    MulAction.isOpenQuotientMap_quotientMk
  exact
    (hq.restrictPreimage
          {q : CuspQuotient.QuotientSpace C ε | ‖CuspQuotient.projection C ε q‖ ≤ η}).comp
      (closedTubePreimageHomeomorph_mo1973_10381 C hηε).isOpenQuotientMap

theorem CuspRetraction.closedQuotientMap_eq_iff (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {ε η : ℝ}
    (hηε : η < ε) (x y : ClosedTube η) :
    closedQuotientMap C hηε x = closedQuotientMap C hηε y ↔
      ∃ v : Fin 2 → ℤ,
        ToricSpace.twistedTranslate C v (y : ToricSpace.Space) = (x : ToricSpace.Space) := by
  let := ToricSpace.tubeAction C (CuspQuotient.disc ε)
  constructor
  · intro h
    have hrel := Quotient.exact (congrArg Subtype.val h)
    change
      (⟨(x : ToricSpace.Space), _⟩ : ToricSpace.Tube (CuspQuotient.disc ε)) ∈
        MulAction.orbit CuspQuotient.LatticeGroup
          (⟨(y : ToricSpace.Space), _⟩ : ToricSpace.Tube (CuspQuotient.disc ε)) at hrel
    obtain ⟨g, hg⟩ := hrel
    exact ⟨g.toAdd, congrArg Subtype.val hg⟩
  · rintro ⟨v, hv⟩
    apply Subtype.ext
    apply Quotient.sound
    change
      (⟨(x : ToricSpace.Space), _⟩ : ToricSpace.Tube (CuspQuotient.disc ε)) ∈
        MulAction.orbit CuspQuotient.LatticeGroup
          (⟨(y : ToricSpace.Space), _⟩ : ToricSpace.Tube (CuspQuotient.disc ε))
    exact ⟨Multiplicative.ofAdd v, Subtype.ext hv⟩

theorem CuspCentralHomology.cuspQuotientMap_surjective (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (δ : ℝ) : Function.Surjective (CuspQuotient.quotientMap C δ) :=
  Quotient.mk_surjective

abbrev CuspCentralHomology.OpenQuotient (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (r δ : ℝ) :=
  { q : CuspQuotient.QuotientSpace C r // ‖CuspQuotient.projection C r q‖ < δ }

def CuspCentralHomology.openQuotientMap (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {r δ : ℝ} (hδr : δ ≤ r)
    (x : ToricSpace.Tube (CuspQuotient.disc δ)) : OpenQuotient C r δ :=
  ⟨CuspQuotient.quotientMap C r
      ⟨x, by
        have hx : ToricSpace.time (x : ToricSpace.Space) ∈ Metric.ball 0 δ := x.2
        exact Metric.ball_subset_ball hδr hx⟩,
    by
    change ‖ToricSpace.time (x : ToricSpace.Space)‖ < δ
    have hx : ToricSpace.time (x : ToricSpace.Space) ∈ Metric.ball 0 δ := x.2
    simpa only [Metric.mem_ball, dist_zero_right] using hx⟩

theorem CuspCentralHomology.openQuotientMap_surjective (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {r δ : ℝ} (hδr : δ ≤ r) : Function.Surjective (openQuotientMap C hδr) := by
  rintro ⟨q, hq⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  change ‖ToricSpace.time (x : ToricSpace.Space)‖ < δ at hq
  refine ⟨⟨x, ?_⟩, rfl⟩
  change ToricSpace.time (x : ToricSpace.Space) ∈ Metric.ball 0 δ
  simpa only [Metric.mem_ball, dist_zero_right] using hq

private def CuspCentralHomology.openTubePreimageHomeomorph_mo1973_10400
    (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {r δ : ℝ} (hδr : δ ≤ r) :
    ToricSpace.Tube (CuspQuotient.disc δ) ≃ₜ
      (CuspQuotient.quotientMap C r ⁻¹'
        {q : CuspQuotient.QuotientSpace C r | ‖CuspQuotient.projection C r q‖ < δ})
    where
  toFun
    x :=
    ⟨⟨x, Metric.ball_subset_ball hδr x.2⟩,
      by
      change ‖ToricSpace.time (x : ToricSpace.Space)‖ < δ
      have hx : ToricSpace.time (x : ToricSpace.Space) ∈ Metric.ball 0 δ := x.2
      simpa only [Metric.mem_ball, dist_zero_right] using hx⟩
  invFun
    x :=
    ⟨x.1.1, by
      change ToricSpace.time (x.1 : ToricSpace.Space) ∈ Metric.ball 0 δ
      have hx : ‖ToricSpace.time (x.1 : ToricSpace.Space)‖ < δ := x.2
      simpa only [Metric.mem_ball, dist_zero_right] using hx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

theorem CuspCentralHomology.openQuotientMap_isOpenQuotientMap (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {r δ : ℝ} (hδr : δ ≤ r) (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 r)) :
    IsOpenQuotientMap (openQuotientMap C hδr) := by
  let := ToricSpace.tubeAction C (CuspQuotient.disc r)
  let := CuspQuotient.continuous_action C r hC
  have hq : IsOpenQuotientMap (CuspQuotient.quotientMap C r) :=
    MulAction.isOpenQuotientMap_quotientMk
  exact
    (hq.restrictPreimage
          {q : CuspQuotient.QuotientSpace C r | ‖CuspQuotient.projection C r q‖ < δ}).comp
      (openTubePreimageHomeomorph_mo1973_10400 C hδr).isOpenQuotientMap

theorem CuspCentralHomology.openQuotientMap_eq_iff (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {r δ : ℝ}
    (hδr : δ ≤ r) (x y : ToricSpace.Tube (CuspQuotient.disc δ)) :
    openQuotientMap C hδr x = openQuotientMap C hδr y ↔
      CuspQuotient.quotientMap C δ x = CuspQuotient.quotientMap C δ y := by
  let := ToricSpace.tubeAction C (CuspQuotient.disc r)
  let := ToricSpace.tubeAction C (CuspQuotient.disc δ)
  constructor
  · intro h
    have hrel := Quotient.exact (congrArg Subtype.val h)
    change
      (⟨(x : ToricSpace.Space), _⟩ : ToricSpace.Tube (CuspQuotient.disc r)) ∈
        MulAction.orbit CuspQuotient.LatticeGroup
          (⟨(y : ToricSpace.Space), _⟩ : ToricSpace.Tube (CuspQuotient.disc r)) at hrel
    obtain ⟨g, hg⟩ := hrel
    have hg' :
      ToricSpace.twistedTranslate C g.toAdd (y : ToricSpace.Space) = (x : ToricSpace.Space) :=
      congrArg (fun z : ToricSpace.Tube (CuspQuotient.disc r) => (z : ToricSpace.Space)) hg
    apply Quotient.sound
    change x ∈ MulAction.orbit CuspQuotient.LatticeGroup y
    exact ⟨g, Subtype.ext hg'⟩
  · intro h
    have hrel := Quotient.exact h
    change x ∈ MulAction.orbit CuspQuotient.LatticeGroup y at hrel
    obtain ⟨g, hg⟩ := hrel
    have hg' :
      ToricSpace.twistedTranslate C g.toAdd (y : ToricSpace.Space) = (x : ToricSpace.Space) :=
      congrArg (fun z : ToricSpace.Tube (CuspQuotient.disc δ) => (z : ToricSpace.Space)) hg
    apply Subtype.ext
    apply Quotient.sound
    change
      (⟨(x : ToricSpace.Space), _⟩ : ToricSpace.Tube (CuspQuotient.disc r)) ∈
        MulAction.orbit CuspQuotient.LatticeGroup
          (⟨(y : ToricSpace.Space), _⟩ : ToricSpace.Tube (CuspQuotient.disc r))
    exact ⟨g, Subtype.ext hg'⟩

def CuspCentralHomology.openQuotientRadiusHomeomorph (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {r δ : ℝ}
    (hδr : δ ≤ r) (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 r)) :
    CuspQuotient.QuotientSpace C δ ≃ₜ OpenQuotient C r δ
    where
  toFun :=
    CuspHoneycombHexagon.CommonFibres.descend (CuspQuotient.quotientMap C δ)
      (openQuotientMap C hδr) (cuspQuotientMap_surjective C δ)
  invFun :=
    CuspHoneycombHexagon.CommonFibres.descend (openQuotientMap C hδr)
      (CuspQuotient.quotientMap C δ) (openQuotientMap_surjective C hδr)
  left_inv
    q := by
    obtain ⟨x, rfl⟩ := cuspQuotientMap_surjective C δ q
    rw [CuspHoneycombHexagon.CommonFibres.descend_apply _ _ _
        (fun x y => (openQuotientMap_eq_iff C hδr x y).mpr),
      CuspHoneycombHexagon.CommonFibres.descend_apply _ _ _
        (fun x y => (openQuotientMap_eq_iff C hδr x y).mp)]
  right_inv
    q := by
    obtain ⟨x, rfl⟩ := openQuotientMap_surjective C hδr q
    rw [CuspHoneycombHexagon.CommonFibres.descend_apply _ _ _
        (fun x y => (openQuotientMap_eq_iff C hδr x y).mp),
      CuspHoneycombHexagon.CommonFibres.descend_apply _ _ _
        (fun x y => (openQuotientMap_eq_iff C hδr x y).mpr)]
  continuous_toFun :=
    CuspHoneycombHexagon.CommonFibres.descend_continuous _ _ _ isQuotientMap_quotient_mk'
      (openQuotientMap_isOpenQuotientMap C hδr hC).continuous
      (fun x y => (openQuotientMap_eq_iff C hδr x y).mpr)
  continuous_invFun :=
    CuspHoneycombHexagon.CommonFibres.descend_continuous _ _ _
      (openQuotientMap_isOpenQuotientMap C hδr hC).isQuotientMap
      (CuspQuotient.quotientMap_continuous C δ) (fun x y => (openQuotientMap_eq_iff C hδr x y).mp)

@[simp]
theorem CuspCentralHomology.openQuotientRadiusHomeomorph_quotientMap
    (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {r δ : ℝ} (hδr : δ ≤ r)
    (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 r))
    (x : ToricSpace.Tube (CuspQuotient.disc δ)) :
    openQuotientRadiusHomeomorph C hδr hC (CuspQuotient.quotientMap C δ x) =
      openQuotientMap C hδr x :=
  CuspHoneycombHexagon.CommonFibres.descend_apply _ _ _
    (fun x y => (openQuotientMap_eq_iff C hδr x y).mpr) x

theorem CuspCentralHomology.openQuotientRadiusHomeomorph_projection
    (C : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {r δ : ℝ} (hδr : δ ≤ r)
    (hC : ∀ i j, ContDiffOn ℂ ω (fun z => C z i j) (Metric.ball 0 r))
    (q : CuspQuotient.QuotientSpace C δ) :
    CuspQuotient.projection C r (openQuotientRadiusHomeomorph C hδr hC q) =
      CuspQuotient.projection C δ q := by
  obtain ⟨x, rfl⟩ := cuspQuotientMap_surjective C δ q
  rw [openQuotientRadiusHomeomorph_quotientMap]
  rfl


end
