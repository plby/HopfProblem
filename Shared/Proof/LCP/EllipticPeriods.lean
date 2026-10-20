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
Original source lines 133802--148196; see PROVENANCE.md.
-/

import Shared.Proof.LibShims
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.AlgebraicTopology.SingularHomology.CirclePaths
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
import Lib.Topology.Homotopy.LocalCollapse
import Lib.Topology.Covering.InvariantSubset
import Lib.AlgebraicTopology.SingularHomology.Pontryagin
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.LinearAlgebra.ExteriorPower.MinorCoordinates
import Shared.Proof.SphereTopology
import Lib.AlgebraicTopology.SingularHomology.SuspensionCover
import Lib.AlgebraicTopology.Hurewicz.CubeSphere
import Lib.Topology.MappingTorus.Wang
import Lib.AlgebraicTopology.SingularHomology.FirstHurewicz
import Lib.AlgebraicTopology.SingularHomology.TorusCoordinates
import Lib.Geometry.Manifold.Quotient.Atlas
import Shared.Proof.Shortcuts
import Shared.Proof.SingularHomology
import Lib.Topology.Homotopy.CellAttachment
import Shared.Proof.LatticeMatrices
import Shared.Proof.LCP.LocalModels

/-!
# The elliptic period data of the old threefold

The special periods `ρ`, the Cayley map, the sections and rotations of orders three and four, the
elliptic families with their cyclic actions and finite quotients, and the disc powers.

Moved verbatim from `Hopf/Proof/LCP/Specialization.lean` on 2026-10-20: the declarations of that
module in the dependency closure of the complex atlas of the old threefold
(`SpecialPeriods.Threefold.space_isManifold`), which the analytic realization of the native zero
center uses (`W4W1/LegacyZeroIdentification.lean`).  The declarations the old proof alone uses
stay in `Hopf/Proof/LCP/Specialization.lean`, which imports this module.  Names and namespaces are
unchanged.
-/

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


def SpecialPeriods.rho : ℂ :=
  (1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

@[simp]
theorem SpecialPeriods.rho_re : rho.re = 1 / 2 := by
  norm_num [rho, Complex.div_re, Complex.normSq_apply]

@[simp]
theorem SpecialPeriods.rho_im : rho.im = Real.sqrt 3 / 2 := by
  norm_num [rho, Complex.div_im, Complex.normSq_apply]

theorem SpecialPeriods.rho_im_pos : 0 < rho.im := by
  rw [rho_im]
  positivity

theorem SpecialPeriods.rho_eq_exp : rho = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  unfold rho
  ring

theorem SpecialPeriods.rho_sq : rho ^ 2 = rho - 1 := by
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re, rho_re, rho_im, Complex.sub_re, Complex.one_re]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp only [pow_two, Complex.mul_im, rho_re, rho_im, Complex.sub_im, Complex.one_im]
    ring

theorem SpecialPeriods.norm_rho : ‖rho‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply, rho_re,
    rho_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem SpecialPeriods.rho_cube : rho ^ 3 = -1 := by
  calc
    rho ^ 3 = rho * rho ^ 2 := by ring
    _ = rho * (rho - 1) := by rw [rho_sq]
    _ = -1 := by linear_combination rho_sq

theorem SpecialPeriods.conj_rho : starRingEnd ℂ rho = 1 - rho := by
  apply Complex.ext <;> simp
  ring

def SpecialPeriods.cayley (a z : ℂ) : ℂ :=
  (a - starRingEnd ℂ a * z) / (1 - z)

@[simp]
theorem SpecialPeriods.cayley_zero (a : ℂ) : cayley a 0 = a := by simp [cayley]

theorem SpecialPeriods.one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have : z = 1 := (sub_eq_zero.mp h).symm
  simp [this] at hz

theorem SpecialPeriods.cayley_im (a z : ℂ) :
    (cayley a z).im = a.im * (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
  simp only [cayley, Complex.div_im, Complex.sub_im, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.one_im,
    Complex.normSq_apply]
  ring

theorem SpecialPeriods.cayley_im_pos {a z : ℂ} (ha : 0 < a.im) (hz : ‖z‖ < 1) :
    0 < (cayley a z).im := by
  rw [cayley_im]
  apply div_pos
  · apply mul_pos ha
    rw [sub_pos, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  · exact Complex.normSq_pos.mpr (one_sub_ne_zero_of_norm_lt_one hz)

theorem SpecialPeriods.cayley_contDiffOn (a : ℂ) : ContDiffOn ℂ ω (cayley a) (Metric.ball 0 1) := by
  apply ContDiffOn.div
  · exact contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)
  · exact contDiffOn_const.sub contDiffOn_id
  · intro z hz
    exact one_sub_ne_zero_of_norm_lt_one (by simpa using hz)

def SpecialPeriods.sectionThree (τ : ℂ) : PeriodPoint :=
  ⟨τ, (2 - τ) / 3, 2 * τ / 3 - Complex.I⟩

def SpecialPeriods.sectionFour (τ : ℂ) : PeriodPoint :=
  ⟨τ, (1 - τ) / 2, 3 * τ / 2 - Complex.I⟩

theorem SpecialPeriods.sectionThree_discriminant (τ : ℂ) (hτ : τ.im ≠ 0) :
    (sectionThree τ).discriminant = -1 := by
  apply mul_left_cancel₀ hτ
  simp [sectionThree, PeriodPoint.discriminant]
  field_simp
  ring

theorem SpecialPeriods.sectionFour_discriminant (τ : ℂ) (hτ : τ.im ≠ 0) :
    (sectionFour τ).discriminant = -1 := by
  apply mul_left_cancel₀ hτ
  simp [sectionFour, PeriodPoint.discriminant]
  field_simp
  ring

theorem SpecialPeriods.sectionThree_admissible {τ : ℂ} (hτ : 0 < τ.im) :
    (sectionThree τ).Admissible := by
  refine ⟨hτ, ?_⟩
  rw [sectionThree_discriminant τ hτ.ne']
  norm_num

theorem SpecialPeriods.sectionFour_admissible {τ : ℂ} (hτ : 0 < τ.im) :
    (sectionFour τ).Admissible := by
  refine ⟨hτ, ?_⟩
  rw [sectionFour_discriminant τ hτ.ne']
  norm_num

theorem SpecialPeriods.sectionThree_step (τ : ℂ) (hτ : τ ≠ 0) :
    (sectionThree τ).step₁ = sectionThree ((τ - 1) / τ) := by
  apply PeriodPoint.ext <;> simp [sectionThree, PeriodPoint.step₁] <;> field_simp <;> ring

theorem SpecialPeriods.sectionFour_step (τ : ℂ) (hτ : τ ≠ 0) :
    (sectionFour τ).step₂ = sectionFour (-1 / τ) := by
  apply PeriodPoint.ext <;> simp [sectionFour, PeriodPoint.step₂] <;> field_simp <;> ring

def SpecialPeriods.rotateThree (z : ℂ) : ℂ :=
  -rho * z

def SpecialPeriods.rotateFour (z : ℂ) : ℂ :=
  -Complex.I * z

@[simp]
theorem SpecialPeriods.norm_rotateThree (z : ℂ) : ‖rotateThree z‖ = ‖z‖ := by
  simp [rotateThree, norm_rho]

theorem SpecialPeriods.rotateThree_cube (z : ℂ) : rotateThree (rotateThree (rotateThree z)) = z :=
  by
  change -rho * (-rho * (-rho * z)) = z
  calc
    -rho * (-rho * (-rho * z)) = -(rho ^ 3) * z := by ring
    _ = z := by rw [rho_cube]; ring

theorem SpecialPeriods.rotateFour_fourth (z : ℂ) :
    rotateFour (rotateFour (rotateFour (rotateFour z))) = z := by simp [rotateFour, ← mul_assoc]

def SpecialPeriods.tauThree (z : ℂ) : ℂ :=
  cayley rho z

def SpecialPeriods.tauFour (z : ℂ) : ℂ :=
  cayley Complex.I (z ^ 2)

theorem SpecialPeriods.tauThree_im_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (tauThree z).im :=
  cayley_im_pos rho_im_pos hz

theorem SpecialPeriods.tauFour_im_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (tauFour z).im := by
  apply cayley_im_pos (by simp)
  rw [norm_pow]
  nlinarith [norm_nonneg z]

theorem SpecialPeriods.tauThree_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : tauThree z ≠ 0 := by
  intro he
  have := tauThree_im_pos hz
  simp [he] at this

theorem SpecialPeriods.tauFour_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : tauFour z ≠ 0 := by
  intro he
  have := tauFour_im_pos hz
  simp [he] at this

theorem SpecialPeriods.tauThree_rotate {z : ℂ} (hz : ‖z‖ < 1) :
    tauThree (rotateThree z) = (tauThree z - 1) / tauThree z := by
  have hd : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
  have hr : 1 + rho * z ≠ 0 := by
    simpa only [rotateThree, neg_mul, sub_neg_eq_add] using
      one_sub_ne_zero_of_norm_lt_one (show ‖rotateThree z‖ < 1 by simpa using hz)
  have hn : rho - (1 - rho) * (-rho * z) = rho + z := by linear_combination -z * rho_sq
  rw [eq_div_iff (tauThree_ne_zero hz)]
  simp only [tauThree, cayley, conj_rho, rotateThree]
  rw [hn]
  simp only [neg_mul, sub_neg_eq_add]
  field_simp
  linear_combination (1 - z ^ 2) * rho_sq

theorem SpecialPeriods.tauFour_rotate {z : ℂ} (hz : ‖z‖ < 1) :
    tauFour (rotateFour z) = -1 / tauFour z := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hd : 1 - z ^ 2 ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz2
  have hp : 1 + z ^ 2 ≠ 0 := by
    intro h
    have he : z ^ 2 = -1 := eq_neg_of_add_eq_zero_right h
    simp [he] at hz2
  simp [tauFour, cayley, rotateFour, mul_pow, Complex.I_sq]
  field_simp
  ring_nf
  simp

theorem SpecialPeriods.tauThree_contDiffOn : ContDiffOn ℂ ω tauThree (Metric.ball 0 1) :=
  cayley_contDiffOn rho

theorem SpecialPeriods.tauFour_contDiffOn : ContDiffOn ℂ ω tauFour (Metric.ball 0 1) := by
  apply (cayley_contDiffOn Complex.I).comp (contDiffOn_id.pow 2)
  intro z hz
  simp only [Metric.mem_ball, dist_zero_right, norm_pow, id_eq] at *
  nlinarith [norm_nonneg z]

def SpecialPeriods.localThree (z : ℂ) : PeriodPoint :=
  sectionThree (tauThree z)

def SpecialPeriods.localFour (z : ℂ) : PeriodPoint :=
  sectionFour (tauFour z)

theorem SpecialPeriods.localThree_admissible {z : ℂ} (hz : ‖z‖ < 1) : (localThree z).Admissible :=
  sectionThree_admissible (tauThree_im_pos hz)

theorem SpecialPeriods.localFour_admissible {z : ℂ} (hz : ‖z‖ < 1) : (localFour z).Admissible :=
  sectionFour_admissible (tauFour_im_pos hz)

theorem SpecialPeriods.localThree_rotate {z : ℂ} (hz : ‖z‖ < 1) :
    localThree (rotateThree z) = (localThree z).step₁ := by
  rw [localThree, tauThree_rotate hz]
  exact (sectionThree_step _ (tauThree_ne_zero hz)).symm

theorem SpecialPeriods.localFour_rotate {z : ℂ} (hz : ‖z‖ < 1) :
    localFour (rotateFour z) = (localFour z).step₂ := by
  rw [localFour, tauFour_rotate hz]
  exact (sectionFour_step _ (tauFour_ne_zero hz)).symm

def SpecialPeriods.unitDisc : TopologicalSpace.Opens ℂ :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

abbrev SpecialPeriods.Disc :=
  unitDisc

theorem SpecialPeriods.disc_norm_lt_one (z : Disc) : ‖(z : ℂ)‖ < 1 := by
  simpa [unitDisc] using z.property

theorem SpecialPeriods.tauThree_holomorphic :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : Disc => tauThree z) :=
  tauThree_contDiffOn.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun z => z.property)

theorem SpecialPeriods.tauFour_holomorphic :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : Disc => tauFour z) :=
  tauFour_contDiffOn.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun z => z.property)

def SpecialPeriods.threePeriodMap : HolomorphicPeriodMap ℂ Disc
    where
  point z := ⟨localThree z, localThree_admissible (disc_norm_lt_one z)⟩
  holomorphic_tau := tauThree_holomorphic
  holomorphic_mu := (contMDiff_const.sub tauThree_holomorphic).div_const 3
  holomorphic_beta := ((contMDiff_const.mul tauThree_holomorphic).div_const 3).sub contMDiff_const

def SpecialPeriods.fourPeriodMap : HolomorphicPeriodMap ℂ Disc
    where
  point z := ⟨localFour z, localFour_admissible (disc_norm_lt_one z)⟩
  holomorphic_tau := tauFour_holomorphic
  holomorphic_mu := (contMDiff_const.sub tauFour_holomorphic).div_const 2
  holomorphic_beta := ((contMDiff_const.mul tauFour_holomorphic).div_const 2).sub contMDiff_const

def SpecialPeriods.discZero : Disc :=
  ⟨0, by simp [unitDisc]⟩

@[simp]
theorem SpecialPeriods.discZero_val : (discZero : ℂ) = 0 :=
  rfl

def SpecialPeriods.discScalar (c : ℂ) (hc : ‖c‖ = 1) (z : Disc) : Disc :=
  ⟨c * z, by
    have hn : ‖c * (z : ℂ)‖ < 1 := by simpa [norm_mul, hc] using disc_norm_lt_one z
    simpa [unitDisc] using hn⟩

@[simp]
theorem SpecialPeriods.discScalar_val (c : ℂ) (hc : ‖c‖ = 1) (z : Disc) :
    (discScalar c hc z : ℂ) = c * z :=
  rfl

theorem SpecialPeriods.discScalar_holomorphic (c : ℂ) (hc : ‖c‖ = 1) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (discScalar c hc) := by
  intro z
  have he :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : Disc => (discScalar c hc w : ℂ)) z ↔
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (discScalar c hc) z :=
    ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..
  exact he.mp ((contMDiff_const.mul contMDiff_subtype_val) z)

theorem SpecialPeriods.discScalar_iterate_val (c : ℂ) (hc : ‖c‖ = 1) (n : ℕ) (z : Disc) :
    ((discScalar c hc)^[n] z : ℂ) = c ^ n * z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', discScalar_val, ih, pow_succ']
    rw [mul_assoc]

def SpecialPeriods.discRotateThree : Disc → Disc :=
  discScalar (-rho) (by simpa using norm_rho)

def SpecialPeriods.discRotateFour : Disc → Disc :=
  discScalar (-Complex.I) (by simp)

theorem SpecialPeriods.discRotateThree_holomorphic :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω discRotateThree :=
  discScalar_holomorphic _ _

theorem SpecialPeriods.discRotateFour_holomorphic : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω discRotateFour :=
  discScalar_holomorphic _ _

theorem SpecialPeriods.discRotateThree_cube (z : Disc) :
    discRotateThree (discRotateThree (discRotateThree z)) = z :=
  Subtype.ext (rotateThree_cube z)

theorem SpecialPeriods.discRotateFour_fourth (z : Disc) :
    discRotateFour (discRotateFour (discRotateFour (discRotateFour z))) = z :=
  Subtype.ext (rotateFour_fourth z)

theorem SpecialPeriods.discRotateThree_iterate_order : discRotateThree^[3] = id := by
  funext z
  exact discRotateThree_cube z

theorem SpecialPeriods.discRotateFour_iterate_order : discRotateFour^[4] = id := by
  funext z
  exact discRotateFour_fourth z

def SpecialPeriods.threeRotation : Diffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Disc Disc ω
    where
  toFun := discRotateThree
  invFun := discRotateThree ∘ discRotateThree
  left_inv := discRotateThree_cube
  right_inv := discRotateThree_cube
  contMDiff_toFun := discRotateThree_holomorphic
  contMDiff_invFun := discRotateThree_holomorphic.comp discRotateThree_holomorphic

def SpecialPeriods.fourRotation : Diffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Disc Disc ω
    where
  toFun := discRotateFour
  invFun := discRotateFour ∘ discRotateFour ∘ discRotateFour
  left_inv := discRotateFour_fourth
  right_inv := discRotateFour_fourth
  contMDiff_toFun := discRotateFour_holomorphic
  contMDiff_invFun :=
    discRotateFour_holomorphic.comp (discRotateFour_holomorphic.comp discRotateFour_holomorphic)

theorem SpecialPeriods.neg_rho_pow_ne_one {n : ℕ} (hn : 0 < n) (hn' : n < 3) : (-rho) ^ n ≠ 1 := by
  interval_cases n
  · simp only [pow_one]
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.neg_im, Complex.one_im] at hh
    linarith [rho_im_pos]
  · rw [neg_sq, rho_sq]
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at hh
    linarith [rho_im_pos]

theorem SpecialPeriods.neg_I_pow_ne_one {n : ℕ} (hn : 0 < n) (hn' : n < 4) :
    (-Complex.I) ^ n ≠ 1 := by
  interval_cases n
  · intro he
    have hh := congrArg Complex.im he
    norm_num at hh
  · norm_num
  · intro he
    have hh := congrArg Complex.im he
    norm_num [pow_succ] at hh

theorem SpecialPeriods.discScalar_iterate_fixed_iff (c : ℂ) (hc : ‖c‖ = 1) (n : ℕ)
    (hn : c ^ n ≠ 1) (z : Disc) : (discScalar c hc)^[n] z = z ↔ z = discZero := by
  constructor
  · intro he
    apply Subtype.ext
    have hv := congrArg Subtype.val he
    rw [discScalar_iterate_val] at hv
    by_contra hz
    apply hn
    exact mul_right_cancel₀ hz (by simpa using hv)
  · intro he
    subst z
    apply Subtype.ext
    rw [discScalar_iterate_val]
    simp

theorem SpecialPeriods.discRotateThree_iterate_fixed_iff (n : ℕ) (hn : 0 < n) (hn' : n < 3)
    (z : Disc) : discRotateThree^[n] z = z ↔ z = discZero :=
  discScalar_iterate_fixed_iff _ _ n (neg_rho_pow_ne_one hn hn') z

theorem SpecialPeriods.discRotateFour_iterate_fixed_iff (n : ℕ) (hn : 0 < n) (hn' : n < 4)
    (z : Disc) : discRotateFour^[n] z = z ↔ z = discZero :=
  discScalar_iterate_fixed_iff _ _ n (neg_I_pow_ne_one hn hn') z

theorem SpecialPeriods.threePeriodMap_rotate (z : Disc) :
    threePeriodMap.point (discRotateThree z) = (threePeriodMap.point z).step₁ :=
  Subtype.ext (localThree_rotate (disc_norm_lt_one z))

theorem SpecialPeriods.fourPeriodMap_rotate (z : Disc) :
    fourPeriodMap.point (discRotateFour z) = (fourPeriodMap.point z).step₂ :=
  Subtype.ext (localFour_rotate (disc_norm_lt_one z))

theorem SpecialPeriods.threePeriodMap_matrix_covariance (z : Disc) :
    (threePeriodMap.point (discRotateThree z)).val.matrix * A₁.map (Int.castRingHom ℂ) =
      (threePeriodMap.point z).val.R₁ * (threePeriodMap.point z).val.matrix := by
  rw [threePeriodMap_rotate]
  change (threePeriodMap.point z).val.step₁.matrix * _ = _
  rw [PeriodPoint.step₁_matrix _
      ((threePeriodMap.point z).val.τ_ne_zero (threePeriodMap.point z).property.1),
    Matrix.mul_assoc]
  have h : (T₁.map (Int.castRingHom ℂ)).transpose * A₁.map (Int.castRingHom ℂ) = 1 := by
    change T₁.transpose.map (Int.castRingHom ℂ) * A₁.map (Int.castRingHom ℂ) = 1
    rw [← Matrix.map_mul, show T₁.transpose * A₁ = 1 by decide]
    simp
  rw [h, Matrix.mul_one]

theorem SpecialPeriods.fourPeriodMap_matrix_covariance (z : Disc) :
    (fourPeriodMap.point (discRotateFour z)).val.matrix * A₂.map (Int.castRingHom ℂ) =
      (fourPeriodMap.point z).val.R₂ * (fourPeriodMap.point z).val.matrix := by
  rw [fourPeriodMap_rotate]
  change (fourPeriodMap.point z).val.step₂.matrix * _ = _
  rw [PeriodPoint.step₂_matrix _
      ((fourPeriodMap.point z).val.τ_ne_zero (fourPeriodMap.point z).property.1),
    Matrix.mul_assoc]
  have h : (T₂.map (Int.castRingHom ℂ)).transpose * A₂.map (Int.castRingHom ℂ) = 1 := by
    change T₂.transpose.map (Int.castRingHom ℂ) * A₂.map (Int.castRingHom ℂ) = 1
    rw [← Matrix.map_mul, show T₂.transpose * A₂ = 1 by decide]
    simp
  rw [h, Matrix.mul_one]

def Elliptic.familyPeriods (j : Kind) : HolomorphicPeriodMap ℂ SpecialPeriods.Disc :=
  match j with
  | .three => SpecialPeriods.threePeriodMap
  | .four => SpecialPeriods.fourPeriodMap

def Elliptic.familyRotation (j : Kind) :
    Diffeomorph (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) SpecialPeriods.Disc
      SpecialPeriods.Disc ω :=
  match j with
  | .three => SpecialPeriods.threeRotation
  | .four => SpecialPeriods.fourRotation

theorem Elliptic.familyRotation_iterate_order (j : Kind) : (familyRotation j)^[j.order] = id := by
  cases j
  · exact SpecialPeriods.discRotateThree_iterate_order
  · exact SpecialPeriods.discRotateFour_iterate_order

abbrev Elliptic.Family (j : Kind) :=
  (familyPeriods j).TotalSpace

abbrev Elliptic.FamilyModel :=
  ℂ × ComplexPlane₂

@[instance_reducible]
def Elliptic.familyCoveringChartedSpace :
    ChartedSpace FamilyModel (SpecialPeriods.Disc × ComplexPlane₂) :=
  inferInstanceAs (ChartedSpace (ModelProd ℂ ComplexPlane₂) (SpecialPeriods.Disc × ComplexPlane₂))

attribute [local instance] Elliptic.familyCoveringChartedSpace in
theorem Elliptic.familyCoveringManifold :
    IsManifold (modelWithCornersSelf ℂ FamilyModel) ω (SpecialPeriods.Disc × ComplexPlane₂) := by
  rw [modelWithCornersSelf_prod]
  exact
    IsManifold.prod (I := modelWithCornersSelf ℂ ℂ) (I' := modelWithCornersSelf ℂ ComplexPlane₂)
      SpecialPeriods.Disc ComplexPlane₂

attribute [local instance] Elliptic.familyCoveringChartedSpace Elliptic.familyCoveringManifold in
theorem Elliptic.familyPeriodEquiv_matrix (j : Kind) (z : SpecialPeriods.Disc)
    (x : RealCoordinates) :
    (familyPeriods j).periodEquiv z x =
      ((familyPeriods j).point z).val.matrix *ᵥ (fun i => (x i : ℂ)) := by
  rw [HolomorphicPeriodMap.periodEquiv_coordinates]
  ext i
  fin_cases i <;> simp [PeriodPoint.matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

attribute [local instance] Elliptic.familyCoveringChartedSpace Elliptic.familyCoveringManifold in
theorem Elliptic.familyPeriods_matrix_covariance (j : Kind) (z : SpecialPeriods.Disc) :
    ((familyPeriods j).point (familyRotation j z)).val.matrix * j.matrix.map (Int.castRingHom ℂ) =
      linearMatrix j ((familyPeriods j).point z) * ((familyPeriods j).point z).val.matrix := by
  cases j
  · exact SpecialPeriods.threePeriodMap_matrix_covariance z
  · exact SpecialPeriods.fourPeriodMap_matrix_covariance z

attribute [local instance] Elliptic.familyCoveringChartedSpace Elliptic.familyCoveringManifold in
theorem Elliptic.familyPeriodEquiv_flatLinear (j : Kind) (z : SpecialPeriods.Disc)
    (x : RealCoordinates) :
    (familyPeriods j).periodEquiv (familyRotation j z) (flatLinear j x) =
      linearMatrix j ((familyPeriods j).point z) *ᵥ (familyPeriods j).periodEquiv z x := by
  rw [familyPeriodEquiv_matrix, flatLinear_complexCast, Matrix.mulVec_mulVec,
    familyPeriodEquiv_matrix, Matrix.mulVec_mulVec, familyPeriods_matrix_covariance]

attribute [local instance] Elliptic.familyCoveringChartedSpace Elliptic.familyCoveringManifold in
theorem Elliptic.familyPeriodEquiv_symm_linearMatrix (j : Kind) (z : SpecialPeriods.Disc)
    (w : ComplexPlane₂) :
    ((familyPeriods j).periodEquiv (familyRotation j z)).symm
        (linearMatrix j ((familyPeriods j).point z) *ᵥ w) =
      flatLinear j (((familyPeriods j).periodEquiv z).symm w) := by
  apply ((familyPeriods j).periodEquiv (familyRotation j z)).injective
  rw [LinearEquiv.apply_symm_apply, familyPeriodEquiv_flatLinear, LinearEquiv.apply_symm_apply]

attribute [local instance] Elliptic.familyCoveringChartedSpace Elliptic.familyCoveringManifold in
def Elliptic.familyPermutation (j : Kind) (v : PeriodLattice) : Equiv.Perm (Family j) :=
  (familyRotation j).toEquiv.prodCongr (flatTorusAffine j v).toEquiv

attribute [local instance] Elliptic.familyCoveringChartedSpace Elliptic.familyCoveringManifold in
@[simp]
theorem Elliptic.familyPermutation_apply (j : Kind) (v : PeriodLattice) (x : Family j) :
    familyPermutation j v x = (familyRotation j x.1, flatTorusAffine j v x.2) :=
  rfl

attribute [local instance] Elliptic.familyCoveringChartedSpace Elliptic.familyCoveringManifold in
def Elliptic.familyLift (j : Kind) (v : PeriodLattice) (x : SpecialPeriods.Disc × ComplexPlane₂) :
    SpecialPeriods.Disc × ComplexPlane₂ :=
  (familyRotation j x.1,
    linearMatrix j ((familyPeriods j).point x.1) *ᵥ x.2 +
      (familyPeriods j).periodEquiv (familyRotation j x.1) ((1 / (j.order : ℝ)) • realCast v))

attribute [local instance] Elliptic.familyCoveringChartedSpace Elliptic.familyCoveringManifold in
theorem Elliptic.familyLift_quotientMap (j : Kind) (v : PeriodLattice)
    (x : SpecialPeriods.Disc × ComplexPlane₂) :
    (familyPeriods j).quotientMap (familyLift j v x) =
      familyPermutation j v ((familyPeriods j).quotientMap x) := by
  change
    (familyRotation j x.1,
        standardLattice.mkQ
          (((familyPeriods j).periodEquiv (familyRotation j x.1)).symm
            (linearMatrix j ((familyPeriods j).point x.1) *ᵥ x.2 +
              (familyPeriods j).periodEquiv (familyRotation j x.1)
                ((1 / (j.order : ℝ)) • realCast v)))) =
      (familyRotation j x.1,
        flatTorusAffine j v (standardLattice.mkQ (((familyPeriods j).periodEquiv x.1).symm x.2)))
  rw [flatTorusAffine_mkQ, map_add, LinearEquiv.symm_apply_apply,
    familyPeriodEquiv_symm_linearMatrix]
  rfl

attribute [local instance] Elliptic.familyCoveringChartedSpace Elliptic.familyCoveringManifold in
theorem Elliptic.familyLinearLift_holomorphic (j : Kind) :
    ContMDiff (modelWithCornersSelf ℂ FamilyModel) (modelWithCornersSelf ℂ ComplexPlane₂) ω
      (fun x : SpecialPeriods.Disc × ComplexPlane₂ =>
        linearMatrix j ((familyPeriods j).point x.1) *ᵥ x.2) := by
  have hf :
    ContMDiff (modelWithCornersSelf ℂ FamilyModel) (modelWithCornersSelf ℂ ℂ) ω
      (Prod.fst : SpecialPeriods.Disc × ComplexPlane₂ → SpecialPeriods.Disc) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hs :
    ContMDiff (modelWithCornersSelf ℂ FamilyModel) (modelWithCornersSelf ℂ ComplexPlane₂) ω
      (Prod.snd : SpecialPeriods.Disc × ComplexPlane₂ → ComplexPlane₂) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hτ := (familyPeriods j).holomorphic_tau.comp hf
  have hμ := (familyPeriods j).holomorphic_mu.comp hf
  have hτ0 : ∀ x : SpecialPeriods.Disc × ComplexPlane₂, ((familyPeriods j).point x.1).val.τ ≠ 0 :=
    fun x => ((familyPeriods j).point x.1).val.τ_ne_zero ((familyPeriods j).point x.1).property.1
  have h₀ := (contMDiff_pi_space.mp hs) 0
  have h₁ := (contMDiff_pi_space.mp hs) 1
  cases j
  · apply contMDiff_pi_space.mpr
    intro i
    fin_cases i
    · convert (((contMDiff_const (c := (-1 : ℂ))).div₀ hτ hτ0).mul h₀) using 1
      funext x
      simp [linearMatrix, PeriodPoint.R₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Function.comp_def]
    · convert (((((contMDiff_const (c := (1 : ℂ))).sub hμ).div₀ hτ hτ0).mul h₀).add h₁) using 1
      funext x
      simp [linearMatrix, PeriodPoint.R₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Function.comp_def]
  · apply contMDiff_pi_space.mpr
    intro i
    fin_cases i
    · convert (((contMDiff_const (c := (1 : ℂ))).div₀ hτ hτ0).mul h₀) using 1
      funext x
      simp [linearMatrix, PeriodPoint.R₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Function.comp_def]
    · convert (((hμ.neg.div₀ hτ hτ0).mul h₀).add h₁) using 1
      funext x
      simp [linearMatrix, PeriodPoint.R₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Function.comp_def]

attribute [local instance] Elliptic.familyCoveringChartedSpace Elliptic.familyCoveringManifold in
theorem Elliptic.familyLift_holomorphic (j : Kind) (v : PeriodLattice) :
    ContMDiff (modelWithCornersSelf ℂ FamilyModel) (modelWithCornersSelf ℂ FamilyModel) ω
      (familyLift j v) := by
  have hf :
    ContMDiff (modelWithCornersSelf ℂ FamilyModel) (modelWithCornersSelf ℂ ℂ) ω
      (fun x : SpecialPeriods.Disc × ComplexPlane₂ => familyRotation j x.1) := by
    rw [modelWithCornersSelf_prod]
    exact (familyRotation j).contMDiff_toFun.comp contMDiff_fst
  have hw :=
    (familyLinearLift_holomorphic j).add
      (((familyPeriods j).holomorphic_periodEquiv_const ((1 / (j.order : ℝ)) • realCast v)).comp
        hf)
  rw [modelWithCornersSelf_prod] at hf hw ⊢
  exact hf.prodMk hw

attribute [local instance] Elliptic.familyCoveringChartedSpace Elliptic.familyCoveringManifold in
theorem Elliptic.familyPermutation_holomorphic (j : Kind) (v : PeriodLattice) :
    letI := (familyPeriods j).totalChartedSpace
    ContMDiff (modelWithCornersSelf ℂ FamilyModel) (modelWithCornersSelf ℂ FamilyModel) ω
      (familyPermutation j v) := by
  let := (familyPeriods j).coveringAction
  let := (familyPeriods j).totalChartedSpace
  apply
    CoveringQuotient.contMDiff_of_comp (E := FamilyModel) (familyPeriods j).quotientCoveringMap
      (modelWithCornersSelf ℂ FamilyModel) ω
  have h := ((familyPeriods j).quotientMap_holomorphic).comp (familyLift_holomorphic j v)
  convert! h using 1
  funext x
  exact (familyLift_quotientMap j v x).symm

theorem Elliptic.LogGauge.exponential_neg_one_third :
    CuspUniformization.exponential (-(1 / (3 : ℂ))) = -SpecialPeriods.rho := by
  have hρ : Complex.exp ((Real.pi : ℂ) / 3 * Complex.I) = SpecialPeriods.rho := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using SpecialPeriods.rho_eq_exp.symm
  rw [CuspUniformization.exponential,
    show
      (2 * Real.pi * Complex.I : ℂ) * -(1 / 3) =
        (Real.pi : ℂ) / 3 * Complex.I - Real.pi * Complex.I
      by ring,
    Complex.exp_sub_pi_mul_I, hρ]

theorem Elliptic.LogGauge.exponential_neg_one_fourth :
    CuspUniformization.exponential (-(1 / (4 : ℂ))) = -Complex.I := by
  rw [CuspUniformization.exponential,
    show (2 * Real.pi * Complex.I : ℂ) * -(1 / 4) = -(Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_neg_pi_div_two_mul_I]

theorem Elliptic.LogGauge.familyRotation_val_exponential (j : Elliptic.Kind)
    (z : SpecialPeriods.Disc) :
    (Elliptic.familyRotation j z : ℂ) =
      CuspUniformization.exponential (-(1 / (j.order : ℂ))) * (z : ℂ) := by
  cases j
  · change
      -SpecialPeriods.rho * (z : ℂ) = CuspUniformization.exponential (-(1 / (3 : ℂ))) * (z : ℂ)
    rw [exponential_neg_one_third]
  · change -Complex.I * (z : ℂ) = CuspUniformization.exponential (-(1 / (4 : ℂ))) * (z : ℂ)
    rw [exponential_neg_one_fourth]

theorem Elliptic.LogGauge.familyRotation_ne_zero (j : Elliptic.Kind) (z : SpecialPeriods.Disc)
    (hz : (z : ℂ) ≠ 0) : (Elliptic.familyRotation j z : ℂ) ≠ 0 := by
  rw [familyRotation_val_exponential]
  exact mul_ne_zero (CuspUniformization.exponential_ne_zero _) hz

theorem Elliptic.LogGauge.familyRotation_logarithms (j : Elliptic.Kind) (z : SpecialPeriods.Disc)
    (s r : ℂ) (hs : CuspUniformization.exponential s = (z : ℂ))
    (hr : CuspUniformization.exponential r = (Elliptic.familyRotation j z : ℂ)) :
    ∃ n : ℤ, r = s - 1 / (j.order : ℂ) + n := by
  apply (CuspUniformization.exponential_eq_iff r (s - 1 / (j.order : ℂ))).mp
  rw [hr, familyRotation_val_exponential, sub_eq_add_neg, CuspUniformization.exponential_add, hs]
  exact mul_comm _ _

theorem Elliptic.LogGauge.logarithm_familyRotation (j : Elliptic.Kind) (z : SpecialPeriods.Disc)
    (hz : (z : ℂ) ≠ 0) :
    ∃ n : ℤ,
      CuspUniformization.logarithm (Elliptic.familyRotation j z : ℂ) =
        CuspUniformization.logarithm (z : ℂ) - 1 / (j.order : ℂ) + n :=
  familyRotation_logarithms j z _ _ (CuspUniformization.exponential_logarithm hz)
    (CuspUniformization.exponential_logarithm (familyRotation_ne_zero j z hz))


@[instance_reducible]
def Elliptic.CyclicAction.action {M : Type*} {m : ℕ} [NeZero m] (σ : Equiv.Perm M)
    (hσ : σ ^ m = 1) : MulAction (Multiplicative (ZMod m)) M
    where
  smul g x := (σ ^ g.toAdd.val) x
  one_smul
    x := by
    change (σ ^ (0 : ZMod m).val) x = x
    simp
  mul_smul g h
    x := by
    change (σ ^ (g.toAdd + h.toAdd).val) x = (σ ^ g.toAdd.val) ((σ ^ h.toAdd.val) x)
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hσ, pow_add]
    rfl


theorem Elliptic.CyclicAction.smul_eq_iterate {M : Type*} {m : ℕ} [NeZero m] (σ : Equiv.Perm M)
    (hσ : σ ^ m = 1) (g : Multiplicative (ZMod m)) (x : M) :
    letI := action σ hσ
    g • x = (σ : M → M)^[g.toAdd.val] x := by
  change (σ ^ g.toAdd.val) x = _
  rw [Equiv.Perm.coe_pow]

theorem Elliptic.CyclicAction.ofAdd_natCast_smul {M : Type*} {m : ℕ} [NeZero m] (σ : Equiv.Perm M)
    (hσ : σ ^ m = 1) (r : ℕ) (x : M) :
    letI := action σ hσ
    Multiplicative.ofAdd (r : ZMod m) • x = (σ : M → M)^[r] x := by
  change (σ ^ (r : ZMod m).val) x = _
  rw [ZMod.val_natCast, ← pow_eq_pow_mod r hσ, Equiv.Perm.coe_pow]


theorem Elliptic.CyclicAction.isCancelSMul {M : Type*} {m : ℕ} [NeZero m] (σ : Equiv.Perm M)
    (hσ : σ ^ m = 1) (hfree : ∀ r : ℕ, 0 < r → r < m → ∀ x : M, (σ : M → M)^[r] x ≠ x) :
    letI := action σ hσ
    IsCancelSMul (Multiplicative (ZMod m)) M := by
  let := action σ hσ
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro g x hx
  have hval : g.toAdd.val = 0 := by
    by_contra hval
    exact
      hfree g.toAdd.val (Nat.pos_of_ne_zero hval) (ZMod.val_lt _) x
        ((smul_eq_iterate σ hσ g x).symm.trans hx)
  apply Multiplicative.ext
  exact (ZMod.val_eq_zero _).mp hval

theorem Elliptic.CyclicAction.isCancelSMul_iff {M : Type*} {m : ℕ} [NeZero m] (σ : Equiv.Perm M)
    (hσ : σ ^ m = 1) :
    letI := action σ hσ
    IsCancelSMul (Multiplicative (ZMod m)) M ↔
      ∀ r : ℕ, 0 < r → r < m → ∀ x : M, (σ : M → M)^[r] x ≠ x := by
  let := action σ hσ
  constructor
  · intro hcancel r hr hrm x hx
    let := hcancel
    have hg : Multiplicative.ofAdd (r : ZMod m) = (1 : Multiplicative (ZMod m)) :=
      IsCancelSMul.eq_one_of_smul ((ofAdd_natCast_smul σ hσ r x).trans hx)
    have hz : (r : ZMod m) = 0 := congrArg Multiplicative.toAdd hg
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hrm, ZMod.val_zero] at hv
    omega
  · exact isCancelSMul σ hσ

theorem Elliptic.CyclicAction.continuousConstSMul {M : Type*} {m : ℕ} [NeZero m]
    [TopologicalSpace M] (σ : Equiv.Perm M) (hσ : σ ^ m = 1) (hcont : Continuous (σ : M → M)) :
    letI := action σ hσ
    ContinuousConstSMul (Multiplicative (ZMod m)) M := by
  let := action σ hσ
  refine ⟨fun g => ?_⟩
  simpa only [smul_eq_iterate σ hσ] using hcont.iterate g.toAdd.val

theorem Elliptic.CyclicAction.smul_contMDiff {M : Type*} {m : ℕ} [NeZero m] {𝕜 E H : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} [TopologicalSpace M] [ChartedSpace H M]
    (σ : Equiv.Perm M) (hσ : σ ^ m = 1) (hreg : ContMDiff I I n (σ : M → M))
    (g : Multiplicative (ZMod m)) :
    letI := action σ hσ
    ContMDiff I I n (fun x : M => g • x) := by
  let := action σ hσ
  simpa only [smul_eq_iterate σ hσ] using hreg.iterate g.toAdd.val

abbrev Elliptic.FiniteQuotient.Space (G M : Type*) [Group G] [MulAction G M] :=
  MulAction.orbitRel.Quotient G M

def Elliptic.FiniteQuotient.project (G M : Type*) [Group G] [MulAction G M] : M → Space G M :=
  Quotient.mk (MulAction.orbitRel G M)

theorem Elliptic.FiniteQuotient.project_surjective (G M : Type*) [Group G] [MulAction G M] :
    Function.Surjective (project G M) :=
  Quotient.mk_surjective


theorem Elliptic.FiniteQuotient.project_isQuotientMap (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace M] : Topology.IsQuotientMap (project G M) :=
  isQuotientMap_quotient_mk'

theorem Elliptic.FiniteQuotient.project_continuous (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace M] : Continuous (project G M) :=
  (project_isQuotientMap G M).continuous

theorem Elliptic.FiniteQuotient.project_isOpenQuotientMap (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace M] [ContinuousConstSMul G M] : IsOpenQuotientMap (project G M) :=
  MulAction.isOpenQuotientMap_quotientMk


theorem Elliptic.FiniteQuotient.spaceSecondCountableTopology (G M : Type*) [Group G]
    [MulAction G M] [TopologicalSpace M] [SecondCountableTopology M] [ContinuousConstSMul G M] :
    SecondCountableTopology (Space G M) :=
  (project_isQuotientMap G M).secondCountableTopology (project_isOpenQuotientMap G M).isOpenMap

theorem Elliptic.FiniteQuotient.spaceT2Space (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace M] [Finite G] [LocallyCompactSpace M] [T2Space M]
    [ContinuousConstSMul G M] : T2Space (Space G M) :=
  inferInstance

theorem Elliptic.FiniteQuotient.project_isQuotientCoveringMap (G M : Type*) [Group G]
    [MulAction G M] [TopologicalSpace M] [Finite G] [LocallyCompactSpace M] [T2Space M]
    [ContinuousConstSMul G M] [IsCancelSMul G M] : IsQuotientCoveringMap (project G M) G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul


@[instance_reducible]
def Elliptic.FiniteQuotient.chartedSpace (G M : Type*) [Group G] [MulAction G M] {E : Type*}
    [NormedAddCommGroup E] [TopologicalSpace M] [ChartedSpace E M] [Finite G]
    [LocallyCompactSpace M] [T2Space M] [ContinuousConstSMul G M] [IsCancelSMul G M] :
    ChartedSpace E (Space G M) :=
  CoveringQuotient.chartedSpace (E := E) (project_isQuotientCoveringMap G M)

theorem Elliptic.FiniteQuotient.project_holomorphic (G M : Type*) [Group G] [MulAction G M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [Finite G] [LocallyCompactSpace M] [T2Space M] [ContinuousConstSMul G M] [IsCancelSMul G M]
    [IsManifold (modelWithCornersSelf ℂ E) ω M]
    (hG :
      ∀ g : G,
        ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω (fun x : M => g • x)) :
    letI := chartedSpace (E := E) G M
    ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ω (project G M) :=
  CoveringQuotient.contMDiff_project (project_isQuotientCoveringMap G M) ω hG

instance Elliptic.instLocal2 (j : Kind) : NeZero j.order :=
  ⟨Nat.ne_of_gt j.order_pos⟩

abbrev Elliptic.CyclicGroup (j : Kind) :=
  Multiplicative (ZMod j.order)


theorem Elliptic.pow_mem_unitDisc_iff (m : ℕ) (hm : 0 < m) (z : ℂ) :
    z ^ m ∈ SpecialPeriods.unitDisc ↔ z ∈ SpecialPeriods.unitDisc := by
  change Dist.dist (z ^ m) 0 < 1 ↔ Dist.dist z 0 < 1
  rw [dist_zero_right, dist_zero_right, norm_pow]
  exact pow_lt_one_iff_of_nonneg (norm_nonneg z) hm.ne'

theorem Elliptic.complexPower_preimage_unitDisc (m : ℕ) (hm : 0 < m) :
    (fun z : ℂ => z ^ m) ⁻¹' (SpecialPeriods.unitDisc : Set ℂ) =
      (SpecialPeriods.unitDisc : Set ℂ) := by
  ext z
  exact pow_mem_unitDisc_iff m hm z

def Elliptic.discPower (m : ℕ) (hm : 0 < m) (z : SpecialPeriods.Disc) : SpecialPeriods.Disc :=
  ⟨(z : ℂ) ^ m, (pow_mem_unitDisc_iff m hm z).mpr z.property⟩

@[simp]
theorem Elliptic.discPower_coe (m : ℕ) (hm : 0 < m) (z : SpecialPeriods.Disc) :
    (discPower m hm z : ℂ) = (z : ℂ) ^ m :=
  rfl

theorem Elliptic.discPower_holomorphic (m : ℕ) (hm : 0 < m) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (discPower m hm) := by
  intro z
  have he :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : SpecialPeriods.Disc => (discPower m hm w : ℂ)) z ↔
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (discPower m hm) z :=
    ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..
  exact he.mp ((contMDiff_subtype_val.pow m) z)

theorem Elliptic.discPower_continuous (m : ℕ) (hm : 0 < m) : Continuous (discPower m hm) :=
  (discPower_holomorphic m hm).continuous

theorem Elliptic.discPower_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (discPower m hm) := by
  intro w
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w : ℂ) hm
  have hmem : z ∈ SpecialPeriods.unitDisc := (pow_mem_unitDisc_iff m hm z).mp (hz ▸ w.property)
  exact ⟨⟨z, hmem⟩, Subtype.ext hz⟩

theorem Elliptic.complexPower_isProperMap (m : ℕ) (hm : 0 < m) :
    IsProperMap (fun z : ℂ => z ^ m) := by
  have hp : 0 < (Polynomial.X ^ m : Polynomial ℂ).degree := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast hm
  simpa only [Polynomial.eval_X_pow] using (Polynomial.X ^ m : Polynomial ℂ).isProperMap_eval hp

theorem Elliptic.discPower_isProperMap (m : ℕ) (hm : 0 < m) : IsProperMap (discPower m hm) := by
  let e : SpecialPeriods.Disc ≃ₜ ((fun z : ℂ => z ^ m) ⁻¹' (SpecialPeriods.unitDisc : Set ℂ)) :=
    Homeomorph.setCongr (complexPower_preimage_unitDisc m hm).symm
  have hp :=
    ((complexPower_isProperMap m hm).restrictPreimage (SpecialPeriods.unitDisc : Set ℂ)).comp
      e.isProperMap
  have he :
    (SpecialPeriods.unitDisc : Set ℂ).restrictPreimage (fun z : ℂ => z ^ m) ∘ e =
      discPower m hm := by
    funext z
    rfl
  rwa [he] at hp

def Elliptic.discZero : SpecialPeriods.Disc :=
  ⟨0, by simp [SpecialPeriods.unitDisc]⟩


theorem Elliptic.familyPermutation_iterate (j : Kind) (v : PeriodLattice) (r : ℕ) (x : Family j) :
    (familyPermutation j v)^[r] x = ((familyRotation j)^[r] x.1, (flatTorusAffine j v)^[r] x.2) :=
  by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, familyPermutation_apply]

theorem Elliptic.familyPermutation_pow_apply (j : Kind) (v : PeriodLattice) (r : ℕ) (x : Family j) :
    (familyPermutation j v ^ r) x = ((familyRotation j)^[r] x.1, (flatTorusAffine j v)^[r] x.2) :=
  by
  rw [Equiv.Perm.coe_pow]
  exact familyPermutation_iterate j v r x

theorem Elliptic.familyPermutation_pow_order (j : Kind) (v : PeriodLattice) (hv : j.matrix *ᵥ v = v) :
    familyPermutation j v ^ j.order = 1 := by
  apply Equiv.ext
  intro x
  rw [familyPermutation_pow_apply, familyRotation_iterate_order,
    flatTorusAffine_iterate_order j v hv]
  rfl

theorem Elliptic.familyPermutation_pow_ne (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v)
    (r : ℕ) (hr : 0 < r) (hrm : r < j.order) (x : Family j) : (familyPermutation j v ^ r) x ≠ x :=
  by
  intro hx
  rw [familyPermutation_pow_apply] at hx
  exact flatTorusAffine_iterate_ne j v hv r hr hrm x.2 (congrArg Prod.snd hx)

@[simp]
theorem Elliptic.familyRotation_zero (j : Kind) : familyRotation j discZero = discZero := by
  cases j <;> apply Subtype.ext
  · change -SpecialPeriods.rho * (0 : ℂ) = 0
    exact MulZeroClass.mul_zero _
  · change -Complex.I * (0 : ℂ) = 0
    exact MulZeroClass.mul_zero _

theorem Elliptic.familyRotation_iterate_fixed_iff (j : Kind) (r : ℕ) (hr : 0 < r)
    (hrm : r < j.order) (z : SpecialPeriods.Disc) : (familyRotation j)^[r] z = z ↔ z = discZero :=
  by
  cases j
  · exact SpecialPeriods.discRotateThree_iterate_fixed_iff r hr hrm z
  · exact SpecialPeriods.discRotateFour_iterate_fixed_iff r hr hrm z

theorem Elliptic.familyPermutation_free_iff (j : Kind) (v : PeriodLattice) (hv : j.matrix *ᵥ v = v) :
    (∀ r : ℕ, 0 < r → r < j.order → ∀ x : Family j, (familyPermutation j v ^ r) x ≠ x) ↔
      AdmissibleTwist j v := by
  constructor
  · intro hf
    apply (flatTorusPermutation_free_iff j v hv).mp
    intro r hr hrm y hy
    apply hf r hr hrm (discZero, y)
    rw [familyPermutation_pow_apply]
    apply Prod.ext (Function.iterate_fixed (familyRotation_zero j) r)
    simpa only [Equiv.Perm.coe_pow, flatTorusPermutation, Homeomorph.coe_toEquiv] using hy
  · intro ha
    exact familyPermutation_pow_ne j v ha

@[instance_reducible]
def Elliptic.familyAction (j : Kind) (v : PeriodLattice) (hv : j.matrix *ᵥ v = v) :
    MulAction (CyclicGroup j) (Family j) :=
  CyclicAction.action (familyPermutation j v) (familyPermutation_pow_order j v hv)


theorem Elliptic.familyAction_apply (j : Kind) (v : PeriodLattice) (hv : j.matrix *ᵥ v = v)
    (g : CyclicGroup j) (x : Family j) :
    letI := familyAction j v hv
    g • x = ((familyRotation j)^[g.toAdd.val] x.1, (flatTorusAffine j v)^[g.toAdd.val] x.2) :=
  (CyclicAction.smul_eq_iterate (familyPermutation j v) (familyPermutation_pow_order j v hv) g
        x).trans
    (familyPermutation_iterate j v g.toAdd.val x)

theorem Elliptic.familyAction_free_iff (j : Kind) (v : PeriodLattice) (hv : j.matrix *ᵥ v = v) :
    letI := familyAction j v hv
    IsCancelSMul (CyclicGroup j) (Family j) ↔ AdmissibleTwist j v := by
  refine
    (CyclicAction.isCancelSMul_iff (familyPermutation j v)
          (familyPermutation_pow_order j v hv)).trans
      ?_
  simpa only [Equiv.Perm.coe_pow] using familyPermutation_free_iff j v hv

theorem Elliptic.familyAction_free (j : Kind) (v : PeriodLattice) (hv : AdmissibleTwist j v) :
    letI := familyAction j v hv.1
    IsCancelSMul (CyclicGroup j) (Family j) :=
  (familyAction_free_iff j v hv.1).mpr hv


theorem Elliptic.familyAction_continuous (j : Kind) (v : PeriodLattice) (hv : j.matrix *ᵥ v = v) :
    letI := familyAction j v hv
    ContinuousConstSMul (CyclicGroup j) (Family j) := by
  apply
    CyclicAction.continuousConstSMul (familyPermutation j v) (familyPermutation_pow_order j v hv)
  let := (familyPeriods j).totalChartedSpace
  exact (familyPermutation_holomorphic j v).continuous

theorem Elliptic.discPower_familyRotation (j : Kind) (z : SpecialPeriods.Disc) :
    discPower j.order j.order_pos (familyRotation j z) = discPower j.order j.order_pos z := by
  cases j <;> apply Subtype.ext
  · change (-SpecialPeriods.rho * (z : ℂ)) ^ 3 = (z : ℂ) ^ 3
    rw [mul_pow, neg_pow, SpecialPeriods.rho_cube]
    norm_num
  · change (-Complex.I * (z : ℂ)) ^ 4 = (z : ℂ) ^ 4
    norm_num [mul_pow]

theorem Elliptic.discPower_familyRotation_iterate (j : Kind) (r : ℕ) (z : SpecialPeriods.Disc) :
    discPower j.order j.order_pos ((familyRotation j)^[r] z) = discPower j.order j.order_pos z := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', discPower_familyRotation, ih]

theorem Elliptic.familyAction_discPower (j : Kind) (v : PeriodLattice) (hv : j.matrix *ᵥ v = v)
    (g : CyclicGroup j) (x : Family j) :
    letI := familyAction j v hv
    discPower j.order j.order_pos (g • x).1 = discPower j.order j.order_pos x.1 := by
  let := familyAction j v hv
  rw [familyAction_apply]
  exact discPower_familyRotation_iterate j g.toAdd.val x.1

def Elliptic.FiniteQuotient.descend {G M B : Type*} [Group G] [MulAction G M] (f : M → B)
    (hf : ∀ (g : G) (x : M), f (g • x) = f x) : Space G M → B :=
  Quotient.lift f
    (by
      rintro x y ⟨g, hg⟩
      rw [← hg]
      exact hf g y)


theorem Elliptic.FiniteQuotient.descend_surjective {G M B : Type*} [Group G] [MulAction G M]
    (f : M → B) (hf : ∀ (g : G) (x : M), f (g • x) = f x) (hs : Function.Surjective f) :
    Function.Surjective (descend f hf) := by
  intro b
  obtain ⟨x, hx⟩ := hs b
  exact ⟨project G M x, hx⟩


theorem Elliptic.FiniteQuotient.descend_continuous {G M B : Type*} [Group G] [MulAction G M]
    (f : M → B) (hf : ∀ (g : G) (x : M), f (g • x) = f x) [TopologicalSpace M]
    [TopologicalSpace B] (hc : Continuous f) : Continuous (descend f hf) :=
  (project_isQuotientMap G M).continuous_iff.mpr hc

theorem Elliptic.FiniteQuotient.descend_isProperMap {G M B : Type*} [Group G] [MulAction G M]
    (f : M → B) (hf : ∀ (g : G) (x : M), f (g • x) = f x) [TopologicalSpace M]
    [TopologicalSpace B] (hp : IsProperMap f) : IsProperMap (descend f hf) :=
  isProperMap_of_comp_of_surj (project_continuous G M) (descend_continuous f hf hp.continuous) hp
    (project_surjective G M)

instance Elliptic.discLocallyCompact : LocallyCompactSpace SpecialPeriods.Disc :=
  SpecialPeriods.unitDisc.isOpen.locallyCompactSpace


def Elliptic.LogGauge.quotientEquiv (G : Type*) [Group G] {M N : Type*} [MulAction G M]
    [MulAction G N] (e : M ≃ N) (heq : ∀ (g : G) (x : M), e (g • x) = g • e x) :
    Elliptic.FiniteQuotient.Space G M ≃ Elliptic.FiniteQuotient.Space G N :=
  Quotient.congr e
    (by
      intro x y
      change (x ∈ MulAction.orbit G y) ↔ (e x ∈ MulAction.orbit G (e y))
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨g, (heq g y).symm.trans (congrArg e hg)⟩
      · rintro ⟨g, hg⟩
        exact ⟨g, e.injective ((heq g y).trans hg)⟩)


end
