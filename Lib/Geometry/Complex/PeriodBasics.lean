/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Analysis.Calculus.ContDiff.ComplexBasic

/-!
# Complex atlases as data, and two facts of complex calculus

A complex structure on a topological space is packaged as the data `ComplexGeometry.Atlas E X`
of a `ChartedSpace E X` together with `IsManifold 𝓘(ℂ, E) 1 X`. Holomorphy of a map between two
such structures (`Hol`, on a set `HolOn`), real smoothness (`Smooth`), biholomorphy of a
homeomorphism (`Bihol`) and holomorphic submersivity (`Submersive`) are Mathlib's predicates read
with the two charted-space structures installed.

Two facts of complex calculus are recorded: a real-differentiable map is complex-differentiable
exactly when its real derivative is complex linear (`complex_differentiable_iff`), and in finite
dimension a complex-differentiable map is real smooth (`holomorphic_real_smooth`): its derivative
is a circle integral of the map along complex lines, hence continuous, so the map is complex
`C^1` and therefore complex `C^∞`.
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

/-- A complex structure on `X`: a charted space modelled on `E` whose transitions are
holomorphic. -/
structure Atlas (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : Type u) [TopologicalSpace X] where
  charts : ChartedSpace E X
  manifold : letI := charts; IsManifold 𝓘(ℂ, E) 1 X

/-- A map is holomorphic for two charted-space structures. -/
def Hol {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) : Prop :=
  letI := a
  letI := b
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f

/-- A map is holomorphic on a set for two charted-space structures. -/
def HolOn {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) (U : Set X) : Prop :=
  letI := a
  letI := b
  ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f U

/-- A map is real smooth for two charted-space structures. -/
def Smooth {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) : Prop :=
  letI := a
  letI := b
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f

/-- A homeomorphism is biholomorphic: it and its inverse are holomorphic. -/
def Bihol {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X ≃ₜ Y) : Prop :=
  Hol a b f ∧ Hol b a f.symm

/-- A map is a holomorphic submersion for two charted-space structures. -/
def Submersive {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) : Prop :=
  letI := a
  letI := b
  IsSubmersion 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f

/-- A real-differentiable map is complex-differentiable at a point exactly when its real
derivative there is complex linear. -/
theorem complex_differentiable_iff {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℂ f x ↔
      ∃ A : E →L[ℂ] F, A.restrictScalars ℝ = fderiv ℝ f x :=
  differentiableAt_iff_restrictScalars ℝ hf

/-- The derivative of a complex-differentiable map between finite-dimensional spaces is
continuous: in every direction it is a circle integral of the map along a complex line. -/
theorem continuous_fderiv_of_differentiable {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} (hf : Differentiable ℂ f) : Continuous (fderiv ℂ f) := by
  rw [continuous_clm_apply]
  intro v
  have key : (fun x => fderiv ℂ f x v) = fun x =>
      (2 * Real.pi * Complex.I)⁻¹ •
        ∮ t in C(0, 1), (1 / (t - 0) ^ 2) • f (x + t • v) := by
    funext x
    exact ComplexManifold.fderiv_apply_eq_circleIntegral isOpen_univ hf.differentiableOn
      one_pos fun _ _ => mem_univ _
  rw [key]
  refine continuous_const.smul ?_
  show Continuous fun x => ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 1) θ •
    ((1 / (circleMap 0 1 θ - 0) ^ 2) • f (x + circleMap 0 1 θ • v))
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x θ => deriv (circleMap 0 1) θ •
      ((1 / (circleMap 0 1 θ - 0) ^ 2) • f (x + circleMap 0 1 θ • v))) ?_ 0 (2 * Real.pi)
  have hdc : Continuous (deriv (circleMap (0 : ℂ) 1)) := by
    show Continuous fun θ => deriv (circleMap (0 : ℂ) 1) θ
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 1).mul continuous_const
  have hk : Continuous fun θ => (1 / (circleMap (0 : ℂ) 1 θ - 0) ^ 2 : ℂ) := by
    refine Continuous.div continuous_const (by fun_prop) fun θ => ?_
    simp only [sub_zero]
    exact pow_ne_zero _ (circleMap_ne_center one_ne_zero)
  refine (hdc.comp continuous_snd).smul ((hk.comp continuous_snd).smul ?_)
  exact hf.continuous.comp (by fun_prop)

/-- A complex-differentiable map between finite-dimensional spaces is real smooth. -/
theorem holomorphic_real_smooth {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} (hf : Differentiable ℂ f) : ContDiff ℝ ∞ f := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have h1 : ContDiff ℂ 1 f :=
    contDiff_one_iff_fderiv.2 ⟨hf, continuous_fderiv_of_differentiable hf⟩
  have hinf : ContDiff ℂ ∞ f :=
    contDiffOn_univ.1 (ComplexManifold.contDiffOn_infty_of_one isOpen_univ h1.contDiffOn)
  exact hinf.restrict_scalars ℝ

end

end ComplexGeometry

end
