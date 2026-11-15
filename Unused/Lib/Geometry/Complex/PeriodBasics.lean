/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.PeriodBasics

/-!
# Unused declarations of `Lib.Geometry.Complex.PeriodBasics`

Moved here verbatim from `Lib/Geometry/Complex/PeriodBasics.lean`: the continuity of the
derivative of a complex-differentiable map (circle integral along complex lines).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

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

end

end ComplexGeometry

end

#print axioms ComplexGeometry.continuous_fderiv_of_differentiable
