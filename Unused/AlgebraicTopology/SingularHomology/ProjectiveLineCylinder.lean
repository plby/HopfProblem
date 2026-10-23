/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder

/-!
# Unused lemmas of the projective line as a collapsed cylinder

Lemmas of `Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder` that nothing uses, moved
here verbatim (receipt: `Center/reports/native/CF2-STAGE6.md`, "Integration review fixes"):

* `circleToTorusOne_comp_torusOneToCircle`: the coordinate of the one-dimensional product torus
  followed by its inclusion is the identity;
* `circleSupNorm_le_one`: the sup norm of a point of the unit circle is at most one;
* `boundaryCircleHomeo_apply`: the radial projection `S¹ ≅ ∂I²` is the boundary circle map;
* `toCircle_surjective`: `ℝ/ℤ → S¹` is surjective.
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace SingularHomology.ProjectiveLineCylinder
open _root_.SingularChains _root_.SingularMayerVietoris _root_.RelativeSingularHomology

theorem circleToTorusOne_comp_torusOneToCircle :
    circleToTorusOne.comp torusOneToCircle =
      ContinuousMap.id (_root_.PeriodTorusHigherHomology.ProductTorus 1) := by
  ext y i
  rw [Fin.eq_zero i]
  change (1 : ℤ) • y 0 = y 0
  rw [one_zsmul]

theorem circleSupNorm_le_one (s : Circle) : circleSupNorm s ≤ 1 := by
  have hn : Complex.normSq (AddCircle.toCircle s : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [Complex.normSq_apply] at hn
  refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> nlinarith

theorem boundaryCircleHomeo_apply (s : Circle) : boundaryCircleHomeo s = boundaryCircleMap s := rfl

theorem toCircle_surjective : Function.Surjective (AddCircle.toCircle : Circle → _root_.Circle) := by
  intro z
  refine ⟨((z : ℂ).arg / (2 * Real.pi) : ℝ), ?_⟩
  rw [AddCircle.toCircle_apply_mk]
  have : 2 * Real.pi / 1 * ((z : ℂ).arg / (2 * Real.pi)) = (z : ℂ).arg := by
    field_simp
  rw [this]
  exact Circle.exp_arg z

end SingularHomology.ProjectiveLineCylinder

end

#print axioms SingularHomology.ProjectiveLineCylinder.circleToTorusOne_comp_torusOneToCircle
#print axioms SingularHomology.ProjectiveLineCylinder.circleSupNorm_le_one
#print axioms SingularHomology.ProjectiveLineCylinder.boundaryCircleHomeo_apply
#print axioms SingularHomology.ProjectiveLineCylinder.toCircle_surjective
