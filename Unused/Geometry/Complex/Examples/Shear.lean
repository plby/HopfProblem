/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Examples.Shear
import Unused.Geometry.Complex.PeriodFamily

/-!
# Unused declarations of `Lib.Geometry.Complex.Examples.Shear`

Moved here verbatim from `Lib/Geometry/Complex/Examples/Shear.lean`: the chart lifted along a
homeomorphism and holomorphy of a homeomorphism onto the transported structure
(`ComplexManifold.lift_homeomorph_apply` and `ComplexManifold.transport_biholomorph`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section
variable {E₁ : Type uE} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
variable {E₂ : Type uV} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {E₃ : Type uW} [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
variable {Z : Type w} [TopologicalSpace Z]

/-- The chart of a structure lifted along a homeomorphism, evaluated at a point. -/
theorem lift_openEmbedding_homeomorph_apply {X' : Type u} {Y' : Type v} {Z' : Type w}
    [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z'] [Nonempty Z']
    (e : OpenPartialHomeomorph X' Z') (h : X' ≃ₜ Y') (y : Y') :
    e.lift_openEmbedding h.isOpenEmbedding y = e (h.symm y) := by
  conv_lhs => rw [← h.apply_symm_apply y]
  exact OpenPartialHomeomorph.lift_openEmbedding_apply e h.isOpenEmbedding

/-- A homeomorphism onto a space with the transported complex structure is holomorphic in both
directions. -/
theorem transport_hol {M : Type u} [TopologicalSpace M] [ChartedSpace E₁ M]
    {N : Type v} [TopologicalSpace N] (h : M ≃ₜ N) :
    letI := ManifoldAtlasTransport.chartedSpace (H := E₁) h
    ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₁) 1 h ∧ ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₁) 1 h.symm := by
  let _i := ManifoldAtlasTransport.chartedSpace (H := E₁) h
  constructor
  · intro x
    refine contMDiffAt_hol_of_chartRep h.continuous.continuousAt
      (contDiffAt_id.congr_of_eventuallyEq ?_)
    filter_upwards [(chartAt E₁ x).open_target.mem_nhds (mem_chart_target E₁ x)] with z hz
    show (chartAt E₁ (h.symm (h x))).lift_openEmbedding h.isOpenEmbedding
      (h ((chartAt E₁ x).symm z)) = z
    rw [lift_openEmbedding_homeomorph_apply, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply, (chartAt E₁ x).right_inv hz]
  · intro y
    refine contMDiffAt_hol_of_chartRep h.symm.continuous.continuousAt
      (contDiffAt_id.congr_of_eventuallyEq ?_)
    have hpt : chartAt E₁ y y = chartAt E₁ (h.symm y) (h.symm y) :=
      lift_openEmbedding_homeomorph_apply (chartAt E₁ (h.symm y)) h y
    rw [hpt]
    filter_upwards [(chartAt E₁ (h.symm y)).open_target.mem_nhds
      (mem_chart_target E₁ (h.symm y))] with z hz
    show chartAt E₁ (h.symm y) (h.symm (h ((chartAt E₁ (h.symm y)).symm z))) = z
    rw [Homeomorph.symm_apply_apply, (chartAt E₁ (h.symm y)).right_inv hz]

end

end ComplexGeometry

end

#print axioms ComplexGeometry.lift_openEmbedding_homeomorph_apply
#print axioms ComplexGeometry.transport_hol
