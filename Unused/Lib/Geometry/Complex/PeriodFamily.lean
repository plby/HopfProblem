/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.PeriodFamily
import Unused.Lib.Geometry.Complex.PeriodFrame

/-!
# Unused declarations of `Lib.Geometry.Complex.PeriodFamily`

Moved here verbatim from `Lib/Geometry/Complex/PeriodFamily.lean`: chart-representation criteria
for holomorphic and real smooth maps and the real structure underlying a complex atlas. The
complex-manifold library states the same facts for all orders
(`ComplexManifold.contMDiffAt_of_chartRep`, `ComplexManifold.contDiffOn_chartRep`,
`ComplexManifold.real_contDiffOn_chartRep`, `ComplexManifold.induced_real_isManifold`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {M : Type w} [TopologicalSpace M] [ChartedSpace X M]
variable {N : Type uB} [TopologicalSpace N] [ChartedSpace Y N]

/-- A map which is continuous at `x` and whose representation in the preferred charts is
holomorphic at the image of `x` is holomorphic at `x`. -/
theorem contMDiffAt_hol_of_chartRep {f : M → N} {x : M} (hc : ContinuousAt f x)
    (h : ContDiffAt ℂ 1 (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x)) :
    ContMDiffAt 𝓘(ℂ, X) 𝓘(ℂ, Y) 1 f x := by
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

/-- The representation of a holomorphic map in two maximal-atlas charts is holomorphic on the
set where it is defined. -/
theorem contDiffOn_hol_chartRep [IsManifold 𝓘(ℂ, X) 1 M] [IsManifold 𝓘(ℂ, Y) 1 N] {f : M → N}
    (hf : ContMDiff 𝓘(ℂ, X) 𝓘(ℂ, Y) 1 f) {e : OpenPartialHomeomorph M X}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, X) 1 M) {e' : OpenPartialHomeomorph N Y}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, Y) 1 N) :
    ContDiffOn ℂ 1 (e' ∘ f ∘ e.symm) (e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)) := by
  intro z hz
  have hx : e.symm z ∈ e.source := e.map_target hz.1
  have h := (contMDiffAt_iff_of_mem_maximalAtlas he he' hx hz.2).1 (hf (e.symm z))
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq] at h
  rw [e.right_inv hz.1] at h
  exact h.2.contDiffWithinAt

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

omit fdE fdV fdW fdF in
/-- The real structure underlying a complex structure, with the same charts. -/
theorem atlas_real_isManifold {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] {M : Type w} [TopologicalSpace M] (c : Atlas X M) :
    letI := c.charts; IsManifold 𝓘(ℝ, X) ∞ M := by
  let _c := c.charts
  have h := c.manifold
  refine isManifold_of_contDiffOn 𝓘(ℝ, X) ∞ M fun e e' he he' => ?_
  have h₁ := (mem_contDiffGroupoid_iff_contDiffOn.1
    ((contDiffGroupoid 1 𝓘(ℂ, X)).compatible he he')).1
  have h' := (ComplexManifold.contDiffOn_infty_of_one (e.symm.trans e').open_source h₁).restrict_scalars ℝ
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id, preimage_id, inter_univ] using h'

omit fdE fdV fdW fdF in
/-- The representation of a real smooth identity in two charts is real `C^1` on its domain. -/
theorem real_chartRep_contDiffAt {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {M : Type w} [TopologicalSpace M]
    (c₁ : ChartedSpace X M) (c₂ : ChartedSpace Y M)
    (h₁ : letI := c₁; IsManifold 𝓘(ℝ, X) ∞ M) (h₂ : letI := c₂; IsManifold 𝓘(ℝ, Y) ∞ M)
    (hid : Smooth c₁ c₂ id) {e : OpenPartialHomeomorph M X} {e' : OpenPartialHomeomorph M Y}
    (he : e ∈ @atlas X _ M _ c₁) (he' : e' ∈ @atlas Y _ M _ c₂) :
    ∀ q ∈ e.target ∩ e.symm ⁻¹' e'.source, ContDiffAt ℝ 1 (e' ∘ e.symm) q := by
  let _c₁ := c₁
  let _c₂ := c₂
  intro q hq
  have hx : e.symm q ∈ e.source := e.map_target hq.1
  have h := (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
    (IsManifold.subset_maximalAtlas he') hx hq.2).1 (hid (e.symm q))
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq] at h
  rw [e.right_inv hq.1] at h
  exact h.2.of_le (by exact_mod_cast le_top)

end

end ComplexGeometry

end

#print axioms ComplexGeometry.contMDiffAt_hol_of_chartRep
#print axioms ComplexGeometry.contDiffOn_hol_chartRep
#print axioms ComplexGeometry.atlas_real_isManifold
#print axioms ComplexGeometry.real_chartRep_contDiffAt
