/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.Surface.Quotient

/-!
# Unused declarations of `Lib.Geometry.Complex.Surface.Quotient`

Moved here verbatim from `Lib/Geometry/Complex/Surface/Quotient.lean`: the one-variable inverse
function theorem (`holomorphic_inverse_chart` states it) and the chart-representation criteria
for holomorphic maps (`ComplexManifold.contMDiffAt_of_chartRep`,
`contDiffAt_chartRep_of_contMDiffAt_hol`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

/-! ### One complex variable -/

section

/-- The holomorphic inverse function theorem in one variable: a holomorphic map with nonzero
derivative restricts to a chart around the point with holomorphic inverse. -/
theorem holomorphic_local_inverse {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : ContDiffOn ℂ 1 f D) {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hd : deriv f z₀ ≠ 0) :
    ∃ ψ : OpenPartialHomeomorph ℂ ℂ, (⇑ψ = f) ∧ z₀ ∈ ψ.source ∧ ψ.source ⊆ D ∧
      ContDiffOn ℂ 1 ψ.symm ψ.target := by
  have hstrict : HasStrictDerivAt f (deriv f z₀) z₀ :=
    (hf.contDiffAt (hD.mem_nhds hz₀)).hasStrictDerivAt one_ne_zero
  let D' : Set ℂ := D ∩ deriv f ⁻¹' {0}ᶜ
  have hD' : IsOpen D' :=
    (hf.continuousOn_deriv_of_isOpen hD le_rfl).isOpen_inter_preimage hD
      isClosed_singleton.isOpen_compl
  let ψ₁ := (hstrict.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph f
  let ψ := ψ₁.restrOpen D' hD'
  refine ⟨ψ, rfl, ⟨(hstrict.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source,
    hz₀, hd⟩, fun z hz => hz.2.1, ?_⟩
  have hdiff : DifferentiableOn ℂ ψ.symm ψ.target := fun w hw => by
    have hx := ψ.map_target hw
    have hne : deriv f (ψ.symm w) ≠ 0 := hx.2.2
    have hder : HasDerivAt ψ (deriv f (ψ.symm w)) (ψ.symm w) :=
      ((hf.contDiffAt (hD.mem_nhds hx.2.1)).differentiableAt one_ne_zero).hasDerivAt
    exact (ψ.hasDerivAt_symm hw hne hder).differentiableAt.differentiableWithinAt
  exact hdiff.contDiffOn ψ.open_target

end

/-! ### Chart representations -/

section
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {M : Type w} [TopologicalSpace M] [ChartedSpace X M]
variable {N : Type uB} [TopologicalSpace N] [ChartedSpace Y N]

/-- A map continuous at `x` whose representation in the preferred charts is holomorphic at the
image of `x` is holomorphic at `x`. -/
theorem surface_contMDiffAt_of_chartRep {f : M → N} {x : M} (hc : ContinuousAt f x)
    (h : ContDiffAt ℂ 1 (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x)) :
    ContMDiffAt 𝓘(ℂ, X) 𝓘(ℂ, Y) 1 f x := by
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

/-- The representation of a holomorphic map in the preferred charts is holomorphic. -/
theorem surface_chartRep_of_contMDiffAt {f : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ, X) 𝓘(ℂ, Y) 1 f x) :
    ContDiffAt ℂ 1 (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x) := by
  have h := (contMDiffAt_iff.1 hf).2
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

end

end ComplexGeometry

end

#print axioms ComplexGeometry.holomorphic_local_inverse
#print axioms ComplexGeometry.surface_contMDiffAt_of_chartRep
#print axioms ComplexGeometry.surface_chartRep_of_contMDiffAt
