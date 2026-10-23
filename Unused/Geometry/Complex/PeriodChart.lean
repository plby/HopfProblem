/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodChart

/-!
# Unused declarations of `Lib.Geometry.Complex.PeriodChart`

Moved here verbatim from `Lib/Geometry/Complex/PeriodChart.lean`: a real smooth chart
representation gives a real smooth map (`ComplexManifold.real_contMDiffAt_of_chartRep` states
the same for all orders).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {M : Type w} [TopologicalSpace M] [ChartedSpace X M]
variable {N : Type uB} [TopologicalSpace N] [ChartedSpace Y N]

/-- A map which is continuous at `x` and whose representation in the preferred charts is real
smooth at the image of `x` is real smooth at `x`. -/
theorem contMDiffAt_real_of_chartRep {f : M → N} {x : M} (hc : ContinuousAt f x)
    (h : ContDiffAt ℝ ∞ (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x)) :
    ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ f x := by
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

end

end ComplexGeometry

end

#print axioms ComplexGeometry.contMDiffAt_real_of_chartRep
