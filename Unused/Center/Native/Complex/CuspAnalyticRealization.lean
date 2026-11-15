/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.Complex.CompletedCuspComparison
import Lib.Geometry.Complex.Transport

/-!
# The native analytic realization

Pulling back the complex structure of the completion of a common-height comparison along a
homeomorphism from the native closed center gives a complex structure on the closed center for
which the transported projection to the compact base is holomorphic; with the completed
comparison this realizes the closed center analytically, without the old atlas.
-/

noncomputable section
open scoped ContDiff
namespace Center.Native.Complex.CuspFilling
open ComplexGeometry
attribute [local instance] C5CorrectedFilling.topology

/-- A complex structure on the native closed center, pulled back from a completion along a
homeomorphism, for which the transported projection is holomorphic. -/
theorem native_transported_projection_holomorphic {c : ℂ} {hc : AdmissibleConstant c}
    (D : NativeFilledComparison c hc)
    (H : Center.Native.closedCenter.Space 0 ≃ₜ NativeCompletion D.attachment) :
    ∃ A : Center.Native.AnalyticRealization Center.Native.closedCenter,
      Hol A.chartedSpace compactBaseAtlas.charts (completionProjection D.attachment ∘ H) := by
  obtain ⟨hT2, hSC, -, -, hp⟩ := completionAtlas_spec D.attachment
  obtain ⟨-, -, -, hpH⟩ := ComplexGeometry.CuspFilling.pullback_projection
    (completionAtlas D.attachment) compactBaseAtlas H (completionProjection D.attachment) hp
  exact ⟨@Center.Native.AnalyticRealization.mk Center.Native.closedCenter
    (ComplexGeometry.CuspFilling.pullbackAtlas (completionAtlas D.attachment) H).charts
    (ComplexGeometry.CuspFilling.pullbackAtlas (completionAtlas D.attachment) H).manifold, hpH⟩

/-- The native closed center carries a complex structure. -/
theorem native_analytic_realization :
    Nonempty (Center.Native.AnalyticRealization Center.Native.closedCenter) := by
  have hc : AdmissibleConstant (Complex.I * ((|nativeDiscriminantMinimum| + 1 : ℝ) : ℂ)) := by
    change -nativeDiscriminantMinimum < (Complex.I * ((|nativeDiscriminantMinimum| + 1 : ℝ) : ℂ)).im
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    linarith [neg_abs_le nativeDiscriminantMinimum]
  obtain ⟨D⟩ := native_filled_comparison_exists _ hc
  obtain ⟨H, -⟩ := native_completed_comparison D
  obtain ⟨A, -⟩ := native_transported_projection_holomorphic D H
  exact ⟨A⟩

end Center.Native.Complex.CuspFilling
end
