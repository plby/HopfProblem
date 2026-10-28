/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FilledCuspBoundary
import Center.Native.Complex.CompletedCuspComparison
import Center.Native.Complex.CuspReceipt

/-!
# The marked cusp receipt of the native completion

For a common-height comparison of height radius below the radius of the marked cusp input, the
marked cusp receipt holds with the annulus of the comparison; the closed center is homeomorphic to
the completion and the boundary class vanishes.
-/

noncomputable section
namespace Center.Native.Complex.CuspFilling
/-- The marked cusp receipt for an annulus of a common-height comparison, with the completed
homeomorphism and the zero boundary class. -/
theorem native_marked_cusp_receipt (c : ℂ) (hc : AdmissibleConstant c) :
    ∃ D : NativeFilledComparison c hc,
      (∃ R : NativeMarkedCuspReceipt c hc, R.annulus=D.annulus) ∧
      ∃ H : Center.Native.closedCenter.Space 0 ≃ₜ NativeCompletion D.attachment,
        ∀ r : Set.Ioo D.annulus.inner D.annulus.outer,
          nativeRealCoinvariantEquiv
            (ComplexGeometry.translationClass nativeFullLattice nativePeripheralLinear nativePeripheralLattice
              (nativeBoundaryTranslation D.annulus hc r))= ![0,0] := by
  let R₀ := nativeMarkedCuspReceipt c hc
  obtain ⟨D, hD⟩ := native_filled_comparison_small c hc R₀.input.radius R₀.input.positive
  have hdisc : ∀ r ∈ Set.Icc D.annulus.inner D.annulus.outer,
      Real.exp (-4*Real.pi*D.annulus.R/r) < R₀.input.radius := by
    intro t ht
    have ht0 : 0 < t := D.annulus.inner_positive.trans_le ht.1
    have h1 : commonHeightRadius t < commonHeightRadius D.attachment.radius :=
      commonHeightRadius_strictMono ht0 D.attachment.positive (ht.2.trans_lt D.annulus_inside)
    have he : Real.exp (-4*Real.pi*D.annulus.R/t) = commonHeightRadius t := by
      rw [commonHeightRadius, D.native_radius]; congr 1; ring
    rw [he]
    refine h1.trans ?_
    rw [commonHeightRadius, ← D.attachment.common_radius]
    exact hD
  let R : NativeMarkedCuspReceipt c hc :=
    { R₀ with
      annulus := D.annulus
      native_radius := D.native_radius
      common_disc := hdisc
      boundary := by
        refine ⟨?_, ?_, fun r => (nativeBoundaryTranslation_zero D.annulus hc r).2.2, ?_⟩
        · intro θ x r
          rw [nativeBoundaryComparison_identity, nativeBoundaryDelta_explicit D.annulus]
        · intro θ r hr
          exact nativeBoundaryDelta_defect D.annulus θ ⟨r, hr⟩
        · obtain ⟨H, hH, hInv, h0, h1, _, _⟩ := nativeBoundaryComparison_isotopy D.annulus hc
          exact ⟨H, hH, hInv, h0, h1⟩ }
  refine ⟨D, ⟨R, rfl⟩, ?_⟩
  obtain ⟨H, -⟩ := native_completed_comparison D
  exact ⟨H, fun r => ((native_filled_boundary_defect D).2.1 r).2⟩
end Center.Native.Complex.CuspFilling
end
