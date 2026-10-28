/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspFraming
import Center.Native.Complex.BoundaryClass

/-!
# The common-height boundary defect

For a common-height comparison, the boundary discrepancy `nativeBoundaryDelta` is exactly
covariant, the boundary translation has zero real defect and zero integral class, and the explicit
isotopy adding `u · nativeBoundaryDelta` ends at the boundary comparison through which the
comparison of the collar at height radius `F(r)` is the attaching map.
-/

noncomputable section
open Set Function Topology
namespace Center.Native.Complex.CuspFilling
open ComplexGeometry
attribute [local instance] C5CorrectedFilling.topology

private theorem cuspEnd_half' (R : ℝ) (hR : 0 < R) (hR2 : R = 1/2)
    (p : Center.Native.MappingTorus × Center.Native.Collar) :
    Center.Native.cuspEnd R hR p = Center.Native.toricCuspCap.cuspEnd p := by
  subst hR2; rfl

private theorem annularEmbedding_mem_end' {c : ℂ} (P : NativeAnnularParameters c) (hP : P.R = 1/2)
    (δ : ℝ) (hδ : P.outer < δ) (q : NativeBoundaryAnnulus P) :
    nativeAnnularEmbedding P q ∈ nativeEndOpen δ :=
  ⟨(q.1, ⟨q.2.val, P.inner_positive.trans q.2.property.1, q.2.property.2.trans P.outer_less_one⟩),
    q.2.property.2.trans hδ, (cuspEnd_half' P.R _ hP _).symm⟩

theorem native_filled_boundary_defect {c : ℂ} {hc : AdmissibleConstant c}
    (D : NativeFilledComparison c hc) :
    (∀ (θ : ℝ) (r : Set.Ioo D.annulus.inner D.annulus.outer),
      nativeBoundaryDelta c D.annulus.R (θ+1) r.val-
        nativePeripheralLinear (nativeBoundaryDelta c D.annulus.R θ r.val)=0) ∧
    (∀ r : Set.Ioo D.annulus.inner D.annulus.outer,
      translationDefect nativeFullLattice nativePeripheralLinear nativePeripheralLattice
        (nativeBoundaryTranslation D.annulus hc r) (nativeBoundaryTranslationLift D.annulus hc r)=0 ∧
      nativeRealCoinvariantEquiv
        (translationClass nativeFullLattice nativePeripheralLinear nativePeripheralLattice
          (nativeBoundaryTranslation D.annulus hc r))= ![0,0]) ∧
    ∃ I : Set.Icc (0:ℝ) 1 → (NativeBoundaryAnnulus D.annulus ≃ₜ NativeBoundaryAnnulus D.annulus),
      Continuous (fun p : Set.Icc (0:ℝ) 1 × NativeBoundaryAnnulus D.annulus => I p.1 p.2) ∧
      Continuous (fun p : Set.Icc (0:ℝ) 1 × NativeBoundaryAnnulus D.annulus => (I p.1).symm p.2) ∧
      I ⟨0,by constructor <;> norm_num⟩=Homeomorph.refl _ ∧
      (∀ u θ x r, I u (nativeBoundaryMk θ x,r)=
        (nativeBoundaryMk θ (x+u.val • nativeBoundaryDelta c D.annulus.R θ r.val),r)) ∧
      ∀ p : NativeBoundaryAnnulus D.annulus,
        D.comparison ⟨commonHeightAnnularCollar D.annulus p,by
        rw [D.attachment.common_radius]
        exact commonHeightAnnularCollar_mem D.annulus D.attachment.radius D.annulus_inside p⟩=
          (D.attachment.map ⟨nativeAnnularEmbedding D.annulus (I ⟨1,by constructor <;> norm_num⟩ p),
            annularEmbedding_mem_end' D.annulus D.native_radius D.attachment.radius D.annulus_inside _⟩).val := by
  refine ⟨fun θ r => nativeBoundaryDelta_defect D.annulus θ r,
    fun r => ⟨(nativeBoundaryTranslation_zero D.annulus hc r).1,
      (nativeBoundaryTranslation_zero D.annulus hc r).2.2⟩, ?_⟩
  obtain ⟨I, hI, hIinv, h0, h1, hformula, -⟩ := nativeBoundaryComparison_isotopy D.annulus hc
  refine ⟨I, hI, hIinv, h0, hformula, fun p => ?_⟩
  rw [native_zero_framing D p]
  congr 2
  rw [h1]

end Center.Native.Complex.CuspFilling
end
