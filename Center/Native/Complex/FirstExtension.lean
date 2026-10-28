/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CoefficientLine

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

/-- The first affine transformation laws have a unique holomorphic cusp-regular solution. -/
theorem firstAffine_exists_unique : ∃! f : UpperHalfPlane → ℂ, FirstAffineCondition f := by
  obtain ⟨s⟩ := sphere_torsor_exists (-1) le_rfl nativeCoefficientLine nativeCoefficientLine_iso nativeFirstTorsor
  let f := nativeFirstSectionEquiv.symm s
  refine ⟨f.val,f.property,?_⟩
  intro g hg
  have he := sphere_torsor_negativeOne_unique nativeCoefficientLine nativeCoefficientLine_iso
    nativeFirstTorsor (nativeFirstSectionEquiv ⟨g,hg⟩) (nativeFirstSectionEquiv f)
  funext z
  obtain ⟨i,hi⟩ := nativeCoefficientLine.cover (nativeCoarseCoordinate z)
  have hgval := nativeFirstSectionEquiv_apply ⟨g,hg⟩ i z hi
  have hfval := nativeFirstSectionEquiv_apply f i z hi
  rw [he i hi] at hgval
  exact hgval.trans hfval.symm

/-- The unique holomorphic first affine function with regular primitive-cusp expansion. -/
def firstAffineFunction : UpperHalfPlane → ℂ := Classical.choose firstAffine_exists_unique

/-- The first affine function satisfies its holomorphic, covariance and cusp conditions. -/
theorem firstAffineFunction_spec : FirstAffineCondition firstAffineFunction :=
  (Classical.choose_spec firstAffine_exists_unique).1

/-- Uniqueness of the first affine function is independent of the auxiliary square-root sign. -/
theorem firstAffineFunction_root_sign_independent
    (F : UpperHalfPlane → ℂ) (hF : Hol baseAtlas.charts complexCharts F)
    (hpow : ∀ z, F z^2=nativeAuxiliaryG z) (f : UpperHalfPlane → ℂ)
    (hf : FirstAffineCondition f) : f=firstAffineFunction :=
  (Classical.choose_spec firstAffine_exists_unique).2 f hf

end Center.Native.Complex
end
