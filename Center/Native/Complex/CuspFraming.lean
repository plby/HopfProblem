/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FilledCuspComparison

/-!
# The native common-height zero framing

For a common-height comparison `D`, the comparison of the collar at height radius `F(r)` over the
boundary annulus is the attaching map of the native attachment at the native boundary comparison
of the boundary point: on an annulus of horocyclic radius `1/2` inside the attachment radius,
the attaching map followed by the punctured identification of the filling is the landed annular
holomorphic identification, since both are `[(exp (2πi L(ζ)(x - k(ζ))), exp (2πiζ))]` on horoball
representatives.
-/

noncomputable section
open Set Function Topology
namespace Center.Native.Complex.CuspFilling
open ComplexGeometry
attribute [local instance] C5CorrectedFilling.topology

private theorem cuspEnd_half (R : ℝ) (hR : 0 < R) (hR2 : R = 1/2)
    (p : Center.Native.MappingTorus × Center.Native.Collar) :
    Center.Native.cuspEnd R hR p = Center.Native.toricCuspCap.cuspEnd p := by
  subst hR2; rfl

/-- The annulus of horocyclic radius `1/2` lies in the native end of any larger radius. -/
theorem annularEmbedding_mem_end {c : ℂ} (P : NativeAnnularParameters c) (hP : P.R = 1/2)
    (δ : ℝ) (hδ : P.outer < δ) (q : NativeBoundaryAnnulus P) :
    nativeAnnularEmbedding P q ∈ nativeEndOpen δ := by
  refine ⟨(q.1, ⟨q.2.val, P.inner_positive.trans q.2.property.1,
    q.2.property.2.trans P.outer_less_one⟩), q.2.property.2.trans hδ, ?_⟩
  exact (cuspEnd_half P.R _ hP _).symm

/-- On an annulus of horocyclic radius `1/2` inside the attachment radius, the attaching map
followed by the punctured identification of the filling is the annular holomorphic
identification. -/
theorem attachment_annular_formula {c : ℂ} {hc : AdmissibleConstant c} (A : NativeAttachment c hc)
    (P : NativeAnnularParameters c) (hP : P.R = 1/2) (hin : P.outer < A.radius)
    (w : NativeCuspAnnulus P) :
    (A.filling.punctured (A.map ⟨w.val, by
      obtain ⟨q, hq⟩ := w.property
      rw [← hq]; exact annularEmbedding_mem_end P hP A.radius hin q⟩)).val =
      (nativeHolomorphicCuspIdentification P hc w).val := by
  obtain ⟨⟨b, r⟩, rfl⟩ := (nativeCuspAnnulusHomeomorph P).surjective w
  obtain ⟨θ, x, rfl⟩ := nativeBoundaryMk_surjective b
  have hr0 : 0 < r.val := P.inner_positive.trans r.property.1
  set z := Center.Native.horoPoint P.R (by linarith [P.half_le]) θ
    ⟨r.val, P.inner_positive.trans r.property.1, r.property.2.trans P.outer_less_one⟩ with hz
  have hζ : cuspParameter z = nativeS P.R θ r.val := (nativeAnnular_coordinates P θ r).1
  have hzim : 1 / A.radius < (cuspParameter z).im := by
    rw [hζ, hP]
    have : (nativeS (1/2) θ r.val).im = 1 / r.val := by
      simp only [nativeS, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, zero_add]
      push_cast
      rw [show ((2:ℂ)*(1/2)/r.val) = ((1/r.val : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [this]
    exact one_div_lt_one_div_of_lt hr0 (r.property.2.trans hin)
  have hw : (nativeCuspAnnulusHomeomorph P (nativeBoundaryMk θ x, r)).val =
      Center.Native.openCenterMk (z, x) := by
    rw [nativeCuspAnnulusHomeomorph_apply, nativeAnnularEmbedding_mk]
  have hsub : (⟨(nativeCuspAnnulusHomeomorph P (nativeBoundaryMk θ x, r)).val, by
      obtain ⟨q, hq⟩ := (nativeCuspAnnulusHomeomorph P (nativeBoundaryMk θ x, r)).property
      rw [← hq]; exact annularEmbedding_mem_end P hP A.radius hin q⟩ : nativeEndOpen A.radius) =
      ⟨Center.Native.openCenterMk (z, x), nativeEndOpen_mk_mem A.radius A.positive A.less_one z x hzim⟩ :=
    Subtype.ext hw
  rw [hsub, A.exponential z x hzim, nativeHolomorphicCuspIdentification_formula]
  congr 2
  refine Prod.ext ?_ ?_
  · funext j
    change Complex.exp _ = Complex.exp _
    congr 1
    rw [hζ, map_sub, nativeAffineGauge, nativeCuspPolynomial_eq]
    rfl
  · change Complex.exp (2*Real.pi*Complex.I*cuspParameter z) = nativeQ P.R θ r.val
    rw [hζ]
    rfl

/-- The comparison of the collar at height radius `exp (-2π/r)` is the attaching map at the
native boundary comparison. -/
theorem native_zero_framing {c : ℂ} {hc : AdmissibleConstant c}
    (D : NativeFilledComparison c hc) :
    ∀ p : NativeBoundaryAnnulus D.annulus,
      D.comparison ⟨commonHeightAnnularCollar D.annulus p,by
        rw [D.attachment.common_radius]
        exact commonHeightAnnularCollar_mem D.annulus D.attachment.radius D.annulus_inside p⟩ =
        (D.attachment.map ⟨nativeAnnularEmbedding D.annulus
          (nativeBoundaryComparison D.annulus hc p),
            annularEmbedding_mem_end D.annulus D.native_radius D.attachment.radius
              D.annulus_inside _⟩).val := by
  intro p
  rw [D.annular_formula p]
  set w := nativeCuspAnnulusHomeomorph D.annulus (nativeBoundaryComparison D.annulus hc p) with hw
  have hid : nativeHolomorphicCuspIdentification D.annulus hc w =
      nativeAnnularComparison D.annulus hc (nativeCollarAnnulusHomeomorph D.annulus p) := by
    simp only [hw, nativeBoundaryComparison, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  have hf := attachment_annular_formula D.attachment D.annulus D.native_radius D.annulus_inside w
  rw [hid] at hf
  have hsub : (⟨w.val, by
      obtain ⟨q, hq⟩ := w.property
      rw [← hq]; exact annularEmbedding_mem_end D.annulus D.native_radius D.attachment.radius
        D.annulus_inside q⟩ : nativeEndOpen D.attachment.radius) =
      ⟨nativeAnnularEmbedding D.annulus (nativeBoundaryComparison D.annulus hc p),
        annularEmbedding_mem_end D.annulus D.native_radius D.attachment.radius
          D.annulus_inside _⟩ := Subtype.ext (nativeCuspAnnulusHomeomorph_apply _ _)
  rw [hsub] at hf
  symm
  rw [← Homeomorph.symm_apply_apply D.attachment.filling.punctured (D.attachment.map _)]
  congr 2
  exact Subtype.ext hf

end Center.Native.Complex.CuspFilling
end
