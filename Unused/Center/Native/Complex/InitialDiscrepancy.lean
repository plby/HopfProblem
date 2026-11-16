/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Unused.Center.Native.Complex.SignedAnnulus
import Center.Native.Complex.CompletedCuspComparison

/-!
# The initial discrepancy of a common-height comparison

For a common-height comparison with attachment radius `a`, the end point of physical radius
`r < a` and the collar point at height radius `F(r) = exp (-2π/r)` have the same height under the
attaching map and the comparison; reading the comparison of the collar back in the end gives a
homeomorphism `Ξ_r` of the mapping torus over the circle, continuous with its inverse in `(r, x)`.
On the prescribed annulus `Ξ_r` is the boundary comparison, hence isotopic to the identity over the
circle at one radius inside the annulus.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry

/-- The circle coordinate of the bridge is the native circle coordinate. -/
private theorem base_nativeConventionBridge (m : Center.Native.MappingTorus) :
    _root_.MappingTorus.base nativeAffineHomeomorph.symm (nativeConventionBridge m) = mtProj m := by
  induction m using Quotient.inductionOn' with
  | h p =>
    obtain ⟨x, s⟩ := p
    rw [nativeConventionBridge_mk, _root_.MappingTorus.base_mk]
    rfl

/-- The end point of physical radius `r < a` of the native end. -/
def initialEnd {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius → OpenCenter :=
  fun p => toricCuspCap.cuspEnd (p.1,⟨p.2.val,by exact ⟨p.2.2.1, p.2.2.2.trans C.attachment.less_one⟩⟩)

/-- The collar point at height radius `F(r) = exp (-2π/r)` over the end point of radius `r < a`. -/
def initialCollar {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius →
      Center.Native.Complex.NativeFilledNeighborhood C.attachment.filling.radius :=
  fun p => ⟨ToricCap.collar (p.1,Center.Native.Complex.CuspFilling.commonHeightCollarRadius
    ⟨p.2.val,by exact ⟨p.2.2.1, p.2.2.2.trans C.attachment.less_one⟩⟩),by
      rw [ToricCap.norm_capHeight_collar, C.attachment.common_radius]
      exact Center.Native.Complex.CuspFilling.commonHeightRadius_strictMono p.2.2.1
        (p.2.2.1.trans p.2.2.2) p.2.2.2⟩

section Discrepancy

/-- For `a < 1`, a radius `r ∈ (0, a)` regarded as a collar radius in `(0, 1)`. -/
def toCollar {a : ℝ} (ha : a < 1) (r : Ioo (0:ℝ) a) : Center.Native.Collar :=
  Center.Native.Complex.CuspFilling.toCollar ha r

/-- The inclusion of radii `(0, a) ⊆ (0, 1)` is an open embedding. -/
theorem toCollar_isOpenEmbedding {a : ℝ} (ha : a < 1) : IsOpenEmbedding (toCollar ha) :=
  Center.Native.Complex.CuspFilling.toCollar_isOpenEmbedding ha

/-- The native end at a horocyclic boundary point is the orbit of the horocyclic point. -/
theorem cuspEnd_boundaryMk (θ : ℝ) (x : Center.Native.E 4) (t : Center.Native.Collar) :
    toricCuspCap.cuspEnd (nativeBoundaryMk θ x, t) =
      openCenterMk (horoPoint (1/2) (by norm_num) θ t, x) :=
  Center.Native.Complex.CuspFilling.cuspEnd_boundaryMk θ x t

end Discrepancy

/-- The discrepancy `Ξ_r` at physical radius `r < a`: the end coordinates of the attaching image of
the comparison of the collar at height radius `exp (-2π/r)`. -/
def initialDiscrepancy {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    Ioo (0:ℝ) C.attachment.radius → (Center.Native.MappingTorus ≃ₜ Center.Native.MappingTorus) :=
  fun r => Center.Native.Complex.CuspFilling.psi C
    (show ComplexGeometry.CuspFilling.Radius C.attachment.radius from r)

/-- The discrepancy is jointly continuous with its inverse, lies over the circle, is read off from
the comparison of the collar, and on the annulus is the translation at `u = 1`. -/
theorem initialDiscrepancy_spec {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    Continuous (fun p : Ioo (0:ℝ) C.attachment.radius × Center.Native.MappingTorus =>
      initialDiscrepancy C p.1 p.2) ∧
    Continuous (fun p : Ioo (0:ℝ) C.attachment.radius × Center.Native.MappingTorus =>
      (initialDiscrepancy C p.1).symm p.2) ∧
    (∀ r x, _root_.MappingTorus.base nativeAffineHomeomorph.symm
      (nativeConventionBridge (initialDiscrepancy C r x)) =
        _root_.MappingTorus.base nativeAffineHomeomorph.symm (nativeConventionBridge x)) ∧
    (∀ r x, ∃ h,
      C.comparison (initialCollar C (x,r)) =
        (C.attachment.map ⟨initialEnd C (initialDiscrepancy C r x,r),h⟩).val) ∧
    ∀ (r : Ioo C.annulus.inner C.annulus.outer) x,
      initialDiscrepancy C ⟨r.val,by exact ⟨C.annulus.inner_positive.trans r.2.1,
        r.2.2.trans C.annulus_inside⟩⟩ x =
        (directAnnularIsotopy hc C.annulus 1 (x,r)).1 := by
  let _ := C.attachment.filling.topology
  refine ⟨Center.Native.Complex.CuspFilling.continuous_psi C,
    Center.Native.Complex.CuspFilling.continuous_psi_symm C, fun r x => ?_, fun r x => ?_,
    fun r x => ?_⟩
  · rw [base_nativeConventionBridge, base_nativeConventionBridge]
    exact Center.Native.Complex.CuspFilling.psi_over C r x
  · have hne : (C.attachment.filling.height (C.comparison (initialCollar C (x, r)))).val ≠ 0 := by
      rw [C.height]; exact ToricCap.capHeight_collar_ne_zero _
    have he : initialEnd C (initialDiscrepancy C r x, r) =
        (C.attachment.map.symm ⟨C.comparison (initialCollar C (x, r)), hne⟩).val :=
      Center.Native.Complex.CuspFilling.endR_psi C r x
    refine ⟨he.symm ▸ (C.attachment.map.symm ⟨_, hne⟩).2, ?_⟩
    have : (⟨initialEnd C (initialDiscrepancy C r x, r), he.symm ▸ (C.attachment.map.symm ⟨_, hne⟩).2⟩ :
          Center.Native.Complex.CuspFilling.nativeEndOpen C.attachment.radius) =
        C.attachment.map.symm ⟨C.comparison (initialCollar C (x, r)), hne⟩ :=
      Subtype.ext he
    rw [this, Homeomorph.apply_symm_apply]
  · rw [(directAnnularIsotopy_spec hc C.annulus).2.2.2.1]
    exact Center.Native.Complex.CuspFilling.psi_annulus C r x

/-- At one radius inside the annulus the discrepancy is isotopic to the identity over the circle. -/
theorem initialDiscrepancy_boundary {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    ∃ b : Ioo (0:ℝ) C.attachment.radius,
      C.annulus.inner < b.val ∧ b.val < C.annulus.outer ∧
      ComplexGeometry.CuspFilling.IsotopyOver
        (fun x => _root_.MappingTorus.base nativeAffineHomeomorph.symm (nativeConventionBridge x))
        (Homeomorph.refl _) (initialDiscrepancy C b) := by
  obtain ⟨-, -, h0, h1, hIc, hIinv, hrad, hover⟩ := directAnnularIsotopy_spec hc C.annulus
  generalize directAnnularIsotopy hc C.annulus = I at h0 h1 hIc hIinv hrad hover
  have hord := C.annulus.ordered
  let rb : Ioo C.annulus.inner C.annulus.outer :=
    ⟨(C.annulus.inner + C.annulus.outer)/2, by linarith, by linarith⟩
  have hr : ∀ u m, I u (m, rb) = ((I u (m, rb)).1, rb) := fun u m =>
    Prod.ext rfl (hrad u (m, rb))
  have hr' : ∀ u m, (I u).symm (m, rb) = (((I u).symm (m, rb)).1, rb) := fun u m => by
    refine Prod.ext rfl ?_
    have h := hrad u ((I u).symm (m, rb))
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  let J : Icc (0:ℝ) 1 → (Center.Native.MappingTorus ≃ₜ Center.Native.MappingTorus) := fun u =>
    { toFun := fun m => (I u (m, rb)).1
      invFun := fun m => ((I u).symm (m, rb)).1
      left_inv := fun m => by
        change ((I u).symm ((I u (m, rb)).1, rb)).1 = m
        rw [← hr, Homeomorph.symm_apply_apply]
      right_inv := fun m => by
        change (I u (((I u).symm (m, rb)).1, rb)).1 = m
        rw [← hr', Homeomorph.apply_symm_apply]
      continuous_toFun := continuous_fst.comp ((hIc.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
      continuous_invFun := continuous_fst.comp ((hIinv.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))) }
  refine ⟨⟨rb.val, C.annulus.inner_positive.trans rb.2.1, rb.2.2.trans C.annulus_inside⟩,
    rb.2.1, rb.2.2, J,
    continuous_fst.comp (hIc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_snd.prodMk continuous_const))),
    continuous_fst.comp (hIinv.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_snd.prodMk continuous_const))),
    ?_, ?_, fun u m => hover u (m, rb)⟩
  · refine Homeomorph.ext fun m => ?_
    change (I 0 (m, rb)).1 = m
    rw [h0]
    rfl
  · refine Homeomorph.ext fun m => ?_
    change (I 1 (m, rb)).1 = _
    rw [h1]
    exact (Center.Native.Complex.CuspFilling.psi_annulus C rb m).symm

end Center.Native.Complex.FixedCarrier
end
