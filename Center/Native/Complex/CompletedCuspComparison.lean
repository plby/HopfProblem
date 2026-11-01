/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspFraming
import Center.Native.Complex.ClosedCuspEnd
import Center.Native.Complex.CommonHeightRegluing
import Lib.Topology.Gluing.EndComparison

/-!
# The completed native cusp comparison

The native closed center at framing zero is homeomorphic to the completion of the open center by
the corrected filling of a common-height comparison `D`, through the comparison of `D` on the part
of the cap below a small height and a homeomorphism of the open center supported in the native
end of the attachment radius `a`. At the end point of radius `r < a` the attaching map has the
filling height `exp (2πi (θ + i/r))`, which is the cap height of the collar at height radius
`exp (-2π/r)`; hence the attaching image of the comparison of that collar is the end point of the
same radius and angle under a homeomorphism `Ψ_r` of the mapping torus, continuous with its
inverse in `(r, x)`. On the annulus of `D`, `Ψ_r` is the native boundary comparison, isotopic to
the identity over the angle, so `Ψ` extends from a small end to a homeomorphism of the open
center. Composed after the regluing at the height radius `exp (-2π/r)`, it agrees with the
comparison on the small collar, and the two glue to the homeomorphism of the completions.
-/

noncomputable section
open Set Function Topology

namespace Center.Native.Complex.CuspFilling
open ComplexGeometry.CuspFilling
open Center.Native.ToricCap (collar capHeight norm_capHeight_collar exists_collar_eq
  capHeight_collar_ne_zero capHeight_collar_mk collar_isOpenEmbedding continuous_collar)
attribute [local instance] C5CorrectedFilling.topology

/-- The radius `r < a` as a collar radius. -/
def toCollar {a : ℝ} (ha : a < 1) (r : Radius a) : Center.Native.Collar :=
  ⟨r.val, r.2.1, r.2.2.trans ha⟩

/-- The inclusion of the radii `(0, a)` into the collar is an open embedding. -/
theorem toCollar_isOpenEmbedding {a : ℝ} (ha : a < 1) : IsOpenEmbedding (toCollar ha) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact Continuous.subtype_mk continuous_subtype_val _
  · intro x y h; exact Subtype.ext (congrArg (fun z : Center.Native.Collar => z.val) h)
  · exact isOpen_Ioo.isOpenMap_subtype_val.codRestrict _

/-- The native end over the radii `(0, a)`. -/
def endR {a : ℝ} (ha : a < 1) (z : Center.Native.MappingTorus × Radius a) :
    Center.Native.OpenCenter :=
  Center.Native.toricCuspCap.cuspEnd (z.1, toCollar ha z.2)

/-- The native end over the radii `(0, a)` is an open embedding. -/
theorem endR_isOpenEmbedding {a : ℝ} (ha : a < 1) : IsOpenEmbedding (endR ha) :=
  Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (toCollar_isOpenEmbedding ha))

/-- The framing shear at `ℓ = 0` is the identity. -/
private theorem cuspShear_zero (m : Center.Native.MappingTorus) :
    (Center.Native.cuspShearHomeo 0).symm m = m := by
  rw [Center.Native.cuspShearHomeo_symm_apply, neg_zero]
  induction m using Quotient.inductionOn' with
  | h p =>
  rw [Center.Native.cuspShear_mk, Center.Native.shearHomeo_apply]
  congr 1
  refine Prod.ext ?_ rfl
  have h0 : Center.Native.shearVector 0 p.2 = 0 := by
    ext i; fin_cases i <;> simp [Center.Native.shearVector]
  rw [h0]
  have : Center.Native.toTorus (0 : Fin 4 → ℝ) = 0 := by
    funext i; simp [Center.Native.toTorus]
  rw [this, add_zero]

/-- At framing zero the sheared collar is the collar. -/
theorem shearedCollar_zero (q : Center.Native.MappingTorus × Center.Native.Collar) :
    Center.Native.toricCuspCap.shearedCollar 0 q = collar q := by
  change collar ((Center.Native.cuspShearHomeo 0).symm q.1, q.2) = _
  rw [cuspShear_zero]

/-- The native end at a horocyclic boundary point is the orbit of the horocyclic point. -/
theorem cuspEnd_boundaryMk (θ : ℝ) (x : Center.Native.E 4) (t : Center.Native.Collar) :
    Center.Native.toricCuspCap.cuspEnd (nativeBoundaryMk θ x, t) =
      Center.Native.openCenterMk (Center.Native.horoPoint (1/2) (by norm_num) θ t, x) := by
  have hR : (0:ℝ) < 1/2 := by norm_num
  let p := Center.Native.horoCoordInv (1/2) hR ((x, θ), t)
  have he : Center.Native.cuspEndHomeo (1/2) hR (Center.Native.cuspEndMk (1/2) p) =
      (nativeBoundaryMk θ x, t) := by
    change Center.Native.torusProj (Center.Native.horoCoordFun (1/2) hR
      (Center.Native.horoCoordInv (1/2) hR ((x, θ), t))) = _
    rw [Center.Native.horoCoordFun_horoCoordInv]
    rfl
  change Center.Native.cuspEnd (1/2) hR (nativeBoundaryMk θ x, t) = Center.Native.openCenterMk p.val
  rw [← he]
  exact Center.Native.cuspEnd_cuspEndHomeo (1/2) hR p

/-- Equal cap heights on the collar have equal angles. -/
private theorem mtProj_eq_of_capHeight (m m' : Center.Native.MappingTorus)
    (t t' : Center.Native.Collar) (h : capHeight (collar (m, t)) = capHeight (collar (m', t'))) :
    Center.Native.mtProj m = Center.Native.mtProj m' := by
  obtain ⟨θ, x, rfl⟩ := nativeBoundaryMk_surjective m
  obtain ⟨θ', x', rfl⟩ := nativeBoundaryMk_surjective m'
  rw [nativeBoundaryMk, nativeBoundaryMk, capHeight_collar_mk, capHeight_collar_mk] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Center.Native.ToricCap.logHeight_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hθ : θ = θ' + n := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    linarith
  change ((θ : ℝ) : Center.Native.Circle₁) = ((θ' : ℝ) : Center.Native.Circle₁)
  rw [hθ, Center.Native.circle₁_coe_add_int]

section Discrepancy

variable {c : ℂ} {hc : AdmissibleConstant c}

/-- The filling height of the attaching map at the end point of radius `r` is the cap height of
the collar at height radius `exp (-2π/r)`. -/
theorem height_map (A : NativeAttachment c hc)
    (q : Center.Native.MappingTorus × Center.Native.Collar) (hq : (q.2 : ℝ) < A.radius) :
    (A.filling.height (A.map ⟨Center.Native.toricCuspCap.cuspEnd q, q, hq, rfl⟩).val).val =
      capHeight (collar (q.1, commonHeightCollarRadius q.2)) := by
  obtain ⟨m, t⟩ := q
  obtain ⟨θ, x, rfl⟩ := nativeBoundaryMk_surjective m
  set z := Center.Native.horoPoint (1/2) (by norm_num) θ t with hz
  have hpar : cuspParameter z = (θ : ℂ) + Complex.I * ((1 / t.val : ℝ) : ℂ) := by
    rw [cuspParameter, hz, Center.Native.cuspCoord_horoPoint]
    push_cast
    ring
  have hzim : 1 / A.radius < (cuspParameter z).im := by
    rw [hpar]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    exact one_div_lt_one_div_of_lt t.2.1 hq
  have hw : (⟨Center.Native.toricCuspCap.cuspEnd (nativeBoundaryMk θ x, t), (nativeBoundaryMk θ x, t),
      hq, rfl⟩ : nativeEndOpen A.radius) =
      ⟨Center.Native.openCenterMk (z, x), nativeEndOpen_mk_mem A.radius A.positive A.less_one z x hzim⟩ :=
    Subtype.ext (cuspEnd_boundaryMk θ x t)
  rw [hw, ← A.filling.punctured_over_disc, A.exponential z x hzim]
  change cuspExponential z = _
  rw [nativeBoundaryMk, capHeight_collar_mk, cuspExponential, hpar]
  unfold Center.Native.ToricCap.logHeight commonHeightCollarRadius commonHeightRadius
  change _ = Complex.exp ((Real.log (Real.exp (-2*Real.pi/t.val)) : ℂ) + _)
  rw [Real.log_exp]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht : (t.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t.2.1.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

variable (D : NativeFilledComparison c hc)

private theorem continuous_commonHeightCollarRadius : Continuous commonHeightCollarRadius :=
  Continuous.subtype_mk (Real.continuous_exp.comp
    (continuous_const.div continuous_subtype_val fun r => r.2.1.ne')) _

/-- The collar point at height radius `exp (-2π/r)` over the end point of radius `r`. -/
def capPoint (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    NativeFilledNeighborhood D.attachment.filling.radius :=
  ⟨collar (z.1, commonHeightCollarRadius (toCollar D.attachment.less_one z.2)), by
    rw [norm_capHeight_collar, D.attachment.common_radius]
    exact commonHeightRadius_strictMono z.2.2.1 (z.2.2.1.trans z.2.2.2) z.2.2.2⟩

private theorem continuous_capPoint : Continuous (capPoint D) :=
  Continuous.subtype_mk (continuous_collar.comp (continuous_fst.prodMk
    (continuous_commonHeightCollarRadius.comp
      ((toCollar_isOpenEmbedding D.attachment.less_one).continuous.comp continuous_snd)))) _

/-- The height of the comparison of a collar point is nonzero. -/
theorem capPoint_ne (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    (D.attachment.filling.height (D.comparison (capPoint D z))).val ≠ 0 := by
  rw [D.height]; exact capHeight_collar_ne_zero _

/-- The end point attached to the comparison of the collar point. -/
private def endPoint (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    nativeEndOpen D.attachment.radius :=
  D.attachment.map.symm ⟨D.comparison (capPoint D z), capPoint_ne D z⟩

private theorem continuous_endPoint : Continuous (endPoint D) :=
  D.attachment.map.symm.continuous.comp (Continuous.subtype_mk
    (D.comparison.continuous.comp (continuous_capPoint D)) _)

private theorem endPoint_mem (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    (endPoint D z).val ∈ range Center.Native.toricCuspCap.cuspEnd :=
  image_subset_range _ _ (endPoint D z).2

/-- The end coordinates of the end point. -/
private def endParam (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    Center.Native.MappingTorus × Center.Native.Collar :=
  Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding.isEmbedding.toHomeomorph.symm
    ⟨(endPoint D z).val, endPoint_mem D z⟩

private theorem continuous_endParam : Continuous (endParam D) :=
  Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_endPoint D)) _)

private theorem cuspEnd_endParam (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    Center.Native.toricCuspCap.cuspEnd (endParam D z) = (endPoint D z).val :=
  congrArg Subtype.val
    (Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply _)

/-- The end coordinates keep the radius and the angle. -/
private theorem endParam_spec (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    endParam D z = ((endParam D z).1, toCollar D.attachment.less_one z.2) ∧
      Center.Native.mtProj (endParam D z).1 = Center.Native.mtProj z.1 := by
  set q := endParam D z with hqdef
  have hq : Center.Native.toricCuspCap.cuspEnd q = (endPoint D z).val := cuspEnd_endParam D z
  have hqa : (q.2 : ℝ) < D.attachment.radius := by
    obtain ⟨q', hq', heq⟩ := (endPoint D z).2
    rw [← hq] at heq
    rw [← Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding.injective heq]
    exact hq'
  have hmap : D.attachment.map ⟨Center.Native.toricCuspCap.cuspEnd q, q, hqa, rfl⟩ =
      ⟨D.comparison (capPoint D z), capPoint_ne D z⟩ := by
    have : (⟨Center.Native.toricCuspCap.cuspEnd q, q, hqa, rfl⟩ : nativeEndOpen D.attachment.radius) =
        endPoint D z := Subtype.ext hq
    rw [this, endPoint, Homeomorph.apply_symm_apply]
  have h1 := height_map D.attachment q hqa
  rw [hmap, D.height] at h1
  replace h1 : capHeight (collar (z.1, commonHeightCollarRadius (toCollar D.attachment.less_one z.2))) =
      capHeight (collar (q.1, commonHeightCollarRadius q.2)) := h1
  refine ⟨Prod.ext rfl ?_, (mtProj_eq_of_capHeight _ _ _ _ h1).symm⟩
  have h2 := congrArg norm h1
  rw [norm_capHeight_collar, norm_capHeight_collar] at h2
  exact Subtype.ext (commonHeightRadius_strictMono.injOn q.2.2.1 z.2.2.1 h2.symm)

private theorem endPoint_eq (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    endR D.attachment.less_one ((endParam D z).1, z.2) = (endPoint D z).val := by
  rw [← cuspEnd_endParam D z, endR, ← (endParam_spec D z).1]

/-- The comparison read back on the cap over the end point of radius `r`. -/
private def backPoint (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    NativeFilledNeighborhood D.attachment.filling.radius :=
  D.comparison.symm (D.attachment.map ⟨endR D.attachment.less_one z,
    (z.1, toCollar D.attachment.less_one z.2), z.2.2.2, rfl⟩).val

private theorem continuous_backPoint : Continuous (backPoint D) :=
  D.comparison.symm.continuous.comp (continuous_subtype_val.comp
    (D.attachment.map.continuous.comp (Continuous.subtype_mk
      (endR_isOpenEmbedding D.attachment.less_one).continuous _)))

private theorem height_backPoint (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    capHeight (backPoint D z).val =
      capHeight (collar (z.1, commonHeightCollarRadius (toCollar D.attachment.less_one z.2))) := by
  rw [← D.height, backPoint, Homeomorph.apply_symm_apply]
  exact height_map D.attachment (z.1, toCollar D.attachment.less_one z.2) z.2.2.2

private theorem backPoint_mem (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    (backPoint D z).val ∈ range collar :=
  exists_collar_eq (by rw [height_backPoint]; exact capHeight_collar_ne_zero _)

/-- The collar coordinates of the read-back point. -/
private def backParam (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    Center.Native.MappingTorus × Center.Native.Collar :=
  collar_isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨(backPoint D z).val, backPoint_mem D z⟩

private theorem continuous_backParam : Continuous (backParam D) :=
  collar_isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_backPoint D)) _)

private theorem collar_backParam (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    collar (backParam D z) = (backPoint D z).val :=
  congrArg Subtype.val (collar_isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply _)

private theorem backParam_snd (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    (backParam D z).2 = commonHeightCollarRadius (toCollar D.attachment.less_one z.2) := by
  apply Subtype.ext
  rw [← norm_capHeight_collar (backParam D z), collar_backParam, height_backPoint,
    norm_capHeight_collar]

private theorem back_left (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    (backParam D ((endParam D z).1, z.2)).1 = z.1 := by
  have hb : backPoint D ((endParam D z).1, z.2) = capPoint D z := by
    rw [backPoint]
    have : (⟨endR D.attachment.less_one ((endParam D z).1, z.2), ((endParam D z).1,
        toCollar D.attachment.less_one z.2), z.2.2.2, rfl⟩ : nativeEndOpen D.attachment.radius) =
        endPoint D z := Subtype.ext (endPoint_eq D z)
    rw [this, endPoint, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  have h := collar_backParam D ((endParam D z).1, z.2)
  rw [hb] at h
  exact congrArg Prod.fst (collar_isOpenEmbedding.injective h)

private theorem back_right (z : Center.Native.MappingTorus × Radius D.attachment.radius) :
    (endParam D ((backParam D z).1, z.2)).1 = z.1 := by
  have hc : capPoint D ((backParam D z).1, z.2) = backPoint D z := by
    apply Subtype.ext
    change collar ((backParam D z).1, _) = _
    rw [← backParam_snd D z, ← collar_backParam D z]
  have he : endPoint D ((backParam D z).1, z.2) = ⟨endR D.attachment.less_one z,
      (z.1, toCollar D.attachment.less_one z.2), z.2.2.2, rfl⟩ := by
    rw [endPoint]
    rw [Homeomorph.symm_apply_eq]
    apply Subtype.ext
    change D.comparison (capPoint D _) = _
    rw [hc, backPoint, Homeomorph.apply_symm_apply]
  have h := cuspEnd_endParam D ((backParam D z).1, z.2)
  rw [he] at h
  exact congrArg Prod.fst (Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding.injective h)

/-- The actual discrepancy at the radius `r`: the end coordinates of the attaching image of the
comparison of the collar at height radius `exp (-2π/r)`. -/
def psi (r : Radius D.attachment.radius) :
    Center.Native.MappingTorus ≃ₜ Center.Native.MappingTorus where
  toFun m := (endParam D (m, r)).1
  invFun m := (backParam D (m, r)).1
  left_inv m := back_left D (m, r)
  right_inv m := back_right D (m, r)
  continuous_toFun := continuous_fst.comp ((continuous_endParam D).comp
    (continuous_id.prodMk continuous_const))
  continuous_invFun := continuous_fst.comp ((continuous_backParam D).comp
    (continuous_id.prodMk continuous_const))

/-- The discrepancy `Ψ_r x` is jointly continuous in `(r, x)`. -/
theorem continuous_psi :
    Continuous (fun z : Radius D.attachment.radius × Center.Native.MappingTorus => psi D z.1 z.2) :=
  continuous_fst.comp ((continuous_endParam D).comp (continuous_snd.prodMk continuous_fst))

/-- The inverse discrepancy `Ψ_r⁻¹ x` is jointly continuous in `(r, x)`. -/
theorem continuous_psi_symm :
    Continuous (fun z : Radius D.attachment.radius × Center.Native.MappingTorus =>
      (psi D z.1).symm z.2) :=
  continuous_fst.comp ((continuous_backParam D).comp (continuous_snd.prodMk continuous_fst))

/-- The discrepancy preserves the angle. -/
theorem psi_over (r : Radius D.attachment.radius) (m : Center.Native.MappingTorus) :
    Center.Native.mtProj (psi D r m) = Center.Native.mtProj m :=
  (endParam_spec D (m, r)).2

/-- The end point of radius `r` over `Ψ_r m` is the attaching image of the comparison of the
collar point over `m`. -/
theorem endR_psi (r : Radius D.attachment.radius) (m : Center.Native.MappingTorus) :
    endR D.attachment.less_one (psi D r m, r) = (endPoint D (m, r)).val :=
  endPoint_eq D (m, r)

private theorem annular_cuspEnd {P : NativeAnnularParameters c} (hP : P.R = 1/2)
    (q : NativeBoundaryAnnulus P) :
    nativeAnnularEmbedding P q = Center.Native.toricCuspCap.cuspEnd (q.1, ⟨q.2.val,
      P.inner_positive.trans q.2.property.1, q.2.property.2.trans P.outer_less_one⟩) := by
  have key : ∀ (R : ℝ) (hR : 0 < R), R = 1/2 → ∀ p,
      Center.Native.cuspEnd R hR p = Center.Native.toricCuspCap.cuspEnd p := by
    intro R hR h p; subst h; rfl
  exact key _ _ hP _

/-- On the annulus the actual discrepancy is the native boundary comparison. -/
theorem psi_annulus (r : Set.Ioo D.annulus.inner D.annulus.outer)
    (m : Center.Native.MappingTorus) :
    psi D ⟨r.val, D.annulus.inner_positive.trans r.2.1, r.2.2.trans D.annulus_inside⟩ m =
      (nativeBoundaryComparison D.annulus hc (m, r)).1 := by
  set b : Radius D.attachment.radius :=
    ⟨r.val, D.annulus.inner_positive.trans r.2.1, r.2.2.trans D.annulus_inside⟩
  have hz := native_zero_framing D (m, r)
  have hc' : capPoint D (m, b) = ⟨commonHeightAnnularCollar D.annulus (m, r), by
      rw [D.attachment.common_radius]
      exact commonHeightAnnularCollar_mem D.annulus D.attachment.radius D.annulus_inside (m, r)⟩ :=
    rfl
  have he : (endPoint D (m, b)).val = nativeAnnularEmbedding D.annulus
      (nativeBoundaryComparison D.annulus hc (m, r)) := by
    obtain ⟨w, hw, hwv⟩ : ∃ w : nativeEndOpen D.attachment.radius,
        D.comparison ⟨commonHeightAnnularCollar D.annulus (m, r), by
          rw [D.attachment.common_radius]
          exact commonHeightAnnularCollar_mem D.annulus D.attachment.radius D.annulus_inside
            (m, r)⟩ = (D.attachment.map w).val ∧
        w.val = nativeAnnularEmbedding D.annulus (nativeBoundaryComparison D.annulus hc (m, r)) :=
      ⟨_, hz, rfl⟩
    have hew : endPoint D (m, b) = w := by
      rw [endPoint, Homeomorph.symm_apply_eq]
      apply Subtype.ext
      change D.comparison (capPoint D (m, b)) = _
      rw [hc', hw]
    rw [hew, hwv]
  have h := cuspEnd_endParam D (m, b)
  rw [he, annular_cuspEnd D.native_radius] at h
  exact congrArg Prod.fst (Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding.injective h)

/-- At a radius of the annulus the actual discrepancy is isotopic to the identity over the
angle. -/
theorem psi_isotopy : ∃ b : Radius D.attachment.radius,
    IsotopyOver Center.Native.mtProj (Homeomorph.refl _) (psi D b) := by
  obtain ⟨I, hIc, hIinv, h0, h1, hform, hform'⟩ := nativeBoundaryComparison_isotopy D.annulus hc
  have hord := D.annulus.ordered
  let rb : Set.Ioo D.annulus.inner D.annulus.outer :=
    ⟨(D.annulus.inner + D.annulus.outer)/2, by linarith, by linarith⟩
  have hrad : ∀ u m, I u (m, rb) = ((I u (m, rb)).1, rb) := by
    intro u m
    obtain ⟨θ, x, rfl⟩ := nativeBoundaryMk_surjective m
    rw [hform]
  have hrad' : ∀ u m, (I u).symm (m, rb) = (((I u).symm (m, rb)).1, rb) := by
    intro u m
    obtain ⟨θ, x, rfl⟩ := nativeBoundaryMk_surjective m
    rw [hform']
  have hang : ∀ u m, Center.Native.mtProj (I u (m, rb)).1 = Center.Native.mtProj m := by
    intro u m
    obtain ⟨θ, x, rfl⟩ := nativeBoundaryMk_surjective m
    rw [hform]
    rfl
  let J : Set.Icc (0:ℝ) 1 → (Center.Native.MappingTorus ≃ₜ Center.Native.MappingTorus) := fun u =>
    { toFun := fun m => (I u (m, rb)).1
      invFun := fun m => ((I u).symm (m, rb)).1
      left_inv := fun m => by
        change ((I u).symm ((I u (m, rb)).1, rb)).1 = m
        rw [← hrad, Homeomorph.symm_apply_apply]
      right_inv := fun m => by
        change (I u (((I u).symm (m, rb)).1, rb)).1 = m
        rw [← hrad', Homeomorph.apply_symm_apply]
      continuous_toFun := continuous_fst.comp ((hIc.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
      continuous_invFun := continuous_fst.comp ((hIinv.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))) }
  refine ⟨⟨rb.val, D.annulus.inner_positive.trans rb.2.1, rb.2.2.trans D.annulus_inside⟩, J,
    continuous_fst.comp (hIc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))),
    continuous_fst.comp (hIinv.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))),
    ?_, ?_, fun u m => hang u m⟩
  · ext m
    change (I _ (m, rb)).1 = m
    rw [h0]
    rfl
  · ext m
    change (I _ (m, rb)).1 = _
    rw [h1, psi_annulus D rb m]

end Discrepancy

/-- A point of the cap below the height radius `ρ`. -/
private def nbhdMk {ρ : ℝ} (y : Center.Native.ToricCap.Cap) (h : ‖capHeight y‖ < ρ) :
    NativeFilledNeighborhood ρ := ⟨y, h⟩

/-- The native closed center at framing zero is homeomorphic to the completion of the open center
by the corrected filling of the attachment: by the comparison on the part of the cap below a
small height, and on the open center by a homeomorphism which is the identity outside the native
end of the attachment radius. -/
theorem native_completed_comparison {c : ℂ} {hc : AdmissibleConstant c}
    (D : NativeFilledComparison c hc) :
    ∃ H : Center.Native.closedCenter.Space 0 ≃ₜ NativeCompletion D.attachment,
      ∃ δ : ℝ, 0 < δ ∧ δ < D.attachment.filling.radius ∧
        (∀ y : NativeFilledNeighborhood D.attachment.filling.radius,
          ‖Center.Native.ToricCap.capHeight y.val‖ < δ →
          H (Center.Native.toricCuspCap.capInclusion 0 y.val)=Glue.inr _ _ (D.comparison y)) ∧
        ∃ K : Center.Native.OpenCenter ≃ₜ Center.Native.OpenCenter,
          (∀ x ∉ nativeEndOpen D.attachment.radius, K x=x) ∧
          ∀ x, H (Center.Native.toricCuspCap.inclusion 0 x)=Glue.inl _ _ (K x) := by
  classical
  have ha1 : D.attachment.radius < 1 := D.attachment.less_one
  have ha0 : 0 < D.attachment.radius := D.attachment.positive
  have : CompactSpace Center.Native.MappingTorus := compact_closed_native_end.1
  have hE := Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding
  -- the truncations of the end are closed
  have hclosed : ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ < D.attachment.radius ∧ ∀ d : ℝ, 0 < d → d ≤ d₀ →
      IsClosed (endR ha1 '' {z | z.2.val ≤ d}) := by
    have hm := min_le_left D.attachment.radius (1/2)
    have hm' := min_le_right D.attachment.radius (1/2)
    have hm0 : 0 < min D.attachment.radius (1/2) := lt_min ha0 (by norm_num)
    refine ⟨min D.attachment.radius (1/2) / 2, by linarith, by linarith, fun d hd hdd => ?_⟩
    have hda : d < D.attachment.radius := by linarith
    have heq : endR ha1 '' {z | z.2.val ≤ d} =
        Center.Native.toricCuspCap.cuspEnd '' {q | (q.2:ℝ) ≤ d} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(z.1, toCollar ha1 z.2), hz, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q.1, ⟨q.2.val, q.2.2.1, lt_of_le_of_lt hq hda⟩), hq, rfl⟩
    rw [heq]
    exact compact_closed_native_end.2.2.1 d hd (by linarith)
  -- the extension of the actual discrepancy from a small end
  obtain ⟨b, hb⟩ := psi_isotopy D
  obtain ⟨b'', d, hb''0, hb''b, hb''d, hda, Kx, -, hKe, hKout⟩ :=
    extend_end_isotopy D.attachment.radius ha0 Center.Native.mtProj Center.Native.continuous_mtProj
      (endR ha1) (endR_isOpenEmbedding ha1) hclosed (fun _ => ()) (fun _ => ()) (fun _ => rfl)
      (psi D) (continuous_psi D) (continuous_psi_symm D) (psi_over D) b hb
  have hba : b.val < D.attachment.radius := b.2.2
  -- the regluing at the exponential height radius
  set m0 := min b'' (1/2) with hm0
  have hm0pos : 0 < m0 := lt_min hb''0 (by norm_num)
  have hm0b : m0 ≤ b'' := min_le_left _ _
  have hm0h : m0 ≤ 1/2 := min_le_right _ _
  obtain ⟨F, hF1, hF2⟩ := commonHeightScalar_exists (m0/2) m0 (by linarith) (by linarith)
    (by linarith)
  obtain ⟨Kr, -, hKr, hKrout, -, -⟩ := native_regluing F (fun r hr => hF2 r (by linarith))
  set δ := commonHeightRadius (m0/2) with hδ
  have hδ0 : 0 < δ := commonHeightRadius_pos _
  have hδρ : δ < D.attachment.filling.radius := by
    rw [D.attachment.common_radius]
    exact commonHeightRadius_strictMono (show (0:ℝ) < m0/2 by linarith) ha0 (by linarith)
  let K := Kr.trans Kx
  -- the exterior homeomorphism is supported in the native end of the attachment radius
  have hKsupp : ∀ x ∉ nativeEndOpen D.attachment.radius, K x = x := by
    intro x hx
    have h1 : Kr x = x := by
      by_cases hx' : x ∈ Center.Native.toricCuspCap.cuspEnd '' {p | (p.2:ℝ) ≤ 1/2}
      · obtain ⟨p, -, rfl⟩ := hx'
        rw [hKr p]
        have hp : D.attachment.radius ≤ (p.2:ℝ) := by
          by_contra h
          exact hx ⟨p, lt_of_not_ge h, rfl⟩
        have hFp : F p.2 = p.2 := hF2 p.2 (by linarith)
        rw [show F.symm p.2 = p.2 from F.symm_apply_eq.mpr hFp.symm]
      · exact hKrout x hx'
    change Kx (Kr x) = x
    rw [h1]
    apply hKout
    rintro ⟨z, hz, rfl⟩
    exact hx ⟨(z.1, toCollar ha1 z.2), lt_trans hz hda, rfl⟩
  -- on the small end the exterior homeomorphism is the attaching map after the comparison
  have hsmall : ∀ q : Center.Native.MappingTorus × Center.Native.Collar, (q.2:ℝ) < δ →
      ∃ y : nativeEndOpen D.attachment.radius, K (Center.Native.toricCuspCap.cuspEnd q) = y.val ∧
        ∀ h, (D.attachment.map y).val = D.comparison ⟨collar q, h⟩ := by
    intro q hq
    have ht0 : 0 < (q.2:ℝ) := q.2.2.1
    have hlog : Real.log q.2 < 0 := Real.log_neg ht0 q.2.2.2
    set s := -2*Real.pi / Real.log q.2 with hs
    have hs0 : 0 < s := div_pos_of_neg_of_neg (by nlinarith [Real.pi_pos]) hlog
    have hcs : commonHeightRadius s = q.2 := by
      rw [commonHeightRadius, hs]
      have : -2*Real.pi / (-2*Real.pi / Real.log q.2) = Real.log q.2 := by
        have hpi : -2*Real.pi ≠ 0 := by nlinarith [Real.pi_pos]
        field_simp
      rw [this, Real.exp_log ht0]
    have hsa : s < m0/2 := by
      by_contra h
      push Not at h
      have := commonHeightRadius_strictMono.monotoneOn (show (0:ℝ) < m0/2 by linarith) hs0 h
      rw [hcs] at this
      linarith
    let sR : Radius D.attachment.radius := ⟨s, hs0, by linarith⟩
    have hFs : F (toCollar ha1 sR) = q.2 := by
      rw [hF1 _ hsa.le]
      exact Subtype.ext hcs
    have hFs' : F.symm q.2 = toCollar ha1 sR := F.symm_apply_eq.mpr hFs.symm
    refine ⟨endPoint D (q.1, sR), ?_, fun h => ?_⟩
    · change Kx (Kr _) = _
      rw [hKr q, hFs']
      change Kx (endR ha1 (q.1, sR)) = _
      rw [hKe q.1 sR (by linarith), endR_psi]
    · rw [endPoint, Homeomorph.apply_symm_apply]
      change D.comparison (capPoint D (q.1, sR)) = _
      congr 1
      apply Subtype.ext
      change collar (q.1, commonHeightCollarRadius (toCollar ha1 sR)) = collar q
      rw [show commonHeightCollarRadius (toCollar ha1 sR) = q.2 from Subtype.ext hcs]
  -- the two subcaps below the height `δ`
  let U : Set Center.Native.ToricCap.Cap := {y | ‖capHeight y‖ < δ}
  have hU : IsOpen U := isOpen_lt Center.Native.ToricCap.continuous_capHeight.norm continuous_const
  let V : Set D.attachment.filling.Space := {x | ‖(D.attachment.filling.height x).val‖ < δ}
  have hht : Continuous (fun x => (D.attachment.filling.height x).val) :=
    continuous_subtype_val.comp D.attachment.filling.proper_height.continuous
  have hV : IsOpen V := isOpen_lt hht.norm continuous_const
  let C : U ≃ₜ V :=
    { toFun := fun n => ⟨D.comparison (nbhdMk n.val (n.2.trans hδρ)), by
        show ‖_‖ < δ
        rw [D.height]
        exact n.2⟩
      invFun := fun v => ⟨(D.comparison.symm v.val).val, by
        show ‖_‖ < δ
        rw [← D.height, Homeomorph.apply_symm_apply]
        exact v.2⟩
      left_inv := fun n => Subtype.ext (by
        change (D.comparison.symm (D.comparison (nbhdMk n.val (n.2.trans hδρ)))).val = n.val
        rw [Homeomorph.symm_apply_apply]
        rfl)
      right_inv := fun v => Subtype.ext (by
        have h : nbhdMk (D.comparison.symm v.val).val (D.comparison.symm v.val).2 =
            D.comparison.symm v.val := rfl
        change D.comparison (nbhdMk (D.comparison.symm v.val).val _) = v.val
        rw [h, Homeomorph.apply_symm_apply])
      continuous_toFun := continuous_induced_rng.2 (D.comparison.continuous.comp
        (continuous_induced_rng.2 continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.2
        (show Continuous fun v : V => (D.comparison.symm v.val).val from
          continuous_subtype_val.comp (D.comparison.symm.continuous.comp continuous_subtype_val)) }
  have he' : IsOpenEmbedding (Subtype.val : nativeEndOpen D.attachment.radius →
      Center.Native.OpenCenter) := (nativeEndOpen _).isOpen.isOpenEmbedding_subtypeVal
  have hf' : IsOpenEmbedding (fun x : nativeEndOpen D.attachment.radius =>
      (D.attachment.map x).val) :=
    (isOpen_ne.preimage hht).isOpenEmbedding_subtypeVal.comp
      D.attachment.map.isOpenEmbedding
  have hcover : U ∪ range (Center.Native.toricCuspCap.shearedCollar 0) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases h : capHeight y = 0
    · left
      show ‖capHeight y‖ < δ
      rw [h, norm_zero]
      exact hδ0
    · right
      obtain ⟨q, hq⟩ := exists_collar_eq h
      exact ⟨q, by rw [shearedCollar_zero, hq]⟩
  have hcover' : V ∪ range (fun x : nativeEndOpen D.attachment.radius =>
      (D.attachment.map x).val) = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases h : (D.attachment.filling.height x).val = 0
    · left
      show ‖_‖ < δ
      rw [h, norm_zero]
      exact hδ0
    · right
      exact ⟨D.attachment.map.symm ⟨x, h⟩, by simp⟩
  have hcompat : ∀ q (h : Center.Native.toricCuspCap.shearedCollar 0 q ∈ U),
      Glue.inl Subtype.val (fun x : nativeEndOpen D.attachment.radius => (D.attachment.map x).val)
        (K (Center.Native.toricCuspCap.cuspEnd q)) =
      Glue.inr Subtype.val (fun x : nativeEndOpen D.attachment.radius => (D.attachment.map x).val)
        (C ⟨Center.Native.toricCuspCap.shearedCollar 0 q, h⟩).val := by
    intro q h
    have hq : (q.2:ℝ) < δ := by
      have h' : ‖capHeight (Center.Native.toricCuspCap.shearedCollar 0 q)‖ < δ := h
      rwa [shearedCollar_zero, norm_capHeight_collar] at h'
    obtain ⟨y, hy, hy'⟩ := hsmall q hq
    rw [hy, Glue.inl_eq_inr]
    congr 1
    change (D.attachment.map y).val =
      D.comparison (nbhdMk (Center.Native.toricCuspCap.shearedCollar 0 q) _)
    have hmem : ‖capHeight (collar q)‖ < D.attachment.filling.radius := by
      rw [norm_capHeight_collar]; exact hq.trans hδρ
    rw [hy' hmem]
    congr 1
    exact Subtype.ext (shearedCollar_zero q).symm
  have hcore : ∀ n : U, (C n).val ∈ range (fun x : nativeEndOpen D.attachment.radius =>
      (D.attachment.map x).val) → n.val ∈ range (Center.Native.toricCuspCap.shearedCollar 0) := by
    rintro n ⟨x, hx⟩
    have hne : capHeight n.val ≠ 0 := by
      rw [show capHeight n.val = capHeight (nbhdMk n.val (n.2.trans hδρ)).val from rfl,
        ← D.height (nbhdMk n.val (n.2.trans hδρ))]
      change (D.attachment.filling.height (C n).val).val ≠ 0
      rw [← hx]
      exact (D.attachment.map x).2
    obtain ⟨q, hq⟩ := exists_collar_eq hne
    exact ⟨q, by rw [shearedCollar_zero, hq]⟩
  obtain ⟨H, hHl, hHr⟩ := compare_capped_completions Center.Native.toricCuspCap.cuspEnd hE
    (Center.Native.toricCuspCap.shearedCollar 0)
    (Center.Native.toricCuspCap.shearedCollar_isOpenEmbedding 0) Subtype.val he'
    (fun x : nativeEndOpen D.attachment.radius => (D.attachment.map x).val) hf' U hU V hV C
    hcover hcover' K hcompat hcore
  exact ⟨H, δ, hδ0, hδρ, fun y hy => hHr y.val hy, K, hKsupp, fun x => hHl x⟩

end Center.Native.Complex.CuspFilling
end
