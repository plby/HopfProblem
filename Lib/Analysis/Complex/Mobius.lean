/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib
import Lib.Geometry.Manifold.Instances.RiemannSphere

/-!
# The Möbius dictionary of the Riemann sphere

The Möbius transformations of the Riemann sphere and their action data: reciprocal,
affine biholomorphisms, the disc/half-plane homeomorphisms, and the finite-image
parametrization — the three-point normalization toolkit of Ahlfors Ch. 3–4.

## Main definitions and results

* `RiemannSphere.reciprocal`, `RiemannSphere.affineBiholomorph_coe` : the basic sphere maps.
* `RiemannSphere.closedDiscHalfPlaneHomeomorph_sphere` : disc ↔ half-plane.
* `RiemannSphere.finiteImageHomeomorph` : the finite-image presentation.

## References

* [Lars Ahlfors, *Complex Analysis*][ahlfors], Ch. 3 §3 and Ch. 4

## Tags

Möbius transformation, Riemann sphere, disc half-plane
-/



open Set Function Filter Manifold Topology

open scoped ComplexConjugate ContDiff

noncomputable section

/-! ### Biholomorphisms of the Riemann sphere -/

/-- A holomorphic bijection of the Riemann sphere with holomorphic inverse. -/
abbrev RiemannSphere.Biholomorph :=
  Diffeomorph (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) RiemannSphere RiemannSphere ω

/-- The reciprocal map `z ↦ 1/z` on the sphere. -/
def RiemannSphere.reciprocal (p : RiemannSphere) : RiemannSphere :=
  p.elim ((0 : ℂ) : RiemannSphere) infinityParametrization

/-- The reciprocal computes `1/z` on finite points. -/
@[simp]
theorem RiemannSphere.reciprocal_coe (z : ℂ) :
    reciprocal (z : RiemannSphere) = infinityParametrization z :=
  rfl

/-- The reciprocal swaps `0` and `∞`. -/
@[simp]
theorem RiemannSphere.reciprocal_infinityParametrization (z : ℂ) :
    reciprocal (infinityParametrization z) = (z : RiemannSphere) := by
  have hinfty : reciprocal (OnePoint.infty) = ((0 : ℂ) : RiemannSphere) := rfl
  by_cases hz : z = 0
  · subst z
    simp [hinfty]
  · rw [infinityParametrization_of_ne hz, reciprocal_coe,
      infinityParametrization_of_ne (inv_ne_zero hz), inv_inv]

/-- The reciprocal is an involution. -/
theorem RiemannSphere.reciprocal_involutive : Function.Involutive reciprocal := by
  have hinfty : reciprocal (OnePoint.infty) = ((0 : ℂ) : RiemannSphere) := rfl
  intro p
  induction p using OnePoint.rec with
  | infty => simp [hinfty]
  | coe z => simp []

/-- The reciprocal is holomorphic. -/
theorem RiemannSphere.reciprocal_holomorphic :
    ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ω reciprocal := by
  apply standardCharts.contMDiff_of_comp_affineMaps (modelWithCornersSelf ℂ ℂ)
  intro b
  have he : reciprocal ∘ standardCharts.affineMap b = standardCharts.affineMap (!b) := by
    funext z
    cases b
    · rfl
    · exact reciprocal_infinityParametrization z
  rw [he]
  exact standardCharts.affineMap_holomorphic (!b)

/-- The reciprocal as a biholomorphism. -/
def RiemannSphere.reciprocalBiholomorph : Biholomorph
    where
  toEquiv := reciprocal_involutive.toPerm reciprocal
  contMDiff_toFun := reciprocal_holomorphic
  contMDiff_invFun := reciprocal_holomorphic

/-- The reciprocal biholomorphism computes `1/z`. -/
@[simp]
theorem RiemannSphere.reciprocalBiholomorph_apply (p : RiemannSphere) :
    reciprocalBiholomorph p = reciprocal p :=
  rfl

/-- The complex affine homeomorphism `z ↦ az + b`. -/
def RiemannSphere.affineComplexHomeomorph (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)

/-- The affine map `z ↦ az + b` on the sphere. -/
def RiemannSphere.affineHomeomorph (a b : ℂ) (ha : a ≠ 0) : RiemannSphere ≃ₜ RiemannSphere :=
  (affineComplexHomeomorph a b ha).onePointCongr

/-- The affine map computes `az + b` on finite points. -/
@[simp]
theorem RiemannSphere.affineHomeomorph_coe (a b z : ℂ) (ha : a ≠ 0) :
    RiemannSphere.affineHomeomorph a b ha (z : RiemannSphere) =
      ((a * z + b : ℂ) : RiemannSphere) :=
  rfl

/-- The affine map fixes `∞`. -/
theorem RiemannSphere.affineHomeomorph_infinityParametrization (a b z : ℂ) (ha : a ≠ 0)
    (hz : a + b * z ≠ 0) :
    RiemannSphere.affineHomeomorph a b ha (infinityParametrization z) =
      infinityParametrization (z / (a + b * z)) := by
  have hinfty :
    RiemannSphere.affineHomeomorph a b ha ((OnePoint.infty) : RiemannSphere) =
      ((OnePoint.infty) : RiemannSphere) :=
    rfl
  by_cases hz0 : z = 0
  · subst z
    simp [hinfty]
  · rw [infinityParametrization_of_ne hz0, affineHomeomorph_coe,
      infinityParametrization_of_ne (div_ne_zero hz0 hz)]
    congr 1
    field_simp

/-- The affine map is holomorphic. -/
theorem RiemannSphere.affineHomeomorph_holomorphic (a b : ℂ) (ha : a ≠ 0) :
    ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ω
      (RiemannSphere.affineHomeomorph a b ha) := by
  apply standardCharts.contMDiff_of_comp_affineMaps (modelWithCornersSelf ℂ ℂ)
  intro chart
  cases chart
  · have hc : ContDiff ℂ ω (fun z : ℂ => a * z + b) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    exact (standardCharts.affineMap_holomorphic Bool.false).comp hc.contMDiff
  · intro z
    by_cases hz : z = 0
    · subst z
      have hd : ContDiffAt ℂ ω (fun w : ℂ => w / (a + b * w)) 0 :=
        contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
          (by simpa using ha)
      have hc :
        ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ω
          (fun w : ℂ => infinityParametrization (w / (a + b * w))) 0 :=
        (standardCharts.affineMap_holomorphic Bool.true).contMDiffAt.comp 0 hd.contMDiffAt
      apply hc.congr_of_eventuallyEq
      have hn : ∀ᶠ w : ℂ in 𝓝 0, a + b * w ≠ 0 :=
        (isOpen_ne_fun (continuous_const.add (continuous_const.mul continuous_id))
              continuous_const).mem_nhds
          (by simpa using ha)
      filter_upwards [hn] with w hw
      exact affineHomeomorph_infinityParametrization a b w ha hw
    · have hd : ContDiffAt ℂ ω (fun w : ℂ => a * w⁻¹ + b) z :=
        (contDiffAt_const.mul (contDiffAt_inv ℂ hz)).add contDiffAt_const
      have hc :
        ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ω
          (fun w : ℂ => ((a * w⁻¹ + b : ℂ) : RiemannSphere)) z :=
        (standardCharts.affineMap_holomorphic Bool.false).contMDiffAt.comp z hd.contMDiffAt
      apply hc.congr_of_eventuallyEq
      filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hz] with w hw
      change w ≠ 0 at hw
      change RiemannSphere.affineHomeomorph a b ha (infinityParametrization w) = _
      rw [infinityParametrization_of_ne hw, affineHomeomorph_coe]

/-- The inverse affine map is affine. -/
theorem RiemannSphere.affineHomeomorph_symm_eq (a b : ℂ) (ha : a ≠ 0) :
    ⇑(RiemannSphere.affineHomeomorph a b ha).symm =
      RiemannSphere.affineHomeomorph a⁻¹ (-a⁻¹ * b) (inv_ne_zero ha) := by
  funext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe
    z =>
    change ((a⁻¹ * (z - b) : ℂ) : RiemannSphere) = ((a⁻¹ * z + -a⁻¹ * b : ℂ) : RiemannSphere)
    congr 1
    ring

/-- The affine map as a biholomorphism. -/
def RiemannSphere.affineBiholomorph (a b : ℂ) (ha : a ≠ 0) : Biholomorph
    where
  toEquiv := (RiemannSphere.affineHomeomorph a b ha).toEquiv
  contMDiff_toFun := affineHomeomorph_holomorphic a b ha
  contMDiff_invFun := by
    change
      ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ω
        (RiemannSphere.affineHomeomorph a b ha).symm
    rw [affineHomeomorph_symm_eq]
    exact affineHomeomorph_holomorphic a⁻¹ (-a⁻¹ * b) (inv_ne_zero ha)

/-- The affine biholomorphism computes `az + b`. -/
@[simp]
theorem RiemannSphere.affineBiholomorph_coe (a b z : ℂ) (ha : a ≠ 0) :
    affineBiholomorph a b ha (z : RiemannSphere) = ((a * z + b : ℂ) : RiemannSphere) :=
  rfl

/-- The cross-ratio scale factor is nonzero. -/
theorem RiemannSphere.crossRatioScale_ne_zero (a b c : ℂ) (hab : a ≠ b) (hbc : b ≠ c) :
    (b - c) / (b - a) ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hab.symm)

/-- The cross-ratio residue factor is nonzero. -/
theorem RiemannSphere.crossRatioResidue_ne_zero (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (c - a) * ((b - c) / (b - a)) ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr hac.symm) (crossRatioScale_ne_zero a b c hab hbc)

/-- The biholomorphism sending three points to `0, 1, ∞`. -/
def RiemannSphere.threePointBiholomorph (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Biholomorph :=
  ((affineBiholomorph 1 (-c) one_ne_zero).trans reciprocalBiholomorph).trans
    (affineBiholomorph ((c - a) * ((b - c) / (b - a))) ((b - c) / (b - a))
      (crossRatioResidue_ne_zero a b c hab hac hbc))

/-- The three-point biholomorphism computes the cross ratio. -/
theorem RiemannSphere.threePointBiholomorph_coe (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (z : ℂ) (hz : z ≠ c) :
    threePointBiholomorph a b c hab hac hbc (z : RiemannSphere) =
      ((((z - a) * (b - c)) / ((z - c) * (b - a)) : ℂ) : RiemannSphere) := by
  change
    affineBiholomorph _ _ _
        (reciprocalBiholomorph (affineBiholomorph 1 (-c) one_ne_zero (z : RiemannSphere))) =
      _
  simp only [affineBiholomorph_coe, one_mul, ← sub_eq_add_neg, reciprocalBiholomorph_apply,
    reciprocal_coe, infinityParametrization_of_ne (sub_ne_zero.mpr hz), affineBiholomorph_coe]
  congr 1
  field_simp
  ring

/-- The three-point map sends the third point to `1`. -/
@[simp]
theorem RiemannSphere.threePointBiholomorph_third (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    threePointBiholomorph a b c hab hac hbc (c : RiemannSphere) =
      ((OnePoint.infty) : RiemannSphere) := by
  have hinfty (a b : ℂ) (ha : a ≠ 0) :
    affineBiholomorph a b ha ((OnePoint.infty) : RiemannSphere) =
      ((OnePoint.infty) : RiemannSphere) :=
    rfl
  have hreciprocal : reciprocal (OnePoint.infty) = ((0 : ℂ) : RiemannSphere) := rfl
  change
    affineBiholomorph _ _ _
        (reciprocalBiholomorph (affineBiholomorph 1 (-c) one_ne_zero (c : RiemannSphere))) =
      _
  simp [hinfty]

/-- The three-point map sends its pole point to `∞`. -/
@[simp]
theorem RiemannSphere.threePointBiholomorph_infty (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    threePointBiholomorph a b c hab hac hbc ((OnePoint.infty) : RiemannSphere) =
      (((b - c) / (b - a) : ℂ) : RiemannSphere) := by
  have hinfty (a b : ℂ) (ha : a ≠ 0) :
    affineBiholomorph a b ha ((OnePoint.infty) : RiemannSphere) =
      ((OnePoint.infty) : RiemannSphere) :=
    rfl
  have hreciprocal : reciprocal (OnePoint.infty) = ((0 : ℂ) : RiemannSphere) := rfl
  change
    affineBiholomorph _ _ _
        (reciprocalBiholomorph
          (affineBiholomorph 1 (-c) one_ne_zero ((OnePoint.infty) : RiemannSphere))) =
      _
  simp [hinfty, hreciprocal]

/-! ### The cross ratio and the Möbius circle -/

/-- The cross ratio of four points. -/
def RiemannSphere.MobiusCircle.crossRatio (a b c z : ℂ) : ℂ :=
  ((z - a) * (b - c)) / ((z - c) * (b - a))

/-- The Möbius circle coefficient. -/
def RiemannSphere.MobiusCircle.coefficient (a b c : ℂ) : ℂ :=
  (b - c) / (b - a)

/-- The orientation factor of a Möbius circle. -/
def RiemannSphere.MobiusCircle.orientation (a b c : ℂ) : ℝ :=
  -(coefficient a b c).im

/-- The cross ratio equals the coefficient times the unit factor. -/
theorem RiemannSphere.MobiusCircle.crossRatio_eq_coefficient (a b c z : ℂ) :
    crossRatio a b c z = coefficient a b c * ((z - a) / (z - c)) := by
  simp only [crossRatio, coefficient, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Cross ratios with three unit-circle marks intertwine circle reflection and conjugation. -/
theorem RiemannSphere.MobiusCircle.crossRatio_inv_conj {a b c v : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hv : v ≠ 0) (hvc : v ≠ c) :
    RiemannSphere.MobiusCircle.crossRatio a b c ((conj v)⁻¹) =
      conj (RiemannSphere.MobiusCircle.crossRatio a b c v) := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  have hw0 : conj v ≠ 0 := map_ne_zero (starRingEnd ℂ) |>.mpr hv
  have hwc : conj v ≠ c⁻¹ := by
    rw [Complex.inv_eq_conj hc]
    exact (starRingEnd ℂ).injective.ne hvc
  have hwci : (conj v)⁻¹ ≠ c := by
    intro h
    apply hwc
    simpa only [inv_inv] using congrArg Inv.inv h
  have hba : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hwc' : conj v - c⁻¹ ≠ 0 := sub_ne_zero.mpr hwc
  have hwci' : (conj v)⁻¹-c ≠ 0 := sub_ne_zero.mpr hwci
  have hbia : b⁻¹-a⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hab.symm)
  simp only [RiemannSphere.MobiusCircle.crossRatio,map_div₀,map_mul,map_sub,
    ← Complex.inv_eq_conj ha,← Complex.inv_eq_conj hb,← Complex.inv_eq_conj hc]
  apply (div_eq_div_iff (mul_ne_zero hwci' hba) (mul_ne_zero hwc' hbia)).mpr
  field_simp
  <;> ring


/-- The circle coefficient is nonzero. -/
theorem RiemannSphere.MobiusCircle.coefficient_ne_zero {a b c : ℂ} (hba : b ≠ a) (hbc : b ≠ c) :
    coefficient a b c ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hba)

/-- The unit factor is nonzero. -/
theorem RiemannSphere.MobiusCircle.unit_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h
  simp [h] at hz

/-- The coefficient times the conjugate identity. -/
theorem RiemannSphere.MobiusCircle.coefficient_mul_eq_conj_mul {a b c : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hba : b ≠ a) :
    coefficient a b c * a = conj (coefficient a b c) * c := by
  have ha0 := unit_ne_zero ha
  have hb0 := unit_ne_zero hb
  have hc0 := unit_ne_zero hc
  have hba0 := sub_ne_zero.mpr hba
  simp only [coefficient, map_div₀, map_sub, ← Complex.inv_eq_conj ha, ← Complex.inv_eq_conj hb,
    ← Complex.inv_eq_conj hc]
  field_simp
  ring

/-- The orientation factor is nonzero. -/
theorem RiemannSphere.MobiusCircle.orientation_ne_zero {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hba : b ≠ a) (hbc : b ≠ c) (hac : a ≠ c) : orientation a b c ≠ 0 := by
  intro h
  have him : (coefficient a b c).im = 0 := neg_eq_zero.mp h
  have hd := coefficient_mul_eq_conj_mul ha hb hc hba
  rw [Complex.conj_eq_iff_im.mpr him] at hd
  exact hac (mul_left_cancel₀ (coefficient_ne_zero hba hbc) hd)

/-- The imaginary part of the circle numerator. -/
theorem RiemannSphere.MobiusCircle.numerator_im {a c d : ℂ} (hc : ‖c‖ = 1)
    (hd : d * a = conj d * c) (z : ℂ) :
    (d * (z - a) * conj (z - c)).im = d.im * (Complex.normSq z - 1) := by
  have hcross : conj (d * z * conj c) = conj d * c * conj z := by
    simp only [map_mul, starRingEnd_self_apply]
    ring
  have hconst : conj d * c * conj c = conj d := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  have heq :
    d * (z - a) * conj (z - c) =
      d * (Complex.normSq z : ℂ) - (d * z * conj c + conj (d * z * conj c)) + conj d := by
    calc
      d * (z - a) * conj (z - c) =
          d * (z * conj z) - (d * z * conj c + d * a * conj z) + d * a * conj c := by
        rw [map_sub]
        ring
      _ = _ := by rw [Complex.mul_conj, hd, hconst, hcross]
  rw [heq]
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_im]
  ring

/-- The imaginary part of the cross ratio. -/
theorem RiemannSphere.MobiusCircle.crossRatio_im {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hba : b ≠ a) (z : ℂ) :
    (crossRatio a b c z).im = orientation a b c * (1 - ‖z‖ ^ 2) / Complex.normSq (z - c) := by
  have heq :
    crossRatio a b c z =
      (coefficient a b c * (z - a) * conj (z - c)) / (Complex.normSq (z - c) : ℂ) := by
    rw [crossRatio_eq_coefficient, div_eq_mul_inv, Complex.inv_def]
    simp only [div_eq_mul_inv, Complex.ofReal_inv]
    ring
  rw [heq, Complex.div_ofReal_im, numerator_im hc (coefficient_mul_eq_conj_mul ha hb hc hba),
    Complex.normSq_eq_norm_sq]
  unfold orientation
  ring

/-- The oriented imaginary part of the cross ratio. -/
theorem RiemannSphere.MobiusCircle.orientation_mul_crossRatio_im {a b c : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hba : b ≠ a) (z : ℂ) :
    orientation a b c * (crossRatio a b c z).im =
      orientation a b c ^ 2 * (1 - ‖z‖ ^ 2) / Complex.normSq (z - c) := by
  rw [crossRatio_im ha hb hc hba]
  ring

/-- Positivity of the oriented imaginary part. -/
theorem RiemannSphere.MobiusCircle.orientation_mul_crossRatio_im_pos_iff {a b c z : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hba : b ≠ a) (hbc : b ≠ c) (hac : a ≠ c)
    (hzc : z ≠ c) : 0 < orientation a b c * (crossRatio a b c z).im ↔ ‖z‖ < 1 := by
  have hK := sq_pos_of_ne_zero (orientation_ne_zero ha hb hc hba hbc hac)
  have hd : 0 < Complex.normSq (z - c) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hzc)
  rw [orientation_mul_crossRatio_im ha hb hc hba, div_pos_iff_of_pos_right hd,
    mul_pos_iff_of_pos_left hK, sub_pos, sq_lt_one_iff₀ (norm_nonneg z)]

/-- Negativity of the oriented imaginary part. -/
theorem RiemannSphere.MobiusCircle.orientation_mul_crossRatio_im_neg_iff {a b c z : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hba : b ≠ a) (hbc : b ≠ c) (hac : a ≠ c)
    (hzc : z ≠ c) : orientation a b c * (crossRatio a b c z).im < 0 ↔ 1 < ‖z‖ := by
  have hK := sq_pos_of_ne_zero (orientation_ne_zero ha hb hc hba hbc hac)
  have hd : 0 < Complex.normSq (z - c) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hzc)
  have heq :
    -(orientation a b c * (crossRatio a b c z).im) =
      orientation a b c ^ 2 * (‖z‖ ^ 2 - 1) / Complex.normSq (z - c) := by
    rw [orientation_mul_crossRatio_im ha hb hc hba]
    ring
  rw [← neg_pos, heq, div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left hK, sub_pos,
    one_lt_sq_iff₀ (norm_nonneg z)]

/-- The oriented imaginary part of the coefficient. -/
theorem RiemannSphere.MobiusCircle.orientation_mul_coefficient_im (a b c : ℂ) :
    orientation a b c * (coefficient a b c).im = -(orientation a b c ^ 2) := by
  unfold orientation
  ring

/-- The oriented coefficient's imaginary part is negative. -/
theorem RiemannSphere.MobiusCircle.orientation_mul_coefficient_im_neg {a b c : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hba : b ≠ a) (hbc : b ≠ c) (hac : a ≠ c) :
    orientation a b c * (coefficient a b c).im < 0 := by
  rw [orientation_mul_coefficient_im]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (orientation_ne_zero ha hb hc hba hbc hac))

/-- The cross ratio at zero. -/
theorem RiemannSphere.MobiusCircle.crossRatio_at_zero (a b c : ℂ) : crossRatio a b c a = 0 := by
  simp [crossRatio]

/-- The cross ratio at one. -/
theorem RiemannSphere.MobiusCircle.crossRatio_at_one {a b c : ℂ} (hba : b ≠ a) (hbc : b ≠ c) :
    crossRatio a b c b = 1 := by
  unfold crossRatio
  rw [mul_comm (b - c) (b - a)]
  exact div_self (mul_ne_zero (sub_ne_zero.mpr hba) (sub_ne_zero.mpr hbc))

/-! ### The finite image and the disc-to-half-plane map -/

/-- The finite image of a sphere subset. -/
def RiemannSphere.finiteImage (s : Set ℂ) : Set RiemannSphere :=
  ((↑) : ℂ → RiemannSphere) '' s

/-- A finite point lies in the finite image. -/
@[simp]
theorem RiemannSphere.coe_mem_finiteImage_iff (s : Set ℂ) (z : ℂ) :
    (z : RiemannSphere) ∈ finiteImage s ↔ z ∈ s := by simp [finiteImage]

/-- `∞` is not in the finite image. -/
@[simp]
theorem RiemannSphere.infty_not_mem_finiteImage (s : Set ℂ) :
    ((OnePoint.infty) : RiemannSphere) ∉ finiteImage s := by simp [finiteImage]

/-- The cross ratio is holomorphic on the disc. -/
theorem RiemannSphere.crossRatio_holomorphicOn_disc {a b c : ℂ} (hab : a ≠ b) (hc : ‖c‖ = 1) :
    ContDiffOn ℂ ω (MobiusCircle.crossRatio a b c) {z : ℂ | ‖z‖ < 1} := by
  intro z hz
  have hzc : z ≠ c := by
    intro he
    subst z
    exact (not_lt_of_ge hc.ge) hz
  have hden : (z - c) * (b - a) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hzc) (sub_ne_zero.mpr hab.symm)
  have hn : ContDiffAt ℂ ω (fun w : ℂ => (w - a) * (b - c)) z :=
    (contDiffAt_id.sub contDiffAt_const).mul contDiffAt_const
  have hd : ContDiffAt ℂ ω (fun w : ℂ => (w - c) * (b - a)) z :=
    (contDiffAt_id.sub contDiffAt_const).mul contDiffAt_const
  exact (hn.div hd hden).contDiffWithinAt

/-- The closed disc with the pole removed. -/
def RiemannSphere.closedDiscWithoutPole (c : ℂ) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ z ≠ c}

/-- The closed oriented half-plane of the Möbius circle. -/
def RiemannSphere.closedOrientedHalfPlane (k : ℝ) : Set ℂ :=
  {w | 0 ≤ k * w.im}

/-- The finite image of a sphere set is homeomorphic to it. -/
def RiemannSphere.finiteImageHomeomorph (s : Set ℂ) : s ≃ₜ finiteImage s :=
  (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.homeomorphImage s

/-- The finite-image homeomorphism inverse computes the coercion. -/
@[simp]
theorem RiemannSphere.finiteImageHomeomorph_symm_apply_coe (s : Set ℂ) (p : finiteImage s) :
    (((finiteImageHomeomorph s).symm p : ℂ) : RiemannSphere) = (p : RiemannSphere) := by
  exact congrArg Subtype.val ((finiteImageHomeomorph s).apply_symm_apply p)

/-- Nonnegativity of the oriented imaginary part. -/
theorem RiemannSphere.orientation_mul_crossRatio_im_nonneg_iff {a b c : ℂ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {z : ℂ}
    (hzc : z ≠ c) :
    0 ≤ MobiusCircle.orientation a b c * (MobiusCircle.crossRatio a b c z).im ↔ ‖z‖ ≤ 1 := by
  have h :=
    not_congr (MobiusCircle.orientation_mul_crossRatio_im_neg_iff ha hb hc hab.symm hbc hac hzc)
  simpa only [not_lt] using h

/-- The three-point map lands in the closed half-plane exactly on the circle side. -/
theorem RiemannSphere.threePointBiholomorph_mem_closedHalfPlane_iff {a b c : ℂ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (p : RiemannSphere) :
    threePointBiholomorph a b c hab hac hbc p ∈
        finiteImage (closedOrientedHalfPlane (MobiusCircle.orientation a b c)) ↔
      p ∈ finiteImage (closedDiscWithoutPole c) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [threePointBiholomorph_infty]
    simp only [coe_mem_finiteImage_iff, infty_not_mem_finiteImage, iff_false,
      closedOrientedHalfPlane, Set.mem_ofPred_eq]
    exact not_le_of_gt (MobiusCircle.orientation_mul_coefficient_im_neg ha hb hc hab.symm hbc hac)
  | coe z =>
    by_cases hzc : z = c
    · subst z
      simp [closedDiscWithoutPole]
    · rw [threePointBiholomorph_coe a b c hab hac hbc z hzc]
      simp only [coe_mem_finiteImage_iff, closedOrientedHalfPlane, closedDiscWithoutPole,
        Set.mem_ofPred_eq, and_iff_left hzc]
      exact orientation_mul_crossRatio_im_nonneg_iff hab hac hbc ha hb hc hzc

/-- The closed disc is sphere-homeomorphic to the closed half-plane. -/
def RiemannSphere.closedDiscHalfPlaneSphereHomeomorph {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    finiteImage (closedDiscWithoutPole c) ≃ₜ
      finiteImage (closedOrientedHalfPlane (MobiusCircle.orientation a b c)) :=
  (threePointBiholomorph a b c hab hac hbc).toHomeomorph.subtype
    (fun p => (threePointBiholomorph_mem_closedHalfPlane_iff hab hac hbc ha hb hc p).symm)

/-- The closed disc is homeomorphic to the closed half-plane. -/
def RiemannSphere.closedDiscHalfPlaneHomeomorph {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    closedDiscWithoutPole c ≃ₜ closedOrientedHalfPlane (MobiusCircle.orientation a b c) :=
  ((finiteImageHomeomorph (closedDiscWithoutPole c)).trans
        (closedDiscHalfPlaneSphereHomeomorph hab hac hbc ha hb hc)).trans
    (finiteImageHomeomorph (closedOrientedHalfPlane (MobiusCircle.orientation a b c))).symm

/-- The disc–half-plane homeomorphism computes through the sphere map. -/
theorem RiemannSphere.closedDiscHalfPlaneHomeomorph_sphere {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (z : closedDiscWithoutPole c) :
    (((closedDiscHalfPlaneHomeomorph hab hac hbc ha hb hc z :
            closedOrientedHalfPlane (MobiusCircle.orientation a b c)) :
          ℂ) :
        RiemannSphere) =
      threePointBiholomorph a b c hab hac hbc ((z : ℂ) : RiemannSphere) := by
  exact
    finiteImageHomeomorph_symm_apply_coe
      (closedOrientedHalfPlane (MobiusCircle.orientation a b c))
      (closedDiscHalfPlaneSphereHomeomorph hab hac hbc ha hb hc
        (finiteImageHomeomorph (closedDiscWithoutPole c) z))

/-- The disc–half-plane homeomorphism computes the cross ratio. -/
@[simp]
theorem RiemannSphere.closedDiscHalfPlaneHomeomorph_apply {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (z : closedDiscWithoutPole c) :
    (closedDiscHalfPlaneHomeomorph hab hac hbc ha hb hc z : ℂ) =
      MobiusCircle.crossRatio a b c z := by
  apply OnePoint.coe_injective
  rw [closedDiscHalfPlaneHomeomorph_sphere,
    threePointBiholomorph_coe a b c hab hac hbc z z.property.2]
  rfl

/-- The strict half-plane corresponds to the open disc. -/
theorem RiemannSphere.closedDiscHalfPlaneHomeomorph_strict_iff {a b c : ℂ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (z : closedDiscWithoutPole c) :
    0 <
        MobiusCircle.orientation a b c *
          (closedDiscHalfPlaneHomeomorph hab hac hbc ha hb hc z : ℂ).im ↔
      ‖(z : ℂ)‖ < 1 := by
  rw [closedDiscHalfPlaneHomeomorph_apply]
  exact MobiusCircle.orientation_mul_crossRatio_im_pos_iff ha hb hc hab.symm hbc hac z.property.2

/-- A two-point fractional-linear coordinate has a pole-safe quantitative inverse
near its first marked point. The inverse identities hold at every point away
from the second marked point; the local norm bound includes the zero numerator.
This is the general distinct-point form of the reviewed reverse-coordinate
argument (P65–81; G2a/G2b/G2c), independent of any triangle or disc map. -/
theorem Complex.fractionalLinear_reverse_local (α β : ℂ) (hαβ : α ≠ β)
    (R : ℝ) (hR : 0 < R) :
    let s := ‖α - β‖
    let U := fun z : ℂ => (z - α) / (z - β)
    let C := fun u : ℂ => (α - β * u) / (1 - u)
    let h := min (s / 4) (s * R / 4)
    0 < s ∧ 0 < h ∧
    (∀ z : ℂ, ‖z - α‖ < h →
      s - ‖z - α‖ ≤ ‖z - β‖ ∧ s / 2 < s - ‖z - α‖ ∧
      ‖U z‖ ≤ 2 * ‖z - α‖ / s ∧ 2 * ‖z - α‖ / s < R / 2 ∧
      R / 2 < R ∧ z ≠ β ∧ U z ≠ 1) ∧
    (∀ z : ℂ, z ≠ β →
      1 - U z = (α - β) / (z - β) ∧ (α - β) / (z - β) ≠ 0 ∧
      α - β * U z = (α - β) * z / (z - β) ∧ C (U z) = z) := by
  -- G2a (P76–81): subtract with the source pole excluded, then divide.
  have inverse_algebra (α β : ℂ) (hαβ : α ≠ β) (z : ℂ) (hz : z ≠ β) :
      1 - (z - α) / (z - β) = (α - β) / (z - β) ∧
      (α - β) / (z - β) ≠ 0 ∧
      α - β * ((z - α) / (z - β)) = (α - β) * z / (z - β) ∧
      (α - β * ((z - α) / (z - β))) / (1 - (z - α) / (z - β)) = z := by
    have hden : z - β ≠ 0 := sub_ne_zero.mpr hz
    have hnum : α - β ≠ 0 := sub_ne_zero.mpr hαβ
    have hfirst : 1 - (z - α) / (z - β) = (α - β) / (z - β) := by
      field_simp
      <;> ring
    have hsecond : α - β * ((z - α) / (z - β)) = (α - β) * z / (z - β) := by
      field_simp
      <;> ring
    refine ⟨hfirst, div_ne_zero hnum hden, hsecond, ?_⟩
    rw [hfirst, hsecond]
    field_simp
  -- G2b (P65–73): reverse triangle and the two source-radius restrictions.
  have local_bounds (α β : ℂ) (hαβ : α ≠ β) (R : ℝ) (hR : 0 < R) :
      let s := ‖α - β‖
      let h := min (s / 4) (s * R / 4)
      0 < s ∧ 0 < h ∧ ∀ z : ℂ, ‖z - α‖ < h →
        s - ‖z - α‖ ≤ ‖z - β‖ ∧ s / 2 < s - ‖z - α‖ ∧
        ‖(z - α) / (z - β)‖ ≤ 2 * ‖z - α‖ / s ∧
        2 * ‖z - α‖ / s < R / 2 ∧ R / 2 < R := by
    dsimp only
    have hs : 0 < ‖α - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hαβ)
    have hh : 0 < min (‖α - β‖ / 4) (‖α - β‖ * R / 4) :=
      lt_min (div_pos hs (by norm_num)) (div_pos (mul_pos hs hR) (by norm_num))
    refine ⟨hs, hh, ?_⟩
    intro z hz
    have hzquarter := lt_of_lt_of_le hz (min_le_left _ _)
    have hzR := lt_of_lt_of_le hz (min_le_right _ _)
    have hd : ‖α - β‖ - ‖z - α‖ ≤ ‖z - β‖ := by
      have hu := norm_add_le (z - β) (α - z)
      have he : (z - β) + (α - z) = α - β := by ring
      rw [he, norm_sub_rev α z] at hu
      linarith
    have hhalf : ‖α - β‖ / 2 < ‖α - β‖ - ‖z - α‖ := by linarith
    have hn : ‖(z - α) / (z - β)‖ ≤ 2 * ‖z - α‖ / ‖α - β‖ := by
      rw [norm_div]
      calc
        ‖z - α‖ / ‖z - β‖ ≤ ‖z - α‖ / (‖α - β‖ / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hs) (hhalf.trans_le hd).le
        _ = 2 * ‖z - α‖ / ‖α - β‖ := by ring
    have hsmall : 2 * ‖z - α‖ / ‖α - β‖ < R / 2 := by
      apply (div_lt_iff₀ hs).mpr
      nlinarith
    exact ⟨hd, hhalf, hn, hsmall, by linarith⟩
  -- G2c: assemble local bounds and the unrestricted off-pole inverse.
  dsimp only
  obtain ⟨hs, hh, hb⟩ := local_bounds α β hαβ R hR
  refine ⟨hs, hh, ?_, fun z hz => inverse_algebra α β hαβ z hz⟩
  intro z hz
  obtain ⟨hd, hdhalf, hn, hsmall, hhalf⟩ := hb z hz
  have hden : 0 < ‖z - β‖ := (half_pos hs).trans (hdhalf.trans_le hd)
  have hzb : z ≠ β := sub_ne_zero.mp (norm_pos_iff.mp hden)
  have hi := inverse_algebra α β hαβ z hzb
  have hu : (z - α) / (z - β) ≠ 1 := by
    intro heq
    have hz0 : (α - β) / (z - β) = 0 := by rw [← hi.1, heq]; simp
    exact hi.2.1 hz0
  exact ⟨hd, hdhalf, hn, hsmall, hhalf, hzb, hu⟩

/-- The closed half-plane oriented by any nonzero real factor has its strict
half-plane as interior and the real axis as frontier. This is F11 of
`CENTER_LCP_FREE_MARKED_NORMALIZATION_TEXTBOOK.md`, P141–150: the open signed
sets and the two paths `w ± i*t*k` are preserved, without choosing a sign for `k`. -/
theorem RiemannSphere.closedOrientedHalfPlane_topology (k : ℝ) (hk : k ≠ 0) :
    interior (RiemannSphere.closedOrientedHalfPlane k) = {w : ℂ | 0 < k * w.im} ∧
    frontier (RiemannSphere.closedOrientedHalfPlane k) = {w : ℂ | w.im = 0} := by
  -- The canonical open sets and both approaching paths are retained for every real boundary point.
  have boundary_witnesses (w : ℂ) (hw : w.im = 0) :
      IsOpen {z : ℂ | 0 < k * z.im} ∧
      IsOpen {z : ℂ | k * z.im < 0} ∧
      IsClosed (RiemannSphere.closedOrientedHalfPlane k) ∧
      (∀ t : ℝ, k * (w + Complex.I * (t : ℂ) * (k : ℂ)).im = t * k ^ 2) ∧
      (∀ t : ℝ, k * (w - Complex.I * (t : ℂ) * (k : ℂ)).im = -(t * k ^ 2)) ∧
      Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ) * (k : ℂ)) (𝓝 0) (𝓝 w) ∧
      Tendsto (fun t : ℝ => w - Complex.I * (t : ℂ) * (k : ℂ)) (𝓝 0) (𝓝 w) := by
    have hL : Continuous (fun z : ℂ => k * z.im) :=
      continuous_const.mul Complex.continuous_im
    have hp : Continuous (fun t : ℝ => w + Complex.I * (t : ℂ) * (k : ℂ)) := by
      fun_prop
    have hm : Continuous (fun t : ℝ => w - Complex.I * (t : ℂ) * (k : ℂ)) := by
      fun_prop
    refine ⟨isOpen_lt continuous_const hL, isOpen_lt hL continuous_const,
      isClosed_le continuous_const hL, ?_, ?_, ?_, ?_⟩
    · intro t
      simp [Complex.mul_im, hw]
      <;> ring
    · intro t
      simp [Complex.mul_im, hw]
      <;> ring
    · simpa using hp.continuousAt.tendsto (x := (0 : ℝ))
    · simpa using hm.continuousAt.tendsto (x := (0 : ℝ))
  -- For positive t the paths have opposite strict signs, regardless of the sign of k.
  have boundary_signs (t : ℝ) (ht : 0 < t) :
      0 < t * k ^ 2 ∧ -(t * k ^ 2) < 0 := by
    have h : 0 < t * k ^ 2 := mul_pos ht (sq_pos_of_ne_zero hk)
    exact ⟨h, neg_neg_of_pos h⟩
  -- The signed coordinate is onto: I*(y/k) maps to y. Apply the existing
  -- interior/frontier preimage theorems with this same surjectivity witness.
  let L : ℂ →L[ℝ] ℝ := k • Complex.imCLM
  have hL (w : ℂ) : L w = k * w.im := rfl
  have hsurj : Function.Surjective L := by
    intro y
    refine ⟨Complex.I * ((y / k : ℝ) : ℂ), ?_⟩
    change k * (Complex.I * ((y / k : ℝ) : ℂ)).im = y
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    field_simp
  have hP : RiemannSphere.closedOrientedHalfPlane k = L ⁻¹' Set.Ici 0 := by
    ext w
    rfl
  have hzero : L ⁻¹' ({0} : Set ℝ) = {w : ℂ | w.im = 0} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hL]
    exact mul_eq_zero.trans (or_iff_right hk)
  constructor
  · rw [hP, L.interior_preimage hsurj, interior_Ici]
    ext w
    rfl
  · rw [hP, L.frontier_preimage hsurj, frontier_Ici]
    exact hzero

/-- The explicit rational inverse of the three-point normalization, with both
punctured-plane inverse laws, all closed/strict/real ranges and preimages,
and both quotient and subtype continuities. This is the FREE F5–F9 calculation
of `CENTER_LCP_FREE_MARKED_NORMALIZATION_TEXTBOOK.md`, P95–137.
The inverse is identified with the same existing disc/half-plane homeomorphism;
no orientation sign or native construction data is assumed. -/
theorem RiemannSphere.closedDiscHalfPlaneHomeomorph_inverse_receipt
    (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    let d := RiemannSphere.MobiusCircle.coefficient a b c
    let k := RiemannSphere.MobiusCircle.orientation a b c
    let M := RiemannSphere.MobiusCircle.crossRatio a b c
    let R := fun w : ℂ => (w * c - d * a) / (w - d)
    let B := RiemannSphere.closedDiscWithoutPole c
    let P := RiemannSphere.closedOrientedHalfPlane k
    let U : Set ℂ := {z | ‖z‖ < 1}
    let S : Set ℂ := {z | ‖z‖ = 1 ∧ z ≠ c}
    let V : Set ℂ := {w | 0 < k * w.im}
    let A : Set ℂ := {w | w.im = 0}
    let H := RiemannSphere.closedDiscHalfPlaneHomeomorph hab hac hbc ha hb hc
    (∀ z : ℂ, z ≠ c →
      (z - c) * (b - a) ≠ 0 ∧
      M z - d = d * (c - a) / (z - c) ∧ M z - d ≠ 0 ∧
      M z * c - d * a = d * z * (c - a) / (z - c) ∧ R (M z) = z) ∧
    (∀ w : ℂ, w ≠ d →
      w - d ≠ 0 ∧ R w - c = d * (c - a) / (w - d) ∧ R w - c ≠ 0 ∧
      R w - a = w * (c - a) / (w - d) ∧ M (R w) = w) ∧
    Set.BijOn M {z | z ≠ c} {w | w ≠ d} ∧
    Set.BijOn R {w | w ≠ d} {z | z ≠ c} ∧
    k * d.im = -(k ^ 2) ∧ k * d.im < 0 ∧
    (∀ w ∈ P, w ≠ d ∧ R w ∈ B) ∧
    Set.MapsTo M B P ∧ Set.BijOn M B P ∧ Set.BijOn R P B ∧
    M '' B = P ∧ R '' P = B ∧
    (∀ w ∈ P, (‖R w‖ < 1 ↔ 0 < k * w.im) ∧
      (R w ∈ S ↔ w.im = 0)) ∧
    M '' U = V ∧ R '' V = U ∧ M '' S = A ∧ R '' A = S ∧
    B ∩ M ⁻¹' V = U ∧ B ∩ M ⁻¹' A = S ∧
    P ∩ R ⁻¹' U = V ∧ P ∩ R ⁻¹' S = A ∧
    ContinuousOn M {z | z ≠ c} ∧ ContinuousOn R {w | w ≠ d} ∧
    (∀ hM : ∀ z : B, M z ∈ P,
      Continuous (fun z : B => (⟨M z, hM z⟩ : P))) ∧
    (∀ hR : ∀ w : P, R w ∈ B,
      Continuous (fun w : P => (⟨R w, hR w⟩ : B))) ∧
    (∀ z : B, (H z : ℂ) = M z) ∧
    (∀ w : P, (H.symm w : ℂ) = R w) := by
  classical
  -- F5a/F5b: full distinct-triple algebra, independent of unit norms.
  have f5_forward (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      let d := RiemannSphere.MobiusCircle.coefficient a b c
      let M := RiemannSphere.MobiusCircle.crossRatio a b c
      let R := fun w : ℂ => (w * c - d * a) / (w - d)
      ∀ z : ℂ, z ≠ c →
        (z - c) * (b - a) ≠ 0 ∧
        M z - d = d * (c - a) / (z - c) ∧ M z - d ≠ 0 ∧
        M z * c - d * a = d * z * (c - a) / (z - c) ∧ R (M z) = z := by
    dsimp only
    let d := RiemannSphere.MobiusCircle.coefficient a b c
    have hd : d ≠ 0 := RiemannSphere.MobiusCircle.coefficient_ne_zero hab.symm hbc
    have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
    intro z hz
    have hzc : z - c ≠ 0 := sub_ne_zero.mpr hz
    have hden : (z - c) * (b - a) ≠ 0 :=
      mul_ne_zero hzc (sub_ne_zero.mpr hab.symm)
    have hdiff : RiemannSphere.MobiusCircle.crossRatio a b c z - d =
        d * (c - a) / (z - c) := by
      rw [RiemannSphere.MobiusCircle.crossRatio_eq_coefficient]
      change d * ((z - a) / (z - c)) - d = d * (c - a) / (z - c)
      field_simp
      <;> ring
    have hnonzero : RiemannSphere.MobiusCircle.crossRatio a b c z - d ≠ 0 := by
      rw [hdiff]
      exact div_ne_zero (mul_ne_zero hd hca) hzc
    have hnum : RiemannSphere.MobiusCircle.crossRatio a b c z * c - d * a =
        d * z * (c - a) / (z - c) := by
      rw [RiemannSphere.MobiusCircle.crossRatio_eq_coefficient]
      change d * ((z - a) / (z - c)) * c - d * a = d * z * (c - a) / (z - c)
      field_simp
      <;> ring
    refine ⟨hden, hdiff, hnonzero, hnum, ?_⟩
    change (RiemannSphere.MobiusCircle.crossRatio a b c z * c - d * a) /
      (RiemannSphere.MobiusCircle.crossRatio a b c z - d) = z
    rw [hnum, hdiff]
    field_simp
    <;> ring

  have f5_reverse (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      let d := RiemannSphere.MobiusCircle.coefficient a b c
      let M := RiemannSphere.MobiusCircle.crossRatio a b c
      let R := fun w : ℂ => (w * c - d * a) / (w - d)
      ∀ w : ℂ, w ≠ d →
        w - d ≠ 0 ∧ R w - c = d * (c - a) / (w - d) ∧ R w - c ≠ 0 ∧
        R w - a = w * (c - a) / (w - d) ∧ M (R w) = w := by
    dsimp only
    let d := RiemannSphere.MobiusCircle.coefficient a b c
    have hd : d ≠ 0 := RiemannSphere.MobiusCircle.coefficient_ne_zero hab.symm hbc
    have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
    intro w hw
    have hwd : w - d ≠ 0 := sub_ne_zero.mpr hw
    have hdiff : (w * c - d * a) / (w - d) - c = d * (c - a) / (w - d) := by
      field_simp
      <;> ring
    have hnonzero : (w * c - d * a) / (w - d) - c ≠ 0 := by
      rw [hdiff]
      exact div_ne_zero (mul_ne_zero hd hca) hwd
    have hnum : (w * c - d * a) / (w - d) - a = w * (c - a) / (w - d) := by
      field_simp
      <;> ring
    refine ⟨hwd, hdiff, hnonzero, hnum, ?_⟩
    rw [RiemannSphere.MobiusCircle.crossRatio_eq_coefficient]
    change d * (((w * c - d * a) / (w - d) - a) /
      ((w * c - d * a) / (w - d) - c)) = w
    rw [hnum, hdiff]
    field_simp
    <;> ring
  dsimp only
  let d := RiemannSphere.MobiusCircle.coefficient a b c
  let k := RiemannSphere.MobiusCircle.orientation a b c
  let M := RiemannSphere.MobiusCircle.crossRatio a b c
  let R := fun w : ℂ => (w * c - d * a) / (w - d)
  let B := RiemannSphere.closedDiscWithoutPole c
  let P := RiemannSphere.closedOrientedHalfPlane k
  let U : Set ℂ := {z | ‖z‖ < 1}
  let S : Set ℂ := {z | ‖z‖ = 1 ∧ z ≠ c}
  let V : Set ℂ := {w | 0 < k * w.im}
  let A : Set ℂ := {w | w.im = 0}
  let H := RiemannSphere.closedDiscHalfPlaneHomeomorph hab hac hbc ha hb hc
  -- F5: exact algebra obligations feed inverse-on and bijection APIs.
  have hforward := f5_forward a b c hab hac hbc
  have hreverse := f5_reverse a b c hab hac hbc
  have hRM (z : ℂ) (hz : z ≠ c) : R (M z) = z := (hforward z hz).2.2.2.2
  have hMR (w : ℂ) (hw : w ≠ d) : M (R w) = w := (hreverse w hw).2.2.2.2
  have hMc (z : ℂ) (hz : z ≠ c) : M z ≠ d :=
    sub_ne_zero.mp (hforward z hz).2.2.1
  have hRc (w : ℂ) (hw : w ≠ d) : R w ≠ c :=
    sub_ne_zero.mp (hreverse w hw).2.2.1
  have inv (s t : Set ℂ) (hs : s ⊆ {z | z ≠ c}) (ht : t ⊆ {w | w ≠ d}) :
      Set.InvOn R M s t :=
    ⟨fun z hz => hRM z (hs hz), fun w hw => hMR w (ht hw)⟩
  have bij (s t : Set ℂ) (hs : s ⊆ {z | z ≠ c}) (ht : t ⊆ {w | w ≠ d})
      (hm : Set.MapsTo M s t) (hr : Set.MapsTo R t s) :
      Set.BijOn M s t ∧ Set.BijOn R t s :=
    ⟨(inv s t hs ht).bijOn hm hr, (inv s t hs ht).symm.bijOn hr hm⟩
  have hplanes := bij {z | z ≠ c} {w | w ≠ d} (fun _ h => h) (fun _ h => h)
    (fun z hz => hMc z hz) (fun w hw => hRc w hw)
  -- F4/F6: actual weak/strict suppliers, with no positive orientation premise.
  have hk : k ≠ 0 :=
    RiemannSphere.MobiusCircle.orientation_ne_zero ha hb hc hab.symm hbc hac
  have hweak (z : ℂ) (hz : z ≠ c) : 0 ≤ k * (M z).im ↔ ‖z‖ ≤ 1 :=
    RiemannSphere.orientation_mul_crossRatio_im_nonneg_iff hab hac hbc ha hb hc hz
  have hstrict (z : ℂ) (hz : z ≠ c) : 0 < k * (M z).im ↔ ‖z‖ < 1 :=
    RiemannSphere.MobiusCircle.orientation_mul_crossRatio_im_pos_iff
      ha hb hc hab.symm hbc hac hz
  have hequal (z : ℂ) (hz : z ≠ c) : (M z).im = 0 ↔ ‖z‖ = 1 := by
    constructor
    · intro he
      have hw : ‖z‖ ≤ 1 := (hweak z hz).mp (by rw [he]; simp)
      have hn : ¬ ‖z‖ < 1 := by
        intro hn
        have hp := (hstrict z hz).mpr hn
        rw [he, mul_zero] at hp
        exact lt_irrefl 0 hp
      exact le_antisymm hw (le_of_not_gt hn)
    · intro he
      have hw : 0 ≤ k * (M z).im := (hweak z hz).mpr he.le
      have hn : ¬ 0 < k * (M z).im := by
        intro hn
        have hp := (hstrict z hz).mp hn
        rw [he] at hp
        exact lt_irrefl 1 hp
      exact (mul_eq_zero.mp (le_antisymm (le_of_not_gt hn) hw)).resolve_left hk
  have hdim : k * d.im = -(k ^ 2) :=
    RiemannSphere.MobiusCircle.orientation_mul_coefficient_im a b c
  have hdneg : k * d.im < 0 :=
    RiemannSphere.MobiusCircle.orientation_mul_coefficient_im_neg ha hb hc hab.symm hbc hac
  have hPd (w : ℂ) (hw : w ∈ P) : w ≠ d := by
    intro he
    subst w
    exact (not_le_of_gt hdneg) hw
  have hMP : Set.MapsTo M B P := fun z hz => (hweak z hz.2).mpr hz.1
  have hRP (w : ℂ) (hw : w ∈ P) : w ≠ d ∧ R w ∈ B := by
    have hd := hPd w hw
    have hc := hRc w hd
    refine ⟨hd, ?_, hc⟩
    apply (hweak (R w) hc).mp
    change 0 ≤ k * w.im at hw
    simpa only [hMR w hd] using hw
  have hclosed := bij B P (fun z hz => hz.2) hPd hMP (fun w hw => (hRP w hw).2)
  -- F7: complete finer range equivalences before the image/preimage recipes.
  have hRstrict (w : ℂ) (hw : w ∈ P) : ‖R w‖ < 1 ↔ 0 < k * w.im := by
    have hi := hstrict (R w) (hRP w hw).2.2
    rw [hMR w (hPd w hw)] at hi
    exact hi.symm
  have hRreal (w : ℂ) (hw : w ∈ P) : R w ∈ S ↔ w.im = 0 := by
    have hi := hequal (R w) (hRP w hw).2.2
    rw [hMR w (hPd w hw)] at hi
    exact ⟨fun h => hi.mpr h.1, fun h => ⟨hi.mp h, (hRP w hw).2.2⟩⟩
  have hUc (z : ℂ) (hz : z ∈ U) : z ≠ c := by
    intro he
    subst z
    exact (not_lt_of_ge hc.ge) hz
  have hVP : V ⊆ P := fun w hw =>
    show 0 ≤ k * w.im from le_of_lt (show 0 < k * w.im from hw)
  have hAP : A ⊆ P := by
    intro w hw
    change 0 ≤ k * w.im
    rw [show w.im = 0 from hw, mul_zero]
  have hopen := bij U V hUc (fun w hw => hPd w (hVP hw))
    (fun z hz => (hstrict z (hUc z hz)).mpr hz)
    (fun w hw => (hRstrict w (hVP hw)).mpr hw)
  have hcircle := bij S A (fun z hz => hz.2) (fun w hw => hPd w (hAP hw))
    (fun z hz => (hequal z hz.2).mpr hz.1)
    (fun w hw => (hRreal w (hAP hw)).mpr hw)
  have hpreU : B ∩ M ⁻¹' V = U := by
    ext z
    exact ⟨fun h => (hstrict z h.1.2).mp h.2,
      fun h => ⟨⟨le_of_lt h, hUc z h⟩, (hstrict z (hUc z h)).mpr h⟩⟩
  have hpreS : B ∩ M ⁻¹' A = S := by
    ext z
    exact ⟨fun h => ⟨(hequal z h.1.2).mp h.2, h.1.2⟩,
      fun h => ⟨⟨h.1.le, h.2⟩, (hequal z h.2).mpr h.1⟩⟩
  have hpreV : P ∩ R ⁻¹' U = V := by
    ext w
    exact ⟨fun h => (hRstrict w h.1).mp h.2,
      fun h => ⟨hVP h, (hRstrict w (hVP h)).mpr h⟩⟩
  have hpreA : P ∩ R ⁻¹' S = A := by
    ext w
    exact ⟨fun h => (hRreal w h.1).mp h.2,
      fun h => ⟨hAP h, (hRreal w (hAP h)).mpr h⟩⟩
  -- F8: actual quotient continuities, then domain and codomain restriction.
  have hCM : ContinuousOn M {z : ℂ | z ≠ c} :=
    ((continuous_id.sub continuous_const).mul continuous_const).continuousOn.div
      ((continuous_id.sub continuous_const).mul continuous_const).continuousOn
      (fun z hz => mul_ne_zero (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hab.symm))
  have hCR : ContinuousOn R {w : ℂ | w ≠ d} :=
    ((continuous_id.mul continuous_const).sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn (fun w hw => sub_ne_zero.mpr hw)
  have hCMsub (hM : ∀ z : B, M z ∈ P) :
      Continuous (fun z : B => (⟨M z, hM z⟩ : P)) :=
    (hCM.mono (fun z hz => hz.2)).domRestrict.subtype_mk hM
  have hCRsub (hR : ∀ w : P, R w ∈ B) :
      Continuous (fun w : P => (⟨R w, hR w⟩ : B)) :=
    (hCR.mono hPd).domRestrict.subtype_mk hR
  -- F9: identify the independently verified rational inverse with SAME H.symm.
  have hH (z : B) : (H z : ℂ) = M z :=
    RiemannSphere.closedDiscHalfPlaneHomeomorph_apply hab hac hbc ha hb hc z
  have hHs (w : P) : (H.symm w : ℂ) = R w := by
    have hm : M (H.symm w) = (w : ℂ) := by
      rw [← hH]
      exact congrArg Subtype.val (H.apply_symm_apply w)
    have hr := hRM (H.symm w) (H.symm w).property.2
    rw [hm] at hr
    exact hr.symm
  exact ⟨hforward, hreverse, hplanes.1, hplanes.2, hdim, hdneg, hRP,
    hMP, hclosed.1, hclosed.2, hclosed.1.image_eq, hclosed.2.image_eq,
    fun w hw => ⟨hRstrict w hw, hRreal w hw⟩,
    hopen.1.image_eq, hopen.2.image_eq, hcircle.1.image_eq, hcircle.2.image_eq,
    hpreU, hpreS, hpreV, hpreA, hCM, hCR, hCMsub, hCRsub, hH, hHs⟩

noncomputable section
set_option autoImplicit false
namespace ComplexGeometry

/-- The imaginary part of a quadratic quotient completes a square with either sign of the denominator. -/
theorem imaginary_square_div (t u : ℂ) (ht : t.im ≠ 0) :
    (u ^ 2 / t).im + ((u / t).im) ^ 2 / (t.im / Complex.normSq t) =
      u.im ^ 2 / t.im := by
  have ht0 : t ≠ 0 := by intro h; exact ht (by simp [h])
  have hnorm : Complex.normSq t ≠ 0 := mt Complex.normSq_eq_zero.mp ht0
  simp only [Complex.div_im, pow_two, Complex.mul_im, Complex.mul_re]
  field_simp
  simp only [Complex.normSq_apply]
  ring

end ComplexGeometry
end

/-! ### Three-point rigidity of the Riemann sphere -/

noncomputable section

/-- A holomorphic sphere homeomorphism fixing infinity induces an entire function on the finite chart. -/
theorem RiemannSphere.exists_entire_of_map_infty (e : RiemannSphere ≃ₜ RiemannSphere)
    (he : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 e) (hInfinity : e OnePoint.infty = OnePoint.infty) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z : ℂ, (f z : RiemannSphere) = e (z : RiemannSphere) := by
  let f : ℂ → ℂ := fun z => (e (z : RiemannSphere)).elim 0 id
  have hfinite (z : ℂ) : e (z : RiemannSphere) ≠ OnePoint.infty := by
    intro h
    exact OnePoint.coe_ne_infty z (e.injective (h.trans hInfinity.symm))
  have hcoe (z : ℂ) : (f z : RiemannSphere) = e (z : RiemannSphere) := by
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp (hfinite z)
    dsimp only [f]
    rw [← hw]
    rfl
  refine ⟨f,?_,hcoe⟩
  let χ := (RiemannSphere.standardCharts.parametrization false).symm
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 RiemannSphere :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self false)
  have hcoehol : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 ((↑) : ℂ → RiemannSphere) :=
    (RiemannSphere.standardCharts.affineMap_holomorphic false).of_le (by norm_num)
  have hehol := he.comp hcoehol
  have hfun : (fun z : ℂ => χ (e (z : RiemannSphere))) = f := by
    funext z
    rw [← hcoe]
    exact RiemannSphere.standardCharts.parametrization_symm_apply false (f z)
  intro z
  have hmem : e (z : RiemannSphere) ∈ χ.source := by
    change e (z : RiemannSphere) ∈ (RiemannSphere.standardCharts.parametrization false).target
    rw [TwoAffineCharts.parametrization_target]
    exact ⟨f z,hcoe z⟩
  have hd := ((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt (χ.open_source.mem_nhds hmem)).comp z (hehol z)
  dsimp only [Function.comp_def] at hd
  rw [hfun] at hd
  exact (contMDiffAt_iff_contDiffAt.mp hd).differentiableAt one_ne_zero

/-- An entire function with an entire left inverse has nonzero derivative. -/
theorem ComplexGeometry.entire_deriv_ne_zero_of_leftInverse {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hgf : Function.LeftInverse g f) (z : ℂ) : deriv f z ≠ 0 := by
  have hd := (hg (f z)).hasDerivAt.comp z (hf z).hasDerivAt
  have he : g ∘ f = id := funext hgf
  rw [he] at hd
  have hp := hd.unique (hasDerivAt_id z)
  intro hz
  rw [hz,mul_zero] at hp
  exact zero_ne_one hp

/-- Entire reciprocal coordinates with a simple zero at infinity force a normalized finite coordinate to be the identity. -/
theorem ComplexGeometry.entire_eq_id_of_reciprocal {f h : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hh : Differentiable ℂ h) (hh0 : h 0 = 0)
    (hhd : deriv h 0 ≠ 0) (hrel : ∀ z : ℂ, z ≠ 0 → h z⁻¹ = (f z)⁻¹) : f = id := by
  have hds : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr hf.differentiableOn)
  have hinv : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝 (0 : ℂ)) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  have hc : ContinuousAt (dslope h 0) 0 := continuousAt_dslope_same.mpr (hh 0)
  have hlim : Tendsto (fun z : ℂ => (dslope h 0 z⁻¹)⁻¹) (cocompact ℂ) (𝓝 ((deriv h 0)⁻¹)) := by
    simpa only [dslope_same,Function.comp_def] using (hc.tendsto.comp hinv).inv₀ (by simpa using hhd)
  have heq : dslope f 0 =ᶠ[cocompact ℂ] fun z : ℂ => (dslope h 0 z⁻¹)⁻¹ := by
    have hne : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
      rw [← Metric.cobounded_eq_cocompact]
      exact Bornology.eventually_ne_cobounded 0
    filter_upwards [hne] with z hz
    rw [dslope_of_ne f hz,dslope_of_ne h (inv_ne_zero hz),slope_def_field,slope_def_field,
      hf0,hh0,sub_zero,sub_zero,hrel z hz,inv_div]
    simp only [sub_zero,div_eq_mul_inv,inv_inv,mul_comm]
  have hconst := hds.eq_const_of_tendsto_cocompact (hlim.congr' heq.symm)
  have hunit : (deriv h 0)⁻¹ = 1 := by
    have hv := congrFun hconst 1
    simpa only [dslope_of_ne f one_ne_zero,slope_def_field,hf0,hf1,sub_zero,div_one,Function.const_apply] using hv.symm
  funext z
  have hv := sub_smul_dslope f 0 z
  rw [hconst,hunit,Function.const_apply,sub_zero,hf0,sub_zero,smul_eq_mul,mul_one] at hv
  exact hv.symm

/-- A biholomorphic self-map of the Riemann sphere fixing zero, one, and infinity is the identity. -/
theorem RiemannSphere.three_point_rigidity (e : RiemannSphere ≃ₜ RiemannSphere)
    (he : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 e) (he' : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 e.symm)
    (h₀ : e (0 : ℂ) = (0 : ℂ)) (h₁ : e (1 : ℂ) = (1 : ℂ))
    (hInfinity : e OnePoint.infty = OnePoint.infty) : e = Homeomorph.refl RiemannSphere := by
  obtain ⟨f,hf,hfe⟩ := RiemannSphere.exists_entire_of_map_infty e he hInfinity
  have hf0 : f 0 = 0 := OnePoint.coe_injective ((hfe 0).trans h₀)
  have hf1 : f 1 = 1 := OnePoint.coe_injective ((hfe 1).trans h₁)
  have hfn (z : ℂ) (hz : z ≠ 0) : f z ≠ 0 := by
    intro h
    apply hz
    apply OnePoint.coe_injective
    apply e.injective
    rw [← hfe z,h,h₀]
  let R : RiemannSphere ≃ₜ RiemannSphere := RiemannSphere.reciprocalBiholomorph.toHomeomorph
  let H := R.trans (e.trans R)
  have hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 R :=
    RiemannSphere.reciprocal_holomorphic.of_le (by norm_num)
  have hH : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 H := hr.comp (he.comp hr)
  have hHs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 H.symm := hr.comp (he'.comp hr)
  have hHInfinity : H OnePoint.infty = OnePoint.infty := by
    change RiemannSphere.reciprocal (e ((0 : ℂ) : RiemannSphere)) = OnePoint.infty
    rw [h₀,RiemannSphere.reciprocal_coe,RiemannSphere.infinityParametrization_zero]
  have hH0 : H (0 : ℂ) = (0 : ℂ) := by
    change RiemannSphere.reciprocal (e (RiemannSphere.reciprocal ((0 : ℂ) : RiemannSphere))) = (0 : ℂ)
    rw [RiemannSphere.reciprocal_coe,RiemannSphere.infinityParametrization_zero,hInfinity]
    rfl
  have hHsInfinity : H.symm OnePoint.infty = OnePoint.infty := by
    apply H.injective
    rw [H.apply_symm_apply,hHInfinity]
  obtain ⟨h,hh,hhe⟩ := RiemannSphere.exists_entire_of_map_infty H hH hHInfinity
  obtain ⟨k,hk,hke⟩ := RiemannSphere.exists_entire_of_map_infty H.symm hHs hHsInfinity
  have hh0 : h 0 = 0 := OnePoint.coe_injective ((hhe 0).trans hH0)
  have hleft : Function.LeftInverse k h := by
    intro z
    apply OnePoint.coe_injective
    rw [hke,hhe,H.symm_apply_apply]
  have hhd : deriv h 0 ≠ 0 := ComplexGeometry.entire_deriv_ne_zero_of_leftInverse hh hk hleft 0
  have hrel (z : ℂ) (hz : z ≠ 0) : h z⁻¹ = (f z)⁻¹ := by
    apply OnePoint.coe_injective
    rw [hhe]
    change RiemannSphere.reciprocal (e (RiemannSphere.reciprocal ((z⁻¹ : ℂ) : RiemannSphere))) = _
    rw [RiemannSphere.reciprocal_coe,RiemannSphere.infinityParametrization_of_ne (inv_ne_zero hz),
      inv_inv,← hfe z,RiemannSphere.reciprocal_coe,RiemannSphere.infinityParametrization_of_ne (hfn z hz)]
  have hid : f = id := ComplexGeometry.entire_eq_id_of_reciprocal hf hf0 hf1 hh hh0 hhd hrel
  apply Homeomorph.ext
  intro p
  induction p using OnePoint.rec with
  | infty => exact hInfinity
  | coe z => simpa only [hid,id_eq,Homeomorph.refl_apply] using (hfe z).symm


end
