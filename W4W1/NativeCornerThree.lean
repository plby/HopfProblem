/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Analysis.Complex.RiemannMapping.Existence
import Lib.Analysis.Complex.RiemannMapping.DiscBoundaryEscape
import Lib.Analysis.Complex.RiemannMapping.HalfStripChart
import Lib.Analysis.Complex.RiemannMapping.RectanglePrimitive
import Lib.Analysis.Complex.ModulusOneReflection
import Lib.Analysis.Complex.RiemannMapping.BoundaryDerivative
import Lib.Analysis.Complex.RiemannMapping.ConformalExtension
import Lib.Analysis.Complex.RiemannMapping.PrincipalRoot
import Lib.Analysis.Complex.RiemannMapping.DiscCompactification
import Shared.Proof.Analysis.Complex.RiemannMapping.SectorRoots
import Shared.Proof.Analysis.Complex.RiemannMapping.TriangleNormalization
import Center.Proof.Analysis.Complex.RiemannMapping.SectorRoots
noncomputable section
set_option autoImplicit false
open Complex
namespace W4W1.NativeCornerThree

def width : ℝ := 1 + Real.sqrt 2
def stripLeft : ℝ := -(width + 1) / 2
def corner : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
def domain : Set ℂ := {z | stripLeft < z.re ∧ z.re < -1 / 2 ∧
  0 < z.im ∧ 1 < ‖z + 1‖}
def cornerCayley (u : ℂ) : ℂ := (corner - star corner * u) / (1 - u)
def cornerChart (w : ℂ) : ℂ := cornerCayley (RiemannBoundary.principalRoot 3 w)
def rootRadius : ℝ := min (1 / 2) ((width / 2) / (4 * Real.sqrt 3))
def chartRadius : ℝ := rootRadius ^ 3

private theorem n01_positivity :
  0 < Real.sqrt 3 ∧ 0 < width ∧
  (-1 / 2 - stripLeft = width / 2) ∧ 0 < width / 2 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hw : 0 < width := by
    unfold width
    have := Real.sqrt_nonneg 2
    linarith
  refine ⟨hs, hw, ?_, div_pos hw (by norm_num)⟩
  unfold stripLeft
  ring

private def rho : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

private theorem rho_coordinates :
  ‖rho‖ = 1 ∧ rho ^ 2 = corner ∧
  (∀ u : ℂ, ‖u‖ < 1 → cornerCayley u + 1 = (rho - star rho * u) / (1 - u)) ∧
  (∀ u : ℂ,
    ‖rho - star rho * u‖ ^ 2 - ‖1 - u‖ ^ 2 =
      2 * u.re - 2 * (rho ^ 2 * star u).re ∧
    2 * u.re - 2 * (rho ^ 2 * star u).re = 3 * u.re - Real.sqrt 3 * u.im) := by
  have hs : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : ‖rho‖ = 1 := by
    have h : ‖rho‖ ^ 2 = (1 / 2 : ℝ) * (1 / 2) +
        (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) := by
      rw [← Complex.normSq_eq_norm_sq]
      rfl
    have := norm_nonneg rho
    nlinarith
  have hc : rho ^ 2 = corner := by
    apply Complex.ext <;>
      simp [pow_two, rho, corner, Complex.mul_re, Complex.mul_im] <;> nlinarith
  refine ⟨hn, hc, ?_, ?_⟩
  · intro u hu
    have hd : 1 - u ≠ 0 := by
      intro h
      have : u = 1 := by linear_combination -h
      simp [this] at hu
    unfold cornerCayley
    apply (eq_div_iff hd).mpr
    rw [add_mul, div_mul_cancel₀ _ hd]
    apply Complex.ext <;>
      simp [corner, rho, Complex.mul_re, Complex.mul_im] <;> ring
  · intro u
    rw [hc]
    constructor
    · simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [rho, corner, Complex.mul_re, Complex.mul_im]
      ring_nf
      rw [hs]
      ring
    · simp [corner, Complex.mul_re]
      ring

private theorem n02_coordinates (u : ℂ) (hu : ‖u‖ < 1) :
  0 < ‖1 - u‖ ^ 2 ∧
  cornerCayley u = (-1 / 2 : ℂ) +
    (Real.sqrt 3 / 2 : ℝ) * I * (1 + u) / (1 - u) ∧
  (cornerCayley u).re = -1 / 2 - Real.sqrt 3 * u.im / ‖1 - u‖ ^ 2 ∧
  (cornerCayley u).im = (Real.sqrt 3 / 2) * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 ∧
  ‖cornerCayley u + 1‖ ^ 2 - 1 = (3 * u.re - Real.sqrt 3 * u.im) / ‖1 - u‖ ^ 2 ∧
  0 < (cornerCayley u).im ∧
  ((cornerCayley u).re < -1 / 2 ↔ 0 < u.im) ∧
  (1 < ‖cornerCayley u + 1‖ ↔ 0 < 3 * u.re - Real.sqrt 3 * u.im) := by
  have hd : 1 - u ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    simp [this] at hu
  have hp : 0 < ‖1 - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hs := n01_positivity.1
  have hsq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hD : ‖1 - u‖ ^ 2 = (1 - u.re) ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  have hU : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hform : cornerCayley u = (-1 / 2 : ℂ) +
      (Real.sqrt 3 / 2 : ℝ) * I * (1 + u) / (1 - u) := by
    unfold cornerCayley
    field_simp [hd]
    apply Complex.ext <;> simp [corner, Complex.mul_re, Complex.mul_im] <;> ring
  have hre : (cornerCayley u).re = -1 / 2 - Real.sqrt 3 * u.im / ‖1 - u‖ ^ 2 := by
    simp [cornerCayley, Complex.div_re, corner, Complex.mul_re, Complex.mul_im,
      Complex.normSq_eq_norm_sq]
    field_simp
    nlinarith [hD]
  have him : (cornerCayley u).im =
      (Real.sqrt 3 / 2) * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
    simp [cornerCayley, Complex.div_im, corner, Complex.mul_re, Complex.mul_im,
      Complex.normSq_eq_norm_sq]
    rw [hU]
    ring
  have hnorm : ‖cornerCayley u + 1‖ ^ 2 - 1 =
      (3 * u.re - Real.sqrt 3 * u.im) / ‖1 - u‖ ^ 2 := by
    rw [rho_coordinates.2.2.1 u hu, norm_div, div_pow]
    apply (eq_div_iff (ne_of_gt hp)).mpr
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hp), one_mul]
    exact (rho_coordinates.2.2.2 u).1.trans (rho_coordinates.2.2.2 u).2
  have hip : 0 < (cornerCayley u).im := by
    rw [him]
    apply div_pos _ hp
    apply mul_pos (div_pos hs (by norm_num))
    have := norm_nonneg u
    nlinarith
  refine ⟨hp, hform, hre, him, hnorm, hip, ?_, ?_⟩
  · rw [hre]
    constructor <;> intro h
    · have : 0 < Real.sqrt 3 * u.im / ‖1 - u‖ ^ 2 := by linarith
      have := (div_pos_iff.mp this)
      rcases this with h | h <;> nlinarith [h.1, h.2]
    · have := div_pos (mul_pos hs h) hp
      linarith
  · have hn := norm_nonneg (cornerCayley u + 1)
    have he : 0 < ‖cornerCayley u + 1‖ ^ 2 - 1 ↔
        0 < 3 * u.re - Real.sqrt 3 * u.im := by
      rw [hnorm, div_pos_iff_of_pos_right hp]
    constructor
    · intro h
      apply he.mp
      nlinarith
    · intro h
      have := he.mpr h
      nlinarith

private theorem n03_radii :
  0 < rootRadius ∧ 0 < chartRadius ∧ rootRadius ≤ 1 / 2 ∧
  2 * Real.sqrt 3 * rootRadius ≤ (width / 2) / 2 := by
  obtain ⟨hs, hw, hg, hgap⟩ := n01_positivity
  have hR : 0 < rootRadius :=
    lt_min (by norm_num) (div_pos hgap (mul_pos (by norm_num) hs))
  refine ⟨hR, pow_pos hR 3, min_le_left _ _, ?_⟩
  have h := min_le_right (1 / 2 : ℝ) ((width / 2) / (4 * Real.sqrt 3))
  have hd : 0 < 4 * Real.sqrt 3 := mul_pos (by norm_num) hs
  have hbound := (le_div_iff₀ hd).mp h
  change rootRadius * (4 * Real.sqrt 3) ≤ width / 2 at hbound
  nlinarith

private theorem n03_root (w : ℂ) (hw : ‖w‖ < chartRadius) :
  ‖RiemannBoundary.principalRoot 3 w‖ < rootRadius := by
  rw [RiemannBoundary.norm_principalRoot]
  have h := Real.rpow_lt_rpow (norm_nonneg w) hw (by norm_num : 0 < (3 : ℝ)⁻¹)
  have heq : (rootRadius ^ 3) ^ ((3 : ℝ)⁻¹) = rootRadius := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt n03_radii.1)]
    norm_num
  exact h.trans_eq heq

private theorem n03_all_u (u : ℂ) (hu : ‖u‖ < rootRadius) :
  1 - ‖u‖ ≤ ‖1 - u‖ ∧ 1 / 2 < 1 - ‖u‖ ∧ 1 - u ≠ 0 ∧
  ‖cornerCayley u - corner‖ = Real.sqrt 3 * ‖u‖ / ‖1 - u‖ ∧
  ‖cornerCayley u - corner‖ < 2 * Real.sqrt 3 * rootRadius ∧
  stripLeft < -1 / 2 - (width / 2) / 2 ∧
  -1 / 2 - (width / 2) / 2 < (cornerCayley u).re ∧
  0 < (cornerCayley u).im ∧
  (cornerCayley u ∈ domain ↔ 0 < u.im ∧ 0 < 3 * u.re - Real.sqrt 3 * u.im) := by
  have hs := n01_positivity.1
  have hhalf : ‖u‖ < 1 / 2 := hu.trans_le n03_radii.2.2.1
  have hu1 : ‖u‖ < 1 := by linarith
  have hrev : 1 - ‖u‖ ≤ ‖1 - u‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) u
  have hdpos : 0 < ‖1 - u‖ := by linarith
  have hd : 1 - u ≠ 0 := norm_pos_iff.mp hdpos
  have hdisp : cornerCayley u - corner =
      ((Real.sqrt 3 : ℂ) * I * u) / (1 - u) := by
    unfold cornerCayley
    field_simp [hd]
    apply Complex.ext <;> simp [corner, Complex.mul_re, Complex.mul_im] <;> ring
  have hnorm : ‖cornerCayley u - corner‖ = Real.sqrt 3 * ‖u‖ / ‖1 - u‖ := by
    rw [hdisp, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, abs_of_pos hs, mul_one]
  have hbound : ‖cornerCayley u - corner‖ < 2 * Real.sqrt 3 * rootRadius := by
    rw [hnorm, div_lt_iff₀ hdpos]
    have hR := n03_radii.1
    have hp : 0 < Real.sqrt 3 * rootRadius := mul_pos hs hR
    have hmul := mul_lt_mul_of_pos_left hu hs
    nlinarith
  have hleft : stripLeft < -1 / 2 - (width / 2) / 2 := by
    have hg := n01_positivity.2.2.1
    have hp := n01_positivity.2.2.2
    linarith
  have hre : -1 / 2 - (width / 2) / 2 < (cornerCayley u).re := by
    have ha := Complex.abs_re_le_norm (cornerCayley u - corner)
    have hb := (abs_le.mp ha).1
    change -‖cornerCayley u - corner‖ ≤ (cornerCayley u).re - (-1 / 2) at hb
    have hr := n03_radii.2.2.2
    linarith
  obtain ⟨_, _, _, _, _, him, hire, hinorm⟩ := n02_coordinates u hu1
  refine ⟨hrev, by linarith, hd, hnorm, hbound, hleft, hre, him, ?_⟩
  change (stripLeft < (cornerCayley u).re ∧ (cornerCayley u).re < -1 / 2 ∧
    0 < (cornerCayley u).im ∧ 1 < ‖cornerCayley u + 1‖) ↔ _
  rw [hire, hinorm]
  exact ⟨fun h => ⟨h.2.1, h.2.2.2⟩,
    fun h => ⟨hleft.trans hre, h.1, him, h.2⟩⟩

theorem localSector :
  0 < Real.sqrt 3 ∧ 0 < width ∧
  (-1 / 2 - stripLeft = width / 2) ∧ 0 < width / 2 ∧
  0 < rootRadius ∧ 0 < chartRadius ∧
  rootRadius ≤ 1 / 2 ∧ 2 * Real.sqrt 3 * rootRadius ≤ (width / 2) / 2 ∧
  (∀ u : ℂ, ‖u‖ < 1 →
    0 < ‖1 - u‖ ^ 2 ∧
    cornerCayley u = (-1 / 2 : ℂ) +
      (Real.sqrt 3 / 2 : ℝ) * I * (1 + u) / (1 - u) ∧
    (cornerCayley u).re = -1 / 2 - Real.sqrt 3 * u.im / ‖1 - u‖ ^ 2 ∧
    (cornerCayley u).im = (Real.sqrt 3 / 2) * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 ∧
    ‖cornerCayley u + 1‖ ^ 2 - 1 = (3 * u.re - Real.sqrt 3 * u.im) / ‖1 - u‖ ^ 2 ∧
    0 < (cornerCayley u).im ∧
    ((cornerCayley u).re < -1 / 2 ↔ 0 < u.im) ∧
    (1 < ‖cornerCayley u + 1‖ ↔ 0 < 3 * u.re - Real.sqrt 3 * u.im)) ∧
  (∀ w : ℂ, ‖w‖ < chartRadius →
    ‖RiemannBoundary.principalRoot 3 w‖ < rootRadius) ∧
  (∀ u : ℂ, ‖u‖ < rootRadius →
    1 - ‖u‖ ≤ ‖1 - u‖ ∧ 1 / 2 < 1 - ‖u‖ ∧ 1 - u ≠ 0 ∧
    ‖cornerCayley u - corner‖ = Real.sqrt 3 * ‖u‖ / ‖1 - u‖ ∧
    ‖cornerCayley u - corner‖ < 2 * Real.sqrt 3 * rootRadius ∧
    stripLeft < -1 / 2 - (width / 2) / 2 ∧
    -1 / 2 - (width / 2) / 2 < (cornerCayley u).re ∧
    0 < (cornerCayley u).im ∧
    (cornerCayley u ∈ domain ↔ 0 < u.im ∧ 0 < 3 * u.re - Real.sqrt 3 * u.im)) := by
  obtain ⟨hs, hw, hg, hp⟩ := n01_positivity
  obtain ⟨hR, hd, hhalf, hbound⟩ := n03_radii
  exact ⟨hs, hw, hg, hp, hR, hd, hhalf, hbound,
    n02_coordinates, n03_root, n03_all_u⟩

private theorem n04_polar (w : ℂ) (hi : 0 < w.im) :
    let u := RiemannBoundary.principalRoot 3 w
    let q := ‖w‖ ^ (3 : ℝ)⁻¹
    let θ := w.arg / 3
    0 < q ∧ θ ∈ Set.Ioo 0 (Real.pi / 3) ∧
    u = (q : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) ∧
    0 < u.im ∧
    3 * u.re - Real.sqrt 3 * u.im =
      2 * Real.sqrt 3 * q * Real.sin (Real.pi / 3 - θ) ∧
    0 < 3 * u.re - Real.sqrt 3 * u.im := by
  dsimp only
  have hn := RiemannBoundary.norm_principalRoot 3 w
  have ha := RiemannBoundary.arg_principalRoot (by norm_num : 0 < 3) w
  have hu := RiemannBoundary.principalRoot_three_upper hi
  have hw : w ≠ 0 := by
    intro h
    simp [h] at hi
  refine ⟨Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) _, ?_, ?_, hu.1, ?_,
    sub_pos.mpr hu.2⟩
  · simpa only [ha, Nat.cast_ofNat] using
      RiemannBoundary.principalRoot_arg_mem_Ioo (by norm_num : 0 < 3) hi
  · simpa only [Complex.ofReal_cos, Complex.ofReal_sin, hn, ha, Nat.cast_ofNat] using
      (Complex.norm_mul_cos_add_sin_mul_I (RiemannBoundary.principalRoot 3 w)).symm
  · simpa only [hn, ha, Nat.cast_ofNat] using
      RiemannBoundary.cubic_sector_slack (RiemannBoundary.principalRoot 3 w)

private theorem n04_positive_root (t : ℝ) (ht : 0 < t) :
    RiemannBoundary.principalRoot 3 (t : ℂ) =
      ((t ^ (3 : ℝ)⁻¹ : ℝ) : ℂ) ∧
    0 < t ^ (3 : ℝ)⁻¹ ∧
    (RiemannBoundary.principalRoot 3 (t : ℂ)).im = 0 := by
  have hr := RiemannBoundary.principalRoot_ofReal_nonneg 3 ht.le
  exact ⟨hr, Real.rpow_pos_of_pos ht _, by rw [hr]; rfl⟩

private theorem n04_upper (w : ℂ) (hw : ‖w‖ < chartRadius)
    (hi : 0 < w.im) : cornerChart w ∈ domain := by
  have h := n04_polar w hi
  exact (localSector.2.2.2.2.2.2.2.2.2.2 _
    (localSector.2.2.2.2.2.2.2.2.2.1 w hw)).2.2.2.2.2.2.2.2.mpr
      ⟨h.2.2.2.1, h.2.2.2.2.2⟩

private theorem n04_positive (t : ℝ) (ht : 0 < t)
    (hb : |t| < chartRadius) : (cornerChart (t : ℂ)).re = -1 / 2 := by
  have hr := n04_positive_root t ht
  have hu := localSector.2.2.2.2.2.2.2.2.2.1 (t : ℂ)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb)
  have hu1 : ‖RiemannBoundary.principalRoot 3 (t : ℂ)‖ < 1 :=
    lt_of_lt_of_le hu (le_trans localSector.2.2.2.2.2.2.1 (by norm_num))
  have hc := (localSector.2.2.2.2.2.2.2.2.1 _ hu1).2.2.1
  simpa only [cornerChart, hr.2.2, mul_zero, zero_div, sub_zero] using hc

private theorem n04_negative (t : ℝ) (ht : t < 0)
    (hb : |t| < chartRadius) :
    Complex.arg (t : ℂ) = Real.pi ∧
    RiemannBoundary.principalRoot 3 (t : ℂ) =
      ((|t| ^ (3 : ℝ)⁻¹ : ℝ) : ℂ) *
        ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * I) ∧
    3 * (RiemannBoundary.principalRoot 3 (t : ℂ)).re -
      Real.sqrt 3 * (RiemannBoundary.principalRoot 3 (t : ℂ)).im = 0 ∧
    ‖cornerChart (t : ℂ) + 1‖ = 1 := by
  have hr := RiemannBoundary.principalRoot_ofReal_nonpos 3 ht.le
  simp only [Nat.cast_ofNat] at hr
  rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three] at hr
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hr
  rw [← abs_of_neg ht] at hr
  have hs : 3 * (RiemannBoundary.principalRoot 3 (t : ℂ)).re -
      Real.sqrt 3 * (RiemannBoundary.principalRoot 3 (t : ℂ)).im = 0 := by
    rw [hr]
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    norm_num [Complex.mul_re, Complex.mul_im]
    nlinarith [congrArg (fun x : ℝ => x * |t| ^ (3 : ℝ)⁻¹) hsq]
  refine ⟨Complex.arg_ofReal_of_neg ht, ?_, hs, ?_⟩
  · simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using hr
  have hu := localSector.2.2.2.2.2.2.2.2.2.1 (t : ℂ)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb)
  have hu1 : ‖RiemannBoundary.principalRoot 3 (t : ℂ)‖ < 1 :=
    lt_of_lt_of_le hu (le_trans localSector.2.2.2.2.2.2.1 (by norm_num))
  have hc := (localSector.2.2.2.2.2.2.2.2.1 _ hu1).2.2.2.2.1
  change ‖cornerChart (t : ℂ) + 1‖ ^ 2 - 1 = _ at hc
  rw [hs, zero_div] at hc
  nlinarith [norm_nonneg (cornerChart (t : ℂ) + 1)]

private theorem n04_zero :
    cornerChart 0 = corner ∧ corner.re = -1 / 2 ∧ ‖corner + 1‖ = 1 := by
  have hz : cornerCayley 0 = corner := by simp [cornerCayley]
  refine ⟨?_, rfl, ?_⟩
  · rw [cornerChart, RiemannBoundary.principalRoot_zero (by norm_num : 0 < 3), hz]
  · have hc := (localSector.2.2.2.2.2.2.2.2.1 0 (by norm_num)).2.2.2.2.1
    simp only [hz, Complex.zero_re, Complex.zero_im, mul_zero, sub_zero, zero_div] at hc
    nlinarith [norm_nonneg (corner + 1)]

private theorem n04_real (t : ℝ) (hb : |t| < chartRadius) :
    cornerChart (t : ℂ) ∉ domain := by
  rcases lt_trichotomy t 0 with hn | hz | hp
  · intro h
    have hc := (n04_negative t hn hb).2.2.2
    have hd : 1 < ‖cornerChart (t : ℂ) + 1‖ := h.2.2.2
    linarith
  · subst t
    simpa only [Complex.ofReal_zero, n04_zero.1, domain, Set.mem_setOf_eq,
      n04_zero.2.1, lt_self_iff_false, and_false, false_and, not_false_eq_true]
  · intro h
    have hc := n04_positive t hp hb
    have hd : (cornerChart (t : ℂ)).re < -1 / 2 := h.2.1
    linarith

private theorem n05_inverse (w : ℂ) (hw : ‖w‖ < chartRadius) :
    let u := RiemannBoundary.principalRoot 3 w
    1 - u ≠ 0 ∧
    cornerChart w - star corner = I * (Real.sqrt 3 : ℂ) / (1 - u) ∧
    cornerChart w - corner = I * (Real.sqrt 3 : ℂ) * u / (1 - u) ∧
    cornerChart w - star corner ≠ 0 ∧
    (cornerChart w - corner) / (cornerChart w - star corner) = u ∧
    0 < (cornerChart w).im ∧
    ((cornerChart w - corner) / (cornerChart w - star corner)) ^ 3 = w := by
  dsimp only
  have h := localSector.2.2.2.2.2.2.2.2.2.2 _
    (localSector.2.2.2.2.2.2.2.2.2.1 w hw)
  have hd := h.2.2.1
  have hk : I * (Real.sqrt 3 : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (ne_of_gt localSector.1))
  have hc : corner - star corner = I * (Real.sqrt 3 : ℂ) := by
    apply Complex.ext <;> simp [corner, Complex.mul_re, Complex.mul_im] <;> ring
  have h1 : cornerChart w - star corner =
      I * (Real.sqrt 3 : ℂ) / (1 - RiemannBoundary.principalRoot 3 w) := by
    unfold cornerChart cornerCayley
    rw [div_sub' hd, ← hc]
    congr 1 <;> ring
  have h2 : cornerChart w - corner =
      I * (Real.sqrt 3 : ℂ) * RiemannBoundary.principalRoot 3 w /
        (1 - RiemannBoundary.principalRoot 3 w) := by
    unfold cornerChart cornerCayley
    rw [div_sub' hd, ← hc]
    congr 1 <;> ring
  have hq : (cornerChart w - corner) / (cornerChart w - star corner) =
      RiemannBoundary.principalRoot 3 w := by
    rw [h1, h2, div_div_div_cancel_right₀ hd, mul_div_cancel_left₀ _ hk]
  exact ⟨hd, h1, h2, by rw [h1]; exact div_ne_zero hk hd, hq, h.2.2.2.2.2.2.2.1,
    by rw [hq]; exact RiemannBoundary.principalRoot_pow (by norm_num) w⟩

private theorem n06_regularity :
    DifferentiableOn ℂ cornerChart
      (Metric.ball 0 chartRadius ∩ {w : ℂ | 0 < w.im}) ∧
    ContinuousOn cornerChart
      (Metric.ball 0 chartRadius ∩ {w : ℂ | 0 ≤ w.im}) := by
  have hn (w : ℂ) (hw : w ∈ Metric.ball 0 chartRadius) :
      1 - RiemannBoundary.principalRoot 3 w ≠ 0 :=
    (localSector.2.2.2.2.2.2.2.2.2.2 _
      (localSector.2.2.2.2.2.2.2.2.2.1 w
        (by simpa only [Metric.mem_ball, dist_zero_right] using hw))).2.2.1
  constructor
  · have hf := (RiemannBoundary.differentiableOn_principalRoot_upper 3).mono
      (show Metric.ball 0 chartRadius ∩ {w : ℂ | 0 < w.im} ⊆
        {w : ℂ | 0 < w.im} from fun _ h => h.2)
    exact ((differentiableOn_const corner).sub
      ((differentiableOn_const (star corner)).mul hf)).div
        ((differentiableOn_const 1).sub hf) (fun w h => hn w h.1)
  · have hf := (RiemannBoundary.continuousOn_principalRoot_closedUpper
      (by norm_num : 0 < 3)).mono
      (show Metric.ball 0 chartRadius ∩ {w : ℂ | 0 ≤ w.im} ⊆
        {w : ℂ | 0 ≤ w.im} from fun _ h => h.2)
    have hz := RiemannBoundary.continuousAt_principalRoot_zero (by norm_num : 0 < 3)
    have ht (t : ℝ) : ContinuousWithinAt (RiemannBoundary.principalRoot 3)
        {w : ℂ | 0 ≤ w.im} (t : ℂ) :=
      RiemannBoundary.continuousOn_principalRoot_closedUpper (by norm_num)
        (t : ℂ) (by simp)
    exact (continuousOn_const.sub (continuousOn_const.mul hf)).div
      (continuousOn_const.sub hf) (fun w h => hn w h.1)

theorem chart_properties :
  0 < chartRadius ∧
  DifferentiableOn ℂ cornerChart
    (Metric.ball 0 chartRadius ∩ {w : ℂ | 0 < w.im}) ∧
  ContinuousOn cornerChart
    (Metric.ball 0 chartRadius ∩ {w : ℂ | 0 ≤ w.im}) ∧
  Set.MapsTo cornerChart
    (Metric.ball 0 chartRadius ∩ {w : ℂ | 0 < w.im}) domain ∧
  (∀ t : ℝ, |t| < chartRadius → cornerChart (t : ℂ) ∉ domain) ∧
  (∀ w : ℂ, ‖w‖ < chartRadius → 0 < (cornerChart w).im) ∧
  (∀ w : ℂ, ‖w‖ < chartRadius →
    ((cornerChart w - corner) / (cornerChart w - star corner)) ^ 3 = w) := by
  refine ⟨localSector.2.2.2.2.2.1, n06_regularity.1, n06_regularity.2,
    ?_, n04_real, ?_, ?_⟩
  · intro w hw
    exact n04_upper w (by simpa only [Metric.mem_ball, dist_zero_right] using hw.1) hw.2
  · intro w hw
    exact (n05_inverse w hw).2.2.2.2.2.1
  · intro w hw
    exact (n05_inverse w hw).2.2.2.2.2.2

private def height (x : ℝ) : ℝ := Real.sqrt (max 0 (1 - (x + 1)^2))
private def strip : Set (ℝ × ℝ) := {p | stripLeft < p.1 ∧ p.1 < -1/2 ∧ 0 < p.2}

private theorem height_continuous : Continuous height :=
  Real.continuous_sqrt.comp (continuous_const.max
    (continuous_const.sub ((continuous_id.add continuous_const).pow 2)))

private theorem height_nonneg (x : ℝ) : 0 ≤ height x := Real.sqrt_nonneg _

private theorem low_radicand (x y : ℝ) (hy : 0 < y)
    (hx : 1 - (x+1)^2 ≤ 0) : 1 < (x+1)^2+y^2 ↔ height x < y := by
  have hh : height x = 0 := by
    unfold height
    rw [max_eq_left hx, Real.sqrt_zero]
  rw [hh]
  have hs := sq_pos_of_pos hy
  constructor
  · intro _
    exact hy
  · intro _
    linarith

private theorem high_radicand (x y : ℝ) (hy : 0 < y)
    (hx : 0 < 1 - (x+1)^2) : 1 < (x+1)^2+y^2 ↔ height x < y := by
  have hh : height x < y ↔ 1 - (x+1)^2 < y^2 := by
    unfold height
    rw [max_eq_right hx.le]
    exact Real.sqrt_lt' hy
  rw [hh]
  constructor <;> intro h <;> linarith

private theorem epigraph : domain = {z | stripLeft < z.re ∧ z.re < -1/2 ∧ height z.re < z.im} := by
  ext z
  have hn : 1 < ‖z+1‖ ↔ (1 : ℝ) < ‖z+1‖^2 := by
    simpa only [one_pow] using
      (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg (z+1))).symm
  have hs : ‖z+1‖^2 = (z.re+1)^2 + z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    ring
  have he (hy : 0 < z.im) : 1 < ‖z+1‖ ↔ height z.re < z.im := by
    rw [hn, hs]
    by_cases hx : 1 - (z.re+1)^2 ≤ 0
    · exact low_radicand _ _ hy hx
    · exact high_radicand _ _ hy (lt_of_not_ge hx)
  change (stripLeft < z.re ∧ z.re < -1/2 ∧ 0 < z.im ∧ 1 < ‖z+1‖) ↔ _
  constructor
  · rintro ⟨hl, hr, hy, hn⟩
    exact ⟨hl, hr, (he hy).mp hn⟩
  · rintro ⟨hl, hr, hh⟩
    have hy := lt_of_le_of_lt (height_nonneg z.re) hh
    exact ⟨hl, hr, hy, (he hy).mpr hh⟩

private def forward (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2 + height p.1⟩
private def backward (z : ℂ) : ℝ × ℝ := (z.re, z.im - height z.re)

private theorem forward_mem (p : strip) : forward p.val ∈ domain := by
  rw [epigraph]
  exact ⟨p.property.1, p.property.2.1, lt_add_of_pos_left _ p.property.2.2⟩

private theorem backward_mem (z : domain) : backward z.val ∈ strip := by
  have hz := (Set.ext_iff.mp epigraph z.val).mp z.property
  exact ⟨hz.1, hz.2.1, sub_pos.mpr hz.2.2⟩

private def toDomain (p : strip) : domain := ⟨forward p.val, forward_mem p⟩
private def toStrip (z : domain) : strip := ⟨backward z.val, backward_mem z⟩
private theorem left_inverse : Function.LeftInverse toStrip toDomain := by
  intro p
  apply Subtype.ext
  apply Prod.ext <;> simp [toStrip, toDomain, backward, forward]
private theorem right_inverse : Function.RightInverse toStrip toDomain := by
  intro z
  apply Subtype.ext
  apply Complex.ext <;> simp [toStrip, toDomain, backward, forward]
private theorem continuous_forward : Continuous forward := by
  have h := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp
      (continuous_snd.add (height_continuous.comp continuous_fst))).mul
        (continuous_const : Continuous (fun _ : ℝ × ℝ => Complex.I)))
  convert h using 1
  funext p
  apply Complex.ext <;> simp [forward]
private theorem continuous_backward : Continuous backward :=
  Complex.continuous_re.prodMk
    (Complex.continuous_im.sub (height_continuous.comp Complex.continuous_re))

private def vertical : strip ≃ₜ domain :=
  { toFun := toDomain
    invFun := toStrip
    left_inv := left_inverse
    right_inv := right_inverse
    continuous_toFun := (continuous_forward.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_backward.comp continuous_subtype_val).subtype_mk _ }
private theorem vertical_apply (p : strip) : (vertical p : ℂ) = ⟨p.val.1, p.val.2 + height p.val.1⟩ := rfl
private theorem vertical_symm (z : domain) : (vertical.symm z).val = (z.val.re, z.val.im - height z.val.re) := rfl
private theorem strip_eq : strip = Set.Ioo stripLeft (-1/2 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
  ext p
  simp [strip, and_assoc]
private theorem strip_convex : Convex ℝ strip := by
  rw [strip_eq]
  exact (convex_Ioo stripLeft (-1/2 : ℝ)).prod (convex_Ioi (0 : ℝ))
private theorem strip_open : IsOpen strip := by
  rw [strip_eq]
  exact isOpen_Ioo.prod isOpen_Ioi
private theorem width_pos : 0 < width := by
  have hs := Real.sqrt_nonneg 2
  unfold width
  linarith
private theorem width_gap : -1/2 - stripLeft = width/2 := by
  unfold stripLeft
  ring

private theorem strip_midpoint (hwidth : 0 < width) : ((stripLeft + (-1/2))/2, (1 : ℝ)) ∈ strip := by
  have hd : stripLeft < (-1/2 : ℝ) := by
    unfold stripLeft
    linarith
  change stripLeft < (stripLeft + (-1/2))/2 ∧ (stripLeft + (-1/2))/2 < -1/2 ∧ 0 < (1 : ℝ)
  constructor
  · linarith
  constructor <;> linarith
private theorem strip_nonempty : strip.Nonempty := ⟨_, strip_midpoint width_pos⟩
private theorem domain_contractible : ContractibleSpace domain := by
  letI : ContractibleSpace strip := strip_convex.contractibleSpace strip_nonempty
  exact vertical.symm.contractibleSpace
private theorem domain_sc : IsSimplyConnected domain := by
  letI : ContractibleSpace domain := domain_contractible
  exact SimplyConnectedSpace.ofContractible domain
private theorem domain_connected : IsConnected domain := domain_sc.isPathConnected.isConnected
private theorem domain_open : IsOpen domain :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt continuous_const ((continuous_id.add continuous_const).norm))))

private theorem zero_not_mem : (0 : ℂ) ∉ domain := by
  intro h
  exact (lt_irrefl (0 : ℝ)) h.2.2.1
private theorem domain_nonempty : domain.Nonempty := by
  obtain ⟨p, hp⟩ := strip_nonempty
  exact ⟨vertical ⟨p, hp⟩, (vertical ⟨p, hp⟩).property⟩
private theorem domain_proper : domain ≠ Set.univ := by
  intro h
  apply zero_not_mem
  rw [h]
  exact Set.mem_univ _

theorem exists_discHomeomorph : ∃ e : domain ≃ₜ Metric.ball (0 : ℂ) 1,
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f domain ∧ ∀ z : domain, (e z : ℂ) = f z := by
  obtain ⟨x₀, hx₀⟩ := domain_nonempty
  obtain ⟨f, hf, hb, _⟩ :=
    RiemannMapping.exists_bijOn_unitBall_deriv_ne_zero_map_eq_zero
      domain_open domain_sc domain_proper hx₀
  have hn : ¬ ∃ w, ∀ z ∈ domain, f z = w := by
    rintro ⟨w, hw⟩
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
    have hh : (1/2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      norm_num [Metric.mem_ball, dist_zero_right, norm_div]
    obtain ⟨x, hx, hfx⟩ := hb.surjOn h0
    obtain ⟨y, hy, hfy⟩ := hb.surjOn hh
    have : (0 : ℂ) = 1/2 := hfx.symm.trans ((hw x hx).trans ((hw y hy).symm.trans hfy))
    norm_num at this
  have ha := ((Complex.analyticOnNhd_iff_differentiableOn domain_open).2 hf).is_constant_or_isOpen
    domain_sc.isPathConnected.isConnected.isPreconnected
  have ho : IsOpenMap (fun z : domain => f z) := by
    intro s hs
    have hi : (Subtype.val '' s : Set ℂ) ⊆ domain := by
      rintro _ ⟨z, _, rfl⟩
      exact z.property
    have hh := (ha.resolve_left hn) (Subtype.val '' s) hi (domain_open.isOpenMap_subtype_val s hs)
    simpa only [Set.image_image] using hh
  have hc : Continuous (hb.equiv f) := hf.continuousOn.mapsToRestrict hb.mapsTo
  have he : IsOpenMap (hb.equiv f) := ho.codRestrict (fun z => hb.mapsTo z.property)
  exact ⟨(hb.equiv f).toHomeomorphOfContinuousOpen hc he, f, hf, fun _ => rfl⟩

open scoped ComplexConjugate Topology

/-- N12, textbook P74: apply half-chart reflection to any supplied disc map. -/
private theorem n12_reflected_germ
    (e : domain ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : domain, f z = (e z : ℂ))
    (hf : DifferentiableOn ℂ f domain) :
    ∃ η > 0, ∃ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H (Metric.ball 0 η) ∧
      Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 η ∩ {w : ℂ | 0 < w.im}) ∧
      Set.EqOn H (fun w => (conj (f (cornerChart (conj w))))⁻¹)
        (Metric.ball 0 η ∩ {w : ℂ | w.im < 0}) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 η → ‖H (t : ℂ)‖ = 1) ∧
      HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 ↔ 0 < w.im :=
  RiemannBoundary.exists_conformal_extension_discHomeomorph_in_half_chart
    e he Metric.isOpen_ball hf chart_properties.2.1 chart_properties.2.2.1
    chart_properties.2.2.2.1
    (fun t ht => chart_properties.2.2.2.2.1 t (by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs] using ht))
    (x := 0) (by simpa only [Complex.ofReal_zero, Metric.mem_ball,
      dist_self] using chart_properties.1)

/-- N13/E, textbook P76: one positive radius lies below all four bounds. -/
private theorem n13_radius (η q k : ℝ)
    (hη : 0 < η) (hq : 0 < q) (hk : 0 < k) :
    ∃ ε : ℝ, ε = min (min (min chartRadius η) q) k / 2 ∧
      0 < ε ∧ ε ≤ chartRadius ∧ ε ≤ η ∧ ε ≤ q ∧ ε ≤ k := by
  have hp : 0 < min (min (min chartRadius η) q) k :=
    lt_min (lt_min (lt_min chart_properties.1 hη) hq) hk
  have hhalf : min (min (min chartRadius η) q) k / 2 ≤
      min (min (min chartRadius η) q) k := by linarith
  exact ⟨_, rfl, by positivity,
    hhalf.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
    hhalf.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
    hhalf.trans ((min_le_left _ _).trans (min_le_right _ _)),
    hhalf.trans (min_le_right _ _)⟩

/-- N13/U, textbook P76: upper agreement restricts to the common ball. -/
private theorem n13_upper (H f : ℂ → ℂ) (ε η : ℝ) (hε : ε ≤ η)
    (hu : Set.EqOn H (f ∘ cornerChart)
      (Metric.ball 0 η ∩ {w : ℂ | 0 < w.im})) :
    Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) :=
  hu.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hε))

/-- N13/L, textbook P76: lower reflection restricts to the same ball. -/
private theorem n13_lower (H f : ℂ → ℂ) (ε η : ℝ) (hε : ε ≤ η)
    (hl : Set.EqOn H (fun w => (conj (f (cornerChart (conj w))))⁻¹)
      (Metric.ball 0 η ∩ {w : ℂ | w.im < 0})) :
    Set.EqOn H (fun w => (conj (f (cornerChart (conj w))))⁻¹)
      (Metric.ball 0 ε ∩ {w : ℂ | w.im < 0}) :=
  hl.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hε))

/-- N13/B1, textbook P23 and P76: retain upper chart holomorphy. -/
private theorem n13_chart_diff (ε : ℝ) (hε : ε ≤ chartRadius) :
    DifferentiableOn ℂ cornerChart (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) :=
  chart_properties.2.1.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hε))

/-- N13/B2, textbook P23 and P76: retain relative closed-upper continuity. -/
private theorem n13_chart_cont (ε : ℝ) (hε : ε ≤ chartRadius) :
    ContinuousOn cornerChart (Metric.ball 0 ε ∩ {w : ℂ | 0 ≤ w.im}) :=
  chart_properties.2.2.1.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hε))

/-- N13/B3, textbook P23 and P76: retain upper chart membership. -/
private theorem n13_chart_maps (ε : ℝ) (hε : ε ≤ chartRadius) :
    Set.MapsTo cornerChart (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) domain :=
  chart_properties.2.2.2.1.mono_left
    (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hε))

/-- N13/B4, textbook P23 and P76: retain exclusion on the real diameter. -/
private theorem n13_chart_real (ε : ℝ) (hε : ε ≤ chartRadius) :
    ∀ t : ℝ, |t| < ε → cornerChart (t : ℂ) ∉ domain :=
  fun t ht => chart_properties.2.2.2.2.1 t (ht.trans_le hε)

/-- N13/B5, textbook P23 and P76: positive imaginary part on the whole ball. -/
private theorem n13_chart_im (ε : ℝ) (hε : ε ≤ chartRadius) :
    ∀ w : ℂ, ‖w‖ < ε → 0 < (cornerChart w).im :=
  fun w hw => chart_properties.2.2.2.2.2.1 w (hw.trans_le hε)

/-- N13/B6, textbook P24 and P76: inverse cube identity on the whole ball. -/
private theorem n13_chart_cube (ε : ℝ) (hε : ε ≤ chartRadius) :
    ∀ w : ℂ, ‖w‖ < ε →
      ((cornerChart w - corner) / (cornerChart w - star corner)) ^ 3 = w :=
  fun w hw => chart_properties.2.2.2.2.2.2 w (hw.trans_le hε)

/-- N13/DEN, textbook P76: conjugation gives a nonzero lower-side denominator. -/
private theorem n13_denominator (H f : ℂ → ℂ) (ε : ℝ)
    (hu : Set.EqOn H (f ∘ cornerChart)
      (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
    (hn : ∀ w ∈ Metric.ball (0 : ℂ) ε, H w ≠ 0) :
    ∀ w ∈ Metric.ball (0 : ℂ) ε, w.im < 0 →
      conj (f (cornerChart (conj w))) ≠ 0 := by
  intro w hw hi
  have hc : conj w ∈ Metric.ball (0 : ℂ) ε := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hw
  have hci : 0 < (conj w).im := by
    simpa only [Complex.conj_im] using neg_pos.mpr hi
  have heq : H (conj w) = f (cornerChart (conj w)) := hu ⟨hc, hci⟩
  have hfne : f (cornerChart (conj w)) ≠ 0 := heq ▸ hn (conj w) hc
  simpa only [map_ne_zero] using hfne

/-- N13/SRC, textbook P76: the norm sublevel has the asserted chart source. -/
private theorem n13_source (H f : ℂ → ℂ) (ε : ℝ)
    (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im)
    (hu : Set.EqOn H (f ∘ cornerChart)
      (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
    (hm : Set.MapsTo cornerChart
      (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) domain) :
    ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
      0 < w.im ∧ cornerChart w ∈ domain ∧ H w = f (cornerChart w) := by
  intro w hw hv
  have hi : 0 < w.im := (hs w hw).mp hv
  exact ⟨hi, hm ⟨hw, hi⟩, hu ⟨hw, hi⟩⟩

/-- N12–N13, textbook P27–29 and P74–76: any holomorphic disc homeomorphism
has a reflected corner germ with all chart conclusions on one common ball.
This local conditional analytic receipt supplies no global realization. -/
theorem exists_reflected_germ
    (e : domain ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : domain, f z = (e z : ℂ))
    (hf : DifferentiableOn ℂ f domain) :
    ∃ ε > 0, ε ≤ chartRadius ∧ ∃ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
      Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) ∧
      Set.EqOn H (fun w => (conj (f (cornerChart (conj w))))⁻¹)
        (Metric.ball 0 ε ∩ {w : ℂ | w.im < 0}) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) ∧
      HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, H w ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, w.im < 0 →
        conj (f (cornerChart (conj w))) ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ cornerChart w ∈ domain ∧ H w = f (cornerChart w)) ∧
      DifferentiableOn ℂ cornerChart (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) ∧
      ContinuousOn cornerChart (Metric.ball 0 ε ∩ {w : ℂ | 0 ≤ w.im}) ∧
      Set.MapsTo cornerChart (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) domain ∧
      (∀ t : ℝ, |t| < ε → cornerChart (t : ℂ) ∉ domain) ∧
      (∀ w : ℂ, ‖w‖ < ε → 0 < (cornerChart w).im) ∧
      (∀ w : ℂ, ‖w‖ < ε →
        ((cornerChart w - corner) / (cornerChart w - star corner)) ^ 3 = w) := by
  obtain ⟨η, hη, H, ha, hu, hl, hr, hs, hd, hi⟩ := n12_reflected_germ e f he hf
  obtain ⟨q, hq, hside⟩ := Metric.eventually_nhds_iff_ball.mp hi
  have hc : ContinuousAt H 0 := (ha 0 (Metric.mem_ball_self hη)).continuousAt
  have h0 : ‖H 0‖ = 1 := by
    simpa only [Complex.ofReal_zero] using
      hr 0 (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hη)
  obtain ⟨k, hk, hnorm⟩ := Metric.eventually_nhds_iff_ball.mp
    (hc.norm.eventually (Ioi_mem_nhds
      (show (1 / 2 : ℝ) < ‖H 0‖ by rw [h0]; norm_num)))
  obtain ⟨ε, hE⟩ := n13_radius η q k hη hq hk
  have hδ := hE.2.2.1
  have hεη := hE.2.2.2.1
  have hεq := hE.2.2.2.2.1
  have hεk := hE.2.2.2.2.2
  have hA := ha.mono (Metric.ball_subset_ball hεη)
  have hU := n13_upper H f ε η hεη hu
  have hL := n13_lower H f ε η hεη hl
  have hR : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1 :=
    fun t ht => hr t (Metric.ball_subset_ball hεη ht)
  have hS : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im :=
    fun w hw => hside w (Metric.ball_subset_ball hεq hw)
  have hNZ : ∀ w ∈ Metric.ball (0 : ℂ) ε, (1 / 2 : ℝ) < ‖H w‖ ∧ H w ≠ 0 := by
    intro w hw
    have hb := hnorm w (Metric.ball_subset_ball hεk hw)
    exact ⟨hb, norm_pos_iff.mp (lt_trans (by norm_num) hb)⟩
  have hB1 := n13_chart_diff ε hδ
  have hB2 := n13_chart_cont ε hδ
  have hB3 := n13_chart_maps ε hδ
  have hB4 := n13_chart_real ε hδ
  have hB5 := n13_chart_im ε hδ
  have hB6 := n13_chart_cube ε hδ
  have hDEN := n13_denominator H f ε hU (fun w hw => (hNZ w hw).2)
  have hSRC := n13_source H f ε hS hU hB3
  exact ⟨ε, hE.2.1, hδ, H, hA, hU, hL, hR, hs, hd, hS,
    (fun w hw => (hNZ w hw).2), hDEN, hSRC, hB1, hB2, hB3, hB4, hB5, hB6⟩

end W4W1.NativeCornerThree

namespace W4W1.NativeCornerThree
open Filter
open scoped Topology

/-- The corner of angle pi/3 has paired relative boundary limits for every
supplied holomorphic disc homeomorphism. The same arbitrary reflected germ
determines both limits at its unit value H(0); no normalization or boundary
extension is assumed. Textbook source: CENTER_LCP_FREE_CORNER3_LIMITS_TEXTBOOK.md,
P62–164 (A1–A8), with existing FREE reverse-coordinate and principal-root inputs.
All scalar, continuity and filter applications below are local. -/
theorem exists_boundary_limits
    (e : domain ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : domain, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f domain) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Tendsto f (𝓝[domain] corner) (𝓝 ζ) ∧
      Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 corner) := by
  -- C0 (P65–67,132–133): actual corner algebra and source-center exclusion.
  have corner_data :
      corner ≠ star corner ∧ ‖corner - star corner‖ = Real.sqrt 3 ∧
      corner - star corner = (Real.sqrt 3 : ℂ) * I ∧ corner ∉ domain := by
    have hdiff : corner - star corner = (Real.sqrt 3 : ℂ) * I := by
      apply Complex.ext <;> simp [corner] <;> ring
    have hnorm : ‖corner - star corner‖ = Real.sqrt 3 := by
      rw [hdiff, norm_mul]
      simp [abs_of_pos localSector.1]
    have hne : corner ≠ star corner := by
      intro he
      have hz : ‖corner - star corner‖ = 0 := by rw [sub_eq_zero.mpr he, norm_zero]
      rw [hnorm] at hz
      linarith [localSector.1]
    refine ⟨hne, hnorm, hdiff, ?_⟩
    intro hz
    have hx := hz.2.1
    change (-1 / 2 : ℝ) < -1 / 2 at hx
    exact (lt_irrefl _) hx

  let U (z : ℂ) : ℂ := (z - corner) / (z - star corner)
  let W (z : ℂ) : ℂ := U z ^ 3
  let h : ℝ := min (Real.sqrt 3 / 4) (Real.sqrt 3 * rootRadius / 4)

  -- G4: actual finite scalar/rpow applications at natural inputs.
  have cube_entry {s h t : ℝ} {p : ℂ} {U : ℂ → ℂ}
      (hs : 0 < s) (hh : 0 < h) (ht : 0 < t)
      (hU : ∀ z : ℂ, ‖z - p‖ < h → ‖U z‖ ≤ 2 * ‖z - p‖ / s) :
      0 < min h (s * t ^ (3 : ℝ)⁻¹ / 4) ∧
      ∀ z : ℂ, ‖z - p‖ < min h (s * t ^ (3 : ℝ)⁻¹ / 4) →
        ‖U z‖ < t ^ (3 : ℝ)⁻¹ / 2 ∧
        ‖U z ^ 3‖ = ‖U z‖ ^ 3 ∧ ‖U z ^ 3‖ < t / 8 ∧ t / 8 < t := by
    have hr : 0 < t ^ (3 : ℝ)⁻¹ := Real.rpow_pos_of_pos ht _
    have hc : (t ^ (3 : ℝ)⁻¹) ^ 3 = t :=
      Real.rpow_inv_natCast_pow ht.le (by norm_num : (3 : ℕ) ≠ 0)
    refine ⟨lt_min hh (div_pos (mul_pos hs hr) (by norm_num)), ?_⟩
    intro z hz
    have hz0 := lt_of_lt_of_le hz (min_le_left _ _)
    have hz1 := lt_of_lt_of_le hz (min_le_right _ _)
    have hb : ‖U z‖ < t ^ (3 : ℝ)⁻¹ / 2 := by
      apply lt_of_le_of_lt (hU z hz0)
      apply (div_lt_iff₀ hs).mpr
      linarith
    have hpow : ‖U z‖ ^ 3 < (t ^ (3 : ℝ)⁻¹ / 2) ^ 3 :=
      pow_lt_pow_left₀ hb (norm_nonneg _) (by norm_num)
    have he : (t ^ (3 : ℝ)⁻¹ / 2) ^ 3 = t / 8 := by
      rw [div_pow, hc]
      norm_num
    exact ⟨hb, norm_pow _ _, by rw [norm_pow]; exact hpow.trans_eq he, by linarith⟩

  -- Material all-direction quotient/root continuity at zero, natural inputs.
  have root_quotient_continuity (α β : ℂ) :
      ContinuousAt (fun w : ℂ =>
        (α - β * RiemannBoundary.principalRoot 3 w) /
          (1 - RiemannBoundary.principalRoot 3 w)) 0 ∧
      (α - β * RiemannBoundary.principalRoot 3 0) /
          (1 - RiemannBoundary.principalRoot 3 0) = α := by
    have hr := RiemannBoundary.continuousAt_principalRoot_zero (by norm_num : 0 < 3)
    have hz : RiemannBoundary.principalRoot 3 0 = 0 :=
      RiemannBoundary.principalRoot_zero (by norm_num : 0 < 3)
    refine ⟨(continuousAt_const.sub (continuousAt_const.mul hr)).div
      (continuousAt_const.sub hr) (by simp [hz]), by simp [hz]⟩

  -- Zero-safe denominator estimate; no positive numerator assumption.
  have ratio_bound {s q d : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q)
      (hd : (1 / 2 : ℝ) < d) : s * q / d ≤ 2 * s * q := by
    apply (div_le_iff₀ (lt_trans (by norm_num) hd)).mpr
    nlinarith [mul_nonneg hs hq,
      mul_nonneg (mul_nonneg hs hq) (show 0 ≤ d - 1 / 2 by linarith)]

  -- A1: actual existing G2 application with the complete pole/inverse packet.
  have source_geometry :
      0 < h ∧
      (∀ z : ℂ, ‖z - corner‖ < h →
        Real.sqrt 3 - ‖z - corner‖ ≤ ‖z - star corner‖ ∧
        Real.sqrt 3 / 2 < Real.sqrt 3 - ‖z - corner‖ ∧
        ‖U z‖ ≤ 2 * ‖z - corner‖ / Real.sqrt 3 ∧
        2 * ‖z - corner‖ / Real.sqrt 3 < rootRadius / 2 ∧
        rootRadius / 2 < rootRadius ∧ z ≠ star corner ∧ U z ≠ 1) ∧
      (∀ z : ℂ, z ≠ star corner →
        1 - U z = (corner - star corner) / (z - star corner) ∧
        (corner - star corner) / (z - star corner) ≠ 0 ∧
        corner - star corner * U z = (corner - star corner) * z / (z - star corner) ∧
        cornerCayley (U z) = z) := by
    have hg := Complex.fractionalLinear_reverse_local corner (star corner)
      corner_data.1 rootRadius localSector.2.2.2.2.1
    simpa only [corner_data.2.1, U, h, cornerCayley] using hg.2

  have source_continuity :
      ContinuousAt U corner ∧ U corner = 0 ∧
      ContinuousAt W corner ∧ W corner = 0 := by
    have hc : ContinuousAt U corner :=
      (continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr corner_data.1)
    have hz : U corner = 0 := by simp [U]
    exact ⟨hc, hz, hc.pow 3, by simp [W, hz]⟩

  -- A2 material public small-ball sector equivalence, not private chart proofs.
  have actual_wedge (z : ℂ) (hz : z ∈ domain) (hb : ‖z - corner‖ < h) :
      0 < (U z).im ∧ 0 < 3 * (U z).re - Real.sqrt 3 * (U z).im := by
    obtain ⟨_, _, hn, hl, hr, hp, _⟩ := source_geometry.2.1 z hb
    have hsmall : ‖U z‖ < rootRadius := lt_of_le_of_lt hn (hl.trans hr)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hall⟩ := localSector
    have hinv := (source_geometry.2.2 z hp).2.2.2
    exact (hall (U z) hsmall).2.2.2.2.2.2.2.2.mp (by rw [hinv]; exact hz)

  -- Material use preserves the ENTIRE green G3 output, not just a root equation.
  have _branch_packet (z : ℂ) (hz : z ∈ domain) (hb : ‖z - corner‖ < h) :=
    RiemannBoundary.principalRoot_three_reverse_of_wedge (U z)
      (actual_wedge z hz hb).1 (actual_wedge z hz hb).2

  have reconstruction (z : ℂ) (hz : z ∈ domain) (hb : ‖z - corner‖ < h) :
      0 < (W z).im ∧ RiemannBoundary.principalRoot 3 (W z) = U z ∧
      1 - RiemannBoundary.principalRoot 3 (W z) ≠ 0 ∧ cornerChart (W z) = z := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hi, _, hr⟩ :=
      RiemannBoundary.principalRoot_three_reverse_of_wedge (U z)
        (actual_wedge z hz hb).1 (actual_wedge z hz hb).2
    obtain ⟨_, _, _, _, _, hp, hne⟩ := source_geometry.2.1 z hb
    have hroot : RiemannBoundary.principalRoot 3 (W z) = U z := hr
    refine ⟨hi, hroot, ?_, ?_⟩
    · rw [hroot]
      exact sub_ne_zero.mpr (Ne.symm hne)
    · simp only [cornerChart, hroot]
      exact (source_geometry.2.2 z hp).2.2.2

  -- A6 actual public full-ball norm formula and generic zero-safe estimate.
  have chart_full :
      ContinuousAt cornerChart 0 ∧ cornerChart 0 = corner ∧
      ∀ w : ℂ, ‖w‖ < chartRadius →
        1 / 2 < ‖1 - RiemannBoundary.principalRoot 3 w‖ ∧
        ‖cornerChart w - corner‖ ≤ 2 * Real.sqrt 3 * ‖w‖ ^ (3 : ℝ)⁻¹ := by
    obtain ⟨hs, _, _, _, _, _, _, _, _, hroot, hall⟩ := localSector
    obtain ⟨hc, hz⟩ := root_quotient_continuity corner (star corner)
    refine ⟨hc, hz, ?_⟩
    intro w hw
    obtain ⟨hle, hhalf, _, hnorm, _⟩ := hall _ (hroot w hw)
    have hd : 1 / 2 < ‖1 - RiemannBoundary.principalRoot 3 w‖ := hhalf.trans_le hle
    refine ⟨hd, ?_⟩
    change ‖cornerCayley (RiemannBoundary.principalRoot 3 w) - corner‖ ≤ _
    rw [hnorm]
    have he := ratio_bound hs.le (norm_nonneg (RiemannBoundary.principalRoot 3 w)) hd
    simpa only [RiemannBoundary.norm_principalRoot, Nat.cast_ofNat] using he

  have unit_zero (H : ℂ → ℂ) {ε : ℝ} (hε : 0 < ε)
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) :
      ‖H 0‖ = 1 := by
    simpa only [Complex.ofReal_zero] using
      hr 0 (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hε)

  have source_eventual {S : Set ℂ} {H f ψ : ℂ → ℂ} {ε : ℝ}
      (hε : 0 < ε)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ ψ w ∈ S ∧ H w = f (ψ w)) :
      ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 → ψ w ∈ S ∧ f (ψ w) = H w :=
    Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun w hw hv =>
      ⟨(hs w hw hv).2.1, (hs w hw hv).2.2.symm⟩⟩

  -- G5 complete explicit source estimate and material relative composition.
  have forward_local {S : Set ℂ} {p : ℂ} {U f H : ℂ → ℂ} {s ε h₀ hε : ℝ}
      (hs : 0 < s) (hεpos : 0 < ε) (hsrc : 0 < hε) (hsub : hε ≤ h₀)
      (hU : ∀ z : ℂ, ‖z - p‖ < h₀ → ‖U z‖ ≤ 2 * ‖z - p‖ / s)
      (hcont : ContinuousAt (fun z => U z ^ 3) p) (hzero : U p ^ 3 = 0)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (heq : ∀ z ∈ S, ‖z - p‖ < hε → H (U z ^ 3) = f z) :
      (∀ τ > 0, ∃ η > 0,
        (∀ w : ℂ, ‖w‖ < η → ‖w‖ < ε → ‖H w - H 0‖ < τ) ∧
        0 < min η ε / 2 ∧
        0 < min hε (s * (min η ε / 2) ^ (3 : ℝ)⁻¹ / 4) ∧
        ∀ z ∈ S, ‖z - p‖ < min hε (s * (min η ε / 2) ^ (3 : ℝ)⁻¹ / 4) →
          ‖U z ^ 3‖ < (min η ε / 2) / 8 ∧
          (min η ε / 2) / 8 < min η ε / 2 ∧
          ‖U z ^ 3‖ < η ∧ ‖U z ^ 3‖ < ε ∧
          ‖H (U z ^ 3) - H 0‖ < τ ∧ ‖f z - H 0‖ < τ) ∧
      Tendsto f (𝓝[S] p) (𝓝 (H 0)) := by
    have hH : ContinuousAt H 0 := (ha 0 (Metric.mem_ball_self hεpos)).continuousAt
    constructor
    · intro τ hτ
      obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.mp hH τ hτ
      have he : ∀ w : ℂ, ‖w‖ < η → ‖w‖ < ε → ‖H w - H 0‖ < τ := by
        intro w hw _
        simpa only [dist_eq_norm] using hb (by simpa only [dist_zero_right] using hw)
      have hB : 0 < min η ε / 2 := half_pos (lt_min hη hεpos)
      have hUs : ∀ z : ℂ, ‖z - p‖ < hε → ‖U z‖ ≤ 2 * ‖z - p‖ / s :=
        fun z hz => hU z (lt_of_lt_of_le hz hsub)
      obtain ⟨ht, hent⟩ := cube_entry hs hsrc hB hUs
      refine ⟨η, hη, he, hB, ht, ?_⟩
      intro z hz hzt
      obtain ⟨_, _, hwB, hBB⟩ := hent z hzt
      have hw : ‖U z ^ 3‖ < min η ε / 2 := hwB.trans hBB
      have hwη := lt_of_lt_of_le hw ((half_le_self (le_of_lt (lt_min hη hεpos))).trans
        (min_le_left η ε))
      have hwε := lt_of_lt_of_le hw ((half_le_self (le_of_lt (lt_min hη hεpos))).trans
        (min_le_right η ε))
      have hest := he (U z ^ 3) hwη hwε
      exact ⟨hwB, hBB, hwη, hwε, hest,
        by rw [← heq z hz (lt_of_lt_of_le hzt (min_le_left _ _))]; exact hest⟩
    · have ht : Tendsto (fun z => U z ^ 3) (𝓝 p) (𝓝 (0 : ℂ)) := by
        simpa only [hzero] using hcont.tendsto
      have hev : (fun z => H (U z ^ 3)) =ᶠ[𝓝[S] p] f := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hsrc)] with z hz hzp
        exact heq z hz (by simpa only [Metric.mem_ball, dist_eq_norm] using hzp)
      exact ((hH.tendsto.comp ht).mono_left nhdsWithin_le_nhds).congr' hev

  -- A4 the exact h_epsilon and target epsilon/8 estimate.
  have agreement (f H : ℂ → ℂ) {ε : ℝ} (hε : 0 < ε)
      (hu : Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im})) :
      0 < min h (Real.sqrt 3 * ε ^ (3 : ℝ)⁻¹ / 4) ∧
      ∀ z ∈ domain, ‖z - corner‖ < min h (Real.sqrt 3 * ε ^ (3 : ℝ)⁻¹ / 4) →
        ‖U z‖ < ε ^ (3 : ℝ)⁻¹ / 2 ∧ ‖W z‖ < ε / 8 ∧ ε / 8 < ε ∧
        0 < (W z).im ∧ cornerChart (W z) = z ∧ H (W z) = f z := by
    have hU := fun z hz => (source_geometry.2.1 z hz).2.2.1
    obtain ⟨hh, hent⟩ := cube_entry localSector.1 source_geometry.1 hε hU
    refine ⟨hh, ?_⟩
    intro z hz hb
    obtain ⟨hn, _, hw, hwe⟩ := hent z hb
    obtain ⟨hi, _, _, heq⟩ := reconstruction z hz (lt_of_lt_of_le hb (min_le_left _ _))
    have hball : W z ∈ Metric.ball (0 : ℂ) ε := by
      simpa only [Metric.mem_ball, dist_zero_right, W] using hw.trans hwe
    exact ⟨hn, hw, hwe, hi, heq,
      by simpa only [Function.comp_apply, heq] using hu ⟨hball, hi⟩⟩

  -- A5 material conditional application retains every eta/B/h_tau field.
  have _forward_packet (f H : ℂ → ℂ) {ε : ℝ} (hε : 0 < ε)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hu : Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im})) :=
    forward_local localSector.1 hε (agreement f H hε hu).1
      (min_le_left _ _) (fun z hz => (source_geometry.2.1 z hz).2.2.1)
      source_continuity.2.2.1 source_continuity.2.2.2 ha
      (fun z hz hb => (agreement f H hε hu).2 z hz hb |>.2.2.2.2.2)

  -- A7 is independent of forward branch and uses exactly the SAME H.
  have inverse_local (e : domain ≃ₜ Metric.ball (0 : ℂ) 1) (f H : ℂ → ℂ)
      (he : ∀ z : domain, f z = (e z : ℂ)) {ε : ℝ} (hε : 0 < ε)
      (hd : HasStrictDerivAt H (deriv H 0) 0) (hdn : deriv H 0 ≠ 0)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ cornerChart w ∈ domain ∧ H w = f (cornerChart w)) :
      Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] (H 0)) (𝓝 corner) := by
    have ht := RiemannBoundary.tendsto_discHomeomorphInverse_of_boundary_chart
      e he chart_full.1 hd hdn (source_eventual hε hs)
    simpa only [chart_full.2.1] using ht

  have paired_from_germ (e : domain ≃ₜ Metric.ball (0 : ℂ) 1) (f H : ℂ → ℂ)
      (he : ∀ z : domain, f z = (e z : ℂ)) {ε : ℝ} (hε : 0 < ε)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hu : Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1)
      (hd : HasStrictDerivAt H (deriv H 0) 0) (hdn : deriv H 0 ≠ 0)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ cornerChart w ∈ domain ∧ H w = f (cornerChart w)) :
      ‖H 0‖ = 1 ∧ Tendsto f (𝓝[domain] corner) (𝓝 (H 0)) ∧
      Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] (H 0)) (𝓝 corner) := by
    have hfw := forward_local localSector.1 hε (agreement f H hε hu).1
      (min_le_left _ _) (fun z hz => (source_geometry.2.1 z hz).2.2.1)
      source_continuity.2.2.1 source_continuity.2.2.2 ha
      (fun z hz hb => (agreement f H hε hu).2 z hz hb |>.2.2.2.2.2)
    exact ⟨unit_zero H hε hr, hfw.2, inverse_local e f H he hε hd hdn hs⟩

  -- A8b: choose a germ only after the universal any-germ local argument.
  obtain ⟨ε, hε, _, H, ha, hu, _, hr, hd, hdn, _, _, _, hs, _⟩ :=
    W4W1.NativeCornerThree.exists_reflected_germ e f he hf
  exact ⟨H 0, paired_from_germ e f H he hε ha hu hr hd hdn hs⟩

end W4W1.NativeCornerThree
