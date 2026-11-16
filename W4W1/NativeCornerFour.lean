/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.NativeCornerThree

noncomputable section
set_option autoImplicit false
open Complex
namespace W4W1.NativeCornerFour

local notation "a" => W4W1.NativeCornerThree.stripLeft
local notation "b" => (Real.sqrt 2 / 2 : ℝ)
local notation "g" => (W4W1.NativeCornerThree.width / 2)

/-- The fixed corner of the marked triangle (Corner4 textbook, P14). -/
def corner : ℂ := ⟨a, b⟩
/-- The explicit Cayley coordinate at that corner (P27). -/
def cornerCayley (u : ℂ) : ℂ := (corner - star corner * u) / (1 - u)
/-- The corner chart, using the existing rotated principal fourth root (P28). -/
def cornerChart (w : ℂ) : ℂ :=
  cornerCayley (RiemannBoundary.rotatedPrincipalRootFour w)
/-- The quantitative radius controlling the right strip inequality (P82–86). -/
def rootRadius : ℝ := min (1 / 2) (g / (8 * b))
/-- The fourth-power radius in the chart variable (P86). -/
def chartRadius : ℝ := rootRadius ^ 4

/-- F1: arithmetic of this fixed corner and its right-strip gap (P63–64,82–84). -/
private theorem center_arithmetic :
  0 < b ∧ 2 * b ^ 2 = 1 ∧ a = -1 - b ∧
  corner + 1 = (-b : ℂ) + (b : ℂ) * I ∧
  ‖corner + 1‖ = 1 ∧ (corner + 1) ^ 2 = -I ∧
  -1 / 2 - a = g ∧ 0 < g := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : 0 < b := by positivity
  have hb2 : 2 * b ^ 2 = 1 := by nlinarith
  have ha : a = -1 - b := by
    unfold W4W1.NativeCornerThree.stripLeft W4W1.NativeCornerThree.width
    ring
  have hc : corner + 1 = (-b : ℂ) + (b : ℂ) * I := by
    apply Complex.ext <;> simp [corner, ha] <;> ring
  have hn2 : ‖corner + 1‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, hc]
    simp [Complex.normSq_apply]
    nlinarith
  have hn : ‖corner + 1‖ = 1 := by nlinarith [norm_nonneg (corner + 1)]
  have hc2 : (corner + 1) ^ 2 = -I := by
    rw [hc]
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;>
      nlinarith
  have hg : -1 / 2 - a = g := by
    unfold W4W1.NativeCornerThree.stripLeft W4W1.NativeCornerThree.width
    ring
  have hgp : 0 < g := by unfold W4W1.NativeCornerThree.width; positivity
  exact ⟨hb, hb2, ha, hc, hn, hc2, hg, hgp⟩

/-- F2: the Cayley coordinate's exact real and imaginary components (P64–68). -/
private theorem cayley_components (u : ℂ) (hu : ‖u‖ < 1) :
  cornerCayley u = (a : ℂ) + (b : ℂ) * I * (1 + u) / (1 - u) ∧
  (cornerCayley u).re = a - 2 * b * u.im / ‖1 - u‖ ^ 2 ∧
  (cornerCayley u).im = b * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
  -- Reverse triangle supplies the nonzero denominator; component division is algebra.
  have hrev : 1 - ‖u‖ ≤ ‖1 - u‖ := by simpa using norm_sub_norm_le (1 : ℂ) u
  have hp0 : 0 < ‖1 - u‖ := lt_of_lt_of_le (sub_pos.mpr hu) hrev
  have hd : 1 - u ≠ 0 := norm_pos_iff.mp hp0
  have hp : ‖1 - u‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hp0)
  have hden : ‖1 - u‖ ^ 2 = (1 - u.re) ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  have hun : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  refine ⟨?_, ?_, ?_⟩
  · unfold cornerCayley
    apply (div_eq_iff hd).mpr
    rw [add_mul, div_mul_cancel₀ _ hd]
    apply Complex.ext <;> simp [corner, Complex.mul_re, Complex.mul_im] <;> ring
  · change ((corner - star corner * u) / (1 - u)).re = _
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    simp only [corner, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]
    change (a - (a * u.re - -b * u.im)) * (1 - u.re) / ‖1 - u‖ ^ 2 +
      (b - (a * u.im + -b * u.re)) * (0 - u.im) / ‖1 - u‖ ^ 2 = _
    field_simp
    nlinarith [congrArg (fun t : ℝ => a * t) hden]
  · change ((corner - star corner * u) / (1 - u)).im = _
    rw [Complex.div_im, Complex.normSq_eq_norm_sq]
    simp only [corner, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]
    change (b - (a * u.im + -b * u.re)) * (1 - u.re) / ‖1 - u‖ ^ 2 -
      (a - (a * u.re - -b * u.im)) * (0 - u.im) / ‖1 - u‖ ^ 2 = _
    rw [hun]
    ring

/-- F2: the circle's numerator difference for this unit corner (P70–74). -/
private theorem circle_numerator (u : ℂ) :
  ‖(corner + 1) - star (corner + 1) * u‖ ^ 2 - ‖1 - u‖ ^ 2 =
    2 * u.re - 2 * ((corner + 1) ^ 2 * star u).re ∧
  2 * u.re - 2 * ((corner + 1) ^ 2 * star u).re = 2 * (u.re + u.im) := by
  obtain ⟨_, hb2, _, hc, _, hc2, _, _⟩ := center_arithmetic
  constructor
  · rw [hc]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two, Complex.mul_re, Complex.mul_im]
    nlinarith [sq_nonneg u.re, sq_nonneg u.im,
      mul_nonneg (sq_nonneg u.re) (sq_nonneg b),
      mul_nonneg (sq_nonneg u.im) (sq_nonneg b)]
  · rw [hc2]
    simp [Complex.mul_re]
    ring

/-- F2: the shifted Cayley formula and circle-excess identity (P70–75). -/
private theorem cayley_circle (u : ℂ) (hu : ‖u‖ < 1) :
  cornerCayley u + 1 =
    ((corner + 1) - star (corner + 1) * u) / (1 - u) ∧
  ‖cornerCayley u + 1‖ ^ 2 - 1 = 2 * (u.re + u.im) / ‖1 - u‖ ^ 2 := by
  have hrev : 1 - ‖u‖ ≤ ‖1 - u‖ := by simpa using norm_sub_norm_le (1 : ℂ) u
  have hp0 : 0 < ‖1 - u‖ := lt_of_lt_of_le (sub_pos.mpr hu) hrev
  have hd : 1 - u ≠ 0 := norm_pos_iff.mp hp0
  have hp : ‖1 - u‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hp0)
  have hf : cornerCayley u + 1 =
      ((corner + 1) - star (corner + 1) * u) / (1 - u) := by
    apply (eq_div_iff hd).mpr
    unfold cornerCayley
    rw [add_mul, div_mul_cancel₀ _ hd]
    simp only [star_add, star_one]
    ring
  refine ⟨hf, ?_⟩
  rw [hf, norm_div, div_pow]
  obtain ⟨hnum, heq⟩ := circle_numerator u
  rw [heq] at hnum
  apply (eq_div_iff hp).mpr
  rw [sub_mul, div_mul_cancel₀ _ hp, one_mul]
  exact hnum

/-- F2: both corner differences and the inverse quotient (P114–116). -/
private theorem cayley_differences (u : ℂ) (hu : ‖u‖ < 1) :
  cornerCayley u - corner = (2 * (b : ℂ) * I * u) / (1 - u) ∧
  cornerCayley u - star corner = (2 * (b : ℂ) * I) / (1 - u) ∧
  cornerCayley u - star corner ≠ 0 ∧
  (cornerCayley u - corner) / (cornerCayley u - star corner) = u := by
  have hrev : 1 - ‖u‖ ≤ ‖1 - u‖ := by simpa using norm_sub_norm_le (1 : ℂ) u
  have hp0 : 0 < ‖1 - u‖ := lt_of_lt_of_le (sub_pos.mpr hu) hrev
  have hd : 1 - u ≠ 0 := norm_pos_iff.mp hp0
  have hb := center_arithmetic.1
  have hc : corner - star corner = 2 * (b : ℂ) * I := by
    apply Complex.ext <;> simp [corner, Complex.mul_re, Complex.mul_im] <;> ring
  have h1 : cornerCayley u - corner = (2 * (b : ℂ) * I * u) / (1 - u) := by
    apply (eq_div_iff hd).mpr
    unfold cornerCayley
    rw [sub_mul, div_mul_cancel₀ _ hd, ← hc]
    ring
  have h2 : cornerCayley u - star corner = (2 * (b : ℂ) * I) / (1 - u) := by
    apply (eq_div_iff hd).mpr
    unfold cornerCayley
    rw [sub_mul, div_mul_cancel₀ _ hd, ← hc]
    ring
  have hn : (2 * (b : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hb.ne'))
      Complex.I_ne_zero
  refine ⟨h1, h2, h2 ▸ div_ne_zero hn hd, ?_⟩
  rw [h1, h2]
  field_simp

/-- F3: the two exact sector sign tests and positive imaginary part (P77–80). -/
private theorem cayley_signs (u : ℂ) (hu : ‖u‖ < 1) :
  0 < (cornerCayley u).im ∧
  (a < (cornerCayley u).re ↔ u.im < 0) ∧
  (1 < ‖cornerCayley u + 1‖ ↔ 0 < u.re + u.im) := by
  have hb := center_arithmetic.1
  have hrev : 1 - ‖u‖ ≤ ‖1 - u‖ := by simpa using norm_sub_norm_le (1 : ℂ) u
  have hp0 : 0 < ‖1 - u‖ := lt_of_lt_of_le (sub_pos.mpr hu) hrev
  have hp : 0 < ‖1 - u‖ ^ 2 := sq_pos_of_pos hp0
  obtain ⟨_, hr, hi⟩ := cayley_components u hu
  have hc := (cayley_circle u hu).2
  have hun : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  refine ⟨?_, ?_, ?_⟩
  · rw [hi]
    exact div_pos (mul_pos hb hun) hp
  · rw [hr]
    have hd : 0 < 2 * b / ‖1 - u‖ ^ 2 := div_pos (by positivity) hp
    have he : 2 * b * u.im / ‖1 - u‖ ^ 2 = (2 * b / ‖1 - u‖ ^ 2) * u.im := by ring
    rw [he]
    constructor <;> intro h <;> nlinarith
  · have hn := norm_nonneg (cornerCayley u + 1)
    have he : (0 < ‖cornerCayley u + 1‖ ^ 2 - 1) ↔ 0 < u.re + u.im := by
      rw [hc, div_pos_iff_of_pos_right hp]
      constructor <;> intro h <;> linarith
    constructor
    · intro h
      apply he.mp
      nlinarith
    · intro h
      have := he.mpr h
      nlinarith

/-- F4: the explicit radius is positive and controls the fixed gap (P82–87). -/
private theorem radius_bounds :
  0 < rootRadius ∧ rootRadius ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
  4 * b * rootRadius ≤ g / 2 := by
  obtain ⟨hb, _, _, _, _, _, _, hg⟩ := center_arithmetic
  have h8 : 0 < 8 * b := by positivity
  have hR : 0 < rootRadius := lt_min (by norm_num) (div_pos hg h8)
  have hle : rootRadius ≤ g / (8 * b) := min_le_right _ _
  have hmul := (le_div_iff₀ h8).mp hle
  exact ⟨hR, min_le_left _ _, by norm_num, by nlinarith⟩

/-- F4: quantitative denominator, displacement and right-strip bounds (P87–91). -/
private theorem quantitative_bounds (u : ℂ) (hu : ‖u‖ < rootRadius) :
  ‖u‖ < 1 ∧ 1 - ‖u‖ ≤ ‖1 - u‖ ∧ 1 / 2 < ‖1 - u‖ ∧
  1 - u ≠ 0 ∧
  ‖cornerCayley u - corner‖ = 2 * b * ‖u‖ / ‖1 - u‖ ∧
  ‖cornerCayley u - corner‖ < 4 * b * rootRadius ∧
  (cornerCayley u).re < a + g / 2 ∧ a + g / 2 < -1 / 2 := by
  obtain ⟨hb, _, _, _, _, _, hgap, hg⟩ := center_arithmetic
  obtain ⟨hR, hhalf, hhalf1, hbound⟩ := radius_bounds
  have hu1 : ‖u‖ < 1 := hu.trans_le (hhalf.trans hhalf1)
  have hrev : 1 - ‖u‖ ≤ ‖1 - u‖ := by simpa using norm_sub_norm_le (1 : ℂ) u
  have hden : 1 / 2 < ‖1 - u‖ := by linarith
  have hp0 : 0 < ‖1 - u‖ := by linarith
  have hd : 1 - u ≠ 0 := norm_pos_iff.mp hp0
  have hn : ‖cornerCayley u - corner‖ = 2 * b * ‖u‖ / ‖1 - u‖ := by
    rw [(cayley_differences u hu1).1, norm_div, norm_mul, norm_mul, norm_mul]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hnumer : 2 * b * ‖u‖ < 2 * b * rootRadius :=
    mul_lt_mul_of_pos_left hu (by positivity)
  have hprod : 0 < 4 * b * rootRadius := by positivity
  have hdisp : ‖cornerCayley u - corner‖ < 4 * b * rootRadius := by
    rw [hn, div_lt_iff₀ hp0]
    nlinarith [mul_lt_mul_of_pos_left hden hprod]
  have hre : (cornerCayley u).re - a ≤ ‖cornerCayley u - corner‖ := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (cornerCayley u - corner))).2
    simpa [corner] using h
  exact ⟨hu1, hrev, hden, hd, hn, hdisp, by linarith, by linarith⟩

/-- F4: all four defining triangle inequalities give exactly this sector (P91–93). -/
private theorem sector_iff (u : ℂ) (hu : ‖u‖ < rootRadius) :
  cornerCayley u ∈ W4W1.NativeCornerThree.domain ↔ u.im < 0 ∧ 0 < u.re + u.im := by
  obtain ⟨hu1, _, _, _, _, _, hr, hs⟩ := quantitative_bounds u hu
  obtain ⟨hi, hl, hc⟩ := cayley_signs u hu1
  change (a < (cornerCayley u).re ∧ (cornerCayley u).re < -1 / 2 ∧
    0 < (cornerCayley u).im ∧ 1 < ‖cornerCayley u + 1‖) ↔ _
  constructor
  · rintro ⟨hl', _, _, hc'⟩
    exact ⟨hl.mp hl', hc.mp hc'⟩
  · rintro ⟨hl', hc'⟩
    exact ⟨hl.mpr hl', hr.trans hs, hi, hc.mpr hc'⟩

/-- F1–F5: the unconditional fixed-corner sector and quantitative radii receipt
(P63–97,114–116). This supplies local geometry, not an analytic realization. -/
theorem localSector :
  0 < b ∧ 2 * b ^ 2 = 1 ∧ a = -1 - b ∧
  corner + 1 = (-b : ℂ) + (b : ℂ) * I ∧
  ‖corner + 1‖ = 1 ∧ (corner + 1) ^ 2 = -I ∧
  -1 / 2 - a = g ∧ 0 < g ∧
  0 < rootRadius ∧ 0 < chartRadius ∧ rootRadius ≤ 1 / 2 ∧
  (1 / 2 : ℝ) ≤ 1 ∧ 4 * b * rootRadius ≤ g / 2 ∧
  (∀ u : ℂ, ‖u‖ < 1 →
    1 - u ≠ 0 ∧ 0 < ‖1 - u‖ ^ 2 ∧
    cornerCayley u = (a : ℂ) + (b : ℂ) * I * (1 + u) / (1 - u) ∧
    (cornerCayley u).re = a - 2 * b * u.im / ‖1 - u‖ ^ 2 ∧
    (cornerCayley u).im = b * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 ∧
    cornerCayley u + 1 = ((corner + 1) - star (corner + 1) * u) / (1 - u) ∧
    ‖cornerCayley u + 1‖ ^ 2 - 1 = 2 * (u.re + u.im) / ‖1 - u‖ ^ 2 ∧
    cornerCayley u - corner = (2 * (b : ℂ) * I * u) / (1 - u) ∧
    cornerCayley u - star corner = (2 * (b : ℂ) * I) / (1 - u) ∧
    cornerCayley u - star corner ≠ 0 ∧
    (cornerCayley u - corner) / (cornerCayley u - star corner) = u ∧
    0 < (cornerCayley u).im ∧
    (a < (cornerCayley u).re ↔ u.im < 0) ∧
    (1 < ‖cornerCayley u + 1‖ ↔ 0 < u.re + u.im)) ∧
  (∀ u : ℂ, ‖u‖ < rootRadius →
    1 - ‖u‖ ≤ ‖1 - u‖ ∧ 1 / 2 < ‖1 - u‖ ∧ 1 - u ≠ 0 ∧
    ‖cornerCayley u - corner‖ = 2 * b * ‖u‖ / ‖1 - u‖ ∧
    ‖cornerCayley u - corner‖ < 4 * b * rootRadius ∧
    (cornerCayley u).re < a + g / 2 ∧ a + g / 2 < -1 / 2 ∧
    (cornerCayley u ∈ W4W1.NativeCornerThree.domain ↔ u.im < 0 ∧ 0 < u.re + u.im)) ∧
  (∀ w : ℂ, ‖w‖ < chartRadius → ‖RiemannBoundary.rotatedPrincipalRootFour w‖ < rootRadius) := by
  obtain ⟨hb, hb2, ha, hc, hn, hc2, hg, hgp⟩ := center_arithmetic
  obtain ⟨hR, hhalf, hhalf1, hbound⟩ := radius_bounds
  refine ⟨hb, hb2, ha, hc, hn, hc2, hg, hgp, hR, pow_pos hR 4,
    hhalf, hhalf1, hbound, ?_, ?_, ?_⟩
  · intro u hu
    have hrev : 1 - ‖u‖ ≤ ‖1 - u‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) u
    have hp0 : 0 < ‖1 - u‖ := lt_of_lt_of_le (sub_pos.mpr hu) hrev
    have hd : 1 - u ≠ 0 := norm_pos_iff.mp hp0
    have hp : 0 < ‖1 - u‖ ^ 2 := sq_pos_of_pos hp0
    obtain ⟨hf, hr, hi⟩ := cayley_components u hu
    obtain ⟨hcf, hcn⟩ := cayley_circle u hu
    obtain ⟨hd1, hd2, hdn, hq⟩ := cayley_differences u hu
    obtain ⟨hip, hleft, hcircle⟩ := cayley_signs u hu
    exact ⟨hd, hp, hf, hr, hi, hcf, hcn, hd1, hd2, hdn, hq, hip, hleft, hcircle⟩
  · intro u hu
    obtain ⟨_, hrev, hden, hd, hn, hdisp, hr, hstrip⟩ := quantitative_bounds u hu
    exact ⟨hrev, hden, hd, hn, hdisp, hr, hstrip, sector_iff u hu⟩
  · intro w hw
    rw [RiemannBoundary.norm_rotatedPrincipalRootFour]
    have h := Real.rpow_lt_rpow (norm_nonneg w) hw (by norm_num : 0 < (4 : ℝ)⁻¹)
    have heq : (rootRadius ^ 4) ^ ((4 : ℝ)⁻¹) = rootRadius := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hR)]
      norm_num
    exact h.trans_eq heq

local notation "r" => RiemannBoundary.rotatedPrincipalRootFour

/-- The upper half-ball enters the triangle because its rotated roots enter
the sector already recognized by the quantitative receipt (F6b, P98–102; B1). -/
private theorem chart_mapsTo :
  Set.MapsTo cornerChart {w : ℂ | ‖w‖ < chartRadius ∧ 0 < w.im}
    W4W1.NativeCornerThree.domain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hball, hroot⟩ := localSector
  intro w hw
  exact ((hball (r w) (hroot w hw.1)).2.2.2.2.2.2.2).mpr
    (RiemannBoundary.rotatedPrincipalRootFour_upper hw.2)

/-- Positive real inputs land on the circle side: the root's real and imaginary
components sum to zero, so the circle excess vanishes (F7, P104–106; B2). -/
private theorem chart_real_pos (t : ℝ) (ht : 0 < t) (hw : |t| < chartRadius) :
  ‖cornerChart (t : ℂ) + 1‖ = 1 ∧ cornerChart (t : ℂ) ∉ W4W1.NativeCornerThree.domain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hhalf, hhalf1, _, hunit, _, hroot⟩ := localSector
  have hw' : ‖(t : ℂ)‖ < chartRadius := by simpa using hw
  have hu : ‖r (t : ℂ)‖ < 1 := (hroot _ hw').trans_le (hhalf.trans hhalf1)
  obtain ⟨_, _, _, _, _, _, hcircle, _, _, _, _, _, _, _⟩ := hunit _ hu
  have hs := RiemannBoundary.rotatedPrincipalRootFour_ofReal_nonneg_boundary ht.le
  rw [hs, mul_zero, zero_div] at hcircle
  have hn : ‖cornerChart (t : ℂ) + 1‖ = 1 := by
    change ‖cornerCayley (r (t : ℂ)) + 1‖ = 1
    nlinarith [norm_nonneg (cornerCayley (r (t : ℂ)) + 1)]
  refine ⟨hn, ?_⟩
  intro h
  have hc := h.2.2.2
  rw [hn] at hc
  exact lt_irrefl _ hc

/-- Negative real inputs land on the vertical side since their rotated root is
real and the real-component correction vanishes (F7, P107–108; B3). -/
private theorem chart_real_neg (t : ℝ) (ht : t < 0) (hw : |t| < chartRadius) :
  (cornerChart (t : ℂ)).re = a ∧ cornerChart (t : ℂ) ∉ W4W1.NativeCornerThree.domain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hhalf, hhalf1, _, hunit, _, hroot⟩ := localSector
  have hw' : ‖(t : ℂ)‖ < chartRadius := by simpa using hw
  have hu : ‖r (t : ℂ)‖ < 1 := (hroot _ hw').trans_le (hhalf.trans hhalf1)
  obtain ⟨_, _, _, hre, _, _, _, _, _, _, _, _, _, _⟩ := hunit _ hu
  have hi := RiemannBoundary.rotatedPrincipalRootFour_ofReal_nonpos_im ht.le
  have he : (cornerChart (t : ℂ)).re = a := by
    change (cornerCayley (r (t : ℂ))).re = a
    simpa [hi] using hre
  refine ⟨he, ?_⟩
  intro h
  have hl := h.1
  rw [he] at hl
  exact lt_irrefl _ hl

/-- At zero the chart is exactly the common circle/vertical corner, outside the
strict triangle (F7, P109–110; B4). -/
private theorem chart_real_zero :
  cornerChart 0 = corner ∧ (cornerChart 0).re = a ∧ ‖cornerChart 0 + 1‖ = 1 ∧
    cornerChart 0 ∉ W4W1.NativeCornerThree.domain := by
  obtain ⟨_, _, _, _, hn, _, _, _, _, _, _, _, _, _, _, _⟩ := localSector
  have h0 : cornerChart 0 = corner := by
    simp [cornerChart, RiemannBoundary.rotatedPrincipalRootFour_zero, cornerCayley]
  have hre : (cornerChart 0).re = a := by rw [h0]; rfl
  refine ⟨h0, hre, h0 ▸ hn, ?_⟩
  intro h
  have hl := h.1
  rw [hre] at hl
  exact lt_irrefl _ hl

/-- The positive, negative and zero cases exhaust the real diameter
(F7, P104–110; B5). -/
private theorem chart_real_boundary (w : ℂ) (hw : ‖w‖ < chartRadius) (hi : w.im = 0) :
  cornerChart w ∉ W4W1.NativeCornerThree.domain := by
  have he : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hi]
  have ht : |w.re| < chartRadius := by
    calc
      |w.re| = ‖(w.re : ℂ)‖ := by simp
      _ = ‖w‖ := (congrArg norm he).symm
      _ < chartRadius := hw
  rcases lt_trichotomy w.re 0 with hn | hz | hp
  · rw [he]
    exact (chart_real_neg w.re hn ht).2
  · have hw0 : w = 0 := by rw [he, hz]; simp
    rw [hw0]
    exact chart_real_zero.2.2.2
  · rw [he]
    exact (chart_real_pos w.re hp ht).2

/-- The positive-imaginary Cayley estimate applies throughout the full chart ball,
without an argument restriction (F8, P112–114; B6). -/
private theorem chart_im_pos (w : ℂ) (hw : ‖w‖ < chartRadius) :
  0 < (cornerChart w).im := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hhalf, hhalf1, _, hunit, _, hroot⟩ := localSector
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, him, _, _⟩ :=
    hunit (r w) ((hroot w hw).trans_le (hhalf.trans hhalf1))
  exact him

/-- Both rational denominators are nonzero on the whole ball by the unit-ball
Cayley identities (F8, P114–116; B7). -/
private theorem chart_denominators (w : ℂ) (hw : ‖w‖ < chartRadius) :
  1 - r w ≠ 0 ∧ cornerChart w - star corner ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hhalf, hhalf1, _, hunit, _, hroot⟩ := localSector
  obtain ⟨hd, _, _, _, _, _, _, _, _, hn, _, _, _, _⟩ :=
    hunit (r w) ((hroot w hw).trans_le (hhalf.trans hhalf1))
  exact ⟨hd, hn⟩

/-- The inverse Cayley quotient is the rotated root, whose fourth power is -w,
including zero (F8, P116–120; B8). -/
private theorem chart_fourth_power (w : ℂ) (hw : ‖w‖ < chartRadius) :
  ((cornerChart w - corner) / (cornerChart w - star corner)) ^ 4 = -w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hhalf, hhalf1, _, hunit, _, hroot⟩ := localSector
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq, _, _, _⟩ :=
    hunit (r w) ((hroot w hw).trans_le (hhalf.trans hhalf1))
  change ((cornerCayley (r w) - corner) / (cornerCayley (r w) - star corner)) ^ 4 = -w
  rw [hq]
  exact RiemannBoundary.rotatedPrincipalRootFour_pow w

/-- On the upper half-ball the analytic root composes with a pole-free rational
map (F9, P122–126; B9). -/
private theorem chart_analytic_upper :
  AnalyticOnNhd ℂ cornerChart {w : ℂ | ‖w‖ < chartRadius ∧ 0 < w.im} := by
  intro w hw
  have hr : AnalyticAt ℂ r w :=
    RiemannBoundary.analyticOnNhd_rotatedPrincipalRootFour_upper w hw.2
  exact (analyticAt_const.sub (analyticAt_const.mul hr)).div
    (analyticAt_const.sub hr) (chart_denominators w hw.1).1

/-- Relative root continuity on the closed upper half-plane restricts to the
closed-upper half-ball before rational composition (F9, P127–135; B10). -/
private theorem chart_continuous_closedUpper :
  ContinuousOn cornerChart {w : ℂ | ‖w‖ < chartRadius ∧ 0 ≤ w.im} := by
  intro w hw
  have hr : ContinuousWithinAt r {z : ℂ | ‖z‖ < chartRadius ∧ 0 ≤ z.im} w :=
    (RiemannBoundary.continuousOn_rotatedPrincipalRootFour_closedUpper w hw.2).mono
      (fun _ h => h.2)
  exact (continuousWithinAt_const.sub (continuousWithinAt_const.mul hr)).div
    (continuousWithinAt_const.sub hr) (chart_denominators w hw.1).1

/-- Full root continuity at zero and denominator one give full chart continuity
there; this does not assert continuity across the nonzero branch cut
(F9, P130–132; B11). -/
private theorem chart_continuous_zero : ContinuousAt cornerChart 0 := by
  have hr : ContinuousAt r 0 := RiemannBoundary.continuousAt_rotatedPrincipalRootFour_zero
  exact (continuousAt_const.sub (continuousAt_const.mul hr)).div
    (continuousAt_const.sub hr) (by simp [RiemannBoundary.rotatedPrincipalRootFour_zero])

/-- The complete fixed-corner chart at the explicit radius: upper analyticity,
relative boundary continuity, three real boundary cases and the full-ball
inverse identity (F10, P31–38,98–135; B12). This is unconditional local geometry;
it does not supply a global analytic realization. -/
theorem chart_properties :
  0 < rootRadius ∧ rootRadius ≤ 1 ∧ 0 < chartRadius ∧
  (∀ u : ℂ, ‖u‖ < rootRadius →
    (cornerCayley u ∈ W4W1.NativeCornerThree.domain ↔ u.im < 0 ∧ 0 < u.re + u.im)) ∧
  AnalyticOnNhd ℂ cornerChart {w : ℂ | ‖w‖ < chartRadius ∧ 0 < w.im} ∧
  ContinuousOn cornerChart {w : ℂ | ‖w‖ < chartRadius ∧ 0 ≤ w.im} ∧
  ContinuousAt cornerChart 0 ∧
  Set.MapsTo cornerChart {w : ℂ | ‖w‖ < chartRadius ∧ 0 < w.im} W4W1.NativeCornerThree.domain ∧
  (∀ t : ℝ, 0 < t → |t| < chartRadius →
    ‖cornerChart (t : ℂ) + 1‖ = 1 ∧ cornerChart (t : ℂ) ∉ W4W1.NativeCornerThree.domain) ∧
  (∀ t : ℝ, t < 0 → |t| < chartRadius →
    (cornerChart (t : ℂ)).re = a ∧ cornerChart (t : ℂ) ∉ W4W1.NativeCornerThree.domain) ∧
  (cornerChart 0 = corner ∧ (cornerChart 0).re = a ∧ ‖cornerChart 0 + 1‖ = 1 ∧
    cornerChart 0 ∉ W4W1.NativeCornerThree.domain) ∧
  (∀ w : ℂ, ‖w‖ < chartRadius → w.im = 0 → cornerChart w ∉ W4W1.NativeCornerThree.domain) ∧
  (∀ w : ℂ, ‖w‖ < chartRadius →
    0 < (cornerChart w).im ∧ 1 - r w ≠ 0 ∧ cornerChart w - star corner ≠ 0 ∧
    ((cornerChart w - corner) / (cornerChart w - star corner)) ^ 4 = -w) := by
  obtain ⟨_, _, _, _, _, _, _, _, hR, hδ, hhalf, hhalf1, _, _, hball, _⟩ := localSector
  refine ⟨hR, hhalf.trans hhalf1, hδ, ?_, chart_analytic_upper, chart_continuous_closedUpper,
    chart_continuous_zero, chart_mapsTo, chart_real_pos, chart_real_neg,
    chart_real_zero, chart_real_boundary, ?_⟩
  · intro u hu
    exact (hball u hu).2.2.2.2.2.2.2
  · intro w hw
    exact ⟨chart_im_pos w hw, (chart_denominators w hw).1,
      (chart_denominators w hw).2, chart_fourth_power w hw⟩

open scoped ComplexConjugate Topology
local notation "D" => W4W1.NativeCornerThree.domain

/-- Apply the general half-chart reflection theorem to the actual fixed corner,
for any supplied disc homeomorphism and holomorphic representative on the domain.
The upper analytic chart, relative continuity and real exclusion supply its
hypotheses (F11, P137–170; C1). -/
private theorem reflected_germ_unshrunk (e : D ≃ₜ Metric.ball (0 : ℂ) 1)
    (f : ℂ → ℂ) (he : ∀ z : D, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f D) :
    ∃ η > 0, ∃ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H (Metric.ball 0 η) ∧
      Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 η ∩ {w : ℂ | 0 < w.im}) ∧
      Set.EqOn H (fun w => (conj (f (cornerChart (conj w))))⁻¹)
        (Metric.ball 0 η ∩ {w : ℂ | w.im < 0}) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 η → ‖H (t : ℂ)‖ = 1) ∧
      HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 ↔ 0 < w.im := by
  obtain ⟨_, _, hδ, _, ha, hc, _, hm, _, _, _, hout, _⟩ :=
    W4W1.NativeCornerFour.chart_properties
  have hup : Metric.ball (0 : ℂ) chartRadius ∩ {w : ℂ | 0 < w.im} =
      {w : ℂ | ‖w‖ < chartRadius ∧ 0 < w.im} := by
    ext w
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
  have hclosed : Metric.ball (0 : ℂ) chartRadius ∩ {w : ℂ | 0 ≤ w.im} =
      {w : ℂ | ‖w‖ < chartRadius ∧ 0 ≤ w.im} := by
    ext w
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
  exact RiemannBoundary.exists_conformal_extension_discHomeomorph_in_half_chart
    e he Metric.isOpen_ball hf (hup ▸ ha.differentiableOn) (hclosed ▸ hc) (hup ▸ hm)
    (fun t ht => hout (t : ℂ) (by simpa only [Metric.mem_ball, dist_zero_right] using ht)
      (by simp))
    (x := 0) (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hδ)

/-- The fixed corner has a reflected germ for every supplied disc homeomorphism
and its holomorphic representative. A single positive radius preserves all chart
fields and reflection, nonzero derivative, nonvanishing and source correspondence.
Reflected f-denominators are controlled only on the lower half-ball; no value of f
outside its domain is assumed. This local statement supplies no global analytic
realization (F12, P40–59,161–195; Q,K,E,BC,GR,DEN,SRC,PUB). -/
theorem exists_reflected_germ (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : D, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f D) :
    ∃ ε > 0, ε ≤ chartRadius ∧ ∃ H : ℂ → ℂ,
    (0 < rootRadius ∧ rootRadius ≤ 1 ∧
      (∀ u : ℂ, ‖u‖ < rootRadius → (cornerCayley u ∈ D ↔ u.im < 0 ∧ 0 < u.re + u.im)) ∧
      AnalyticOnNhd ℂ cornerChart {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} ∧
      ContinuousOn cornerChart {w : ℂ | ‖w‖ < ε ∧ 0 ≤ w.im} ∧ ContinuousAt cornerChart 0 ∧
      Set.MapsTo cornerChart {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} D ∧
      (∀ t : ℝ, 0 < t → |t| < ε → ‖cornerChart (t : ℂ) + 1‖ = 1 ∧ cornerChart (t : ℂ) ∉ D) ∧
      (∀ t : ℝ, t < 0 → |t| < ε → (cornerChart (t : ℂ)).re = a ∧ cornerChart (t : ℂ) ∉ D) ∧
      (cornerChart 0 = corner ∧ (cornerChart 0).re = a ∧ ‖cornerChart 0 + 1‖ = 1 ∧ cornerChart 0 ∉ D) ∧
      (∀ w : ℂ, ‖w‖ < ε → w.im = 0 → cornerChart w ∉ D) ∧
      (∀ w : ℂ, ‖w‖ < ε → 0 < (cornerChart w).im ∧ 1 - r w ≠ 0 ∧
        cornerChart w - star corner ≠ 0 ∧ ((cornerChart w - corner) / (cornerChart w - star corner)) ^ 4 = -w)) ∧
    (AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
      Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) ∧
      Set.EqOn H (fun w => (conj (f (cornerChart (conj w))))⁻¹)
        (Metric.ball 0 ε ∩ {w : ℂ | w.im < 0}) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) ∧
      HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, H w ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, w.im < 0 →
        f (cornerChart (conj w)) ≠ 0 ∧ conj (f (cornerChart (conj w))) ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ cornerChart w ∈ D ∧ H w = f (cornerChart w))) := by
  -- Reflection first supplies eta and H, retaining its point derivative facts (C1).
  obtain ⟨η, hη, H, ha, hu, hl, hr, hd, hdn, hs⟩ :=
    reflected_germ_unshrunk e f he hf
  -- The side equivalence holds on a positive ball (Q).
  obtain ⟨q, hq, hside⟩ := Metric.eventually_nhds_iff_ball.mp hs
  -- Continuity and real norm one give a quantitative nonzero ball within eta (K).
  have hkExists : ∃ k > 0, k ≤ η ∧
      ∀ w ∈ Metric.ball (0 : ℂ) k, (1 / 2 : ℝ) < ‖H w‖ := by
    have hc : ContinuousAt H 0 := (ha 0 (Metric.mem_ball_self hη)).continuousAt
    have h0 : ‖H 0‖ = 1 := by
      simpa only [Complex.ofReal_zero] using
        hr 0 (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hη)
    obtain ⟨k₀, hk₀, hnorm⟩ := Metric.eventually_nhds_iff_ball.mp
      (hc.norm.eventually (Ioi_mem_nhds
        (show (1 / 2 : ℝ) < ‖H 0‖ by rw [h0]; norm_num)))
    exact ⟨min η k₀, lt_min hη hk₀, min_le_left _ _,
      fun w hw => hnorm w (Metric.ball_subset_ball (min_le_right _ _) hw)⟩
  obtain ⟨k, hk, hkη, hnorm⟩ := hkExists
  -- One half-minimum controls all chart, reflection, side and norm domains (E).
  let ε := min (min (min chartRadius η) q) k / 2
  have hE : ε = min (min (min chartRadius η) q) k / 2 ∧
      0 < ε ∧ ε ≤ chartRadius ∧ ε ≤ η ∧ ε ≤ q ∧ ε ≤ k := by
    obtain ⟨_, _, hδ, _⟩ := W4W1.NativeCornerFour.chart_properties
    have hp : 0 < min (min (min chartRadius η) q) k :=
      lt_min (lt_min (lt_min hδ hη) hq) hk
    have hh : min (min (min chartRadius η) q) k / 2 ≤ min (min (min chartRadius η) q) k := by
      linarith
    exact ⟨rfl, by positivity,
      hh.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      hh.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      hh.trans ((min_le_left _ _).trans (min_le_right _ _)), hh.trans (min_le_right _ _)⟩
  have hεδ : ε ≤ chartRadius := hE.2.2.1
  have hEη : ε ≤ η := hE.2.2.2.1
  have hEq : ε ≤ q := hE.2.2.2.2.1
  have hEk : ε ≤ k := hE.2.2.2.2.2
  -- Restrict every public chart field together; pointwise zero data are unchanged (BC).
  have hChart :
    0 < rootRadius ∧ rootRadius ≤ 1 ∧
    (∀ u : ℂ, ‖u‖ < rootRadius → (cornerCayley u ∈ D ↔ u.im < 0 ∧ 0 < u.re + u.im)) ∧
    AnalyticOnNhd ℂ cornerChart {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} ∧
    ContinuousOn cornerChart {w : ℂ | ‖w‖ < ε ∧ 0 ≤ w.im} ∧ ContinuousAt cornerChart 0 ∧
    Set.MapsTo cornerChart {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} D ∧
    (∀ t : ℝ, 0 < t → |t| < ε → ‖cornerChart (t : ℂ) + 1‖ = 1 ∧ cornerChart (t : ℂ) ∉ D) ∧
    (∀ t : ℝ, t < 0 → |t| < ε → (cornerChart (t : ℂ)).re = a ∧ cornerChart (t : ℂ) ∉ D) ∧
    (cornerChart 0 = corner ∧ (cornerChart 0).re = a ∧ ‖cornerChart 0 + 1‖ = 1 ∧ cornerChart 0 ∉ D) ∧
    (∀ w : ℂ, ‖w‖ < ε → w.im = 0 → cornerChart w ∉ D) ∧
    (∀ w : ℂ, ‖w‖ < ε → 0 < (cornerChart w).im ∧ 1 - r w ≠ 0 ∧
      cornerChart w - star corner ≠ 0 ∧ ((cornerChart w - corner) / (cornerChart w - star corner)) ^ 4 = -w) := by
    obtain ⟨hR, hR1, _, hsector, ha, hc, hc0, hm, hp, hn, hz, hout, hall⟩ :=
      W4W1.NativeCornerFour.chart_properties
    have hu : {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} ⊆ {w : ℂ | ‖w‖ < chartRadius ∧ 0 < w.im} :=
      fun _ h => ⟨h.1.trans_le hεδ, h.2⟩
    have hcl : {w : ℂ | ‖w‖ < ε ∧ 0 ≤ w.im} ⊆ {w : ℂ | ‖w‖ < chartRadius ∧ 0 ≤ w.im} :=
      fun _ h => ⟨h.1.trans_le hεδ, h.2⟩
    exact ⟨hR, hR1, hsector, ha.mono hu, hc.mono hcl, hc0, hm.mono_left hu,
      fun t ht hw => hp t ht (hw.trans_le hεδ), fun t ht hw => hn t ht (hw.trans_le hεδ), hz,
      fun w hw hi => hout w (hw.trans_le hεδ) hi, fun w hw => hall w (hw.trans_le hεδ)⟩
  -- Restrict the germ and quantitative norm bound to the same epsilon (GR).
  have hGerm :
      AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
      Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) ∧
      Set.EqOn H (fun w => (conj (f (cornerChart (conj w))))⁻¹)
        (Metric.ball 0 ε ∩ {w : ℂ | w.im < 0}) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, (1 / 2 : ℝ) < ‖H w‖ ∧ H w ≠ 0) := by
    refine ⟨ha.mono (Metric.ball_subset_ball hEη),
      hu.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hEη)),
      hl.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hEη)),
      fun t ht => hr t (Metric.ball_subset_ball hEη ht),
      fun w hw => hside w (Metric.ball_subset_ball hEq hw), ?_⟩
    intro w hw
    have hb := hnorm w (Metric.ball_subset_ball hEk hw)
    exact ⟨hb, norm_pos_iff.mp (lt_trans (by norm_num) hb)⟩
  obtain ⟨haε, huε, hlε, hrε, hsε, hnε⟩ := hGerm
  have hmε : Set.MapsTo cornerChart {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} D :=
    hChart.2.2.2.2.2.2.1
  -- Lower points conjugate into the upper half-ball, where agreement and H nonzero
  -- control both reflected denominators; no off-domain value of f is used (DEN).
  have hlower : ∀ w ∈ Metric.ball (0 : ℂ) ε, w.im < 0 →
      f (cornerChart (conj w)) ≠ 0 ∧ conj (f (cornerChart (conj w))) ≠ 0 := by
    intro w hw hi
    have hc : conj w ∈ Metric.ball (0 : ℂ) ε := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hw
    have hci : 0 < (conj w).im := by simpa only [Complex.conj_im] using neg_pos.mpr hi
    have hcm := hmε ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hc, hci⟩
    have heq : H (conj w) = f (cornerChart (conj w)) := huε ⟨hc, hci⟩
    have hfne : f (cornerChart (conj w)) ≠ 0 := heq ▸ (hnε (conj w) hc).2
    exact ⟨hfne, by simpa only [map_ne_zero] using hfne⟩
  -- The side equivalence recovers upper membership and the full source equality (SRC).
  have hsource : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
      0 < w.im ∧ cornerChart w ∈ D ∧ H w = f (cornerChart w) := by
    intro w hw hv
    have hi := (hsε w hw).mp hv
    exact ⟨hi, hmε ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hw, hi⟩,
      huε ⟨hw, hi⟩⟩
  exact ⟨ε, hE.2.1, hE.2.2.1, H, hChart, haε, huε, hlε, hrε, hd, hdn,
    (fun w hw => (hnε w hw).2), hlower, hsε, hsource⟩


open Filter in
/-- Both boundary limits at the fourth-root corner, for any supplied disc
homeomorphism and holomorphic representative. The reviewed paired-limit proof
(P10–58,62–166; A1–A8) uses one arbitrary admissible germ for both directions,
then chooses its unit center value. The quartic reverse branch is W=-(U^4).
This local receipt makes no claim of a global analytic realization. -/
theorem exists_boundary_limits
    (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : D, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f D) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Tendsto f (𝓝[D] corner) (𝓝 ζ) ∧
      Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 corner) := by
  -- C0 (P65,106–108): literal corner coordinates, positive distance, and exclusion.
  have corner_data :
      corner ≠ star corner ∧ ‖corner - star corner‖ = Real.sqrt 2 ∧
      corner - star corner = (Real.sqrt 2 : ℂ) * I ∧ corner ∉ D := by
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hc : corner - star corner = (Real.sqrt 2 : ℂ) * I := by
      apply Complex.ext <;> simp [corner] <;> ring
    have hn : ‖corner - star corner‖ = Real.sqrt 2 := by
      rw [hc, norm_mul]
      simp [Real.norm_eq_abs, abs_of_pos hs]
    have hp : 0 < ‖corner - star corner‖ := by rw [hn]; exact hs
    refine ⟨sub_ne_zero.mp (norm_pos_iff.mp hp), hn, hc, ?_⟩
    intro hz
    exact (lt_irrefl W4W1.NativeCornerThree.stripLeft)
      (show W4W1.NativeCornerThree.stripLeft < W4W1.NativeCornerThree.stripLeft from hz.1)
  -- D0 (P65–69): actual reverse coordinates and the source radius.
  let U (z : ℂ) : ℂ := (z - corner) / (z - star corner)
  let W (z : ℂ) : ℂ := -(U z ^ 4)
  let h : ℝ := min (Real.sqrt 2 / 4) (Real.sqrt 2 * rootRadius / 4)

  -- G4: actual finite scalar/rpow applications at natural inputs.
  have quartic_entry {s h t : ℝ} {p : ℂ} {U : ℂ → ℂ}
      (hs : 0 < s) (hh : 0 < h) (ht : 0 < t)
      (hU : ∀ z : ℂ, ‖z - p‖ < h → ‖U z‖ ≤ 2 * ‖z - p‖ / s) :
      0 < min h (s * t ^ (4 : ℝ)⁻¹ / 4) ∧
      ∀ z : ℂ, ‖z - p‖ < min h (s * t ^ (4 : ℝ)⁻¹ / 4) →
        ‖U z‖ < t ^ (4 : ℝ)⁻¹ / 2 ∧
        ‖-(U z ^ 4)‖ = ‖U z‖ ^ 4 ∧ ‖-(U z ^ 4)‖ < t / 16 ∧ t / 16 < t := by
    have hr : 0 < t ^ (4 : ℝ)⁻¹ := Real.rpow_pos_of_pos ht _
    have hc : (t ^ (4 : ℝ)⁻¹) ^ 4 = t :=
      Real.rpow_inv_natCast_pow ht.le (by norm_num : (4 : ℕ) ≠ 0)
    refine ⟨lt_min hh (div_pos (mul_pos hs hr) (by norm_num)), ?_⟩
    intro z hz
    have hz0 := lt_of_lt_of_le hz (min_le_left _ _)
    have hz1 := lt_of_lt_of_le hz (min_le_right _ _)
    have hb : ‖U z‖ < t ^ (4 : ℝ)⁻¹ / 2 := by
      apply lt_of_le_of_lt (hU z hz0)
      apply (div_lt_iff₀ hs).mpr
      linarith
    have hpow : ‖U z‖ ^ 4 < (t ^ (4 : ℝ)⁻¹ / 2) ^ 4 :=
      pow_lt_pow_left₀ hb (norm_nonneg _) (by norm_num)
    have he : (t ^ (4 : ℝ)⁻¹ / 2) ^ 4 = t / 16 := by
      rw [div_pow, hc]
      norm_num
    exact ⟨hb, by rw [norm_neg, norm_pow], by rw [norm_neg, norm_pow]; exact hpow.trans_eq he, by linarith⟩

  -- Material all-direction quotient/root continuity at zero, natural inputs.
  have root_quotient_continuity (α β : ℂ) :
      ContinuousAt (fun w : ℂ =>
        (α - β * RiemannBoundary.rotatedPrincipalRootFour w) /
          (1 - RiemannBoundary.rotatedPrincipalRootFour w)) 0 ∧
      (α - β * RiemannBoundary.rotatedPrincipalRootFour 0) /
          (1 - RiemannBoundary.rotatedPrincipalRootFour 0) = α := by
    have hr := RiemannBoundary.continuousAt_rotatedPrincipalRootFour_zero
    have hz : RiemannBoundary.rotatedPrincipalRootFour 0 = 0 :=
      RiemannBoundary.rotatedPrincipalRootFour_zero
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
        Real.sqrt 2 - ‖z - corner‖ ≤ ‖z - star corner‖ ∧
        Real.sqrt 2 / 2 < Real.sqrt 2 - ‖z - corner‖ ∧
        ‖U z‖ ≤ 2 * ‖z - corner‖ / Real.sqrt 2 ∧
        2 * ‖z - corner‖ / Real.sqrt 2 < rootRadius / 2 ∧
        rootRadius / 2 < rootRadius ∧ z ≠ star corner ∧ U z ≠ 1) ∧
      (∀ z : ℂ, z ≠ star corner →
        1 - U z = (corner - star corner) / (z - star corner) ∧
        (corner - star corner) / (z - star corner) ≠ 0 ∧
        corner - star corner * U z = (corner - star corner) * z / (z - star corner) ∧
        cornerCayley (U z) = z) := by
    have hg := Complex.fractionalLinear_reverse_local corner (star corner)
      corner_data.1 rootRadius chart_properties.1
    simpa only [corner_data.2.1, U, h, cornerCayley] using hg.2

  have source_continuity :
      ContinuousAt U corner ∧ U corner = 0 ∧
      ContinuousAt W corner ∧ W corner = 0 := by
    have hc : ContinuousAt U corner :=
      (continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr corner_data.1)
    have hz : U corner = 0 := by simp [U]
    exact ⟨hc, hz, (hc.pow 4).neg, by simp [W, hz]⟩

  -- A2 material public small-ball sector equivalence, not private chart proofs.
  have actual_wedge (z : ℂ) (hz : z ∈ D) (hb : ‖z - corner‖ < h) :
      (U z).im < 0 ∧ 0 < (U z).re + (U z).im := by
    obtain ⟨_, _, hn, hl, hr, hp, _⟩ := source_geometry.2.1 z hb
    have hsmall : ‖U z‖ < rootRadius := lt_of_le_of_lt hn (hl.trans hr)
    have hinv := (source_geometry.2.2 z hp).2.2.2
    exact (chart_properties.2.2.2.1 (U z) hsmall).mp (by rw [hinv]; exact hz)

  -- Material use preserves the ENTIRE green G3 output, not just a root equation.
  have full_g3 (z : ℂ) (hz : z ∈ D) (hb : ‖z - corner‖ < h) :=
    RiemannBoundary.rotatedPrincipalRootFour_reverse_of_wedge (U z)
      (actual_wedge z hz hb).1 (actual_wedge z hz hb).2

  have reconstruction (z : ℂ) (hz : z ∈ D) (hb : ‖z - corner‖ < h) :
      0 < (W z).im ∧ RiemannBoundary.rotatedPrincipalRootFour (W z) = U z ∧
      1 - RiemannBoundary.rotatedPrincipalRootFour (W z) ≠ 0 ∧ cornerChart (W z) = z := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _, _, hr⟩ :=
      RiemannBoundary.rotatedPrincipalRootFour_reverse_of_wedge (U z)
        (actual_wedge z hz hb).1 (actual_wedge z hz hb).2
    obtain ⟨_, _, _, _, _, hp, hne⟩ := source_geometry.2.1 z hb
    have hroot : RiemannBoundary.rotatedPrincipalRootFour (W z) = U z := hr
    refine ⟨hi, hroot, ?_, ?_⟩
    · rw [hroot]
      exact sub_ne_zero.mpr (Ne.symm hne)
    · simp only [cornerChart, hroot]
      exact (source_geometry.2.2 z hp).2.2.2

  -- A6 exact subtraction and explicit denominator safety on the entire target ball.
  have chart_difference (w : ℂ) (hw : ‖w‖ < chartRadius) :
      1 - RiemannBoundary.rotatedPrincipalRootFour w ≠ 0 ∧
      cornerChart w - corner =
        (corner - star corner) * RiemannBoundary.rotatedPrincipalRootFour w /
          (1 - RiemannBoundary.rotatedPrincipalRootFour w) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hhalf, _, _, hcomp, hball, hroot⟩ := localSector
    have hsmall := hroot w hw
    have hone : ‖RiemannBoundary.rotatedPrincipalRootFour w‖ < 1 :=
      hsmall.trans_le (hhalf.trans (by norm_num))
    have hd := (hcomp _ hone).2.2.2.2.2.2.2.1
    refine ⟨(hball _ hsmall).2.2.1, ?_⟩
    change cornerCayley _ - corner = _
    rw [hd, corner_data.2.2.1]
    congr 2
    push_cast
    ring

  -- A6 actual public full-ball norm formula and generic zero-safe estimate.
  have chart_full :
      ContinuousAt cornerChart 0 ∧ cornerChart 0 = corner ∧
      ∀ w : ℂ, ‖w‖ < chartRadius →
        1 / 2 < ‖1 - RiemannBoundary.rotatedPrincipalRootFour w‖ ∧
        ‖cornerChart w - corner‖ ≤ 2 * Real.sqrt 2 * ‖w‖ ^ (4 : ℝ)⁻¹ := by
    obtain ⟨hb, _, _, _, _, _, _, _, _, _, _, _, _, _, hall, hroot⟩ := localSector
    obtain ⟨hc, hz⟩ := root_quotient_continuity corner (star corner)
    refine ⟨hc, hz, ?_⟩
    intro w hw
    obtain ⟨_, hd, _, hnorm, _⟩ := hall _ (hroot w hw)
    refine ⟨hd, ?_⟩
    change ‖cornerCayley (RiemannBoundary.rotatedPrincipalRootFour w) - corner‖ ≤ _
    rw [hnorm]
    have he := ratio_bound (show 0 ≤ 2 * (Real.sqrt 2 / 2) by positivity)
      (norm_nonneg (RiemannBoundary.rotatedPrincipalRootFour w)) hd
    simpa only [RiemannBoundary.norm_rotatedPrincipalRootFour, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using he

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
      (hcont : ContinuousAt (fun z => -(U z ^ 4)) p) (hzero : -(U p ^ 4) = 0)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (heq : ∀ z ∈ S, ‖z - p‖ < hε → H (-(U z ^ 4)) = f z) :
      (∀ τ > 0, ∃ η > 0,
        (∀ w : ℂ, ‖w‖ < η → ‖w‖ < ε → ‖H w - H 0‖ < τ) ∧
        0 < min η ε / 2 ∧
        0 < min hε (s * (min η ε / 2) ^ (4 : ℝ)⁻¹ / 4) ∧
        ∀ z ∈ S, ‖z - p‖ < min hε (s * (min η ε / 2) ^ (4 : ℝ)⁻¹ / 4) →
          ‖-(U z ^ 4)‖ < (min η ε / 2) / 16 ∧
          (min η ε / 2) / 16 < min η ε / 2 ∧
          ‖-(U z ^ 4)‖ < η ∧ ‖-(U z ^ 4)‖ < ε ∧
          ‖H (-(U z ^ 4)) - H 0‖ < τ ∧ ‖f z - H 0‖ < τ) ∧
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
      obtain ⟨ht, hent⟩ := quartic_entry hs hsrc hB hUs
      refine ⟨η, hη, he, hB, ht, ?_⟩
      intro z hz hzt
      obtain ⟨_, _, hwB, hBB⟩ := hent z hzt
      have hw : ‖-(U z ^ 4)‖ < min η ε / 2 := hwB.trans hBB
      have hwη := lt_of_lt_of_le hw ((half_le_self (le_of_lt (lt_min hη hεpos))).trans
        (min_le_left η ε))
      have hwε := lt_of_lt_of_le hw ((half_le_self (le_of_lt (lt_min hη hεpos))).trans
        (min_le_right η ε))
      have hest := he (-(U z ^ 4)) hwη hwε
      exact ⟨hwB, hBB, hwη, hwε, hest,
        by rw [← heq z hz (lt_of_lt_of_le hzt (min_le_left _ _))]; exact hest⟩
    · have ht : Tendsto (fun z => -(U z ^ 4)) (𝓝 p) (𝓝 (0 : ℂ)) := by
        simpa only [hzero] using hcont.tendsto
      have hev : (fun z => H (-(U z ^ 4))) =ᶠ[𝓝[S] p] f := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hsrc)] with z hz hzp
        exact heq z hz (by simpa only [Metric.mem_ball, dist_eq_norm] using hzp)
      exact ((hH.tendsto.comp ht).mono_left nhdsWithin_le_nhds).congr' hev

  -- A4 the exact h_epsilon and target epsilon/16 estimate.
  have agreement (f H : ℂ → ℂ) {ε : ℝ} (hε : 0 < ε)
      (hu : Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im})) :
      0 < min h (Real.sqrt 2 * ε ^ (4 : ℝ)⁻¹ / 4) ∧
      ∀ z ∈ D, ‖z - corner‖ < min h (Real.sqrt 2 * ε ^ (4 : ℝ)⁻¹ / 4) →
        ‖U z‖ < ε ^ (4 : ℝ)⁻¹ / 2 ∧ ‖W z‖ < ε / 16 ∧ ε / 16 < ε ∧
        0 < (W z).im ∧ cornerChart (W z) = z ∧ H (W z) = f z := by
    have hU := fun z hz => (source_geometry.2.1 z hz).2.2.1
    obtain ⟨hh, hent⟩ := quartic_entry (Real.sqrt_pos.mpr (by norm_num)) source_geometry.1 hε hU
    refine ⟨hh, ?_⟩
    intro z hz hb
    obtain ⟨hn, _, hw, hwe⟩ := hent z hb
    obtain ⟨hi, _, _, heq⟩ := reconstruction z hz (lt_of_lt_of_le hb (min_le_left _ _))
    have hball : W z ∈ Metric.ball (0 : ℂ) ε := by
      simpa only [Metric.mem_ball, dist_zero_right, W] using hw.trans hwe
    exact ⟨hn, hw, hwe, hi, heq,
      by simpa only [Function.comp_apply, heq] using hu ⟨hball, hi⟩⟩

  -- A5 material conditional application retains every eta/B/h_tau field.
  have full_forward (f H : ℂ → ℂ) {ε : ℝ} (hε : 0 < ε)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hu : Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im})) :=
    forward_local (Real.sqrt_pos.mpr (by norm_num)) hε (agreement f H hε hu).1
      (min_le_left _ _) (fun z hz => (source_geometry.2.1 z hz).2.2.1)
      source_continuity.2.2.1 source_continuity.2.2.2 ha
      (fun z hz hb => (agreement f H hε hu).2 z hz hb |>.2.2.2.2.2)

  -- A7 is independent of forward branch and uses exactly the SAME H.
  have inverse_local (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (f H : ℂ → ℂ)
      (he : ∀ z : D, f z = (e z : ℂ)) {ε : ℝ} (hε : 0 < ε)
      (hd : HasStrictDerivAt H (deriv H 0) 0) (hdn : deriv H 0 ≠ 0)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ cornerChart w ∈ D ∧ H w = f (cornerChart w)) :
      Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] (H 0)) (𝓝 corner) := by
    have ht := RiemannBoundary.tendsto_discHomeomorphInverse_of_boundary_chart
      e he chart_full.1 hd hdn (source_eventual hε hs)
    simpa only [chart_full.2.1] using ht

  have paired_from_germ (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (f H : ℂ → ℂ)
      (he : ∀ z : D, f z = (e z : ℂ)) {ε : ℝ} (hε : 0 < ε)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hu : Set.EqOn H (f ∘ cornerChart) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1)
      (hd : HasStrictDerivAt H (deriv H 0) 0) (hdn : deriv H 0 ≠ 0)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ cornerChart w ∈ D ∧ H w = f (cornerChart w)) :
      ‖H 0‖ = 1 ∧ Tendsto f (𝓝[D] corner) (𝓝 (H 0)) ∧
      Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] (H 0)) (𝓝 corner) := by
    have hfw := forward_local (Real.sqrt_pos.mpr (by norm_num)) hε (agreement f H hε hu).1
      (min_le_left _ _) (fun z hz => (source_geometry.2.1 z hz).2.2.1)
      source_continuity.2.2.1 source_continuity.2.2.2 ha
      (fun z hz hb => (agreement f H hε hu).2 z hz hb |>.2.2.2.2.2)
    exact ⟨unit_zero H hε hr, hfw.2, inverse_local e f H he hε hd hdn hs⟩
  -- A8b (P158–166): choose a germ only after proving the any-germ pair.
  obtain ⟨ε, hε, _, H, _, ha, hu, _, hr, hd, hdn, _, _, _, hs⟩ :=
    W4W1.NativeCornerFour.exists_reflected_germ e f he hf
  exact ⟨H 0, paired_from_germ e f H he hε ha hu hr hd hdn hs⟩

end W4W1.NativeCornerFour
