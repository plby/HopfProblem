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
namespace W4W1.NativeStraightSides
local notation "a" => W4W1.NativeCornerThree.stripLeft
local notation "g" => (W4W1.NativeCornerThree.width / 2)
local notation "D" => W4W1.NativeCornerThree.domain

/-- The triangle gap and the point's imaginary/circle margins are positive.
Their half-minimum retains half of every margin (P13–24,77–79; C0,R1). -/
private theorem point_margins (p : ℂ) (hi : 0 < p.im) (hc : 1 < ‖p + 1‖) :
  let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
  0 < W4W1.NativeCornerThree.width ∧ -1 / 2 - a = g ∧ 0 < g ∧
  0 < p.im ∧ 0 < ‖p + 1‖ - 1 ∧
  (0 < ρ ∧ ρ ≤ g / 2 ∧ ρ ≤ p.im / 2 ∧ ρ ≤ (‖p + 1‖ - 1) / 2) := by
  have hv : 0 < W4W1.NativeCornerThree.width := by
    unfold W4W1.NativeCornerThree.width
    positivity
  have hgap : -1 / 2 - a = g := by
    unfold W4W1.NativeCornerThree.stripLeft
    ring
  have hg : 0 < g := div_pos hv (by norm_num)
  have hm : 0 < ‖p + 1‖ - 1 := sub_pos.mpr hc
  dsimp only
  exact ⟨hv, hgap, hg, hi, hm,
    div_pos (lt_min (lt_min hg hi) hm) (by norm_num),
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num),
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num),
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)⟩

/-- The left affine chart preserves three strict triangle inequalities on the
whole ball: component bounds control height/opposite strip, and reverse triangle
controls the circle margin (P101–108; C1). -/
private theorem left_persistent_inequalities (p : ℂ)
    (hp : p.re = a) (hi : 0 < p.im) (hc : 1 < ‖p + 1‖)
    (w : ℂ) (hw : ‖w‖ < min (min g p.im) (‖p + 1‖ - 1) / 2) :
    p.im / 2 < (p - I * w).im ∧ 0 < p.im / 2 ∧
    (p - I * w).re < a + g / 2 ∧ a + g / 2 < -1 / 2 ∧
    (‖p + 1‖ + 1) / 2 < ‖(p - I * w) + 1‖ ∧ 1 < (‖p + 1‖ + 1) / 2 := by
  obtain ⟨_, hgap, hg, _, _, hρ, hρg, hρi, hρc⟩ := point_margins p hi hc
  have hx := abs_le.mp (Complex.abs_re_le_norm w)
  have hy := abs_le.mp (Complex.abs_im_le_norm w)
  have hre : (p - I * w).re = a + w.im := by
    simp [Complex.mul_re, hp]
  have him : (p - I * w).im = p.im - w.re := by
    simp [Complex.mul_im]
  have hn : ‖(p - I * w) - p‖ = ‖w‖ := by
    have he : (p - I * w) - p = -(I * w) := by ring
    rw [he]
    simp
  have hrev : ‖p + 1‖ - ‖(p - I * w) - p‖ ≤ ‖(p - I * w) + 1‖ := by
    have he : p + 1 - (p - (p - I * w)) = (p - I * w) + 1 := by ring
    have hn' : ‖p - (p - I * w)‖ = ‖(p - I * w) - p‖ := norm_sub_rev _ _
    simpa only [he, hn'] using norm_sub_norm_le (p + 1) (p - (p - I * w))
  rw [hn] at hrev
  refine ⟨?_, by linarith, ?_, by linarith, by linarith, by linarith⟩
  · rw [him]
    linarith
  · rw [hre]
    linarith

/-- The right affine chart preserves three strict triangle inequalities on the
whole ball: component bounds control height/opposite strip, and reverse triangle
controls the circle margin (P115–122; C2). -/
private theorem right_persistent_inequalities (p : ℂ)
    (hp : p.re = -1 / 2) (hi : 0 < p.im) (hc : 1 < ‖p + 1‖)
    (w : ℂ) (hw : ‖w‖ < min (min g p.im) (‖p + 1‖ - 1) / 2) :
    p.im / 2 < (p + I * w).im ∧ 0 < p.im / 2 ∧
    (-1 / 2 : ℝ) - g / 2 < (p + I * w).re ∧ a < (-1 / 2 : ℝ) - g / 2 ∧
    (‖p + 1‖ + 1) / 2 < ‖(p + I * w) + 1‖ ∧ 1 < (‖p + 1‖ + 1) / 2 := by
  obtain ⟨_, hgap, hg, _, _, hρ, hρg, hρi, hρc⟩ := point_margins p hi hc
  have hx := abs_le.mp (Complex.abs_re_le_norm w)
  have hy := abs_le.mp (Complex.abs_im_le_norm w)
  have hre : (p + I * w).re = (-1 / 2 : ℝ) - w.im := by
    simp [Complex.mul_re, hp]; ring
  have him : (p + I * w).im = p.im + w.re := by
    simp [Complex.mul_im]
  have hn : ‖(p + I * w) - p‖ = ‖w‖ := by
    have he : (p + I * w) - p = I * w := by ring
    rw [he]
    simp
  have hrev : ‖p + 1‖ - ‖(p + I * w) - p‖ ≤ ‖(p + I * w) + 1‖ := by
    have he : p + 1 - (p - (p + I * w)) = (p + I * w) + 1 := by ring
    have hn' : ‖p - (p + I * w)‖ = ‖(p + I * w) - p‖ := norm_sub_rev _ _
    simpa only [he, hn'] using norm_sub_norm_le (p + 1) (p - (p + I * w))
  rw [hn] at hrev
  refine ⟨?_, by linarith, ?_, by linarith, by linarith, by linarith⟩
  · rw [him]
    linarith
  · rw [hre]
    linarith

/-- The remaining left strip condition is exactly positive input imaginary
part. This yields upper mapping and the real/lower exclusions
(P109–113; C3L). -/
private theorem left_membership (p : ℂ)
    (hp : p.re = a) (hi : 0 < p.im) (hc : 1 < ‖p + 1‖) :
  let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
  (∀ w : ℂ, ‖w‖ < ρ → ((p - I * w) ∈ D ↔ 0 < w.im)) ∧
  Set.MapsTo (fun w : ℂ => p - I * w) {w : ℂ | ‖w‖ < ρ ∧ 0 < w.im} D ∧
  (∀ t : ℝ, |t| < ρ → (p - I * (t : ℂ)).re = a ∧ p - I * (t : ℂ) ∉ D) ∧
  (∀ w : ℂ, ‖w‖ < ρ → w.im < 0 → (p - I * w).re < a ∧ p - I * w ∉ D) := by
  dsimp only
  have hmem : ∀ w : ℂ, ‖w‖ < min (min g p.im) (‖p + 1‖ - 1) / 2 →
      ((p - I * w) ∈ D ↔ 0 < w.im) := by
    intro w hw
    obtain ⟨hheight, hheight0, hstrip, hstrip0, hcircle, hcircle1⟩ :=
      left_persistent_inequalities p hp hi hc w hw
    have hre : (p - I * w).re = a + w.im := by
      simp [Complex.mul_re, hp]
    constructor
    · intro h
      have hh := h.1
      rw [hre] at hh
      linarith
    · intro h
      exact ⟨by rw [hre]; linarith,
        hstrip.trans hstrip0,
        hheight0.trans hheight, hcircle1.trans hcircle⟩
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro w hw
    exact (hmem w hw.1).mpr hw.2
  · intro t ht
    have hre : (p - I * (t : ℂ)).re = a := by simp [Complex.mul_re, hp]
    refine ⟨hre, ?_⟩
    intro h
    have hh := (hmem (t : ℂ) (by simpa using ht)).mp h
    simpa using hh
  · intro w hw hiw
    have hre : (p - I * w).re = a + w.im := by
      simp [Complex.mul_re, hp]
    refine ⟨by rw [hre]; linarith, ?_⟩
    intro h
    have hh := (hmem w hw).mp h
    linarith

/-- The remaining right strip condition is exactly positive input imaginary
part. This yields upper mapping and the real/lower exclusions
(P122–126; C3R). -/
private theorem right_membership (p : ℂ)
    (hp : p.re = -1 / 2) (hi : 0 < p.im) (hc : 1 < ‖p + 1‖) :
  let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
  (∀ w : ℂ, ‖w‖ < ρ → ((p + I * w) ∈ D ↔ 0 < w.im)) ∧
  Set.MapsTo (fun w : ℂ => p + I * w) {w : ℂ | ‖w‖ < ρ ∧ 0 < w.im} D ∧
  (∀ t : ℝ, |t| < ρ → (p + I * (t : ℂ)).re = (-1 / 2 : ℝ) ∧ p + I * (t : ℂ) ∉ D) ∧
  (∀ w : ℂ, ‖w‖ < ρ → w.im < 0 → (-1 / 2 : ℝ) < (p + I * w).re ∧ p + I * w ∉ D) := by
  dsimp only
  have hmem : ∀ w : ℂ, ‖w‖ < min (min g p.im) (‖p + 1‖ - 1) / 2 →
      ((p + I * w) ∈ D ↔ 0 < w.im) := by
    intro w hw
    obtain ⟨hheight, hheight0, hstrip, hstrip0, hcircle, hcircle1⟩ :=
      right_persistent_inequalities p hp hi hc w hw
    have hre : (p + I * w).re = (-1 / 2 : ℝ) - w.im := by
      simp [Complex.mul_re, hp]; ring
    constructor
    · intro h
      have hh := h.2.1
      rw [hre] at hh
      linarith
    · intro h
      exact ⟨hstrip0.trans hstrip,
        by rw [hre]; linarith,
        hheight0.trans hheight, hcircle1.trans hcircle⟩
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro w hw
    exact (hmem w hw.1).mpr hw.2
  · intro t ht
    have hre : (p + I * (t : ℂ)).re = (-1 / 2 : ℝ) := by simp [Complex.mul_re, hp]
    refine ⟨hre, ?_⟩
    intro h
    have hh := (hmem (t : ℂ) (by simpa using ht)).mp h
    simpa using hh
  · intro w hw hiw
    have hre : (p + I * w).re = (-1 / 2 : ℝ) - w.im := by
      simp [Complex.mul_re, hp]; ring
    refine ⟨by rw [hre]; linarith, ?_⟩
    intro h
    have hh := (hmem w hw).mp h
    linarith

/-- The left open side has an explicit point-dependent affine chart, with
whole-plane inverse/isometry/regularity and nonzero derivatives, quantitative
full-ball bounds and exact triangle membership. This local geometric receipt
does not assert a global analytic realization (P13–38,77–130; PL). -/
theorem left_chart_properties (p : ℂ) (hp : p.re = a)
    (hi : 0 < p.im) (hc : 1 < ‖p + 1‖) :
  let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
  (0 < ρ ∧ ρ ≤ g / 2 ∧ ρ ≤ p.im / 2 ∧ ρ ≤ (‖p + 1‖ - 1) / 2) ∧
  ((∀ w : ℂ, (p - I * w).re = a + w.im ∧ (p - I * w).im = p.im - w.re) ∧
  (∀ z : ℂ, (I * (z - p)).re = -(z.im - p.im) ∧ (I * (z - p)).im = z.re - a) ∧
  (p - I * 0 = p) ∧ (I * (p - p) = 0) ∧
  (∀ w : ℂ, I * ((p - I * w) - p) = w) ∧
  (∀ z : ℂ, p - I * (I * (z - p)) = z) ∧
  (∀ w : ℂ, ‖(p - I * w) - p‖ = ‖w‖) ∧ (∀ z : ℂ, ‖I * (z - p)‖ = ‖z - p‖) ∧
  AnalyticOnNhd ℂ (fun w : ℂ => p - I * w) Set.univ ∧
  AnalyticOnNhd ℂ (fun z : ℂ => I * (z - p)) Set.univ ∧
  Continuous (fun w : ℂ => p - I * w) ∧ Continuous (fun z : ℂ => I * (z - p)) ∧
  (∀ w : ℂ, HasDerivAt (fun w : ℂ => p - I * w) (-I) w ∧
    deriv (fun w : ℂ => p - I * w) w = -I ∧ deriv (fun w : ℂ => p - I * w) w ≠ 0) ∧
  (∀ z : ℂ, HasDerivAt (fun z : ℂ => I * (z - p)) (I) z ∧
    deriv (fun z : ℂ => I * (z - p)) z = I ∧ deriv (fun z : ℂ => I * (z - p)) z ≠ 0)) ∧
  (∀ w : ℂ, ‖w‖ < ρ → p.im / 2 < (p - I * w).im ∧ 0 < p.im / 2 ∧
    (p - I * w).re < a + g / 2 ∧ a + g / 2 < -1 / 2 ∧
    (‖p + 1‖ + 1) / 2 < ‖(p - I * w) + 1‖ ∧ 1 < (‖p + 1‖ + 1) / 2) ∧
  ((∀ w : ℂ, ‖w‖ < ρ → ((p - I * w) ∈ D ↔ 0 < w.im)) ∧
  Set.MapsTo (fun w : ℂ => p - I * w) {w : ℂ | ‖w‖ < ρ ∧ 0 < w.im} D ∧
  (∀ t : ℝ, |t| < ρ → (p - I * (t : ℂ)).re = a ∧ p - I * (t : ℂ) ∉ D) ∧
  (∀ w : ℂ, ‖w‖ < ρ → w.im < 0 → (p - I * w).re < a ∧ p - I * w ∉ D)) ∧
  (∀ z : ℂ, ‖z - p‖ < ρ → ‖I * (z - p)‖ < ρ ∧
    p - I * (I * (z - p)) = z ∧ (z ∈ D ↔ 0 < (I * (z - p)).im)) := by
  dsimp only
  have hmarg := (point_margins p hi hc).2.2.2.2.2
  have haff :
    (∀ w : ℂ, (p - I * w).re = p.re + w.im ∧ (p - I * w).im = p.im - w.re) ∧
    (∀ z : ℂ, (I * (z - p)).re = -(z.im - p.im) ∧ (I * (z - p)).im = z.re - p.re) ∧
    (p - I * 0 = p) ∧ (I * (p - p) = 0) ∧
    (∀ w : ℂ, I * ((p - I * w) - p) = w) ∧
    (∀ z : ℂ, p - I * (I * (z - p)) = z) ∧
    (∀ w : ℂ, ‖(p - I * w) - p‖ = ‖w‖) ∧ (∀ z : ℂ, ‖I * (z - p)‖ = ‖z - p‖) ∧
    AnalyticOnNhd ℂ (fun w : ℂ => p - I * w) Set.univ ∧
    AnalyticOnNhd ℂ (fun z : ℂ => I * (z - p)) Set.univ ∧
    Continuous (fun w : ℂ => p - I * w) ∧ Continuous (fun z : ℂ => I * (z - p)) ∧
    (∀ w : ℂ, HasDerivAt (fun w : ℂ => p - I * w) (-I) w ∧
      deriv (fun w : ℂ => p - I * w) w = -I ∧ deriv (fun w : ℂ => p - I * w) w ≠ 0) ∧
    (∀ z : ℂ, HasDerivAt (fun z : ℂ => I * (z - p)) (I) z ∧
      deriv (fun z : ℂ => I * (z - p)) z = I ∧ deriv (fun z : ℂ => I * (z - p)) z ≠ 0) := by
    refine ⟨?_, ?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w
      constructor <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    · intro z
      constructor <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    · intro w
      ring_nf
      simp
    · intro z
      ring_nf
      simp
    · intro w
      have he : (p - I * w) - p = -(I * w) := by ring
      rw [he]
      simp
    · intro z
      simp
    · intro w _
      exact analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    · intro z _
      exact analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    · exact continuous_const.sub (continuous_const.mul continuous_id)
    · exact continuous_const.mul (continuous_id.sub continuous_const)
    · intro w
      have hd : HasDerivAt (fun w : ℂ => p - I * w) (-I) w := by
        exact (hasDerivAt_const_mul I).const_sub p
      exact ⟨hd, hd.deriv, by rw [hd.deriv]; exact neg_ne_zero.mpr Complex.I_ne_zero⟩
    · intro z
      have hd : HasDerivAt (fun z : ℂ => I * (z - p)) (I) z := by
        simpa using ((hasDerivAt_id z).sub_const p).const_mul (I)
      exact ⟨hd, hd.deriv, by rw [hd.deriv]; exact Complex.I_ne_zero⟩
  have haff' :   (∀ w : ℂ, (p - I * w).re = a + w.im ∧ (p - I * w).im = p.im - w.re) ∧
  (∀ z : ℂ, (I * (z - p)).re = -(z.im - p.im) ∧ (I * (z - p)).im = z.re - a) ∧
  (p - I * 0 = p) ∧ (I * (p - p) = 0) ∧
  (∀ w : ℂ, I * ((p - I * w) - p) = w) ∧
  (∀ z : ℂ, p - I * (I * (z - p)) = z) ∧
  (∀ w : ℂ, ‖(p - I * w) - p‖ = ‖w‖) ∧ (∀ z : ℂ, ‖I * (z - p)‖ = ‖z - p‖) ∧
  AnalyticOnNhd ℂ (fun w : ℂ => p - I * w) Set.univ ∧
  AnalyticOnNhd ℂ (fun z : ℂ => I * (z - p)) Set.univ ∧
  Continuous (fun w : ℂ => p - I * w) ∧ Continuous (fun z : ℂ => I * (z - p)) ∧
  (∀ w : ℂ, HasDerivAt (fun w : ℂ => p - I * w) (-I) w ∧
    deriv (fun w : ℂ => p - I * w) w = -I ∧ deriv (fun w : ℂ => p - I * w) w ≠ 0) ∧
  (∀ z : ℂ, HasDerivAt (fun z : ℂ => I * (z - p)) (I) z ∧
    deriv (fun z : ℂ => I * (z - p)) z = I ∧ deriv (fun z : ℂ => I * (z - p)) z ≠ 0) := by simpa only [hp] using haff
  have hmem := left_membership p hp hi hc
  refine ⟨hmarg, haff', left_persistent_inequalities p hp hi hc, hmem, ?_⟩
  intro z hz
  have hn : ‖I * (z - p)‖ = ‖z - p‖ := haff.2.2.2.2.2.2.2.1 z
  have hinv : p - I * (I * (z - p)) = z := haff.2.2.2.2.2.1 z
  have hw : ‖I * (z - p)‖ < min (min g p.im) (‖p + 1‖ - 1) / 2 := hn.trans_lt hz
  exact ⟨hw, hinv, by simpa only [hinv] using hmem.1 (I * (z - p)) hw⟩

/-- The right open side has an explicit point-dependent affine chart, with
whole-plane inverse/isometry/regularity and nonzero derivatives, quantitative
full-ball bounds and exact triangle membership. This local geometric receipt
does not assert a global analytic realization (P13–38,77–130; PR). -/
theorem right_chart_properties (p : ℂ) (hp : p.re = -1 / 2)
    (hi : 0 < p.im) (hc : 1 < ‖p + 1‖) :
  let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
  (0 < ρ ∧ ρ ≤ g / 2 ∧ ρ ≤ p.im / 2 ∧ ρ ≤ (‖p + 1‖ - 1) / 2) ∧
  ((∀ w : ℂ, (p + I * w).re = (-1 / 2 : ℝ) - w.im ∧ (p + I * w).im = p.im + w.re) ∧
  (∀ z : ℂ, (-I * (z - p)).re = z.im - p.im ∧ (-I * (z - p)).im = (-1 / 2 : ℝ) - z.re) ∧
  (p + I * 0 = p) ∧ (-I * (p - p) = 0) ∧
  (∀ w : ℂ, -I * ((p + I * w) - p) = w) ∧
  (∀ z : ℂ, p + I * (-I * (z - p)) = z) ∧
  (∀ w : ℂ, ‖(p + I * w) - p‖ = ‖w‖) ∧ (∀ z : ℂ, ‖-I * (z - p)‖ = ‖z - p‖) ∧
  AnalyticOnNhd ℂ (fun w : ℂ => p + I * w) Set.univ ∧
  AnalyticOnNhd ℂ (fun z : ℂ => -I * (z - p)) Set.univ ∧
  Continuous (fun w : ℂ => p + I * w) ∧ Continuous (fun z : ℂ => -I * (z - p)) ∧
  (∀ w : ℂ, HasDerivAt (fun w : ℂ => p + I * w) (I) w ∧
    deriv (fun w : ℂ => p + I * w) w = I ∧ deriv (fun w : ℂ => p + I * w) w ≠ 0) ∧
  (∀ z : ℂ, HasDerivAt (fun z : ℂ => -I * (z - p)) (-I) z ∧
    deriv (fun z : ℂ => -I * (z - p)) z = -I ∧ deriv (fun z : ℂ => -I * (z - p)) z ≠ 0)) ∧
  (∀ w : ℂ, ‖w‖ < ρ → p.im / 2 < (p + I * w).im ∧ 0 < p.im / 2 ∧
    (-1 / 2 : ℝ) - g / 2 < (p + I * w).re ∧ a < (-1 / 2 : ℝ) - g / 2 ∧
    (‖p + 1‖ + 1) / 2 < ‖(p + I * w) + 1‖ ∧ 1 < (‖p + 1‖ + 1) / 2) ∧
  ((∀ w : ℂ, ‖w‖ < ρ → ((p + I * w) ∈ D ↔ 0 < w.im)) ∧
  Set.MapsTo (fun w : ℂ => p + I * w) {w : ℂ | ‖w‖ < ρ ∧ 0 < w.im} D ∧
  (∀ t : ℝ, |t| < ρ → (p + I * (t : ℂ)).re = (-1 / 2 : ℝ) ∧ p + I * (t : ℂ) ∉ D) ∧
  (∀ w : ℂ, ‖w‖ < ρ → w.im < 0 → (-1 / 2 : ℝ) < (p + I * w).re ∧ p + I * w ∉ D)) ∧
  (∀ z : ℂ, ‖z - p‖ < ρ → ‖-I * (z - p)‖ < ρ ∧
    p + I * (-I * (z - p)) = z ∧ (z ∈ D ↔ 0 < (-I * (z - p)).im)) := by
  dsimp only
  have hmarg := (point_margins p hi hc).2.2.2.2.2
  have haff :
    (∀ w : ℂ, (p + I * w).re = p.re - w.im ∧ (p + I * w).im = p.im + w.re) ∧
    (∀ z : ℂ, (-I * (z - p)).re = z.im - p.im ∧ (-I * (z - p)).im = p.re - z.re) ∧
    (p + I * 0 = p) ∧ (-I * (p - p) = 0) ∧
    (∀ w : ℂ, -I * ((p + I * w) - p) = w) ∧
    (∀ z : ℂ, p + I * (-I * (z - p)) = z) ∧
    (∀ w : ℂ, ‖(p + I * w) - p‖ = ‖w‖) ∧ (∀ z : ℂ, ‖-I * (z - p)‖ = ‖z - p‖) ∧
    AnalyticOnNhd ℂ (fun w : ℂ => p + I * w) Set.univ ∧
    AnalyticOnNhd ℂ (fun z : ℂ => -I * (z - p)) Set.univ ∧
    Continuous (fun w : ℂ => p + I * w) ∧ Continuous (fun z : ℂ => -I * (z - p)) ∧
    (∀ w : ℂ, HasDerivAt (fun w : ℂ => p + I * w) (I) w ∧
      deriv (fun w : ℂ => p + I * w) w = I ∧ deriv (fun w : ℂ => p + I * w) w ≠ 0) ∧
    (∀ z : ℂ, HasDerivAt (fun z : ℂ => -I * (z - p)) (-I) z ∧
      deriv (fun z : ℂ => -I * (z - p)) z = -I ∧ deriv (fun z : ℂ => -I * (z - p)) z ≠ 0) := by
    refine ⟨?_, ?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w
      constructor <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    · intro z
      constructor <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    · intro w
      ring_nf
      simp
    · intro z
      ring_nf
      simp
    · intro w
      have he : (p + I * w) - p = I * w := by ring
      rw [he]
      simp
    · intro z
      simp
    · intro w _
      exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    · intro z _
      exact analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    · exact continuous_const.add (continuous_const.mul continuous_id)
    · exact continuous_const.mul (continuous_id.sub continuous_const)
    · intro w
      have hd : HasDerivAt (fun w : ℂ => p + I * w) (I) w := by
        exact (hasDerivAt_const_mul I).const_add p
      exact ⟨hd, hd.deriv, by rw [hd.deriv]; exact Complex.I_ne_zero⟩
    · intro z
      have hd : HasDerivAt (fun z : ℂ => -I * (z - p)) (-I) z := by
        simpa using ((hasDerivAt_id z).sub_const p).const_mul (-I)
      exact ⟨hd, hd.deriv, by rw [hd.deriv]; exact neg_ne_zero.mpr Complex.I_ne_zero⟩
  have haff' :   (∀ w : ℂ, (p + I * w).re = (-1 / 2 : ℝ) - w.im ∧ (p + I * w).im = p.im + w.re) ∧
  (∀ z : ℂ, (-I * (z - p)).re = z.im - p.im ∧ (-I * (z - p)).im = (-1 / 2 : ℝ) - z.re) ∧
  (p + I * 0 = p) ∧ (-I * (p - p) = 0) ∧
  (∀ w : ℂ, -I * ((p + I * w) - p) = w) ∧
  (∀ z : ℂ, p + I * (-I * (z - p)) = z) ∧
  (∀ w : ℂ, ‖(p + I * w) - p‖ = ‖w‖) ∧ (∀ z : ℂ, ‖-I * (z - p)‖ = ‖z - p‖) ∧
  AnalyticOnNhd ℂ (fun w : ℂ => p + I * w) Set.univ ∧
  AnalyticOnNhd ℂ (fun z : ℂ => -I * (z - p)) Set.univ ∧
  Continuous (fun w : ℂ => p + I * w) ∧ Continuous (fun z : ℂ => -I * (z - p)) ∧
  (∀ w : ℂ, HasDerivAt (fun w : ℂ => p + I * w) (I) w ∧
    deriv (fun w : ℂ => p + I * w) w = I ∧ deriv (fun w : ℂ => p + I * w) w ≠ 0) ∧
  (∀ z : ℂ, HasDerivAt (fun z : ℂ => -I * (z - p)) (-I) z ∧
    deriv (fun z : ℂ => -I * (z - p)) z = -I ∧ deriv (fun z : ℂ => -I * (z - p)) z ≠ 0) := by simpa only [hp] using haff
  have hmem := right_membership p hp hi hc
  refine ⟨hmarg, haff', right_persistent_inequalities p hp hi hc, hmem, ?_⟩
  intro z hz
  have hn : ‖-I * (z - p)‖ = ‖z - p‖ := haff.2.2.2.2.2.2.2.1 z
  have hinv : p + I * (-I * (z - p)) = z := haff.2.2.2.2.2.1 z
  have hw : ‖-I * (z - p)‖ < min (min g p.im) (‖p + 1‖ - 1) / 2 := hn.trans_lt hz
  exact ⟨hw, hinv, by simpa only [hinv] using hmem.1 (-I * (z - p)) hw⟩

open scoped ComplexConjugate Topology

/-- At an open left-side point the positive-radius affine chart is entire
and continuous, maps its upper half into the triangle, and excludes the real
diameter. Substituting these facts and the arbitrary supplied disc representative
in the general half-chart reflection theorem gives the unshrunk germ
(P132–148; C5L). -/
private theorem left_reflection_application (p : ℂ) (hp : p.re = a) (hi : 0 < p.im) (hc : 1 < ‖p + 1‖)
    (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : D, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f D) :
    ∃ η > 0, ∃ H : ℂ → ℂ,
    AnalyticOnNhd ℂ H (Metric.ball 0 η) ∧
    Set.EqOn H (fun w => f (p - I * w)) (Metric.ball 0 η ∩ {w : ℂ | 0 < w.im}) ∧
    Set.EqOn H (fun w => (conj (f (p - I * conj w)))⁻¹)
      (Metric.ball 0 η ∩ {w : ℂ | w.im < 0}) ∧
    (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 η → ‖H (t : ℂ)‖ = 1) ∧
    HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 ↔ 0 < w.im := by
  let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
  obtain ⟨hρ, haff, _, hmem, _⟩ := W4W1.NativeStraightSides.left_chart_properties p hp hi hc
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => p - I * w) Set.univ :=
    haff.2.2.2.2.2.2.2.2.1
  have hcont : Continuous (fun w : ℂ => p - I * w) :=
    haff.2.2.2.2.2.2.2.2.2.2.1
  have hup : Metric.ball (0 : ℂ) ρ ∩ {w : ℂ | 0 < w.im} =
      {w : ℂ | ‖w‖ < ρ ∧ 0 < w.im} := by
    ext w
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
  have hpa : DifferentiableOn ℂ (fun w : ℂ => p - I * w)
      (Metric.ball 0 ρ ∩ {w : ℂ | 0 < w.im}) :=
    ha.differentiableOn.mono (Set.subset_univ _)
  exact RiemannBoundary.exists_conformal_extension_discHomeomorph_in_half_chart
    e he Metric.isOpen_ball hf hpa hcont.continuousOn (hup ▸ hmem.2.1)
    (fun t ht => (hmem.2.2.1 t (by simpa only [Metric.mem_ball, dist_zero_right,
      Complex.norm_real, Real.norm_eq_abs] using ht)).2)
    (x := 0) (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hρ.1)

/-- At an open right-side point the positive-radius affine chart is entire
and continuous, maps its upper half into the triangle, and excludes the real
diameter. Substituting these facts and the arbitrary supplied disc representative
in the general half-chart reflection theorem gives the unshrunk germ
(P132–148; C5R). -/
private theorem right_reflection_application (p : ℂ) (hp : p.re = -1 / 2) (hi : 0 < p.im) (hc : 1 < ‖p + 1‖)
    (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : D, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f D) :
    ∃ η > 0, ∃ H : ℂ → ℂ,
    AnalyticOnNhd ℂ H (Metric.ball 0 η) ∧
    Set.EqOn H (fun w => f (p + I * w)) (Metric.ball 0 η ∩ {w : ℂ | 0 < w.im}) ∧
    Set.EqOn H (fun w => (conj (f (p + I * conj w)))⁻¹)
      (Metric.ball 0 η ∩ {w : ℂ | w.im < 0}) ∧
    (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 η → ‖H (t : ℂ)‖ = 1) ∧
    HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 ↔ 0 < w.im := by
  let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
  obtain ⟨hρ, haff, _, hmem, _⟩ := W4W1.NativeStraightSides.right_chart_properties p hp hi hc
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => p + I * w) Set.univ :=
    haff.2.2.2.2.2.2.2.2.1
  have hcont : Continuous (fun w : ℂ => p + I * w) :=
    haff.2.2.2.2.2.2.2.2.2.2.1
  have hup : Metric.ball (0 : ℂ) ρ ∩ {w : ℂ | 0 < w.im} =
      {w : ℂ | ‖w‖ < ρ ∧ 0 < w.im} := by
    ext w
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
  have hpa : DifferentiableOn ℂ (fun w : ℂ => p + I * w)
      (Metric.ball 0 ρ ∩ {w : ℂ | 0 < w.im}) :=
    ha.differentiableOn.mono (Set.subset_univ _)
  exact RiemannBoundary.exists_conformal_extension_discHomeomorph_in_half_chart
    e he Metric.isOpen_ball hf hpa hcont.continuousOn (hup ▸ hmem.2.1)
    (fun t ht => (hmem.2.2.1 t (by simpa only [Metric.mem_ball, dist_zero_right,
      Complex.norm_real, Real.norm_eq_abs] using ht)).2)
    (x := 0) (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hρ.1)

/-- For any admissible disc homeomorphism and holomorphic representative,
reflection at this open left-side point gives a germ on one common radius.
Choose a side-equivalence ball of radius q at most eta. Unit modulus at zero
and continuity of H-H(0) give a radius k0 with difference norm below one half;
on k=min(k0,eta)/2, reverse triangle gives norm H greater than one half.
Set epsilon=min(min(min(rho,eta),q),k)/2. Restrict every chart and germ field
to this ball. Conjugation sends lower points to upper points in the same ball,
so upper agreement and nonvanishing make both reflected denominators nonzero.
Finally the side equivalence, upper mapping and agreement give the full source
triple. The point and representative remain arbitrary; this is a local receipt,
not a global analytic realization (P40–60,132–183; R2–R6,C6L). -/
theorem exists_left_reflected_germ (p : ℂ) (hp : p.re = a) (hi : 0 < p.im) (hc : 1 < ‖p + 1‖)
    (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : D, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f D) :
  let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
  ∃ ε > 0, ε ≤ ρ ∧ ∃ H : ℂ → ℂ,
  ((0 < ρ ∧ ρ ≤ g / 2 ∧ ρ ≤ p.im / 2 ∧ ρ ≤ (‖p + 1‖ - 1) / 2) ∧
  ((∀ w : ℂ, (p - I * w).re = a + w.im ∧ (p - I * w).im = p.im - w.re) ∧
  (∀ z : ℂ, (I * (z - p)).re = -(z.im - p.im) ∧ (I * (z - p)).im = z.re - a) ∧
  (p - I * 0 = p) ∧ (I * (p - p) = 0) ∧
  (∀ w : ℂ, I * ((p - I * w) - p) = w) ∧
  (∀ z : ℂ, p - I * (I * (z - p)) = z) ∧
  (∀ w : ℂ, ‖(p - I * w) - p‖ = ‖w‖) ∧ (∀ z : ℂ, ‖I * (z - p)‖ = ‖z - p‖) ∧
  AnalyticOnNhd ℂ (fun w : ℂ => p - I * w) Set.univ ∧
  AnalyticOnNhd ℂ (fun z : ℂ => I * (z - p)) Set.univ ∧
  Continuous (fun w : ℂ => p - I * w) ∧ Continuous (fun z : ℂ => I * (z - p)) ∧
  (∀ w : ℂ, HasDerivAt (fun w : ℂ => p - I * w) (-I) w ∧
    deriv (fun w : ℂ => p - I * w) w = -I ∧ deriv (fun w : ℂ => p - I * w) w ≠ 0) ∧
  (∀ z : ℂ, HasDerivAt (fun z : ℂ => I * (z - p)) (I) z ∧
    deriv (fun z : ℂ => I * (z - p)) z = I ∧ deriv (fun z : ℂ => I * (z - p)) z ≠ 0)) ∧
  (∀ w : ℂ, ‖w‖ < ε → p.im / 2 < (p - I * w).im ∧ 0 < p.im / 2 ∧
    (p - I * w).re < a + g / 2 ∧ a + g / 2 < -1 / 2 ∧
    (‖p + 1‖ + 1) / 2 < ‖(p - I * w) + 1‖ ∧ 1 < (‖p + 1‖ + 1) / 2) ∧
  ((∀ w : ℂ, ‖w‖ < ε → ((p - I * w) ∈ D ↔ 0 < w.im)) ∧
  Set.MapsTo (fun w : ℂ => p - I * w) {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} D ∧
  (∀ t : ℝ, |t| < ε → (p - I * (t : ℂ)).re = a ∧ p - I * (t : ℂ) ∉ D) ∧
  (∀ w : ℂ, ‖w‖ < ε → w.im < 0 → (p - I * w).re < a ∧ p - I * w ∉ D)) ∧
  (∀ z : ℂ, ‖z - p‖ < ε → ‖I * (z - p)‖ < ε ∧
    p - I * (I * (z - p)) = z ∧ (z ∈ D ↔ 0 < (I * (z - p)).im))) ∧
  (AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
    Set.EqOn H (fun w => f (p - I * w)) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) ∧
    Set.EqOn H (fun w => (conj (f (p - I * conj w)))⁻¹)
      (Metric.ball 0 ε ∩ {w : ℂ | w.im < 0}) ∧
    (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) ∧
    HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, H w ≠ 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, w.im < 0 →
      f (p - I * conj w) ≠ 0 ∧ conj (f (p - I * conj w)) ≠ 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
      0 < w.im ∧ p - I * w ∈ D ∧ H w = f (p - I * w))) := by
  -- Open balls give the side neighborhood; shrink it to at most eta.
  have side_radius (H : ℂ → ℂ) (η : ℝ) (hη : 0 < η)
      (hs : ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 ↔ 0 < w.im) :
      ∃ q > 0, q ≤ η ∧ ∀ w ∈ Metric.ball (0 : ℂ) q, ‖H w‖ < 1 ↔ 0 < w.im := by
    obtain ⟨q₀, hq₀, hside⟩ := Metric.eventually_nhds_iff_ball.mp hs
    exact ⟨min q₀ η, lt_min hq₀ hη, min_le_right _ _,
      fun w hw => hside w (Metric.ball_subset_ball (min_le_left _ _) hw)⟩

  -- Continuity of the difference and reverse triangle give whole-ball nonvanishing.
  have nonzero_radius (H : ℂ → ℂ) (η : ℝ) (hη : 0 < η)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 η))
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 η → ‖H (t : ℂ)‖ = 1) :
      ‖H 0‖ = 1 ∧ ∃ k₀ > 0,
        (∀ w ∈ Metric.ball (0 : ℂ) k₀, w ∈ Metric.ball (0 : ℂ) η →
          ‖H w - H 0‖ < (1 / 2 : ℝ)) ∧
        (let k := min k₀ η / 2
         0 < k ∧ k ≤ k₀ ∧ k ≤ η ∧
         ∀ w ∈ Metric.ball (0 : ℂ) k, (1 / 2 : ℝ) < ‖H w‖) := by
    have h0 : ‖H 0‖ = 1 := by
      simpa only [Complex.ofReal_zero] using
        hr 0 (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hη)
    have hc : ContinuousAt H 0 := (ha 0 (Metric.mem_ball_self hη)).continuousAt
    have hdiff : ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w - H 0‖ < (1 / 2 : ℝ) :=
      ((hc.sub continuousAt_const).norm).eventually
        (Iio_mem_nhds (by simp))
    obtain ⟨k₀, hk₀, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hdiff
    refine ⟨h0, k₀, hk₀, fun w hw _ => hbound w hw, ?_⟩
    dsimp only
    have hp : 0 < min k₀ η := lt_min hk₀ hη
    have hh : min k₀ η / 2 ≤ min k₀ η := by linarith
    have hk0 : min k₀ η / 2 ≤ k₀ := hh.trans (min_le_left _ _)
    have hkη : min k₀ η / 2 ≤ η := hh.trans (min_le_right _ _)
    refine ⟨by positivity, hk0, hkη, ?_⟩
    intro w hw
    have hb := hbound w (Metric.ball_subset_ball hk0 hw)
    have hrev := norm_sub_norm_le (H 0) (H 0 - H w)
    have he : H 0 - (H 0 - H w) = H w := by ring
    have hn : ‖H 0 - H w‖ = ‖H w - H 0‖ := norm_sub_rev _ _
    rw [he, hn, h0] at hrev
    linarith
  -- The half-minimum is positive and lies below each of the four radii.
  have shared_radius (ρ η q k : ℝ)
      (hρ : 0 < ρ) (hη : 0 < η) (hq : 0 < q) (hk : 0 < k) :
      let ε := min (min (min ρ η) q) k / 2
      0 < ε ∧ ε ≤ ρ ∧ ε ≤ η ∧ ε ≤ q ∧ ε ≤ k := by
    dsimp only
    have hp : 0 < min (min (min ρ η) q) k := lt_min (lt_min (lt_min hρ hη) hq) hk
    have hh : min (min (min ρ η) q) k / 2 ≤ min (min (min ρ η) q) k := by linarith
    exact ⟨by positivity,
      hh.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      hh.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      hh.trans ((min_le_left _ _).trans (min_le_right _ _)), hh.trans (min_le_right _ _)⟩
  -- Restrict the public chart tuple; use its isometry for the inverse radius.
  have left_restricted_chart (p : ℂ) (hp : p.re = a) (hi : 0 < p.im) (hc : 1 < ‖p + 1‖)
      (ε : ℝ) (hε : ε ≤ min (min g p.im) (‖p + 1‖ - 1) / 2) :
    let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
    (0 < ρ ∧ ρ ≤ g / 2 ∧ ρ ≤ p.im / 2 ∧ ρ ≤ (‖p + 1‖ - 1) / 2) ∧
    ((∀ w : ℂ, (p - I * w).re = a + w.im ∧ (p - I * w).im = p.im - w.re) ∧
    (∀ z : ℂ, (I * (z - p)).re = -(z.im - p.im) ∧ (I * (z - p)).im = z.re - a) ∧
    (p - I * 0 = p) ∧ (I * (p - p) = 0) ∧
    (∀ w : ℂ, I * ((p - I * w) - p) = w) ∧
    (∀ z : ℂ, p - I * (I * (z - p)) = z) ∧
    (∀ w : ℂ, ‖(p - I * w) - p‖ = ‖w‖) ∧ (∀ z : ℂ, ‖I * (z - p)‖ = ‖z - p‖) ∧
    AnalyticOnNhd ℂ (fun w : ℂ => p - I * w) Set.univ ∧
    AnalyticOnNhd ℂ (fun z : ℂ => I * (z - p)) Set.univ ∧
    Continuous (fun w : ℂ => p - I * w) ∧ Continuous (fun z : ℂ => I * (z - p)) ∧
    (∀ w : ℂ, HasDerivAt (fun w : ℂ => p - I * w) (-I) w ∧
      deriv (fun w : ℂ => p - I * w) w = -I ∧ deriv (fun w : ℂ => p - I * w) w ≠ 0) ∧
    (∀ z : ℂ, HasDerivAt (fun z : ℂ => I * (z - p)) (I) z ∧
      deriv (fun z : ℂ => I * (z - p)) z = I ∧ deriv (fun z : ℂ => I * (z - p)) z ≠ 0)) ∧
    (∀ w : ℂ, ‖w‖ < ε → p.im / 2 < (p - I * w).im ∧ 0 < p.im / 2 ∧
      (p - I * w).re < a + g / 2 ∧ a + g / 2 < -1 / 2 ∧
      (‖p + 1‖ + 1) / 2 < ‖(p - I * w) + 1‖ ∧ 1 < (‖p + 1‖ + 1) / 2) ∧
    ((∀ w : ℂ, ‖w‖ < ε → ((p - I * w) ∈ D ↔ 0 < w.im)) ∧
    Set.MapsTo (fun w : ℂ => p - I * w) {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} D ∧
    (∀ t : ℝ, |t| < ε → (p - I * (t : ℂ)).re = a ∧ p - I * (t : ℂ) ∉ D) ∧
    (∀ w : ℂ, ‖w‖ < ε → w.im < 0 → (p - I * w).re < a ∧ p - I * w ∉ D)) ∧
    (∀ z : ℂ, ‖z - p‖ < ε → ‖I * (z - p)‖ < ε ∧
      p - I * (I * (z - p)) = z ∧ (z ∈ D ↔ 0 < (I * (z - p)).im)) := by
    obtain ⟨hmarg, haff, hall, hmem, hinv⟩ := W4W1.NativeStraightSides.left_chart_properties p hp hi hc
    refine ⟨hmarg, haff, (fun w hw => hall w (hw.trans_le hε)), ?_, ?_⟩
    · exact ⟨(fun w hw => hmem.1 w (hw.trans_le hε)),
        (fun w hw => hmem.2.1 ⟨hw.1.trans_le hε, hw.2⟩),
        (fun t ht => hmem.2.2.1 t (ht.trans_le hε)),
        (fun w hw hiw => hmem.2.2.2 w (hw.trans_le hε) hiw)⟩
    · intro z hz
      have hh := hinv z (hz.trans_le hε)
      have hn : ‖I * (z - p)‖ = ‖z - p‖ := haff.2.2.2.2.2.2.2.1 z
      exact ⟨hn.trans_lt hz, hh.2⟩
  -- Restrict all analytic and half-ball data to the same ball.
  have germ_restriction {H f ψ : ℂ → ℂ} {ε η q k : ℝ}
      (hη : ε ≤ η) (hq : ε ≤ q) (hk : ε ≤ k)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 η))
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 η ∩ {w : ℂ | 0 < w.im}))
      (hl : Set.EqOn H (fun w => (conj (f (ψ (conj w))))⁻¹)
        (Metric.ball 0 η ∩ {w : ℂ | w.im < 0}))
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 η → ‖H (t : ℂ)‖ = 1)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) q, ‖H w‖ < 1 ↔ 0 < w.im)
      (hn : ∀ w ∈ Metric.ball (0 : ℂ) k, (1 / 2 : ℝ) < ‖H w‖) :
      AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
      Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) ∧
      Set.EqOn H (fun w => (conj (f (ψ (conj w))))⁻¹)
        (Metric.ball 0 ε ∩ {w : ℂ | w.im < 0}) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, (1 / 2 : ℝ) < ‖H w‖ ∧ H w ≠ 0) := by
    refine ⟨ha.mono (Metric.ball_subset_ball hη),
      hu.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hη)),
      hl.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hη)),
      fun t ht => hr t (Metric.ball_subset_ball hη ht),
      fun w hw => hs w (Metric.ball_subset_ball hq hw), ?_⟩
    intro w hw
    have hb := hn w (Metric.ball_subset_ball hk hw)
    exact ⟨hb, norm_pos_iff.mp (lt_trans (by norm_num) hb)⟩

  -- A lower point conjugates to an upper source point; transfer nonvanishing.
  have lower_denominators {H f ψ : ℂ → ℂ} {ε : ℝ} {S : Set ℂ}
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hn : ∀ w ∈ Metric.ball (0 : ℂ) ε, H w ≠ 0)
      (hm : Set.MapsTo ψ {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} S)
      (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) (hi : w.im < 0) :
      conj w ∈ Metric.ball (0 : ℂ) ε ∧ 0 < (conj w).im ∧ ψ (conj w) ∈ S ∧
      H (conj w) = f (ψ (conj w)) ∧ f (ψ (conj w)) ≠ 0 ∧
      conj (f (ψ (conj w))) ≠ 0 := by
    have hc : conj w ∈ Metric.ball (0 : ℂ) ε := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hw
    have hci : 0 < (conj w).im := by simpa only [Complex.conj_im] using neg_pos.mpr hi
    have hcm := hm ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hc, hci⟩
    have heq : H (conj w) = f (ψ (conj w)) := hu ⟨hc, hci⟩
    have hfne : f (ψ (conj w)) ≠ 0 := heq ▸ hn (conj w) hc
    exact ⟨hc, hci, hcm, heq, hfne, by simpa only [map_ne_zero] using hfne⟩
  -- The side equivalence, mapping, and agreement give all three conclusions.
  have source_triple {H f ψ : ℂ → ℂ} {ε : ℝ} {S : Set ℂ}
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im)
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hm : Set.MapsTo ψ {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} S)
      (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) (hv : ‖H w‖ < 1) :
      0 < w.im ∧ ψ w ∈ S ∧ H w = f (ψ w) := by
    have hi := (hs w hw).mp hv
    exact ⟨hi, hm ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hw, hi⟩, hu ⟨hw, hi⟩⟩
  let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
  have hρ : 0 < ρ := (W4W1.NativeStraightSides.left_chart_properties p hp hi hc).1.1
  obtain ⟨η, hη, H, ha, hu, hl, hr, hd, hdn, hs⟩ :=
    left_reflection_application p hp hi hc e f he hf
  obtain ⟨q, hq, hqη, hside⟩ := side_radius H η hη hs
  obtain ⟨h0, k₀, hk₀, hdiff, hk⟩ := nonzero_radius H η hη ha hr
  let k := min k₀ η / 2
  let ε := min (min (min ρ η) q) k / 2
  obtain ⟨hε, hερ, hεη, hεq, hεk⟩ := shared_radius ρ η q k hρ hη hq hk.1
  have hchart := left_restricted_chart p hp hi hc ε hερ
  obtain ⟨haE, huE, hlE, hrE, hsE, hnE⟩ :=
    germ_restriction hεη hεq hεk ha hu hl hr hside hk.2.2.2
  have hm := hchart.2.2.2.1.2.1
  refine ⟨ε, hε, hερ, H, hchart, haE, huE, hlE, hrE, hd, hdn,
    (fun w hw => (hnE w hw).2), ?_, hsE, ?_⟩
  · intro w hw hiw
    exact (lower_denominators huE (fun z hz => (hnE z hz).2) hm w hw hiw).2.2.2.2
  · exact source_triple hsE huE hm
/-- For any admissible disc homeomorphism and holomorphic representative,
reflection at this open right-side point gives a germ on one common radius.
Choose a side-equivalence ball of radius q at most eta. Unit modulus at zero
and continuity of H-H(0) give a radius k0 with difference norm below one half;
on k=min(k0,eta)/2, reverse triangle gives norm H greater than one half.
Set epsilon=min(min(min(rho,eta),q),k)/2. Restrict every chart and germ field
to this ball. Conjugation sends lower points to upper points in the same ball,
so upper agreement and nonvanishing make both reflected denominators nonzero.
Finally the side equivalence, upper mapping and agreement give the full source
triple. The point and representative remain arbitrary; this is a local receipt,
not a global analytic realization (P40–60,132–183; R2–R6,C6R). -/
theorem exists_right_reflected_germ (p : ℂ) (hp : p.re = -1 / 2) (hi : 0 < p.im) (hc : 1 < ‖p + 1‖)
    (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : D, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f D) :
  let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
  ∃ ε > 0, ε ≤ ρ ∧ ∃ H : ℂ → ℂ,
  ((0 < ρ ∧ ρ ≤ g / 2 ∧ ρ ≤ p.im / 2 ∧ ρ ≤ (‖p + 1‖ - 1) / 2) ∧
  ((∀ w : ℂ, (p + I * w).re = (-1 / 2 : ℝ) - w.im ∧ (p + I * w).im = p.im + w.re) ∧
  (∀ z : ℂ, (-I * (z - p)).re = z.im - p.im ∧ (-I * (z - p)).im = (-1 / 2 : ℝ) - z.re) ∧
  (p + I * 0 = p) ∧ (-I * (p - p) = 0) ∧
  (∀ w : ℂ, -I * ((p + I * w) - p) = w) ∧
  (∀ z : ℂ, p + I * (-I * (z - p)) = z) ∧
  (∀ w : ℂ, ‖(p + I * w) - p‖ = ‖w‖) ∧ (∀ z : ℂ, ‖-I * (z - p)‖ = ‖z - p‖) ∧
  AnalyticOnNhd ℂ (fun w : ℂ => p + I * w) Set.univ ∧
  AnalyticOnNhd ℂ (fun z : ℂ => -I * (z - p)) Set.univ ∧
  Continuous (fun w : ℂ => p + I * w) ∧ Continuous (fun z : ℂ => -I * (z - p)) ∧
  (∀ w : ℂ, HasDerivAt (fun w : ℂ => p + I * w) (I) w ∧
    deriv (fun w : ℂ => p + I * w) w = I ∧ deriv (fun w : ℂ => p + I * w) w ≠ 0) ∧
  (∀ z : ℂ, HasDerivAt (fun z : ℂ => -I * (z - p)) (-I) z ∧
    deriv (fun z : ℂ => -I * (z - p)) z = -I ∧ deriv (fun z : ℂ => -I * (z - p)) z ≠ 0)) ∧
  (∀ w : ℂ, ‖w‖ < ε → p.im / 2 < (p + I * w).im ∧ 0 < p.im / 2 ∧
    (-1 / 2 : ℝ) - g / 2 < (p + I * w).re ∧ a < (-1 / 2 : ℝ) - g / 2 ∧
    (‖p + 1‖ + 1) / 2 < ‖(p + I * w) + 1‖ ∧ 1 < (‖p + 1‖ + 1) / 2) ∧
  ((∀ w : ℂ, ‖w‖ < ε → ((p + I * w) ∈ D ↔ 0 < w.im)) ∧
  Set.MapsTo (fun w : ℂ => p + I * w) {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} D ∧
  (∀ t : ℝ, |t| < ε → (p + I * (t : ℂ)).re = (-1 / 2 : ℝ) ∧ p + I * (t : ℂ) ∉ D) ∧
  (∀ w : ℂ, ‖w‖ < ε → w.im < 0 → (-1 / 2 : ℝ) < (p + I * w).re ∧ p + I * w ∉ D)) ∧
  (∀ z : ℂ, ‖z - p‖ < ε → ‖-I * (z - p)‖ < ε ∧
    p + I * (-I * (z - p)) = z ∧ (z ∈ D ↔ 0 < (-I * (z - p)).im))) ∧
  (AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
    Set.EqOn H (fun w => f (p + I * w)) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) ∧
    Set.EqOn H (fun w => (conj (f (p + I * conj w)))⁻¹)
      (Metric.ball 0 ε ∩ {w : ℂ | w.im < 0}) ∧
    (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) ∧
    HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, H w ≠ 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, w.im < 0 →
      f (p + I * conj w) ≠ 0 ∧ conj (f (p + I * conj w)) ≠ 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
      0 < w.im ∧ p + I * w ∈ D ∧ H w = f (p + I * w))) := by
  -- Open balls give the side neighborhood; shrink it to at most eta.
  have side_radius (H : ℂ → ℂ) (η : ℝ) (hη : 0 < η)
      (hs : ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 ↔ 0 < w.im) :
      ∃ q > 0, q ≤ η ∧ ∀ w ∈ Metric.ball (0 : ℂ) q, ‖H w‖ < 1 ↔ 0 < w.im := by
    obtain ⟨q₀, hq₀, hside⟩ := Metric.eventually_nhds_iff_ball.mp hs
    exact ⟨min q₀ η, lt_min hq₀ hη, min_le_right _ _,
      fun w hw => hside w (Metric.ball_subset_ball (min_le_left _ _) hw)⟩

  -- Continuity of the difference and reverse triangle give whole-ball nonvanishing.
  have nonzero_radius (H : ℂ → ℂ) (η : ℝ) (hη : 0 < η)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 η))
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 η → ‖H (t : ℂ)‖ = 1) :
      ‖H 0‖ = 1 ∧ ∃ k₀ > 0,
        (∀ w ∈ Metric.ball (0 : ℂ) k₀, w ∈ Metric.ball (0 : ℂ) η →
          ‖H w - H 0‖ < (1 / 2 : ℝ)) ∧
        (let k := min k₀ η / 2
         0 < k ∧ k ≤ k₀ ∧ k ≤ η ∧
         ∀ w ∈ Metric.ball (0 : ℂ) k, (1 / 2 : ℝ) < ‖H w‖) := by
    have h0 : ‖H 0‖ = 1 := by
      simpa only [Complex.ofReal_zero] using
        hr 0 (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hη)
    have hc : ContinuousAt H 0 := (ha 0 (Metric.mem_ball_self hη)).continuousAt
    have hdiff : ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w - H 0‖ < (1 / 2 : ℝ) :=
      ((hc.sub continuousAt_const).norm).eventually
        (Iio_mem_nhds (by simp))
    obtain ⟨k₀, hk₀, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hdiff
    refine ⟨h0, k₀, hk₀, fun w hw _ => hbound w hw, ?_⟩
    dsimp only
    have hp : 0 < min k₀ η := lt_min hk₀ hη
    have hh : min k₀ η / 2 ≤ min k₀ η := by linarith
    have hk0 : min k₀ η / 2 ≤ k₀ := hh.trans (min_le_left _ _)
    have hkη : min k₀ η / 2 ≤ η := hh.trans (min_le_right _ _)
    refine ⟨by positivity, hk0, hkη, ?_⟩
    intro w hw
    have hb := hbound w (Metric.ball_subset_ball hk0 hw)
    have hrev := norm_sub_norm_le (H 0) (H 0 - H w)
    have he : H 0 - (H 0 - H w) = H w := by ring
    have hn : ‖H 0 - H w‖ = ‖H w - H 0‖ := norm_sub_rev _ _
    rw [he, hn, h0] at hrev
    linarith
  -- The half-minimum is positive and lies below each of the four radii.
  have shared_radius (ρ η q k : ℝ)
      (hρ : 0 < ρ) (hη : 0 < η) (hq : 0 < q) (hk : 0 < k) :
      let ε := min (min (min ρ η) q) k / 2
      0 < ε ∧ ε ≤ ρ ∧ ε ≤ η ∧ ε ≤ q ∧ ε ≤ k := by
    dsimp only
    have hp : 0 < min (min (min ρ η) q) k := lt_min (lt_min (lt_min hρ hη) hq) hk
    have hh : min (min (min ρ η) q) k / 2 ≤ min (min (min ρ η) q) k := by linarith
    exact ⟨by positivity,
      hh.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      hh.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      hh.trans ((min_le_left _ _).trans (min_le_right _ _)), hh.trans (min_le_right _ _)⟩
  -- Restrict the public chart tuple; use its isometry for the inverse radius.
  have right_restricted_chart (p : ℂ) (hp : p.re = -1 / 2) (hi : 0 < p.im) (hc : 1 < ‖p + 1‖)
      (ε : ℝ) (hε : ε ≤ min (min g p.im) (‖p + 1‖ - 1) / 2) :
    let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
    (0 < ρ ∧ ρ ≤ g / 2 ∧ ρ ≤ p.im / 2 ∧ ρ ≤ (‖p + 1‖ - 1) / 2) ∧
    ((∀ w : ℂ, (p + I * w).re = (-1 / 2 : ℝ) - w.im ∧ (p + I * w).im = p.im + w.re) ∧
    (∀ z : ℂ, (-I * (z - p)).re = z.im - p.im ∧ (-I * (z - p)).im = (-1 / 2 : ℝ) - z.re) ∧
    (p + I * 0 = p) ∧ (-I * (p - p) = 0) ∧
    (∀ w : ℂ, -I * ((p + I * w) - p) = w) ∧
    (∀ z : ℂ, p + I * (-I * (z - p)) = z) ∧
    (∀ w : ℂ, ‖(p + I * w) - p‖ = ‖w‖) ∧ (∀ z : ℂ, ‖-I * (z - p)‖ = ‖z - p‖) ∧
    AnalyticOnNhd ℂ (fun w : ℂ => p + I * w) Set.univ ∧
    AnalyticOnNhd ℂ (fun z : ℂ => -I * (z - p)) Set.univ ∧
    Continuous (fun w : ℂ => p + I * w) ∧ Continuous (fun z : ℂ => -I * (z - p)) ∧
    (∀ w : ℂ, HasDerivAt (fun w : ℂ => p + I * w) (I) w ∧
      deriv (fun w : ℂ => p + I * w) w = I ∧ deriv (fun w : ℂ => p + I * w) w ≠ 0) ∧
    (∀ z : ℂ, HasDerivAt (fun z : ℂ => -I * (z - p)) (-I) z ∧
      deriv (fun z : ℂ => -I * (z - p)) z = -I ∧ deriv (fun z : ℂ => -I * (z - p)) z ≠ 0)) ∧
    (∀ w : ℂ, ‖w‖ < ε → p.im / 2 < (p + I * w).im ∧ 0 < p.im / 2 ∧
      (-1 / 2 : ℝ) - g / 2 < (p + I * w).re ∧ a < (-1 / 2 : ℝ) - g / 2 ∧
      (‖p + 1‖ + 1) / 2 < ‖(p + I * w) + 1‖ ∧ 1 < (‖p + 1‖ + 1) / 2) ∧
    ((∀ w : ℂ, ‖w‖ < ε → ((p + I * w) ∈ D ↔ 0 < w.im)) ∧
    Set.MapsTo (fun w : ℂ => p + I * w) {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} D ∧
    (∀ t : ℝ, |t| < ε → (p + I * (t : ℂ)).re = (-1 / 2 : ℝ) ∧ p + I * (t : ℂ) ∉ D) ∧
    (∀ w : ℂ, ‖w‖ < ε → w.im < 0 → (-1 / 2 : ℝ) < (p + I * w).re ∧ p + I * w ∉ D)) ∧
    (∀ z : ℂ, ‖z - p‖ < ε → ‖-I * (z - p)‖ < ε ∧
      p + I * (-I * (z - p)) = z ∧ (z ∈ D ↔ 0 < (-I * (z - p)).im)) := by
    obtain ⟨hmarg, haff, hall, hmem, hinv⟩ := W4W1.NativeStraightSides.right_chart_properties p hp hi hc
    refine ⟨hmarg, haff, (fun w hw => hall w (hw.trans_le hε)), ?_, ?_⟩
    · exact ⟨(fun w hw => hmem.1 w (hw.trans_le hε)),
        (fun w hw => hmem.2.1 ⟨hw.1.trans_le hε, hw.2⟩),
        (fun t ht => hmem.2.2.1 t (ht.trans_le hε)),
        (fun w hw hiw => hmem.2.2.2 w (hw.trans_le hε) hiw)⟩
    · intro z hz
      have hh := hinv z (hz.trans_le hε)
      have hn : ‖-I * (z - p)‖ = ‖z - p‖ := haff.2.2.2.2.2.2.2.1 z
      exact ⟨hn.trans_lt hz, hh.2⟩
  -- Restrict all analytic and half-ball data to the same ball.
  have germ_restriction {H f ψ : ℂ → ℂ} {ε η q k : ℝ}
      (hη : ε ≤ η) (hq : ε ≤ q) (hk : ε ≤ k)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 η))
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 η ∩ {w : ℂ | 0 < w.im}))
      (hl : Set.EqOn H (fun w => (conj (f (ψ (conj w))))⁻¹)
        (Metric.ball 0 η ∩ {w : ℂ | w.im < 0}))
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 η → ‖H (t : ℂ)‖ = 1)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) q, ‖H w‖ < 1 ↔ 0 < w.im)
      (hn : ∀ w ∈ Metric.ball (0 : ℂ) k, (1 / 2 : ℝ) < ‖H w‖) :
      AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
      Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) ∧
      Set.EqOn H (fun w => (conj (f (ψ (conj w))))⁻¹)
        (Metric.ball 0 ε ∩ {w : ℂ | w.im < 0}) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, (1 / 2 : ℝ) < ‖H w‖ ∧ H w ≠ 0) := by
    refine ⟨ha.mono (Metric.ball_subset_ball hη),
      hu.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hη)),
      hl.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hη)),
      fun t ht => hr t (Metric.ball_subset_ball hη ht),
      fun w hw => hs w (Metric.ball_subset_ball hq hw), ?_⟩
    intro w hw
    have hb := hn w (Metric.ball_subset_ball hk hw)
    exact ⟨hb, norm_pos_iff.mp (lt_trans (by norm_num) hb)⟩

  -- A lower point conjugates to an upper source point; transfer nonvanishing.
  have lower_denominators {H f ψ : ℂ → ℂ} {ε : ℝ} {S : Set ℂ}
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hn : ∀ w ∈ Metric.ball (0 : ℂ) ε, H w ≠ 0)
      (hm : Set.MapsTo ψ {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} S)
      (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) (hi : w.im < 0) :
      conj w ∈ Metric.ball (0 : ℂ) ε ∧ 0 < (conj w).im ∧ ψ (conj w) ∈ S ∧
      H (conj w) = f (ψ (conj w)) ∧ f (ψ (conj w)) ≠ 0 ∧
      conj (f (ψ (conj w))) ≠ 0 := by
    have hc : conj w ∈ Metric.ball (0 : ℂ) ε := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hw
    have hci : 0 < (conj w).im := by simpa only [Complex.conj_im] using neg_pos.mpr hi
    have hcm := hm ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hc, hci⟩
    have heq : H (conj w) = f (ψ (conj w)) := hu ⟨hc, hci⟩
    have hfne : f (ψ (conj w)) ≠ 0 := heq ▸ hn (conj w) hc
    exact ⟨hc, hci, hcm, heq, hfne, by simpa only [map_ne_zero] using hfne⟩
  -- The side equivalence, mapping, and agreement give all three conclusions.
  have source_triple {H f ψ : ℂ → ℂ} {ε : ℝ} {S : Set ℂ}
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im)
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hm : Set.MapsTo ψ {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} S)
      (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) (hv : ‖H w‖ < 1) :
      0 < w.im ∧ ψ w ∈ S ∧ H w = f (ψ w) := by
    have hi := (hs w hw).mp hv
    exact ⟨hi, hm ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hw, hi⟩, hu ⟨hw, hi⟩⟩
  let ρ := min (min g p.im) (‖p + 1‖ - 1) / 2
  have hρ : 0 < ρ := (W4W1.NativeStraightSides.right_chart_properties p hp hi hc).1.1
  obtain ⟨η, hη, H, ha, hu, hl, hr, hd, hdn, hs⟩ :=
    right_reflection_application p hp hi hc e f he hf
  obtain ⟨q, hq, hqη, hside⟩ := side_radius H η hη hs
  obtain ⟨h0, k₀, hk₀, hdiff, hk⟩ := nonzero_radius H η hη ha hr
  let k := min k₀ η / 2
  let ε := min (min (min ρ η) q) k / 2
  obtain ⟨hε, hερ, hεη, hεq, hεk⟩ := shared_radius ρ η q k hρ hη hq hk.1
  have hchart := right_restricted_chart p hp hi hc ε hερ
  obtain ⟨haE, huE, hlE, hrE, hsE, hnE⟩ :=
    germ_restriction hεη hεq hεk ha hu hl hr hside hk.2.2.2
  have hm := hchart.2.2.2.1.2.1
  refine ⟨ε, hε, hερ, H, hchart, haE, huE, hlE, hrE, hd, hdn,
    (fun w hw => (hnE w hw).2), ?_, hsE, ?_⟩
  · intro w hw hiw
    exact (lower_denominators huE (fun z hz => (hnE z hz).2) hm w hw hiw).2.2.2.2
  · exact source_triple hsE huE hm

/-- At each genuine open left-side point, every supplied disc homeomorphism
and agreeing holomorphic representative have paired forward and inverse
boundary limits with the same unit boundary value. A single local germ fixes
that value as H(0); the inverse is considered only within the open disc.
This local receipt asserts neither closed-disc extension nor global analytic
realization (P21–30,59–89; G1–G3,L1–L5). -/
theorem exists_left_boundary_limits (p : ℂ) (hp : p.re = a)
    (hi : 0 < p.im) (hc : 1 < ‖p + 1‖)
    (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : D, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f D) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      Filter.Tendsto f (𝓝[D] p) (𝓝 ζ) ∧
      Filter.Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 p) := by
  -- G1: evaluate real unit modulus at the center (P59–61).
  have unit_at_zero (H : ℂ → ℂ) (ε : ℝ) (hε : 0 < ε)
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) :
      ‖H 0‖ = 1 := by
    simpa only [Complex.ofReal_zero] using
      hr 0 (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hε)
  -- G2: continuity gives the explicit half-domain estimate; compose and transfer the relative limit (P71–78).
  have forward_local {S : Set ℂ} {p : ℂ} {f H χ : ℂ → ℂ} {ε : ℝ}
      (hε : 0 < ε) (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hχ : ContinuousAt χ p) (hχ0 : χ p = 0)
      (hn : ∀ z, ‖χ z‖ = ‖z - p‖)
      (heq : ∀ z ∈ S, ‖z - p‖ < ε → H (χ z) = f z) :
      (∀ τ > 0, ∃ δ₀ > 0, δ₀ ≤ ε ∧
        (∀ w : ℂ, ‖w‖ < δ₀ → ‖H w - H 0‖ < τ) ∧
        (∀ z ∈ S, ‖z - p‖ < δ₀ → ‖f z - H 0‖ < τ)) ∧
      Filter.Tendsto f (𝓝[S] p) (𝓝 (H 0)) := by
    have hH : ContinuousAt H 0 := (ha 0 (Metric.mem_ball_self hε)).continuousAt
    constructor
    · intro τ hτ
      obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hH τ hτ
      refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, ?_, ?_⟩
      · intro w hw
        simpa only [dist_eq_norm] using
          hb (by simpa only [dist_zero_right] using lt_of_lt_of_le hw (min_le_left δ ε))
      · intro z hz hzp
        have hzε := lt_of_lt_of_le hzp (min_le_right δ ε)
        rw [← heq z hz hzε]
        have hw : ‖χ z‖ < δ := (hn z).trans_lt (lt_of_lt_of_le hzp (min_le_left δ ε))
        simpa only [dist_eq_norm] using hb (by simpa only [dist_zero_right] using hw)
    · have ht : Filter.Tendsto (fun z => H (χ z)) (𝓝 p) (𝓝 (H 0)) := by
        have hχt : Filter.Tendsto χ (𝓝 p) (𝓝 (0 : ℂ)) := by
          simpa only [hχ0] using hχ.tendsto
        exact hH.tendsto.comp hχt
      have hevent : (fun z => H (χ z)) =ᶠ[𝓝[S] p] f := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hε)] with z hz hzp
        exact heq z hz (by simpa only [Metric.mem_ball, dist_eq_norm] using hzp)
      exact (ht.mono_left nhdsWithin_le_nhds).congr' hevent
  -- G3: the positive-ball source triple is a neighborhood implication (P84–86).
  have source_eventual {S : Set ℂ} {H f ψ : ℂ → ℂ} {ε : ℝ}
      (hε : 0 < ε)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ ψ w ∈ S ∧ H w = f (ψ w)) :
      ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 → ψ w ∈ S ∧ f (ψ w) = H w :=
    Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun w hw hv =>
      ⟨(hs w hw hv).2.1, (hs w hw hv).2.2.symm⟩⟩
  -- L2: the actual left inequality gives an upper coordinate and source agreement (P64–69).
  have left_local_agreement (p : ℂ) (f H : ℂ → ℂ) (ε : ℝ)
      (hcoord : ∀ z : ℂ, (I * (z - p)).im = z.re - a)
      (hinv : ∀ z : ℂ, p - I * (I * (z - p)) = z)
      (hn : ∀ z : ℂ, ‖I * (z - p)‖ = ‖z - p‖)
      (hu : Set.EqOn H (fun w => f (p - I * w))
        (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im})) :
      ∀ z ∈ D, ‖z - p‖ < ε →
        0 < (I * (z - p)).im ∧ I * (z - p) ∈ Metric.ball 0 ε ∧
        p - I * (I * (z - p)) ∈ D ∧ H (I * (z - p)) = f z := by
    intro z hz hzp
    have hi : 0 < (I * (z - p)).im := by rw [hcoord]; exact sub_pos.mpr hz.1
    have hb : I * (z - p) ∈ Metric.ball (0 : ℂ) ε := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using hzp
    have heq := hu ⟨hb, hi⟩
    exact ⟨hi, hb, by simpa only [hinv] using hz, by simpa only [hinv] using heq⟩
  -- L3/L4: any admissible single germ supplies both limits at its own H(0) (P71–89).
  have paired_from_germ
      (p : ℂ) (f H : ℂ → ℂ) (ε : ℝ) (hε : 0 < ε)
      (hcoord : ∀ z : ℂ, (I * (z - p)).im = z.re - a)
      (hψ0 : p - I * 0 = p) (hχ0 : I * (p - p) = 0)
      (hinv : ∀ z : ℂ, p - I * (I * (z - p)) = z)
      (hn : ∀ z : ℂ, ‖I * (z - p)‖ = ‖z - p‖)
      (hψ : Continuous (fun w : ℂ => p - I * w))
      (hχ : Continuous (fun z : ℂ => I * (z - p)))
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hu : Set.EqOn H (fun w => f (p - I * w))
        (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1)
      (hd : HasStrictDerivAt H (deriv H 0) 0) (hdn : deriv H 0 ≠ 0)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ p - I * w ∈ D ∧ H w = f (p - I * w))
      (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (he : ∀ z : D, f z = (e z : ℂ)) :
      ‖H 0‖ = 1 ∧
      Filter.Tendsto f (𝓝[D] p) (𝓝 (H 0)) ∧
      Filter.Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] (H 0)) (𝓝 p) := by
    have heq : ∀ z ∈ D, ‖z - p‖ < ε → H (I * (z - p)) = f z :=
      fun z hz hzp => (left_local_agreement p f H ε hcoord hinv hn hu z hz hzp).2.2.2
    have hforward := (forward_local hε ha hχ.continuousAt hχ0 hn heq).2
    have hsource := source_eventual hε hs
    have hinverse := RiemannBoundary.tendsto_discHomeomorphInverse_of_boundary_chart
      e he hψ.continuousAt hd hdn hsource
    exact ⟨unit_at_zero H ε hε hr, hforward, by simpa only [hψ0] using hinverse⟩
  -- Fix one actual germ and its boundary value for both directions.
  obtain ⟨ε, hε, _, H, hchart, ha, hu, _, hr, hd, hdn, _, _, _, hs⟩ :=
    W4W1.NativeStraightSides.exists_left_reflected_germ p hp hi hc e f he hf
  obtain ⟨_, haff, _, _, _⟩ := hchart
  obtain ⟨_, hcoord, hψ0, hχ0, _, hinv, _, hn, _, _, hψ, hχ, _, _⟩ := haff
  let ζ := H 0
  exact ⟨ζ, paired_from_germ p f H ε hε (fun z => (hcoord z).2)
    hψ0 hχ0 hinv hn hψ hχ ha hu hr hd hdn hs e he⟩

/-- At each genuine open right-side point, every supplied disc homeomorphism
and agreeing holomorphic representative have paired forward and inverse
boundary limits with the same unit boundary value. A single local germ fixes
that value as H(0); the inverse is considered only within the open disc.
This local receipt asserts neither closed-disc extension nor global analytic
realization (P21–30,91–114; G1–G3,R1–R5). -/
theorem exists_right_boundary_limits (p : ℂ) (hp : p.re = -1 / 2)
    (hi : 0 < p.im) (hc : 1 < ‖p + 1‖)
    (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : D, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f D) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      Filter.Tendsto f (𝓝[D] p) (𝓝 ζ) ∧
      Filter.Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 p) := by
  -- G1: natural local evaluation at zero, no construction hypotheses.
  have unit_at_zero (H : ℂ → ℂ) (ε : ℝ) (hε : 0 < ε)
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) :
      ‖H 0‖ = 1 := by
    simpa only [Complex.ofReal_zero] using
      hr 0 (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hε)

  -- G2: composition, relative eventual equality, and the explicit source delta estimate.
  have forward_local {S : Set ℂ} {p : ℂ} {f H χ : ℂ → ℂ} {ε : ℝ}
      (hε : 0 < ε) (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hχ : ContinuousAt χ p) (hχ0 : χ p = 0)
      (hn : ∀ z, ‖χ z‖ = ‖z - p‖)
      (heq : ∀ z ∈ S, ‖z - p‖ < ε → H (χ z) = f z) :
      (∀ τ > 0, ∃ δ₀ > 0, δ₀ ≤ ε ∧
        (∀ w : ℂ, ‖w‖ < δ₀ → ‖H w - H 0‖ < τ) ∧
        (∀ z ∈ S, ‖z - p‖ < δ₀ → ‖f z - H 0‖ < τ)) ∧
      Filter.Tendsto f (𝓝[S] p) (𝓝 (H 0)) := by
    have hH : ContinuousAt H 0 := (ha 0 (Metric.mem_ball_self hε)).continuousAt
    constructor
    · intro τ hτ
      obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hH τ hτ
      refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, ?_, ?_⟩
      · intro w hw
        simpa only [dist_eq_norm] using
          hb (by simpa only [dist_zero_right] using lt_of_lt_of_le hw (min_le_left δ ε))
      · intro z hz hzp
        have hzε := lt_of_lt_of_le hzp (min_le_right δ ε)
        rw [← heq z hz hzε]
        have hw : ‖χ z‖ < δ := (hn z).trans_lt (lt_of_lt_of_le hzp (min_le_left δ ε))
        simpa only [dist_eq_norm] using hb (by simpa only [dist_zero_right] using hw)
    · have ht : Filter.Tendsto (fun z => H (χ z)) (𝓝 p) (𝓝 (H 0)) := by
        have hχt : Filter.Tendsto χ (𝓝 p) (𝓝 (0 : ℂ)) := by
          simpa only [hχ0] using hχ.tendsto
        exact hH.tendsto.comp hχt
      have hevent : (fun z => H (χ z)) =ᶠ[𝓝[S] p] f := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hε)] with z hz hzp
        exact heq z hz (by simpa only [Metric.mem_ball, dist_eq_norm] using hzp)
      exact (ht.mono_left nhdsWithin_le_nhds).congr' hevent

  -- G3: a positive-ball source implication supplies the precise generic theorem input.
  have source_eventual {S : Set ℂ} {H f ψ : ℂ → ℂ} {ε : ℝ}
      (hε : 0 < ε)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ ψ w ∈ S ∧ H w = f (ψ w)) :
      ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 → ψ w ∈ S ∧ f (ψ w) = H w :=
    Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun w hw hv =>
      ⟨(hs w hw hv).2.1, (hs w hw hv).2.2.symm⟩⟩

  -- R2: actual right-domain sign and local source equality, with the literal affine inverse.
  have right_local_agreement (p : ℂ) (f H : ℂ → ℂ) (ε : ℝ)
      (hcoord : ∀ z : ℂ, (-I * (z - p)).im = (-1 / 2 : ℝ) - z.re)
      (hinv : ∀ z : ℂ, p + I * (-I * (z - p)) = z)
      (hn : ∀ z : ℂ, ‖-I * (z - p)‖ = ‖z - p‖)
      (hu : Set.EqOn H (fun w => f (p + I * w))
        (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im})) :
      ∀ z ∈ D, ‖z - p‖ < ε →
        0 < (-I * (z - p)).im ∧ -I * (z - p) ∈ Metric.ball 0 ε ∧
        p + I * (-I * (z - p)) ∈ D ∧ H (-I * (z - p)) = f z := by
    intro z hz hzp
    have hi : 0 < (-I * (z - p)).im := by rw [hcoord]; exact sub_pos.mpr hz.2.1
    have hb : -I * (z - p) ∈ Metric.ball (0 : ℂ) ε := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using hzp
    have heq := hu ⟨hb, hi⟩
    exact ⟨hi, hb, by simpa only [hinv] using hz, by simpa only [hinv] using heq⟩

  -- R3/R4: ANY one supplied germ with these retained fields gives both limits at its H(0).
  have paired_from_germ
      (p : ℂ) (f H : ℂ → ℂ) (ε : ℝ) (hε : 0 < ε)
      (hcoord : ∀ z : ℂ, (-I * (z - p)).im = (-1 / 2 : ℝ) - z.re)
      (hψ0 : p + I * 0 = p) (hχ0 : -I * (p - p) = 0)
      (hinv : ∀ z : ℂ, p + I * (-I * (z - p)) = z)
      (hn : ∀ z : ℂ, ‖-I * (z - p)‖ = ‖z - p‖)
      (hψ : Continuous (fun w : ℂ => p + I * w))
      (hχ : Continuous (fun z : ℂ => -I * (z - p)))
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hu : Set.EqOn H (fun w => f (p + I * w))
        (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1)
      (hd : HasStrictDerivAt H (deriv H 0) 0) (hdn : deriv H 0 ≠ 0)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ p + I * w ∈ D ∧ H w = f (p + I * w))
      (e : D ≃ₜ Metric.ball (0 : ℂ) 1) (he : ∀ z : D, f z = (e z : ℂ)) :
      ‖H 0‖ = 1 ∧
      Filter.Tendsto f (𝓝[D] p) (𝓝 (H 0)) ∧
      Filter.Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] (H 0)) (𝓝 p) := by
    have heq : ∀ z ∈ D, ‖z - p‖ < ε → H (-I * (z - p)) = f z :=
      fun z hz hzp => (right_local_agreement p f H ε hcoord hinv hn hu z hz hzp).2.2.2
    have hforward := (forward_local hε ha hχ.continuousAt hχ0 hn heq).2
    have hsource := source_eventual hε hs
    have hinverse := RiemannBoundary.tendsto_discHomeomorphInverse_of_boundary_chart
      e he hψ.continuousAt hd hdn hsource
    exact ⟨unit_at_zero H ε hε hr, hforward, by simpa only [hψ0] using hinverse⟩
  -- Fix one actual right germ and its boundary value for both directions.
  obtain ⟨ε, hε, _, H, hchart, ha, hu, _, hr, hd, hdn, _, _, _, hs⟩ :=
    W4W1.NativeStraightSides.exists_right_reflected_germ p hp hi hc e f he hf
  obtain ⟨_, haff, _, _, _⟩ := hchart
  obtain ⟨_, hcoord, hψ0, hχ0, _, hinv, _, hn, _, _, hψ, hχ, _, _⟩ := haff
  let ζ := H 0
  exact ⟨ζ, paired_from_germ p f H ε hε (fun z => (hcoord z).2)
    hψ0 hχ0 hinv hn hψ hχ ha hu hr hd hdn hs e he⟩

end W4W1.NativeStraightSides
