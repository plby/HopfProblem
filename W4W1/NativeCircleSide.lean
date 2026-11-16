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
namespace W4W1.NativeCircleSide
local notation "a" => W4W1.NativeCornerThree.stripLeft
local notation "T" => W4W1.NativeCornerThree.domain

/-- The three strict strip/height margins have positive minimum m. Component
norm bounds show that displacement less than m/2 preserves each half-margin;
positive height also excludes the rational pole (P107–113; C2). -/
private theorem source_margins (p : ℂ) (hl : a < p.re) (hr : p.re < -1 / 2) (hi : 0 < p.im) :
  let t := I * p / (p + 2)
  let m := min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im
  let D := ‖I - t‖
  let r := m / 2
  let δ := min (D / 2) (m * D^2 / 8)
  let χ := fun z : ℂ => I * z / (z + 2) - t
  let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
  0 < m ∧ 0 < r ∧ (∀ z : ℂ, ‖z - p‖ < r →
    p.re - r < z.re ∧ a + m / 2 ≤ p.re - r ∧ a < a + m / 2 ∧
    z.re < p.re + r ∧ p.re + r ≤ (-1 / 2 : ℝ) - m / 2 ∧ (-1 / 2 : ℝ) - m / 2 < -1 / 2 ∧
    p.im - r < z.im ∧ m / 2 ≤ p.im - r ∧ 0 < m / 2 ∧ z + 2 ≠ 0) := by
  dsimp only
  let m := min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im
  have hm : 0 < m := lt_min (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)) hi
  have hml : m ≤ p.re - a := (min_le_left _ _).trans (min_le_left _ _)
  have hmr : m ≤ (-1 / 2 : ℝ) - p.re := (min_le_left _ _).trans (min_le_right _ _)
  have hmi : m ≤ p.im := min_le_right _ _
  refine ⟨hm, by positivity, ?_⟩
  intro z hz
  have hx := abs_le.mp (Complex.abs_re_le_norm (z - p))
  have hy := abs_le.mp (Complex.abs_im_le_norm (z - p))
  simp only [Complex.sub_re, Complex.sub_im] at hx hy
  change ‖z - p‖ < m / 2 at hz
  have hzi : 0 < z.im := by linarith
  dsimp only [m] at hm hml hmr hmi hz
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro he
  have hh := congrArg Complex.im he
  norm_num at hh
  linarith

/-- Within the source ball the strip and height inequalities persist. The
imaginary quotient detects the remaining circle condition, and subtracting
the real center does not change its imaginary part (P113–116; C3). -/
private theorem source_membership (p : ℂ) (hl : a < p.re) (hr : p.re < -1 / 2)
    (hi : 0 < p.im) (hc : ‖p + 1‖ = 1) :
  let t := I * p / (p + 2)
  let m := min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im
  let D := ‖I - t‖
  let r := m / 2
  let δ := min (D / 2) (m * D^2 / 8)
  let χ := fun z : ℂ => I * z / (z + 2) - t
  let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
  (∀ z : ℂ, ‖z - p‖ < r → (χ z).im = (I * z / (z + 2)).im ∧
    (z ∈ T ↔ 0 < (χ z).im)) := by
  have rational_im (z : ℂ) (hz : z + 2 ≠ 0) :
      0 < ‖z + 2‖ ^ 2 ∧
      (I * z / (z + 2)).im = (‖z + 1‖ ^ 2 - 1) / ‖z + 2‖ ^ 2 ∧
      (0 < (I * z / (z + 2)).im ↔ 1 < ‖z + 1‖) ∧
      ((I * z / (z + 2)).im = 0 ↔ ‖z + 1‖ = 1) ∧
      ((I * z / (z + 2)).im < 0 ↔ ‖z + 1‖ < 1) := by
    have hp : 0 < ‖z + 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have he : (I * z / (z + 2)).im = (‖z + 1‖ ^ 2 - 1) / ‖z + 2‖ ^ 2 := by
      simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_add, add_zero,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    refine ⟨hp, he, ?_, ?_, ?_⟩
    · rw [he, lt_div_iff₀ hp]
      have hn := norm_nonneg (z + 1)
      constructor <;> intro h <;> nlinarith
    · rw [he, div_eq_zero_iff]
      have hn := norm_nonneg (z + 1)
      constructor
      · intro h
        rcases h with h | h
        · nlinarith
        · exact (ne_of_gt hp h).elim
      · intro h
        left
        rw [h]
        norm_num
    · rw [he, div_lt_iff₀ hp]
      have hn := norm_nonneg (z + 1)
      constructor <;> intro h <;> nlinarith
  have real_center (p : ℂ) (hi : 0 < p.im) (hc : ‖p + 1‖ = 1) :
      p + 2 ≠ 0 ∧ (I * p / (p + 2)).im = 0 ∧
      I - I * p / (p + 2) ≠ 0 ∧ 0 < ‖I - I * p / (p + 2)‖ := by
    have hp : p + 2 ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      norm_num at hh
      linarith
    have ht := (rational_im p hp).2.2.2.1.mpr hc
    have hden : I - I * p / (p + 2) ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      simp only [Complex.sub_im, Complex.I_im, Complex.zero_im, ht] at hh
      norm_num at hh
    exact ⟨hp, ht, hden, norm_pos_iff.mpr hden⟩
  dsimp only
  obtain ⟨hp, ht, _, _⟩ := real_center p hi hc
  obtain ⟨_, _, hs⟩ := source_margins p hl hr hi
  intro z hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hden⟩ := hs z hz
  have him : (I * z / (z + 2) - I * p / (p + 2)).im =
      (I * z / (z + 2)).im := by simp only [Complex.sub_im, ht, sub_zero]
  refine ⟨him, ?_⟩
  rw [him]
  have hsign := (rational_im z hden).2.2.1
  change (a < z.re ∧ z.re < -1 / 2 ∧ 0 < z.im ∧ 1 < ‖z + 1‖) ↔ _
  constructor
  · intro h
    exact hsign.mpr h.2.2.2
  · intro h
    exact ⟨by linarith, by linarith, by linarith, hsign.mp h⟩

/-- The target denominator stays more than half its center norm from zero.
The rational displacement estimate, with separate zero and nonzero cases,
puts the whole target ball inside the source ball. Inverse coordinates then
transport membership. The positive-denominator circle identity gives unit
norm on the real diameter and strict norm below one on the lower half;
these exclude the triangle (P118–141; C4,C5). -/
private theorem target_membership (p : ℂ) (hl : a < p.re) (hr : p.re < -1 / 2)
    (hi : 0 < p.im) (hc : ‖p + 1‖ = 1) :
  let t := I * p / (p + 2)
  let m := min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im
  let D := ‖I - t‖
  let r := m / 2
  let δ := min (D / 2) (m * D^2 / 8)
  let χ := fun z : ℂ => I * z / (z + 2) - t
  let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
  (∀ w : ℂ, ‖w‖ < δ →
    χ (ψ w) = w ∧ (I * ψ w / (ψ w + 2)).im = w.im ∧
    ‖ψ w + 1‖^2 - 1 = ‖ψ w + 2‖^2 * w.im ∧ (ψ w ∈ T ↔ 0 < w.im)) ∧
  Set.MapsTo ψ {w : ℂ | ‖w‖ < δ ∧ 0 < w.im} T ∧
  (∀ u : ℝ, |u| < δ → ‖ψ (u : ℂ) + 1‖ = 1 ∧ ψ (u : ℂ) ∉ T) ∧
  (∀ w : ℂ, ‖w‖ < δ → w.im < 0 → ‖ψ w + 1‖ < 1 ∧ ψ w ∉ T) := by
  have rational_im (z : ℂ) (hz : z + 2 ≠ 0) :
      0 < ‖z + 2‖ ^ 2 ∧
      (I * z / (z + 2)).im = (‖z + 1‖ ^ 2 - 1) / ‖z + 2‖ ^ 2 ∧
      (0 < (I * z / (z + 2)).im ↔ 1 < ‖z + 1‖) ∧
      ((I * z / (z + 2)).im = 0 ↔ ‖z + 1‖ = 1) ∧
      ((I * z / (z + 2)).im < 0 ↔ ‖z + 1‖ < 1) := by
    have hp : 0 < ‖z + 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have he : (I * z / (z + 2)).im = (‖z + 1‖ ^ 2 - 1) / ‖z + 2‖ ^ 2 := by
      simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_add, add_zero,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    refine ⟨hp, he, ?_, ?_, ?_⟩
    · rw [he, lt_div_iff₀ hp]
      have hn := norm_nonneg (z + 1)
      constructor <;> intro h <;> nlinarith
    · rw [he, div_eq_zero_iff]
      have hn := norm_nonneg (z + 1)
      constructor
      · intro h
        rcases h with h | h
        · nlinarith
        · exact (ne_of_gt hp h).elim
      · intro h
        left
        rw [h]
        norm_num
    · rw [he, div_lt_iff₀ hp]
      have hn := norm_nonneg (z + 1)
      constructor <;> intro h <;> nlinarith
  have rational_inverse :
      (∀ z : ℂ, z + 2 ≠ 0 →
        I - I * z / (z + 2) = 2 * I / (z + 2) ∧
        I - I * z / (z + 2) ≠ 0 ∧
        2 * (I * z / (z + 2)) / (I - I * z / (z + 2)) = z) ∧
      (∀ v : ℂ, I - v ≠ 0 →
        2 * v / (I - v) + 2 = 2 * I / (I - v) ∧
        2 * v / (I - v) + 2 ≠ 0 ∧
        I * (2 * v / (I - v)) / (2 * v / (I - v) + 2) = v) := by
    have hn : (2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    constructor
    · intro z hz
      have he : I - I * z / (z + 2) = 2 * I / (z + 2) := by field_simp; ring
      refine ⟨he, he ▸ div_ne_zero hn hz, ?_⟩
      rw [he]
      field_simp
    · intro v hv
      have he : 2 * v / (I - v) + 2 = 2 * I / (I - v) := by field_simp; ring
      refine ⟨he, he ▸ div_ne_zero hn hv, ?_⟩
      rw [he]
      field_simp
  have real_center (p : ℂ) (hi : 0 < p.im) (hc : ‖p + 1‖ = 1) :
      p + 2 ≠ 0 ∧ (I * p / (p + 2)).im = 0 ∧
      I - I * p / (p + 2) ≠ 0 ∧ 0 < ‖I - I * p / (p + 2)‖ := by
    have hp : p + 2 ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      norm_num at hh
      linarith
    have ht := (rational_im p hp).2.2.2.1.mpr hc
    have hden : I - I * p / (p + 2) ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      simp only [Complex.sub_im, Complex.I_im, Complex.zero_im, ht] at hh
      norm_num at hh
    exact ⟨hp, ht, hden, norm_pos_iff.mpr hden⟩
  have centered_inverse (p : ℂ) (hp : p + 2 ≠ 0) :
      let t := I * p / (p + 2)
      let χ := fun z : ℂ => I * z / (z + 2) - t
      let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
      ψ 0 = p ∧ χ p = 0 ∧
      (∀ w : ℂ, w ≠ I - t → I - t - w ≠ 0 ∧ ψ w + 2 ≠ 0 ∧ χ (ψ w) = w) ∧
      (∀ z : ℂ, z ≠ -2 → z + 2 ≠ 0 ∧ χ z ≠ I - t ∧ ψ (χ z) = z) := by
    dsimp only
    refine ⟨by simpa using (rational_inverse.1 p hp).2.2, sub_self _, ?_, ?_⟩
    · intro w hw
      have hd : I - (I * p / (p + 2) + w) ≠ 0 := by intro h; apply hw; linear_combination -h
      have hd' : I - I * p / (p + 2) - w ≠ 0 := by simpa only [sub_add_eq_sub_sub] using hd
      have hh := rational_inverse.2 (I * p / (p + 2) + w) hd
      exact ⟨hd', hh.2.1, by rw [hh.2.2]; ring⟩
    · intro z hz
      have hd : z + 2 ≠ 0 := by intro h; apply hz; linear_combination h
      have hh := rational_inverse.1 z hd
      refine ⟨hd, ?_, ?_⟩
      · intro h
        apply hh.2.1
        linear_combination -h
      · have he : I * p / (p + 2) + (I * z / (z + 2) - I * p / (p + 2)) =
            I * z / (z + 2) := by ring
        rw [he]
        exact hh.2.2
  have displacement_identity (p w : ℂ) (hp : p + 2 ≠ 0)
      (hw : w ≠ I - I * p / (p + 2)) :
      let t := I * p / (p + 2)
      2 * (t + w) / (I - (t + w)) - p =
        2 * I * w / ((I - t - w) * (I - t)) := by
    dsimp only
    have ht := (rational_inverse.1 p hp).2.1
    have hw' : I - (I * p / (p + 2) + w) ≠ 0 := by intro h; apply hw; linear_combination -h
    have hId : I - (I * p / (p + 2) + w) = I - I * p / (p + 2) - w := by ring
    have hgeneric (s : ℂ) (hs : I - s ≠ 0) (hsw : I - s - w ≠ 0) :
        2 * (s + w) / (I - s - w) - 2 * s / (I - s) =
          2 * I * w / ((I - s - w) * (I - s)) := by
      field_simp
      ring
    calc
      _ = 2 * (I * p / (p + 2) + w) / (I - (I * p / (p + 2) + w)) -
          2 * (I * p / (p + 2)) / (I - I * p / (p + 2)) := by
        rw [(rational_inverse.1 p hp).2.2]
      _ = _ := by
        rw [hId]
        exact hgeneric _ ht (by simpa only [hId] using hw')
  have target_estimate (p : ℂ) (hp : p + 2 ≠ 0) (m : ℝ) (hm : 0 < m) :
      let t := I * p / (p + 2)
      let D := ‖I - t‖
      let δ := min (D / 2) (m * D^2 / 8)
      let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
      0 < D ∧ 0 < δ ∧
      ∀ w : ℂ, ‖w‖ < δ →
        D / 2 < ‖I - t - w‖ ∧ 0 < D / 2 ∧ w ≠ I - t ∧
        (w ≠ 0 → ‖ψ w - p‖ < 4 * ‖w‖ / D^2 ∧
          4 * ‖w‖ / D^2 < 4 * δ / D^2 ∧ 4 * δ / D^2 ≤ m / 2) ∧
        (w = 0 → ψ w = p) ∧ ‖ψ w - p‖ < m / 2 := by
    let t := I * p / (p + 2)
    let D := ‖I - t‖
    let δ := min (D / 2) (m * D^2 / 8)
    let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
    have hD : 0 < D := norm_pos_iff.mpr (rational_inverse.1 p hp).2.1
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨hD, hδ, ?_⟩
    intro w hw
    have hhalf : δ ≤ D / 2 := min_le_left _ _
    have hmarg : δ ≤ m * D^2 / 8 := min_le_right _ _
    have hrev := norm_sub_norm_le (I - t) w
    have hdist : D / 2 < ‖I - t - w‖ := by change D - ‖w‖ ≤ _ at hrev; linarith
    have hden : 0 < ‖I - t - w‖ := lt_trans (by positivity) hdist
    have hpole : w ≠ I - t := by
      intro h
      have hh : I - t - w = 0 := by rw [h]; ring
      rw [hh, norm_zero] at hden
      exact (lt_irrefl _ hden)
    have hchain : w ≠ 0 → ‖ψ w - p‖ < 4 * ‖w‖ / D^2 ∧
        4 * ‖w‖ / D^2 < 4 * δ / D^2 ∧ 4 * δ / D^2 ≤ m / 2 := by
      intro hn
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hn
      have he : ‖ψ w - p‖ = 2 * ‖w‖ / (‖I - t - w‖ * D) := by
        rw [displacement_identity p w hp hpole]
        simp only [norm_div, norm_mul, Complex.norm_I, norm_ofNat, mul_one]
        rfl
      have hfirst : ‖ψ w - p‖ < 4 * ‖w‖ / D^2 := by
        rw [he]
        calc
          2 * ‖w‖ / (‖I - t - w‖ * D) < 2 * ‖w‖ / (D^2 / 2) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
          _ = 4 * ‖w‖ / D^2 := by field_simp; ring
      refine ⟨hfirst, (div_lt_div_iff_of_pos_right (sq_pos_of_pos hD)).mpr (by linarith), ?_⟩
      apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
      nlinarith
    have hzero : w = 0 → ψ w = p := by
      intro h
      subst w
      exact (centered_inverse p hp).1
    refine ⟨hdist, by positivity, hpole, hchain, hzero, ?_⟩
    by_cases hn : w = 0
    · change ‖ψ w - p‖ < m / 2
      rw [hzero hn, sub_self, norm_zero]
      positivity
    · exact (hchain hn).1.trans_le ((hchain hn).2.1.le.trans (hchain hn).2.2)
  have circle_sign (z w t : ℂ) (hz : z + 2 ≠ 0) (ht : t.im = 0)
      (he : I * z / (z + 2) = t + w) :
      ‖z + 1‖^2 - 1 = ‖z + 2‖^2 * w.im ∧
      (w.im = 0 → ‖z + 1‖ = 1) ∧ (w.im < 0 → ‖z + 1‖ < 1) := by
    have him : (I * z / (z + 2)).im = w.im := by rw [he, Complex.add_im, ht, zero_add]
    have hh := rational_im z hz
    refine ⟨?_, ?_, ?_⟩
    · have heq := (eq_div_iff (ne_of_gt hh.1)).mp hh.2.1
      rw [him] at heq
      nlinarith [heq]
    · intro h
      exact hh.2.2.2.1.mp (him.trans h)
    · intro h
      exact hh.2.2.2.2.mp (him.trans_lt h)
  let t := I * p / (p + 2)
  let m := min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im
  let D := ‖I - t‖
  let δ := min (D / 2) (m * D^2 / 8)
  let χ := fun z : ℂ => I * z / (z + 2) - t
  let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
  obtain ⟨hp, ht, _, _⟩ := real_center p hi hc
  have hm := (source_margins p hl hr hi).1
  obtain ⟨_, _, hest⟩ := target_estimate p hp m hm
  have hinv := centered_inverse p hp
  have hsource := source_membership p hl hr hi hc
  have hall : ∀ w : ℂ, ‖w‖ < δ →
      χ (ψ w) = w ∧ (I * ψ w / (ψ w + 2)).im = w.im ∧
      ‖ψ w + 1‖^2 - 1 = ‖ψ w + 2‖^2 * w.im ∧ (ψ w ∈ T ↔ 0 < w.im) := by
    intro w hw
    obtain ⟨_, _, hpole, _, _, hdisp⟩ := hest w hw
    have hn := hinv.2.2.1 w hpole
    have he : I * ψ w / (ψ w + 2) = t + w := by
      have hh : I * ψ w / (ψ w + 2) - t = w := hn.2.2
      linear_combination hh
    have him : (I * ψ w / (ψ w + 2)).im = w.im := by
      rw [he, Complex.add_im, ht, zero_add]
    have hmem := (hsource (ψ w) hdisp).2
    change (ψ w ∈ T ↔ 0 < (χ (ψ w)).im) at hmem
    have hchi : χ (ψ w) = w := hn.2.2
    rw [hchi] at hmem
    exact ⟨hn.2.2, him, (circle_sign (ψ w) w t hn.2.1 ht he).1, hmem⟩
  refine ⟨hall, (fun w hw => (hall w hw.1).2.2.2.mpr hw.2), ?_, ?_⟩
  · intro u hu
    have hw : ‖(u : ℂ)‖ < δ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hu
    have hh := hall (u : ℂ) hw
    have hden := (hinv.2.2.1 (u : ℂ) (hest (u : ℂ) hw).2.2.1).2.1
    have hn := (rational_im (ψ (u : ℂ)) hden).2.2.2.1.mp
      (hh.2.1.trans (Complex.ofReal_im u))
    refine ⟨hn, ?_⟩
    intro h
    have hiu := hh.2.2.2.mp h
    simp only [Complex.ofReal_im] at hiu
    exact (lt_irrefl 0) hiu
  · intro w hw hiw
    have hh := hall w hw
    have hden := (hinv.2.2.1 w (hest w hw).2.2.1).2.1
    have hn := (rational_im (ψ w) hden).2.2.2.2.mp (hh.2.1.trans_lt hiw)
    refine ⟨hn, ?_⟩
    intro h
    exact (not_lt_of_ge hiw.le) (hh.2.2.2.mp h)

/-- Every open circular-side point has the explicit rational chart centered
at its real rational coordinate. Positive source margins and the quantitative
target displacement preserve all triangle inequalities except the circle sign,
which is exactly the sign of the target imaginary part. Natural-domain inverse
identities and quotient regularity retain both poles and nonzero derivatives;
restricting the target natural domain gives whole-ball analyticity and continuity.
This is a local chart receipt, not a global analytic realization
(P13–39,72–141; R1–R6,C1–C5). -/
theorem chart_properties (p : ℂ) (hl : a < p.re) (hr : p.re < -1 / 2)
    (hi : 0 < p.im) (hc : ‖p + 1‖ = 1) :
  let t := I * p / (p + 2)
  let m := min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im
  let D := ‖I - t‖
  let r := m / 2
  let δ := min (D / 2) (m * D^2 / 8)
  let χ := fun z : ℂ => I * z / (z + 2) - t
  let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
  (p + 2 ≠ 0 ∧ t.im = 0 ∧ I - t ≠ 0 ∧ 0 < m ∧ 0 < D ∧ 0 < r ∧ 0 < δ) ∧
  (ψ 0 = p ∧ χ p = 0 ∧
    (∀ w : ℂ, w ≠ I - t → I - t - w ≠ 0 ∧ ψ w + 2 ≠ 0 ∧ χ (ψ w) = w) ∧
    (∀ z : ℂ, z ≠ -2 → z + 2 ≠ 0 ∧ χ z ≠ I - t ∧ ψ (χ z) = z)) ∧
  (IsOpen {z : ℂ | z ≠ -2} ∧ IsOpen {w : ℂ | w ≠ I - t} ∧
    AnalyticOnNhd ℂ χ {z : ℂ | z ≠ -2} ∧ ContinuousOn χ {z : ℂ | z ≠ -2} ∧
    AnalyticOnNhd ℂ ψ {w : ℂ | w ≠ I - t} ∧ ContinuousOn ψ {w : ℂ | w ≠ I - t} ∧
    (∀ z : ℂ, z ≠ -2 → HasDerivAt χ (2 * I / (z + 2)^2) z ∧
      deriv χ z = 2 * I / (z + 2)^2 ∧ deriv χ z ≠ 0) ∧
    (∀ w : ℂ, w ≠ I - t → HasDerivAt ψ (2 * I / (I - t - w)^2) w ∧
      deriv ψ w = 2 * I / (I - t - w)^2 ∧ deriv ψ w ≠ 0)) ∧
  (∀ z : ℂ, ‖z - p‖ < r →
    p.re - r < z.re ∧ a + m / 2 ≤ p.re - r ∧ a < a + m / 2 ∧
    z.re < p.re + r ∧ p.re + r ≤ (-1 / 2 : ℝ) - m / 2 ∧ (-1 / 2 : ℝ) - m / 2 < -1 / 2 ∧
    p.im - r < z.im ∧ m / 2 ≤ p.im - r ∧ 0 < m / 2 ∧ z + 2 ≠ 0) ∧
  (∀ z : ℂ, ‖z - p‖ < r → (χ z).im = (I * z / (z + 2)).im ∧
    (z ∈ T ↔ 0 < (χ z).im)) ∧
  (∀ w : ℂ, ‖w‖ < δ →
    D / 2 < ‖I - t - w‖ ∧ 0 < D / 2 ∧ I - t - w ≠ 0 ∧
    w ≠ I - t ∧ ψ w + 2 ≠ 0 ∧ ‖ψ w - p‖ < r ∧
    p.re - r < (ψ w).re ∧ a + m / 2 ≤ p.re - r ∧ a < a + m / 2 ∧
    (ψ w).re < p.re + r ∧ p.re + r ≤ (-1 / 2 : ℝ) - m / 2 ∧ (-1 / 2 : ℝ) - m / 2 < -1 / 2 ∧
    p.im - r < (ψ w).im ∧ m / 2 ≤ p.im - r ∧ 0 < m / 2) ∧
  ((∀ w : ℂ, ‖w‖ < δ →
    χ (ψ w) = w ∧ (I * ψ w / (ψ w + 2)).im = w.im ∧
    ‖ψ w + 1‖^2 - 1 = ‖ψ w + 2‖^2 * w.im ∧ (ψ w ∈ T ↔ 0 < w.im)) ∧
  Set.MapsTo ψ {w : ℂ | ‖w‖ < δ ∧ 0 < w.im} T ∧
  (∀ u : ℝ, |u| < δ → ‖ψ (u : ℂ) + 1‖ = 1 ∧ ψ (u : ℂ) ∉ T) ∧
  (∀ w : ℂ, ‖w‖ < δ → w.im < 0 → ‖ψ w + 1‖ < 1 ∧ ψ w ∉ T)) ∧
  AnalyticOnNhd ℂ ψ (Metric.ball 0 δ) ∧ ContinuousOn ψ (Metric.ball 0 δ) := by
  have rational_im (z : ℂ) (hz : z + 2 ≠ 0) :
      0 < ‖z + 2‖ ^ 2 ∧
      (I * z / (z + 2)).im = (‖z + 1‖ ^ 2 - 1) / ‖z + 2‖ ^ 2 ∧
      (0 < (I * z / (z + 2)).im ↔ 1 < ‖z + 1‖) ∧
      ((I * z / (z + 2)).im = 0 ↔ ‖z + 1‖ = 1) ∧
      ((I * z / (z + 2)).im < 0 ↔ ‖z + 1‖ < 1) := by
    have hp : 0 < ‖z + 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have he : (I * z / (z + 2)).im = (‖z + 1‖ ^ 2 - 1) / ‖z + 2‖ ^ 2 := by
      simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_add, add_zero,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    refine ⟨hp, he, ?_, ?_, ?_⟩
    · rw [he, lt_div_iff₀ hp]
      have hn := norm_nonneg (z + 1)
      constructor <;> intro h <;> nlinarith
    · rw [he, div_eq_zero_iff]
      have hn := norm_nonneg (z + 1)
      constructor
      · intro h
        rcases h with h | h
        · nlinarith
        · exact (ne_of_gt hp h).elim
      · intro h
        left
        rw [h]
        norm_num
    · rw [he, div_lt_iff₀ hp]
      have hn := norm_nonneg (z + 1)
      constructor <;> intro h <;> nlinarith
  have rational_inverse :
      (∀ z : ℂ, z + 2 ≠ 0 →
        I - I * z / (z + 2) = 2 * I / (z + 2) ∧
        I - I * z / (z + 2) ≠ 0 ∧
        2 * (I * z / (z + 2)) / (I - I * z / (z + 2)) = z) ∧
      (∀ v : ℂ, I - v ≠ 0 →
        2 * v / (I - v) + 2 = 2 * I / (I - v) ∧
        2 * v / (I - v) + 2 ≠ 0 ∧
        I * (2 * v / (I - v)) / (2 * v / (I - v) + 2) = v) := by
    have hn : (2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    constructor
    · intro z hz
      have he : I - I * z / (z + 2) = 2 * I / (z + 2) := by field_simp; ring
      refine ⟨he, he ▸ div_ne_zero hn hz, ?_⟩
      rw [he]
      field_simp
    · intro v hv
      have he : 2 * v / (I - v) + 2 = 2 * I / (I - v) := by field_simp; ring
      refine ⟨he, he ▸ div_ne_zero hn hv, ?_⟩
      rw [he]
      field_simp
  have real_center (p : ℂ) (hi : 0 < p.im) (hc : ‖p + 1‖ = 1) :
      p + 2 ≠ 0 ∧ (I * p / (p + 2)).im = 0 ∧
      I - I * p / (p + 2) ≠ 0 ∧ 0 < ‖I - I * p / (p + 2)‖ := by
    have hp : p + 2 ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      norm_num at hh
      linarith
    have ht := (rational_im p hp).2.2.2.1.mpr hc
    have hden : I - I * p / (p + 2) ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      simp only [Complex.sub_im, Complex.I_im, Complex.zero_im, ht] at hh
      norm_num at hh
    exact ⟨hp, ht, hden, norm_pos_iff.mpr hden⟩
  have centered_inverse (p : ℂ) (hp : p + 2 ≠ 0) :
      let t := I * p / (p + 2)
      let χ := fun z : ℂ => I * z / (z + 2) - t
      let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
      ψ 0 = p ∧ χ p = 0 ∧
      (∀ w : ℂ, w ≠ I - t → I - t - w ≠ 0 ∧ ψ w + 2 ≠ 0 ∧ χ (ψ w) = w) ∧
      (∀ z : ℂ, z ≠ -2 → z + 2 ≠ 0 ∧ χ z ≠ I - t ∧ ψ (χ z) = z) := by
    dsimp only
    refine ⟨by simpa using (rational_inverse.1 p hp).2.2, sub_self _, ?_, ?_⟩
    · intro w hw
      have hd : I - (I * p / (p + 2) + w) ≠ 0 := by intro h; apply hw; linear_combination -h
      have hd' : I - I * p / (p + 2) - w ≠ 0 := by simpa only [sub_add_eq_sub_sub] using hd
      have hh := rational_inverse.2 (I * p / (p + 2) + w) hd
      exact ⟨hd', hh.2.1, by rw [hh.2.2]; ring⟩
    · intro z hz
      have hd : z + 2 ≠ 0 := by intro h; apply hz; linear_combination h
      have hh := rational_inverse.1 z hd
      refine ⟨hd, ?_, ?_⟩
      · intro h
        apply hh.2.1
        linear_combination -h
      · have he : I * p / (p + 2) + (I * z / (z + 2) - I * p / (p + 2)) =
            I * z / (z + 2) := by ring
        rw [he]
        exact hh.2.2
  have rational_regular (t : ℂ) :
      let χ := fun z : ℂ => I * z / (z + 2) - t
      let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
      IsOpen {z : ℂ | z ≠ -2} ∧ IsOpen {w : ℂ | w ≠ I - t} ∧
      AnalyticOnNhd ℂ χ {z : ℂ | z ≠ -2} ∧ ContinuousOn χ {z : ℂ | z ≠ -2} ∧
      AnalyticOnNhd ℂ ψ {w : ℂ | w ≠ I - t} ∧ ContinuousOn ψ {w : ℂ | w ≠ I - t} ∧
      (∀ z : ℂ, z ≠ -2 → HasDerivAt χ (2 * I / (z + 2)^2) z ∧
        deriv χ z = 2 * I / (z + 2)^2 ∧ deriv χ z ≠ 0) ∧
      (∀ w : ℂ, w ≠ I - t → HasDerivAt ψ (2 * I / (I - t - w)^2) w ∧
        deriv ψ w = 2 * I / (I - t - w)^2 ∧ deriv ψ w ≠ 0) := by
    dsimp only
    have ha : AnalyticOnNhd ℂ (fun z : ℂ => I * z / (z + 2) - t) {z : ℂ | z ≠ -2} := by
      intro z hz
      have hd : z + 2 ≠ 0 := by intro h; apply hz; linear_combination h
      exact ((analyticAt_const.mul analyticAt_id).div
        (analyticAt_id.add analyticAt_const) hd).sub analyticAt_const
    have hb : AnalyticOnNhd ℂ (fun w : ℂ => 2 * (t + w) / (I - (t + w))) {w : ℂ | w ≠ I - t} := by
      intro w hw
      have hd : I - (t + w) ≠ 0 := by intro h; apply hw; linear_combination -h
      exact (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
        (analyticAt_const.sub (analyticAt_const.add analyticAt_id)) hd
    refine ⟨isClosed_singleton.isOpen_compl, isClosed_singleton.isOpen_compl,
      ha, ha.continuousOn, hb, hb.continuousOn, ?_, ?_⟩
    · intro z hz
      have hd : z + 2 ≠ 0 := by intro h; apply hz; linear_combination h
      have he : (I * (z + 2) - I * z * 1) / (z + 2)^2 = 2 * I / (z + 2)^2 := by congr 1; ring
      have hf : HasDerivAt (fun z : ℂ => I * z / (z + 2) - t) (2 * I / (z + 2)^2) z := by
        convert (((hasDerivAt_const_mul I).fun_div ((hasDerivAt_id z).add_const 2) hd).sub_const t) using 1 <;>
          first | rfl | simp only [id_eq, he]
      refine ⟨hf, hf.deriv, ?_⟩
      rw [hf.deriv]
      exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero _ hd)
    · intro w hw
      have hd : I - (t + w) ≠ 0 := by intro h; apply hw; linear_combination -h
      have he : ((2 : ℂ) * (I - (t + w)) - 2 * (t + w) * (-1)) /
          (I - (t + w))^2 = 2 * I / (I - t - w)^2 := by
        rw [sub_add_eq_sub_sub]; congr 1; ring
      have hf : HasDerivAt (fun w : ℂ => 2 * (t + w) / (I - (t + w)))
          (2 * I / (I - t - w)^2) w := by
        have hn : HasDerivAt (fun w : ℂ => 2 * (t + w)) 2 w := by
          simpa using ((hasDerivAt_id w).const_add t).const_mul (2 : ℂ)
        have hh : HasDerivAt (fun w : ℂ => I - (t + w)) (-1) w :=
          ((hasDerivAt_id w).const_add t).const_sub I
        convert hn.fun_div hh hd using 1 <;> first | rfl | exact he.symm
      refine ⟨hf, hf.deriv, ?_⟩
      rw [hf.deriv]
      exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (pow_ne_zero _ (by simpa only [sub_add_eq_sub_sub] using hd))
  have displacement_identity (p w : ℂ) (hp : p + 2 ≠ 0)
      (hw : w ≠ I - I * p / (p + 2)) :
      let t := I * p / (p + 2)
      2 * (t + w) / (I - (t + w)) - p =
        2 * I * w / ((I - t - w) * (I - t)) := by
    dsimp only
    have ht := (rational_inverse.1 p hp).2.1
    have hw' : I - (I * p / (p + 2) + w) ≠ 0 := by intro h; apply hw; linear_combination -h
    have hId : I - (I * p / (p + 2) + w) = I - I * p / (p + 2) - w := by ring
    have hgeneric (s : ℂ) (hs : I - s ≠ 0) (hsw : I - s - w ≠ 0) :
        2 * (s + w) / (I - s - w) - 2 * s / (I - s) =
          2 * I * w / ((I - s - w) * (I - s)) := by
      field_simp
      ring
    calc
      _ = 2 * (I * p / (p + 2) + w) / (I - (I * p / (p + 2) + w)) -
          2 * (I * p / (p + 2)) / (I - I * p / (p + 2)) := by
        rw [(rational_inverse.1 p hp).2.2]
      _ = _ := by
        rw [hId]
        exact hgeneric _ ht (by simpa only [hId] using hw')
  have target_estimate (p : ℂ) (hp : p + 2 ≠ 0) (m : ℝ) (hm : 0 < m) :
      let t := I * p / (p + 2)
      let D := ‖I - t‖
      let δ := min (D / 2) (m * D^2 / 8)
      let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
      0 < D ∧ 0 < δ ∧
      ∀ w : ℂ, ‖w‖ < δ →
        D / 2 < ‖I - t - w‖ ∧ 0 < D / 2 ∧ w ≠ I - t ∧
        (w ≠ 0 → ‖ψ w - p‖ < 4 * ‖w‖ / D^2 ∧
          4 * ‖w‖ / D^2 < 4 * δ / D^2 ∧ 4 * δ / D^2 ≤ m / 2) ∧
        (w = 0 → ψ w = p) ∧ ‖ψ w - p‖ < m / 2 := by
    let t := I * p / (p + 2)
    let D := ‖I - t‖
    let δ := min (D / 2) (m * D^2 / 8)
    let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
    have hD : 0 < D := norm_pos_iff.mpr (rational_inverse.1 p hp).2.1
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨hD, hδ, ?_⟩
    intro w hw
    have hhalf : δ ≤ D / 2 := min_le_left _ _
    have hmarg : δ ≤ m * D^2 / 8 := min_le_right _ _
    have hrev := norm_sub_norm_le (I - t) w
    have hdist : D / 2 < ‖I - t - w‖ := by change D - ‖w‖ ≤ _ at hrev; linarith
    have hden : 0 < ‖I - t - w‖ := lt_trans (by positivity) hdist
    have hpole : w ≠ I - t := by
      intro h
      have hh : I - t - w = 0 := by rw [h]; ring
      rw [hh, norm_zero] at hden
      exact (lt_irrefl _ hden)
    have hchain : w ≠ 0 → ‖ψ w - p‖ < 4 * ‖w‖ / D^2 ∧
        4 * ‖w‖ / D^2 < 4 * δ / D^2 ∧ 4 * δ / D^2 ≤ m / 2 := by
      intro hn
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hn
      have he : ‖ψ w - p‖ = 2 * ‖w‖ / (‖I - t - w‖ * D) := by
        rw [displacement_identity p w hp hpole]
        simp only [norm_div, norm_mul, Complex.norm_I, norm_ofNat, mul_one]
        rfl
      have hfirst : ‖ψ w - p‖ < 4 * ‖w‖ / D^2 := by
        rw [he]
        calc
          2 * ‖w‖ / (‖I - t - w‖ * D) < 2 * ‖w‖ / (D^2 / 2) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
          _ = 4 * ‖w‖ / D^2 := by field_simp; ring
      refine ⟨hfirst, (div_lt_div_iff_of_pos_right (sq_pos_of_pos hD)).mpr (by linarith), ?_⟩
      apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
      nlinarith
    have hzero : w = 0 → ψ w = p := by
      intro h
      subst w
      exact (centered_inverse p hp).1
    refine ⟨hdist, by positivity, hpole, hchain, hzero, ?_⟩
    by_cases hn : w = 0
    · change ‖ψ w - p‖ < m / 2
      rw [hzero hn, sub_self, norm_zero]
      positivity
    · exact (hchain hn).1.trans_le ((hchain hn).2.1.le.trans (hchain hn).2.2)
  let t := I * p / (p + 2)
  let m := min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im
  let D := ‖I - t‖
  let r := m / 2
  let δ := min (D / 2) (m * D^2 / 8)
  let χ := fun z : ℂ => I * z / (z + 2) - t
  let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
  obtain ⟨hp, ht, hden, hD⟩ := real_center p hi hc
  obtain ⟨hm, hrad, hsource⟩ := source_margins p hl hr hi
  have hinv := centered_inverse p hp
  have hreg := rational_regular t
  obtain ⟨_, hδ, hest⟩ := target_estimate p hp m hm
  have htar : (∀ w : ℂ, ‖w‖ < δ →
    D / 2 < ‖I - t - w‖ ∧ 0 < D / 2 ∧ I - t - w ≠ 0 ∧
    w ≠ I - t ∧ ψ w + 2 ≠ 0 ∧ ‖ψ w - p‖ < r ∧
    p.re - r < (ψ w).re ∧ a + m / 2 ≤ p.re - r ∧ a < a + m / 2 ∧
    (ψ w).re < p.re + r ∧ p.re + r ≤ (-1 / 2 : ℝ) - m / 2 ∧ (-1 / 2 : ℝ) - m / 2 < -1 / 2 ∧
    p.im - r < (ψ w).im ∧ m / 2 ≤ p.im - r ∧ 0 < m / 2) := by
    intro w hw
    obtain ⟨hbound, hhalf, hpole, _, _, hdisp⟩ := hest w hw
    have hs := hsource (ψ w) hdisp
    have hnatural := hinv.2.2.1 w hpole
    exact ⟨hbound, hhalf, hnatural.1, hpole, hnatural.2.1, hdisp,
      hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1⟩
  have hsub : Metric.ball (0 : ℂ) δ ⊆ {w : ℂ | w ≠ I - t} := by
    intro w hw
    exact (hest w (by simpa only [Metric.mem_ball, dist_zero_right] using hw)).2.2.1
  exact ⟨⟨hp, ht, hden, hm, hD, hrad, hδ⟩, hinv, hreg, hsource,
    source_membership p hl hr hi hc, htar, target_membership p hl hr hi hc,
    hreg.2.2.2.2.1.mono hsub, hreg.2.2.2.2.2.1.mono hsub⟩

open scoped ComplexConjugate Topology

/-- The rational chart is analytic and continuous on its positive target ball,
maps upper points into the triangle and excludes real points. With the supplied
arbitrary disc homeomorphism and holomorphic representative, these are exactly
the hypotheses of general half-chart reflection at zero (P143–152; C6). -/
private theorem reflection_application (p : ℂ) (hl : a < p.re) (hr : p.re < -1 / 2)
    (hi : 0 < p.im) (hc : ‖p + 1‖ = 1)
    (e : T ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : T, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f T) :
  let t := I * p / (p + 2)
  let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
    ∃ η > 0, ∃ H : ℂ → ℂ,
    AnalyticOnNhd ℂ H (Metric.ball 0 η) ∧
    Set.EqOn H (f ∘ ψ) (Metric.ball 0 η ∩ {w : ℂ | 0 < w.im}) ∧
    Set.EqOn H (fun w => (conj (f (ψ (conj w))))⁻¹)
      (Metric.ball 0 η ∩ {w : ℂ | w.im < 0}) ∧
    (∀ u : ℝ, (u : ℂ) ∈ Metric.ball 0 η → ‖H (u : ℂ)‖ = 1) ∧
    HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 ↔ 0 < w.im := by
  let t := I * p / (p + 2)
  let m := min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im
  let D := ‖I - t‖
  let r := m / 2
  let δ := min (D / 2) (m * D^2 / 8)
  let χ := fun z : ℂ => I * z / (z + 2) - t
  let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
  obtain ⟨hpos, _, _, _, _, _, hmem, ha, hcont⟩ :=
    W4W1.NativeCircleSide.chart_properties p hl hr hi hc
  have hδ : 0 < δ := hpos.2.2.2.2.2.2
  have hup : Metric.ball (0 : ℂ) δ ∩ {w : ℂ | 0 < w.im} =
      {w : ℂ | ‖w‖ < δ ∧ 0 < w.im} := by
    ext w
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
  exact RiemannBoundary.exists_conformal_extension_discHomeomorph_in_half_chart
    e he Metric.isOpen_ball hf
    (ha.differentiableOn.mono Set.inter_subset_left)
    (hcont.mono Set.inter_subset_left) (hup ▸ hmem.2.1)
    (fun u hu => (hmem.2.2.1 u (by simpa only [Metric.mem_ball, dist_zero_right,
      Complex.norm_real, Real.norm_eq_abs] using hu)).2)
    (x := 0) (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hδ)

/-- Reflection supplies a germ for any admissible circle point and any supplied
disc representative. Choose a side-equivalence radius q at most eta. Unit norm
at zero and continuity of H-H(0) give k0 with difference norm below one half;
on k=min(k0,eta)/2 reverse triangle gives norm H greater than one half.
The common radius epsilon=min(min(min(delta,eta),q),k)/2 preserves every
target-ball chart and germ field. The original source radius r, displacement
bound by r, and natural pole-complement statements remain unchanged.
Conjugating a lower point gives an upper point in this same ball, so membership,
agreement and H nonzero prove both reflected denominators nonzero. Finally the
side equivalence and upper mapping/agreement give the complete source triple.
This local universal receipt makes no global analytic realization claim
(P41–58,143–174; S1–S5,C7). -/
theorem exists_reflected_germ (p : ℂ) (hl : a < p.re) (hr : p.re < -1 / 2)
    (hi : 0 < p.im) (hc : ‖p + 1‖ = 1)
    (e : T ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : T, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f T) :
  let t := I * p / (p + 2)
  let m := min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im
  let D := ‖I - t‖
  let r := m / 2
  let δ := min (D / 2) (m * D^2 / 8)
  let χ := fun z : ℂ => I * z / (z + 2) - t
  let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
  ∃ ε > 0, ε ≤ δ ∧ ∃ H : ℂ → ℂ,
  ((p + 2 ≠ 0 ∧ t.im = 0 ∧ I - t ≠ 0 ∧ 0 < m ∧ 0 < D ∧ 0 < r ∧ 0 < δ) ∧
  (ψ 0 = p ∧ χ p = 0 ∧
    (∀ w : ℂ, w ≠ I - t → I - t - w ≠ 0 ∧ ψ w + 2 ≠ 0 ∧ χ (ψ w) = w) ∧
    (∀ z : ℂ, z ≠ -2 → z + 2 ≠ 0 ∧ χ z ≠ I - t ∧ ψ (χ z) = z)) ∧
  (IsOpen {z : ℂ | z ≠ -2} ∧ IsOpen {w : ℂ | w ≠ I - t} ∧
    AnalyticOnNhd ℂ χ {z : ℂ | z ≠ -2} ∧ ContinuousOn χ {z : ℂ | z ≠ -2} ∧
    AnalyticOnNhd ℂ ψ {w : ℂ | w ≠ I - t} ∧ ContinuousOn ψ {w : ℂ | w ≠ I - t} ∧
    (∀ z : ℂ, z ≠ -2 → HasDerivAt χ (2 * I / (z + 2)^2) z ∧
      deriv χ z = 2 * I / (z + 2)^2 ∧ deriv χ z ≠ 0) ∧
    (∀ w : ℂ, w ≠ I - t → HasDerivAt ψ (2 * I / (I - t - w)^2) w ∧
      deriv ψ w = 2 * I / (I - t - w)^2 ∧ deriv ψ w ≠ 0)) ∧
  (∀ z : ℂ, ‖z - p‖ < r →
    p.re - r < z.re ∧ a + m / 2 ≤ p.re - r ∧ a < a + m / 2 ∧
    z.re < p.re + r ∧ p.re + r ≤ (-1 / 2 : ℝ) - m / 2 ∧ (-1 / 2 : ℝ) - m / 2 < -1 / 2 ∧
    p.im - r < z.im ∧ m / 2 ≤ p.im - r ∧ 0 < m / 2 ∧ z + 2 ≠ 0) ∧
  (∀ z : ℂ, ‖z - p‖ < r → (χ z).im = (I * z / (z + 2)).im ∧
    (z ∈ T ↔ 0 < (χ z).im)) ∧
  (∀ w : ℂ, ‖w‖ < ε →
    D / 2 < ‖I - t - w‖ ∧ 0 < D / 2 ∧ I - t - w ≠ 0 ∧
    w ≠ I - t ∧ ψ w + 2 ≠ 0 ∧ ‖ψ w - p‖ < r ∧
    p.re - r < (ψ w).re ∧ a + m / 2 ≤ p.re - r ∧ a < a + m / 2 ∧
    (ψ w).re < p.re + r ∧ p.re + r ≤ (-1 / 2 : ℝ) - m / 2 ∧ (-1 / 2 : ℝ) - m / 2 < -1 / 2 ∧
    p.im - r < (ψ w).im ∧ m / 2 ≤ p.im - r ∧ 0 < m / 2) ∧
  ((∀ w : ℂ, ‖w‖ < ε →
    χ (ψ w) = w ∧ (I * ψ w / (ψ w + 2)).im = w.im ∧
    ‖ψ w + 1‖^2 - 1 = ‖ψ w + 2‖^2 * w.im ∧ (ψ w ∈ T ↔ 0 < w.im)) ∧
  Set.MapsTo ψ {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} T ∧
  (∀ u : ℝ, |u| < ε → ‖ψ (u : ℂ) + 1‖ = 1 ∧ ψ (u : ℂ) ∉ T) ∧
  (∀ w : ℂ, ‖w‖ < ε → w.im < 0 → ‖ψ w + 1‖ < 1 ∧ ψ w ∉ T)) ∧
  AnalyticOnNhd ℂ ψ (Metric.ball 0 ε) ∧ ContinuousOn ψ (Metric.ball 0 ε)) ∧
  (AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
    Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) ∧
    Set.EqOn H (fun w => (conj (f (ψ (conj w))))⁻¹)
      (Metric.ball 0 ε ∩ {w : ℂ | w.im < 0}) ∧
    (∀ u : ℝ, (u : ℂ) ∈ Metric.ball 0 ε → ‖H (u : ℂ)‖ = 1) ∧
    HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, H w ≠ 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, w.im < 0 →
      f (ψ (conj w)) ≠ 0 ∧ conj (f (ψ (conj w))) ≠ 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
      0 < w.im ∧ ψ w ∈ T ∧ H w = f (ψ w))) := by
  have side_radius (H : ℂ → ℂ) (η : ℝ) (hη : 0 < η)
      (hs : ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 ↔ 0 < w.im) :
      ∃ q > 0, q ≤ η ∧ ∀ w ∈ Metric.ball (0 : ℂ) q, ‖H w‖ < 1 ↔ 0 < w.im := by
    obtain ⟨q₀, hq₀, hside⟩ := Metric.eventually_nhds_iff_ball.mp hs
    exact ⟨min q₀ η, lt_min hq₀ hη, min_le_right _ _,
      fun w hw => hside w (Metric.ball_subset_ball (min_le_left _ _) hw)⟩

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
  have restricted_chart (p : ℂ) (hl : a < p.re) (hr : p.re < -1 / 2)
      (hi : 0 < p.im) (hc : ‖p + 1‖ = 1)
      (ε : ℝ) (hε : ε ≤ min (‖I - I * p / (p + 2)‖ / 2)
        (min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im * ‖I - I * p / (p + 2)‖^2 / 8)) :
    let t := I * p / (p + 2)
    let m := min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im
    let D := ‖I - t‖
    let r := m / 2
    let δ := min (D / 2) (m * D^2 / 8)
    let χ := fun z : ℂ => I * z / (z + 2) - t
    let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
    (p + 2 ≠ 0 ∧ t.im = 0 ∧ I - t ≠ 0 ∧ 0 < m ∧ 0 < D ∧ 0 < r ∧ 0 < δ) ∧
    (ψ 0 = p ∧ χ p = 0 ∧
      (∀ w : ℂ, w ≠ I - t → I - t - w ≠ 0 ∧ ψ w + 2 ≠ 0 ∧ χ (ψ w) = w) ∧
      (∀ z : ℂ, z ≠ -2 → z + 2 ≠ 0 ∧ χ z ≠ I - t ∧ ψ (χ z) = z)) ∧
    (IsOpen {z : ℂ | z ≠ -2} ∧ IsOpen {w : ℂ | w ≠ I - t} ∧
      AnalyticOnNhd ℂ χ {z : ℂ | z ≠ -2} ∧ ContinuousOn χ {z : ℂ | z ≠ -2} ∧
      AnalyticOnNhd ℂ ψ {w : ℂ | w ≠ I - t} ∧ ContinuousOn ψ {w : ℂ | w ≠ I - t} ∧
      (∀ z : ℂ, z ≠ -2 → HasDerivAt χ (2 * I / (z + 2)^2) z ∧
        deriv χ z = 2 * I / (z + 2)^2 ∧ deriv χ z ≠ 0) ∧
      (∀ w : ℂ, w ≠ I - t → HasDerivAt ψ (2 * I / (I - t - w)^2) w ∧
        deriv ψ w = 2 * I / (I - t - w)^2 ∧ deriv ψ w ≠ 0)) ∧
    (∀ z : ℂ, ‖z - p‖ < r →
      p.re - r < z.re ∧ a + m / 2 ≤ p.re - r ∧ a < a + m / 2 ∧
      z.re < p.re + r ∧ p.re + r ≤ (-1 / 2 : ℝ) - m / 2 ∧ (-1 / 2 : ℝ) - m / 2 < -1 / 2 ∧
      p.im - r < z.im ∧ m / 2 ≤ p.im - r ∧ 0 < m / 2 ∧ z + 2 ≠ 0) ∧
    (∀ z : ℂ, ‖z - p‖ < r → (χ z).im = (I * z / (z + 2)).im ∧
      (z ∈ T ↔ 0 < (χ z).im)) ∧
    (∀ w : ℂ, ‖w‖ < ε →
      D / 2 < ‖I - t - w‖ ∧ 0 < D / 2 ∧ I - t - w ≠ 0 ∧
      w ≠ I - t ∧ ψ w + 2 ≠ 0 ∧ ‖ψ w - p‖ < r ∧
      p.re - r < (ψ w).re ∧ a + m / 2 ≤ p.re - r ∧ a < a + m / 2 ∧
      (ψ w).re < p.re + r ∧ p.re + r ≤ (-1 / 2 : ℝ) - m / 2 ∧ (-1 / 2 : ℝ) - m / 2 < -1 / 2 ∧
      p.im - r < (ψ w).im ∧ m / 2 ≤ p.im - r ∧ 0 < m / 2) ∧
    ((∀ w : ℂ, ‖w‖ < ε →
      χ (ψ w) = w ∧ (I * ψ w / (ψ w + 2)).im = w.im ∧
      ‖ψ w + 1‖^2 - 1 = ‖ψ w + 2‖^2 * w.im ∧ (ψ w ∈ T ↔ 0 < w.im)) ∧
    Set.MapsTo ψ {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} T ∧
    (∀ u : ℝ, |u| < ε → ‖ψ (u : ℂ) + 1‖ = 1 ∧ ψ (u : ℂ) ∉ T) ∧
    (∀ w : ℂ, ‖w‖ < ε → w.im < 0 → ‖ψ w + 1‖ < 1 ∧ ψ w ∉ T)) ∧
    AnalyticOnNhd ℂ ψ (Metric.ball 0 ε) ∧ ContinuousOn ψ (Metric.ball 0 ε) := by
    obtain ⟨hpos, hinv, hreg, hsrc, hsmem, htar, hmem, ha, hcont⟩ :=
      W4W1.NativeCircleSide.chart_properties p hl hr hi hc
    refine ⟨hpos, hinv, hreg, hsrc, hsmem, (fun w hw => htar w (hw.trans_le hε)), ?_,
      ha.mono (Metric.ball_subset_ball hε), hcont.mono (Metric.ball_subset_ball hε)⟩
    exact ⟨(fun w hw => hmem.1 w (hw.trans_le hε)),
      (fun w hw => hmem.2.1 ⟨hw.1.trans_le hε, hw.2⟩),
      (fun u hu => hmem.2.2.1 u (hu.trans_le hε)),
      (fun w hw hiw => hmem.2.2.2 w (hw.trans_le hε) hiw)⟩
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
  have source_triple {H f ψ : ℂ → ℂ} {ε : ℝ} {S : Set ℂ}
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im)
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hm : Set.MapsTo ψ {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} S)
      (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) (hv : ‖H w‖ < 1) :
      0 < w.im ∧ ψ w ∈ S ∧ H w = f (ψ w) := by
    have hi := (hs w hw).mp hv
    exact ⟨hi, hm ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hw, hi⟩, hu ⟨hw, hi⟩⟩
  let t := I * p / (p + 2)
  let m := min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im
  let D := ‖I - t‖
  let r := m / 2
  let δ := min (D / 2) (m * D^2 / 8)
  let χ := fun z : ℂ => I * z / (z + 2) - t
  let ψ := fun w : ℂ => 2 * (t + w) / (I - (t + w))
  have hδ : 0 < δ := (W4W1.NativeCircleSide.chart_properties p hl hr hi hc).1.2.2.2.2.2.2
  obtain ⟨η, hη, H, ha, hu, hlow, hreal, hd, hdn, hs⟩ :=
    reflection_application p hl hr hi hc e f he hf
  obtain ⟨q, hq, hqη, hside⟩ := side_radius H η hη hs
  obtain ⟨h0, k₀, hk₀, hdiff, hk⟩ := nonzero_radius H η hη ha hreal
  let k := min k₀ η / 2
  let ε := min (min (min δ η) q) k / 2
  obtain ⟨hε, hεδ, hεη, hεq, hεk⟩ := shared_radius δ η q k hδ hη hq hk.1
  have hchart := restricted_chart p hl hr hi hc ε hεδ
  obtain ⟨haE, huE, hlE, hrE, hsE, hnE⟩ :=
    germ_restriction hεη hεq hεk ha hu hlow hreal hside hk.2.2.2
  have hm := hchart.2.2.2.2.2.2.1.2.1
  refine ⟨ε, hε, hεδ, H, hchart, haE, huE, hlE, hrE, hd, hdn,
    (fun w hw => (hnE w hw).2), ?_, hsE, ?_⟩
  · intro w hw hiw
    exact (lower_denominators huE (fun z hz => (hnE z hz).2) hm w hw hiw).2.2.2.2
  · exact source_triple hsE huE hm


/-- At an open circular-side point, every supplied disc homeomorphism and
agreeing holomorphic representative have forward and inverse boundary limits
at the same unit value H(0). Natural pole domains and distinct source and
coordinate radii are retained; no boundary extension or global realization
is asserted (P18–24,73–148; G1–G4,C1–C5). -/
theorem exists_boundary_limits (p : ℂ) (hl : a < p.re) (hr : p.re < -1 / 2)
    (hi : 0 < p.im) (hc : ‖p + 1‖ = 1)
    (e : T ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : T, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f T) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Filter.Tendsto f (𝓝[T] p) (𝓝 ζ) ∧
      Filter.Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 p) := by
  -- G1: local real-zero evaluation.
  have unit_at_zero (H : ℂ → ℂ) (ε : ℝ) (hε : 0 < ε)
      (hr : ∀ u : ℝ, (u : ℂ) ∈ Metric.ball 0 ε → ‖H (u : ℂ)‖ = 1) :
      ‖H 0‖ = 1 := by
    simpa only [Complex.ofReal_zero] using
      hr 0 (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hε)

  -- G2: retain the source radius while entering a distinct coordinate ball.
  have enter_ball {p : ℂ} {χ : ℂ → ℂ} {r ε : ℝ}
      (hr : 0 < r) (hε : 0 < ε) (hχ : ContinuousAt χ p) (hχ0 : χ p = 0) :
      ∃ s > 0, (∀ z : ℂ, ‖z - p‖ < s → ‖χ z‖ < ε) ∧
        0 < min r s / 2 ∧ min r s / 2 ≤ r ∧
        ∀ z : ℂ, ‖z - p‖ < min r s / 2 → ‖z - p‖ < r ∧ ‖χ z‖ < ε := by
    obtain ⟨s, hs, hb⟩ := Metric.continuousAt_iff.mp hχ ε hε
    have he : ∀ z : ℂ, ‖z - p‖ < s → ‖χ z‖ < ε := by
      intro z hz
      simpa only [hχ0, dist_zero_right] using hb (by simpa only [dist_eq_norm] using hz)
    have hm : 0 < min r s := lt_min hr hs
    have hqr : min r s / 2 ≤ r := (half_le_self hm.le).trans (min_le_left _ _)
    have hqs : min r s / 2 ≤ s := (half_le_self hm.le).trans (min_le_right _ _)
    exact ⟨s, hs, he, half_pos hm, hqr,
      fun z hz => ⟨lt_of_lt_of_le hz hqr, he z (lt_of_lt_of_le hz hqs)⟩⟩

  -- G3: both explicit radii/estimates and material relative composition.
  have forward_local {S : Set ℂ} {p : ℂ} {f H χ : ℂ → ℂ} {ε q : ℝ}
      (hε : 0 < ε) (hq : 0 < q) (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hχ : ContinuousAt χ p) (hχ0 : χ p = 0)
      (heq : ∀ z ∈ S, ‖z - p‖ < q → H (χ z) = f z) :
      (∀ τ > 0, ∃ η > 0,
        (∀ w : ℂ, ‖w‖ < η → ‖w‖ < ε → ‖H w - H 0‖ < τ) ∧
        0 < min η ε / 2 ∧ ∃ sτ > 0,
        (∀ z : ℂ, ‖z - p‖ < sτ → ‖χ z‖ < min η ε / 2) ∧
        0 < min q sτ / 2 ∧ min q sτ / 2 ≤ q ∧
        ∀ z ∈ S, ‖z - p‖ < min q sτ / 2 →
          ‖χ z‖ < η ∧ ‖χ z‖ < ε ∧ ‖H (χ z) - H 0‖ < τ ∧ ‖f z - H 0‖ < τ) ∧
      Filter.Tendsto f (𝓝[S] p) (𝓝 (H 0)) := by
    have hH : ContinuousAt H 0 := (ha 0 (Metric.mem_ball_self hε)).continuousAt
    constructor
    · intro τ hτ
      obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.mp hH τ hτ
      have hest : ∀ w : ℂ, ‖w‖ < η → ‖w‖ < ε → ‖H w - H 0‖ < τ := by
        intro w hw _
        simpa only [dist_eq_norm] using hb (by simpa only [dist_zero_right] using hw)
      have hmin : 0 < min η ε := lt_min hη hε
      obtain ⟨sτ, hsτ, hent, hqτ, hle, hsmall⟩ :=
        enter_ball hq (half_pos hmin) hχ hχ0
      refine ⟨η, hη, hest, half_pos hmin, sτ, hsτ, hent, hqτ, hle, ?_⟩
      intro z hz hzp
      have hbz := (hsmall z hzp).2
      have hηz : ‖χ z‖ < η := lt_of_lt_of_le hbz
        ((half_le_self hmin.le).trans (min_le_left _ _))
      have hεz : ‖χ z‖ < ε := lt_of_lt_of_le hbz
        ((half_le_self hmin.le).trans (min_le_right _ _))
      have he := hest (χ z) hηz hεz
      exact ⟨hηz, hεz, he, by rw [← heq z hz (hsmall z hzp).1]; exact he⟩
    · have hχt : Filter.Tendsto χ (𝓝 p) (𝓝 (0 : ℂ)) := by
        simpa only [hχ0] using hχ.tendsto
      have ht := hH.tendsto.comp hχt
      have hev : (fun z => H (χ z)) =ᶠ[𝓝[S] p] f := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hq)] with z hz hzp
        exact heq z hz (by simpa only [Metric.mem_ball, dist_eq_norm] using hzp)
      exact (ht.mono_left nhdsWithin_le_nhds).congr' hev

  -- G4: precise general inverse supplier input.
  have source_eventual {S : Set ℂ} {H f ψ : ℂ → ℂ} {ε : ℝ}
      (hε : 0 < ε)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ ψ w ∈ S ∧ H w = f (ψ w)) :
      ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < 1 → ψ w ∈ S ∧ f (ψ w) = H w :=
    Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun w hw hv =>
      ⟨(hs w hw hv).2.1, (hs w hw hv).2.2.symm⟩⟩

  -- C1/C2: actual source geometry, pole-safe inverse, and upper agreement.
  have circle_agreement (p : ℂ) (f H χ ψ : ℂ → ℂ) (r ε q : ℝ)
      (hsmall : ∀ z : ℂ, ‖z - p‖ < q → ‖z - p‖ < r ∧ ‖χ z‖ < ε)
      (hpole : ∀ z : ℂ, ‖z - p‖ < r → z ≠ -2)
      (hside : ∀ z : ℂ, ‖z - p‖ < r → (z ∈ T ↔ 0 < (χ z).im))
      (hinv : ∀ z : ℂ, z ≠ -2 → ψ (χ z) = z)
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im})) :
      ∀ z ∈ T, ‖z - p‖ < q →
        z ≠ -2 ∧ 0 < (χ z).im ∧ χ z ∈ Metric.ball 0 ε ∧
        ψ (χ z) ∈ T ∧ H (χ z) = f z := by
    intro z hz hzp
    obtain ⟨hzr, hχε⟩ := hsmall z hzp
    have hzp0 := hpole z hzr
    have hi := (hside z hzr).mp hz
    have hb : χ z ∈ Metric.ball (0 : ℂ) ε := by
      simpa only [Metric.mem_ball, dist_zero_right] using hχε
    have he := hu ⟨hb, hi⟩
    exact ⟨hzp0, hi, hb, by simpa only [hinv z hzp0] using hz,
      by simpa only [Function.comp_apply, hinv z hzp0] using he⟩

  -- C3/C4: conditional ANY admissible germ, same H0 and same e/f.
  have paired_from_germ (p : ℂ) (f H χ ψ : ℂ → ℂ) (r ε : ℝ)
      (hr : 0 < r) (hε : 0 < ε) (hχ : ContinuousAt χ p) (hχ0 : χ p = 0)
      (hψ : ContinuousAt ψ 0) (hψ0 : ψ 0 = p)
      (hpole : ∀ z : ℂ, ‖z - p‖ < r → z ≠ -2)
      (hside : ∀ z : ℂ, ‖z - p‖ < r → (z ∈ T ↔ 0 < (χ z).im))
      (hinv : ∀ z : ℂ, z ≠ -2 → ψ (χ z) = z)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hreal : ∀ u : ℝ, (u : ℂ) ∈ Metric.ball 0 ε → ‖H (u : ℂ)‖ = 1)
      (hd : HasStrictDerivAt H (deriv H 0) 0) (hdn : deriv H 0 ≠ 0)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 →
        0 < w.im ∧ ψ w ∈ T ∧ H w = f (ψ w))
      (e : T ≃ₜ Metric.ball (0 : ℂ) 1) (he : ∀ z : T, f z = (e z : ℂ)) :
      ‖H 0‖ = 1 ∧ Filter.Tendsto f (𝓝[T] p) (𝓝 (H 0)) ∧
      Filter.Tendsto (RiemannBoundary.discHomeomorphInverse e)
        (𝓝[Metric.ball (0 : ℂ) 1] (H 0)) (𝓝 p) := by
    obtain ⟨s, _, _, hq, _, hsmall⟩ := enter_ball hr hε hχ hχ0
    have heq : ∀ z ∈ T, ‖z - p‖ < min r s / 2 → H (χ z) = f z :=
      fun z hz hzp => (circle_agreement p f H χ ψ r ε (min r s / 2)
        hsmall hpole hside hinv hu z hz hzp).2.2.2.2
    have hfwd := (forward_local hε hq ha hχ hχ0 heq).2
    have hinverse := RiemannBoundary.tendsto_discHomeomorphInverse_of_boundary_chart
      e he hψ hd hdn (source_eventual hε hs)
    exact ⟨unit_at_zero H ε hε hreal, hfwd, by simpa only [hψ0] using hinverse⟩
  -- One actual circle germ fixes the shared boundary value.
  obtain ⟨ε, hε, hεδ, H, hchart, ha, hu, _, hreal, hd, hdn, _, _, _, hs⟩ :=
    W4W1.NativeCircleSide.exists_reflected_germ p hl hr hi hc e f he hf
  obtain ⟨hbase, hcenter, hregular, hsource, hside, htarget, _, _, hψball⟩ := hchart
  obtain ⟨hp2, ht, hIt, hm, hD, hr0, hδ⟩ := hbase
  obtain ⟨hψ0, hχ0, hχψ, hψχ⟩ := hcenter
  obtain ⟨hU, hV, _, hχon, _, hψon, _, _⟩ := hregular
  have hpU : p ≠ -2 := by intro hp; apply hp2; simp [hp]
  have h0V : (0 : ℂ) ≠ I - I * p / (p + 2) := Ne.symm hIt
  have hχ := hχon.continuousAt (hU.mem_nhds hpU)
  have hψ := hψon.continuousAt (hV.mem_nhds h0V)
  -- Full target-ball pole field is conserved, independently of source radius r.
  have htarget_pole : ∀ w : ℂ, ‖w‖ < ε → w ≠ I - I * p / (p + 2) :=
    fun w hw => (htarget w hw).2.2.2.1
  have hpole : ∀ z : ℂ,
      ‖z - p‖ < min (min (p.re - a) ((-1 / 2 : ℝ) - p.re)) p.im / 2 → z ≠ -2 := by
    intro z hz heq
    have hz2 := (hsource z hz).2.2.2.2.2.2.2.2.2
    apply hz2
    simp [heq]
  let ζ := H 0
  exact ⟨ζ, paired_from_germ p f H _ _ _ ε hr0 hε hχ hχ0 hψ hψ0 hpole
    (fun z hz => (hside z hz).2) (fun z hz => (hψχ z hz).2.2)
    ha hu hreal hd hdn hs e he⟩

end W4W1.NativeCircleSide
