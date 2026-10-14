/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib

/-!
# Möbius transformations of `SL(2, ℝ)` as smooth maps of the upper half-plane

`UpperHalfPlane.mobius m : ℂ → ℂ` is the fractional linear map of `m ∈ SL(2, ℝ)`; it agrees with
Mathlib's action on `ℍ` (`coe_sl_smul`), its denominator does not vanish on `{im > 0}`
(`mobius_denom_ne_zero`, by the determinant), it preserves `{im > 0}` (`mobius_im_pos`), and it is
real-smooth there (`contDiffOn_mobius`, holomorphic then restricted).

(Promoted verbatim from `Center/Native/Smooth/OpenCenter.lean` and `Center/Native/Smooth/Overlap.lean`,
2026-10-14; the namespace `Center.Native` was replaced by `UpperHalfPlane`.)
-/

open Complex

open scoped ContDiff MatrixGroups

noncomputable section

namespace UpperHalfPlane

/-! ## Möbius transformations are smooth on the upper half-plane -/

/-- The Möbius transformation of `m ∈ SL(2, ℝ)` on `ℂ`. -/
def mobius (m : SL(2, ℝ)) (w : ℂ) : ℂ :=
  ((m 0 0 : ℝ) * w + (m 0 1 : ℝ)) / ((m 1 0 : ℝ) * w + (m 1 1 : ℝ))

theorem coe_sl_smul (m : SL(2, ℝ)) (z : ℍ) : ((m • z : ℍ) : ℂ) = mobius m z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [mobius]

theorem mobius_denom_ne_zero (m : SL(2, ℝ)) {w : ℂ} (hw : 0 < w.im) :
    (m 1 0 : ℝ) * w + (m 1 1 : ℝ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at him
  have hc : m 1 0 = 0 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · exact h0
    · exact absurd h0 hw.ne'
  have hre := congrArg Complex.re h
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re, hc, zero_add] at hre
  have hdet := m.2
  rw [Matrix.det_fin_two] at hdet
  simp only [hc, hre] at hdet
  norm_num at hdet

theorem contDiffOn_mobius (m : SL(2, ℝ)) : ContDiffOn ℝ ∞ (mobius m) {w : ℂ | 0 < w.im} := by
  have h : ContDiffOn ℂ ∞ (mobius m) {w : ℂ | 0 < w.im} := by
    refine ContDiffOn.div ?_ ?_ fun w hw => mobius_denom_ne_zero m hw
    · exact ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    · exact ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  exact h.restrict_scalars ℝ

theorem mobius_im_pos (m : SL(2, ℝ)) {w : ℂ} (hw : 0 < w.im) : 0 < (mobius m w).im := by
  have := (m • (⟨w, hw⟩ : ℍ)).im_pos
  rwa [← coe_im, coe_sl_smul] at this

end UpperHalfPlane

end
