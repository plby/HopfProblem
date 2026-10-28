/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib

/-!
# A uniform logarithmic bound near the origin

A function `D : ℂ → V` into a real normed space which is continuous at `0` is bounded near `0`,
and `-log |q|` tends to infinity as `q → 0`. Hence for every `ε > 0` and every bound `K` there is a
radius `ρ < min r₀ 1` such that `‖(-log |q|)⁻¹ • (a • D q)‖ < ε` for all `0 < |q| < ρ` and all
real `|a| ≤ K`.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter

universe u

namespace ComplexManifold

/-- A function continuous at the origin, divided by `-log |q|` and multiplied by a bounded real
scalar, is uniformly small on a small punctured disc. -/
theorem uniform_logarithmic_bound {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : ℂ → V) (hD : ContinuousAt D 0) (r₀ ε K : ℝ) (hr : 0 < r₀) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min r₀ 1 ∧ ∀ a : ℝ, |a| ≤ K →
      ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ρ → ‖(-Real.log ‖q‖)⁻¹ • (a • D q)‖ < ε := by
  obtain ⟨r₁, hr₁, hball⟩ := Metric.continuousAt_iff.1 hD 1 one_pos
  set C := ‖D 0‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  set N := |K| * C + 1 with hN
  have hN0 : 0 < N := by positivity
  set ρ := min (min (min r₀ 1) r₁) (Real.exp (-(N / ε))) / 2 with hρ
  have hm0 : 0 < min (min (min r₀ 1) r₁) (Real.exp (-(N / ε))) :=
    lt_min (lt_min (lt_min hr one_pos) hr₁) (Real.exp_pos _)
  have hρ0 : 0 < ρ := half_pos hm0
  have hρm : ρ < min (min (min r₀ 1) r₁) (Real.exp (-(N / ε))) := half_lt_self hm0
  refine ⟨ρ, hρ0, hρm.trans_le ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  intro a ha q hq hqρ
  have hqr₁ : ‖q‖ < r₁ := hqρ.trans (hρm.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hqe : ‖q‖ < Real.exp (-(N / ε)) := hqρ.trans (hρm.trans_le (min_le_right _ _))
  have hl : N / ε < -Real.log ‖q‖ := by
    have := Real.log_lt_log hq hqe
    rw [Real.log_exp] at this
    linarith
  have hl0 : 0 < -Real.log ‖q‖ := (div_pos hN0 hε).trans hl
  have hDq : ‖D q‖ ≤ C := by
    have h := hball (by rwa [dist_zero_right])
    rw [dist_eq_norm] at h
    have := norm_le_norm_add_norm_sub' (D q) (D 0)
    linarith [norm_sub_rev (D q) (D 0)]
  have haK : |a| ≤ |K| := ha.trans (le_abs_self K)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hl0]
  have hnum : |a| * ‖D q‖ < N := by
    calc |a| * ‖D q‖ ≤ |K| * C := mul_le_mul haK hDq (norm_nonneg _) (abs_nonneg _)
      _ < N := by rw [hN]; linarith
  rw [inv_mul_lt_iff₀ hl0]
  calc |a| * ‖D q‖ < N := hnum
    _ = (N / ε) * ε := by field_simp
    _ ≤ -Real.log ‖q‖ * ε := mul_le_mul_of_nonneg_right hl.le hε.le

end ComplexManifold
