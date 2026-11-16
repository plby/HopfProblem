/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
import Lib.Analysis.Calculus.ContDiff.ComplexBasic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Osgood's lemma in two complex variables

A continuous function on an open subset of `ℂ × ℂ` that is holomorphic in each variable
separately is analytic. The proof expands the function by the Cauchy integral formula first in
the second and then in the first variable; the iterated Cauchy coefficients satisfy the Cauchy
estimates, so the resulting double power series converges absolutely on a polydisc and is
regrouped by total degree into a power series on `ℂ × ℂ`.

The second part is Osgood's lemma in complex `C¹` form: a continuous function on an open subset
of `ℂ × E` (`E` finite-dimensional) which is holomorphic in each factor separately is complex `C¹`
(`contDiffOn_of_separately_prod`), and so is a continuous function on an open subset of `ℂᵈ`
holomorphic in each coordinate separately (`contDiffOn_of_separately_pi`). The proof writes the
function as a Cauchy integral in the first variable and differentiates under the integral sign;
the second statement follows by induction on `d`.
-/

@[expose] public noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace ComplexGeometry

/-- The `n`-th Cauchy coefficient of `g` on the circle of radius `R` about `c`. -/
private def cauchyCoeff (g : ℂ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) : ℂ :=
  (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c)⁻¹ ^ n • (z - c)⁻¹ • g z

private lemma cauchyPowerSeries_apply_eq (g : ℂ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) (w : ℂ) :
    cauchyPowerSeries g c R n (fun _ => w) = w ^ n * cauchyCoeff g c R n := by
  simp [cauchyPowerSeries, cauchyCoeff, ContinuousMultilinearMap.mkPiRing_apply,
    smul_eq_mul]

/-- The Cauchy estimate for the coefficients. -/
private lemma norm_cauchyCoeff_le {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) {C : ℝ}
    (hg : ∀ z ∈ sphere c R, ‖g z‖ ≤ C) (n : ℕ) :
    ‖cauchyCoeff g c R n‖ ≤ C * R⁻¹ ^ n := by
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le
    (f := fun z => (z - c)⁻¹ ^ n • (z - c)⁻¹ • g z) (C := R⁻¹ ^ n * R⁻¹ * C) (by
      intro z hz
      have hz' : ‖z - c‖ = R := by simpa [dist_eq_norm] using hz
      simp only [smul_eq_mul, norm_mul, norm_pow, norm_inv, hz']
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hg z hz) (by positivity))
  calc ‖cauchyCoeff g c R n‖ ≤ R * (R⁻¹ ^ n * R⁻¹ * C) := h
    _ = C * R⁻¹ ^ n := by field_simp

/-- Evaluation of the product of coordinate projections on a constant vector. -/
private lemma projProduct_apply (n j : ℕ) (hj : j ≤ n) (y : ℂ × ℂ) :
    ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
      (fun i : Fin n => if (i : ℕ) < j then ContinuousLinearMap.fst ℂ ℂ ℂ
        else ContinuousLinearMap.snd ℂ ℂ ℂ)) (fun _ => y) = y.1 ^ j * y.2 ^ (n - j) := by
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have h : ∀ i : Fin n, (if (i : ℕ) < j then ContinuousLinearMap.fst ℂ ℂ ℂ
      else ContinuousLinearMap.snd ℂ ℂ ℂ) y = (fun k : ℕ => if k < j then y.1 else y.2) i := by
    intro i
    split_ifs with hi <;> simp [hi]
  rw [Finset.prod_congr rfl (fun i _ => h i),
    Fin.prod_univ_eq_prod_range (fun k : ℕ => if k < j then y.1 else y.2) n,
    ← Finset.prod_range_mul_prod_Ico _ hj]
  rw [Finset.prod_congr rfl (fun k hk => if_pos (Finset.mem_range.1 hk)),
    Finset.prod_congr rfl (fun k hk => if_neg (not_lt.2 (Finset.mem_Ico.1 hk).1))]
  simp

private lemma norm_projProduct_le (n j : ℕ) :
    ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
      (fun i : Fin n => if (i : ℕ) < j then ContinuousLinearMap.fst ℂ ℂ ℂ
        else ContinuousLinearMap.snd ℂ ℂ ℂ)‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  split_ifs
  · exact ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ
  · exact ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ

/-- **Osgood's lemma** in two variables: a continuous function on an open subset of `ℂ × ℂ` that is
holomorphic in each variable separately is analytic. -/
theorem analyticOnNhd_of_separately_holomorphic {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hc : ContinuousOn f U)
    (h₁ : ∀ p ∈ U, DifferentiableAt ℂ (fun z => f (z, p.2)) p.1)
    (h₂ : ∀ p ∈ U, DifferentiableAt ℂ (fun w => f (p.1, w)) p.2) :
    AnalyticOnNhd ℂ f U := by
  intro p hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hp
  set r : ℝ := ε / 2 with hr_def
  have hr : 0 < r := by positivity
  have hsub : closedBall p r ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨a, b⟩ := p
  have hmem : ∀ ζ ∈ closedBall a r, ∀ η ∈ closedBall b r, (ζ, η) ∈ U := fun ζ hζ η hη =>
    hsub (by rw [mem_closedBall, Prod.dist_eq]; exact max_le hζ hη)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (a, b) r).exists_bound_of_continuousOn (hc.mono hsub)
  set M := max C 0 with hM_def
  have hM : ∀ ζ ∈ closedBall a r, ∀ η ∈ closedBall b r, ‖f (ζ, η)‖ ≤ M := fun ζ hζ η hη =>
    (hC _ (by rw [mem_closedBall, Prod.dist_eq]; exact max_le hζ hη)).trans (le_max_left _ _)
  -- iterated Cauchy coefficients
  let c : ℕ → ℂ → ℂ := fun k ζ => cauchyCoeff (fun η => f (ζ, η)) b r k
  let B : ℕ → ℕ → ℂ := fun j k => cauchyCoeff (c k) a r j
  have hc_bound : ∀ k, ∀ ζ ∈ closedBall a r, ‖c k ζ‖ ≤ M * r⁻¹ ^ k := fun k ζ hζ =>
    norm_cauchyCoeff_le hr (fun η hη => hM ζ hζ η (sphere_subset_closedBall hη)) k
  have hB_bound : ∀ j k, ‖B j k‖ ≤ M * r⁻¹ ^ k * r⁻¹ ^ j := fun j k =>
    norm_cauchyCoeff_le hr
      (fun ζ hζ => hc_bound k ζ (sphere_subset_closedBall hζ)) j
  set R : ℝ≥0 := ⟨r, hr.le⟩ with hR_def
  have hR : (0 : ℝ≥0) < R := hr
  have hball_mem : ∀ t : ℂ, ‖t‖ < r → t ∈ Metric.eball (0 : ℂ) R := by
    intro t ht
    rw [mem_eball_zero_iff]
    exact_mod_cast ht
  -- expansion in the second variable
  have hser2 : ∀ ζ ∈ closedBall a r, ∀ t : ℂ, ‖t‖ < r →
      HasSum (fun k => t ^ k * c k ζ) (f (ζ, b + t)) := by
    intro ζ hζ t ht
    have hd : DifferentiableOn ℂ (fun η => f (ζ, η)) (closedBall b R) := fun η hη =>
      (h₂ (ζ, η) (hmem ζ hζ η hη)).differentiableWithinAt
    have := (hd.hasFPowerSeriesOnBall hR).hasSum (hball_mem t ht)
    rw [show (fun k => t ^ k * c k ζ) =
        fun n => cauchyPowerSeries (fun η => f (ζ, η)) b R n (fun _ => t) from
      funext fun k => (cauchyPowerSeries_apply_eq _ _ _ _ _).symm]
    exact this
  -- expansion in the first variable
  have hser1 : ∀ w ∈ closedBall b r, ∀ s : ℂ, ‖s‖ < r →
      HasSum (fun j => s ^ j * cauchyCoeff (fun ζ => f (ζ, w)) a r j) (f (a + s, w)) := by
    intro w hw s hs
    have hd : DifferentiableOn ℂ (fun ζ => f (ζ, w)) (closedBall a R) := fun ζ hζ =>
      (h₁ (ζ, w) (hmem ζ hζ w hw)).differentiableWithinAt
    have := (hd.hasFPowerSeriesOnBall hR).hasSum (hball_mem s hs)
    rw [show (fun j => s ^ j * cauchyCoeff (fun ζ => f (ζ, w)) a r j) =
        fun n => cauchyPowerSeries (fun ζ => f (ζ, w)) a R n (fun _ => s) from
      funext fun k => (cauchyPowerSeries_apply_eq _ _ _ _ _).symm]
    exact this
  -- continuity of the inner coefficients along the circle
  have hcirc : ∀ θ : ℝ, circleMap a r θ ∈ closedBall a r := circleMap_mem_closedBall a hr.le
  have hcircb : ∀ φ : ℝ, circleMap b r φ ∈ closedBall b r := circleMap_mem_closedBall b hr.le
  have hc_cont : ∀ k, Continuous fun θ : ℝ => c k (circleMap a r θ) := by
    intro k
    have hf : Continuous fun x : ℝ × ℝ => f (circleMap a r x.1, circleMap b r x.2) :=
      hc.comp_continuous (by fun_prop) (fun x => hmem _ (hcirc x.1) _ (hcircb x.2))
    have hinv : Continuous fun φ : ℝ => (circleMap b r φ - b)⁻¹ := by
      simp_rw [circleMap_sub_center]
      exact (continuous_circleMap 0 r).inv₀ (fun φ => circleMap_ne_center hr.ne')
    have hj : Continuous (Function.uncurry fun (θ φ : ℝ) =>
        deriv (circleMap b r) φ • ((circleMap b r φ - b)⁻¹ ^ k • (circleMap b r φ - b)⁻¹ •
          f (circleMap a r θ, circleMap b r φ))) := by
      simp only [deriv_circleMap, smul_eq_mul]
      exact ((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const |>.mul
        (((hinv.comp continuous_snd).pow k).mul ((hinv.comp continuous_snd).mul hf))
    exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0
      (2 * π)).const_smul ((2 * π * Complex.I : ℂ)⁻¹)).congr fun θ => rfl
  -- the inner coefficient series integrate termwise
  have hser3 : ∀ t : ℂ, ‖t‖ < r → ∀ j,
      HasSum (fun k => t ^ k * B j k) (cauchyCoeff (fun ζ => f (ζ, b + t)) a r j) := by
    intro t ht j
    have hq0 : 0 ≤ ‖t‖ * r⁻¹ := by positivity
    have hq1 : ‖t‖ * r⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hr]; exact ht
    have hinv : ∀ θ : ℝ, ‖(circleMap a r θ - a)⁻¹‖ = r⁻¹ := fun θ => by
      rw [circleMap_sub_center, norm_inv, norm_circleMap_zero, abs_of_pos hr]
    have hder : ∀ θ : ℝ, ‖deriv (circleMap a r) θ‖ = r := fun θ => by
      rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hr]
    have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
      (a := 0) (b := 2 * π)
      (F := fun k θ => deriv (circleMap a r) θ • ((circleMap a r θ - a)⁻¹ ^ j •
        (circleMap a r θ - a)⁻¹ • (t ^ k * c k (circleMap a r θ))))
      (f := fun θ => deriv (circleMap a r) θ • ((circleMap a r θ - a)⁻¹ ^ j •
        (circleMap a r θ - a)⁻¹ • f (circleMap a r θ, b + t)))
      (fun k _ => r * (r⁻¹ ^ j * (r⁻¹ * (M * (‖t‖ * r⁻¹) ^ k))))
      (fun k => by
        refine Continuous.aestronglyMeasurable ?_
        have hinvc : Continuous fun θ : ℝ => (circleMap a r θ - a)⁻¹ := by
          simp_rw [circleMap_sub_center]
          exact (continuous_circleMap 0 r).inv₀ (fun φ => circleMap_ne_center hr.ne')
        simp only [deriv_circleMap, smul_eq_mul]
        exact ((continuous_circleMap 0 r).mul continuous_const).mul
          ((hinvc.pow j).mul (hinvc.mul (continuous_const.mul (hc_cont k)))))
      (fun k => Filter.Eventually.of_forall fun θ _ => by
        simp only [smul_eq_mul, norm_mul, norm_pow, hinv, hder]
        have hk : ‖t‖ ^ k * ‖c k (circleMap a r θ)‖ ≤ M * (‖t‖ * r⁻¹) ^ k := by
          calc ‖t‖ ^ k * ‖c k (circleMap a r θ)‖ ≤ ‖t‖ ^ k * (M * r⁻¹ ^ k) :=
                mul_le_mul_of_nonneg_left (hc_bound k _ (hcirc θ)) (by positivity)
            _ = M * (‖t‖ * r⁻¹) ^ k := by rw [mul_pow]; ring
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity)) (by positivity))
      (Filter.Eventually.of_forall fun θ _ => by
        exact ((summable_geometric_of_lt_one hq0 hq1).mul_left M).mul_left _ |>.mul_left _
          |>.mul_left _)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ => by
        have h := hser2 _ (hcirc θ) t ht
        exact ((h.mul_left _).mul_left _).mul_left _)
    have hcoef : ∀ k, t ^ k * B j k = (2 * π * Complex.I : ℂ)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * π, deriv (circleMap a r) θ • ((circleMap a r θ - a)⁻¹ ^ j •
          (circleMap a r θ - a)⁻¹ • (t ^ k * c k (circleMap a r θ))) := by
      intro k
      simp only [B, cauchyCoeff, circleIntegral, smul_eq_mul]
      rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      ring
    simp_rw [hcoef]
    exact hint.const_smul _
  -- the double series
  have hdouble : ∀ s t : ℂ, ‖s‖ < r → ‖t‖ < r →
      HasSum (fun x : ℕ × ℕ => s ^ x.1 * t ^ x.2 * B x.1 x.2) (f (a + s, b + t)) := by
    intro s t hs ht
    have hs0 : 0 ≤ ‖s‖ * r⁻¹ := by positivity
    have hs1 : ‖s‖ * r⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hr]; exact hs
    have ht0 : 0 ≤ ‖t‖ * r⁻¹ := by positivity
    have ht1 : ‖t‖ * r⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hr]; exact ht
    have hsum : Summable (fun x : ℕ × ℕ => s ^ x.1 * t ^ x.2 * B x.1 x.2) := by
      refine Summable.of_norm_bounded
        (((summable_geometric_of_lt_one hs0 hs1).mul_of_nonneg
          (summable_geometric_of_lt_one ht0 ht1) (fun _ => by positivity)
          (fun _ => by positivity)).mul_left M) (fun x => ?_)
      simp only [norm_mul, norm_pow]
      calc ‖s‖ ^ x.1 * ‖t‖ ^ x.2 * ‖B x.1 x.2‖
          ≤ ‖s‖ ^ x.1 * ‖t‖ ^ x.2 * (M * r⁻¹ ^ x.2 * r⁻¹ ^ x.1) :=
            mul_le_mul_of_nonneg_left (hB_bound _ _) (by positivity)
        _ = M * ((‖s‖ * r⁻¹) ^ x.1 * (‖t‖ * r⁻¹) ^ x.2) := by rw [mul_pow, mul_pow]; ring
    have hfib : HasSum (fun j => s ^ j * cauchyCoeff (fun ζ => f (ζ, b + t)) a r j)
        (∑' x : ℕ × ℕ, s ^ x.1 * t ^ x.2 * B x.1 x.2) := by
      refine hsum.hasSum.prod_fiberwise (fun j => ?_)
      have := (hser3 t ht j).mul_left (s ^ j)
      simpa only [mul_assoc] using this
    have hbt : b + t ∈ closedBall b r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact ht.le
    rw [(hser1 (b + t) hbt s hs).unique hfib]
    exact hsum.hasSum
  -- the power series on `ℂ × ℂ`
  let L : (n : ℕ) → ℕ → ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ := fun n j =>
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
      (fun i : Fin n => if (i : ℕ) < j then ContinuousLinearMap.fst ℂ ℂ ℂ
        else ContinuousLinearMap.snd ℂ ℂ ℂ)
  let P : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ := fun n =>
    ∑ x ∈ Finset.antidiagonal n, B x.1 x.2 • L n x.1
  have hP_apply : ∀ n (y : ℂ × ℂ),
      P n (fun _ => y) = ∑ x ∈ Finset.antidiagonal n, y.1 ^ x.1 * y.2 ^ x.2 * B x.1 x.2 := by
    intro n y
    simp only [P, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_antidiagonal.1 hx
    rw [projProduct_apply n x.1 (by omega) y, show n - x.1 = x.2 by omega]
    ring
  have hP_norm : ∀ n, ‖P n‖ ≤ (n + 1) * (M * r⁻¹ ^ n) := by
    intro n
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x ∈ Finset.antidiagonal n, ‖B x.1 x.2 • L n x.1‖
        ≤ ∑ _x ∈ Finset.antidiagonal n, M * r⁻¹ ^ n := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [norm_smul]
          have hx' := Finset.mem_antidiagonal.1 hx
          calc ‖B x.1 x.2‖ * ‖L n x.1‖ ≤ (M * r⁻¹ ^ x.2 * r⁻¹ ^ x.1) * 1 :=
                mul_le_mul (hB_bound _ _) (norm_projProduct_le n x.1) (norm_nonneg _)
                  (by positivity)
            _ = M * r⁻¹ ^ n := by rw [← hx', pow_add]; ring
      _ = (n + 1) * (M * r⁻¹ ^ n) := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring
  set R' : ℝ≥0 := ⟨r / 2, by positivity⟩ with hR'_def
  have hrad : (R' : ℝ≥0∞) ≤ P.radius := by
    refine P.le_radius_of_bound M (fun n => ?_)
    have h2 : ((n : ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    calc ‖P n‖ * ((R' : ℝ)) ^ n ≤ (n + 1) * (M * r⁻¹ ^ n) * (r / 2) ^ n :=
          mul_le_mul_of_nonneg_right (hP_norm n) (by positivity)
      _ = M * (((n : ℝ) + 1) / 2 ^ n) := by
          have hrn : r ^ n ≠ 0 := by positivity
          rw [div_pow, inv_pow]; field_simp
      _ ≤ M * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; exact h2
      _ = M := mul_one M
  have hps : HasFPowerSeriesOnBall f P (a, b) R' :=
    { r_le := hrad
      r_pos := by
        exact_mod_cast (show (0 : ℝ) < r / 2 by positivity)
      hasSum := by
        intro y hy
        rw [mem_eball_zero_iff] at hy
        have hy' : ‖y‖ < r / 2 := by exact_mod_cast hy
        have hy1 : ‖y.1‖ < r := (norm_fst_le y).trans_lt (by linarith)
        have hy2 : ‖y.2‖ < r := (norm_snd_le y).trans_lt (by linarith)
        have h := hdouble y.1 y.2 hy1 hy2
        have h' := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 h).sigma
          (fun n => hasSum_fintype _)
        have e : (fun n => P n (fun _ => y)) = fun n => ∑ x : Finset.antidiagonal n,
            ((fun x : ℕ × ℕ => y.1 ^ x.1 * y.2 ^ x.2 * B x.1 x.2) ∘
              Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨n, x⟩ := by
          funext n
          rw [hP_apply, ← Finset.sum_coe_sort]
          rfl
        show HasSum _ (f (a + y.1, b + y.2))
        rw [e]
        exact h' }
  exact ⟨P, R', hps⟩

end ComplexGeometry

open Function Manifold MeasureTheory
open scoped ContDiff

namespace RealizationFunctor

namespace ComplexManifold

section Osgood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A circle integral depending continuously on a parameter is continuous in the parameter. -/
private theorem continuousOn_circleIntegral_param {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : X → ℂ → F} {S : Set X} {c : ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hg : ContinuousOn (fun p : X × ℂ => g p.1 p.2) (S ×ˢ sphere c ρ)) :
    ContinuousOn (fun x => ∮ t in C(c, ρ), g x t) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun x : S => ∫ θ in (0:ℝ)..2 * π, deriv (circleMap c ρ) θ • g x (circleMap c ρ θ)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hd : Continuous fun θ => deriv (circleMap c ρ) θ := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 ρ).mul continuous_const
  refine (hd.comp continuous_snd).smul ?_
  exact hg.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_circleMap c ρ).comp continuous_snd))
    fun p => ⟨p.1.property, circleMap_mem_sphere c hρ p.2⟩

/-- **Osgood's lemma** for a product: a continuous function on an open subset of `ℂ × E` which is
holomorphic in each factor separately is complex `C¹`. -/
theorem contDiffOn_of_separately_prod {U : Set (ℂ × E)} (hU : IsOpen U) {f : ℂ × E → ℂ}
    (hc : ContinuousOn f U)
    (h₁ : ∀ p ∈ U, DifferentiableAt ℂ (fun z => f (z, p.2)) p.1)
    (h₂ : ∀ p ∈ U, DifferentiableAt ℂ (fun w => f (p.1, w)) p.2) :
    ContDiffOn ℂ 1 f U := by
  refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hp
  obtain ⟨a, b⟩ := p
  set r : ℝ := ε / 2 with hr_def
  have hr : 0 < r := by positivity
  have hmem : ∀ ξ ∈ closedBall a r, ∀ w ∈ ball b ε, (ξ, w) ∈ U := fun ξ hξ w hw =>
    hball (by
      rw [mem_ball, Prod.dist_eq]
      refine max_lt ((mem_closedBall.1 hξ).trans_lt (by linarith)) (mem_ball.1 hw))
  -- a bound for `f` on a compact neighbourhood
  have hK : IsCompact (closedBall a r ×ˢ closedBall b (3 * ε / 4)) :=
    (isCompact_closedBall a r).prod (isCompact_closedBall b _)
  have hKU : closedBall a r ×ˢ closedBall b (3 * ε / 4) ⊆ U := by
    rintro ⟨ξ, w⟩ ⟨hξ, hw⟩
    exact hmem ξ hξ w ((mem_closedBall.1 hw).trans_lt (by linarith))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  set M : ℝ := max C 0 with hM_def
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ ξ ∈ closedBall a r, ∀ w ∈ closedBall b (3 * ε / 4), ‖f (ξ, w)‖ ≤ M :=
    fun ξ hξ w hw => (hC _ ⟨hξ, hw⟩).trans (le_max_left _ _)
  -- the partial derivative in the second factor
  let D : ℂ → E → E →L[ℂ] ℂ := fun ξ w => fderiv ℂ (fun w' => f (ξ, w')) w
  have hslice : ∀ ξ ∈ closedBall a r, DifferentiableOn ℂ (fun w => f (ξ, w)) (ball b ε) :=
    fun ξ hξ w hw => (h₂ (ξ, w) (hmem ξ hξ w hw)).differentiableWithinAt
  have hline : ∀ w ∈ ball b (ε / 2), ∀ v : E, ∀ t : ℂ,
      ‖t‖ ≤ ε / (4 * (‖v‖ + 1)) → w + t • v ∈ closedBall b (3 * ε / 4) := by
    intro w hw v t ht
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hw
    have h1 : ‖w + t • v - b‖ ≤ ‖w - b‖ + ‖t‖ * ‖v‖ := by
      calc ‖w + t • v - b‖ = ‖(w - b) + t • v‖ := by abel_nf
        _ ≤ ‖w - b‖ + ‖t • v‖ := norm_add_le _ _
        _ = ‖w - b‖ + ‖t‖ * ‖v‖ := by rw [norm_smul]
    have h2 : ‖t‖ * ‖v‖ ≤ ε / 4 := by
      calc ‖t‖ * ‖v‖ ≤ ε / (4 * (‖v‖ + 1)) * (‖v‖ + 1) := by
            gcongr
            · linarith [norm_nonneg v]
        _ = ε / 4 := by field_simp
    linarith
  have hρpos : ∀ v : E, 0 < ε / (4 * (‖v‖ + 1)) := fun v => by positivity
  have hDformula : ∀ ξ ∈ closedBall a r, ∀ w ∈ ball b (ε / 2), ∀ v : E,
      D ξ w v = (2 * π * Complex.I)⁻¹ •
        ∮ t in C(0, ε / (4 * (‖v‖ + 1))), (1 / (t - 0) ^ 2) • f (ξ, w + t • v) := by
    intro ξ hξ w hw v
    exact _root_.ComplexManifold.fderiv_apply_eq_circleIntegral isOpen_ball (hslice ξ hξ)
      (hρpos v) fun t ht => mem_ball.2 ((mem_closedBall.1
        (hline w hw v t (mem_closedBall_zero_iff.1 ht))).trans_lt (by linarith))
  -- continuity of the partial derivative
  have hDcont : ContinuousOn (fun q : ℂ × E => D q.1 q.2) (closedBall a r ×ˢ ball b (ε / 2)) := by
    rw [continuousOn_clm_apply]
    intro v
    refine ContinuousOn.congr ?_ fun q hq => hDformula q.1 hq.1 q.2 hq.2 v
    refine (continuousOn_circleIntegral_param (F := ℂ)
      (g := fun (q : ℂ × E) (t : ℂ) => (1 / (t - 0) ^ 2) • f (q.1, q.2 + t • v))
      (hρpos v).le ?_).const_smul ((2 * π * Complex.I)⁻¹ : ℂ)
    refine ContinuousOn.smul (f := fun p : (ℂ × E) × ℂ => (1 / (p.2 - 0) ^ 2 : ℂ)) ?_ ?_
    · refine ContinuousOn.div continuousOn_const (by fun_prop) fun p hp => ?_
      have h1 : p.2 ≠ 0 := by
        have := hp.2
        rw [mem_sphere_zero_iff_norm] at this
        intro h0; rw [h0, norm_zero] at this; linarith [hρpos v]
      simpa using pow_ne_zero 2 h1
    · refine hc.comp (by fun_prop) fun p hp => ?_
      have ht : ‖p.2‖ ≤ ε / (4 * (‖v‖ + 1)) := by
        have := hp.2
        rw [mem_sphere_zero_iff_norm] at this
        exact this.le
      exact hmem _ hp.1.1 _ ((mem_closedBall.1 (hline _ hp.1.2 v _ ht)).trans_lt (by linarith))
  -- a bound for the partial derivative
  have hDbound : ∀ ξ ∈ closedBall a r, ∀ w ∈ ball b (ε / 2), ‖D ξ w‖ ≤ 8 * M / ε := by
    intro ξ hξ w hw
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
    rw [hDformula ξ hξ w hw v, hv]
    set ρ := ε / (4 * (1 + 1)) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hint : ‖∮ t in C(0, ρ), (1 / (t - 0) ^ 2) • f (ξ, w + t • v)‖ ≤ 2 * π * ρ * (1 / ρ ^ 2 * M) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hρ0.le fun t ht => ?_
      have htn : ‖t‖ = ρ := by simpa using ht
      have hfw : ‖f (ξ, w + t • v)‖ ≤ M := hM ξ hξ _ (hline w hw v t (by rw [htn, hv]))
      rw [norm_smul, norm_div, norm_one, norm_pow, sub_zero, htn]
      gcongr
    rw [norm_smul]
    have h2 : ‖((2 * π * Complex.I)⁻¹ : ℂ)‖ = (2 * π)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_two, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [h2]
    calc (2 * π)⁻¹ * ‖∮ t in C(0, ρ), (1 / (t - 0) ^ 2) • f (ξ, w + t • v)‖
        ≤ (2 * π)⁻¹ * (2 * π * ρ * (1 / ρ ^ 2 * M)) := by gcongr
      _ = 8 * M / ε := by
        rw [hρ]; field_simp; ring
  -- the integrand of the Cauchy formula and its derivative
  let c : ℝ → ℂ := circleMap a r
  have hc_mem : ∀ θ, c θ ∈ closedBall a r := fun θ => circleMap_mem_closedBall a hr.le θ
  have hc_norm : ∀ θ, ‖c θ - a‖ = r := fun θ => by
    simp [c, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
  set V : Set (ℂ × E) := ball a (r / 2) ×ˢ ball b (ε / 2) with hV_def
  have hVo : IsOpen V := isOpen_ball.prod isOpen_ball
  have hVsub : ∀ q ∈ V, q.2 ∈ ball b ε := fun q hq =>
    (ball_subset_ball (by linarith)) hq.2
  have hfar : ∀ θ, ∀ q ∈ V, r / 2 ≤ ‖c θ - q.1‖ := by
    intro θ q hq
    have h1 := hc_norm θ
    have h2 : ‖q.1 - a‖ < r / 2 := by simpa [dist_eq_norm] using hq.1
    have h3 : ‖c θ - a‖ ≤ ‖c θ - q.1‖ + ‖q.1 - a‖ := by
      calc ‖c θ - a‖ = ‖(c θ - q.1) + (q.1 - a)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hne : ∀ θ, ∀ q ∈ V, c θ - q.1 ≠ 0 := fun θ q hq h => by
    have := hfar θ q hq
    rw [h, norm_zero] at this
    linarith
  let G : ℂ × E → ℝ → ℂ := fun q θ => deriv c θ • ((c θ - q.1)⁻¹ • f (c θ, q.2))
  let G' : ℂ × E → ℝ → ℂ × E →L[ℂ] ℂ := fun q θ => deriv c θ •
    ((c θ - q.1)⁻¹ • (D (c θ) q.2).comp (ContinuousLinearMap.snd ℂ ℂ E) +
      f (c θ, q.2) • ((((c θ - q.1) ^ 2)⁻¹ : ℂ) • ContinuousLinearMap.fst ℂ ℂ E))
  have hcont_dc : Continuous (deriv c) := by
    show Continuous fun θ => deriv (circleMap a r) θ
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hdc_norm : ∀ θ, ‖deriv c θ‖ = r := fun θ => by
    simp [c, deriv_circleMap, norm_circleMap_zero, abs_of_pos hr]
  have hG_diff : ∀ θ, ∀ q ∈ V, HasFDerivAt (fun q => G q θ) (G' q θ) q := by
    intro θ q hq
    have hz : HasDerivAt (fun z : ℂ => (c θ - z)⁻¹) (((c θ - q.1) ^ 2)⁻¹) q.1 := by
      have h1 : HasDerivAt (fun z : ℂ => c θ - z) (-1) q.1 := by
        simpa using (hasDerivAt_id q.1).const_sub (c θ)
      have h2 := (hasDerivAt_inv (hne θ q hq)).comp q.1 h1
      have e : (-((c θ - q.1) ^ 2)⁻¹) * (-1) = ((c θ - q.1) ^ 2)⁻¹ := by ring
      rw [e] at h2
      exact h2
    have hu : HasFDerivAt (fun q : ℂ × E => (c θ - q.1)⁻¹)
        ((((c θ - q.1) ^ 2)⁻¹ : ℂ) • ContinuousLinearMap.fst ℂ ℂ E) q := by
      exact hz.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℂ) (p := q))
    have hv : HasFDerivAt (fun q : ℂ × E => f (c θ, q.2))
        ((D (c θ) q.2).comp (ContinuousLinearMap.snd ℂ ℂ E)) q := by
      have h1 : HasFDerivAt (fun w => f (c θ, w)) (D (c θ) q.2) q.2 :=
        (h₂ (c θ, q.2) (hmem _ (hc_mem θ) _ (hVsub q hq))).hasFDerivAt
      exact h1.comp q (hasFDerivAt_snd (𝕜 := ℂ) (p := q))
    exact (hu.mul hv).const_smul (deriv c θ)
  have hD_circle : Continuous fun p : V × ℝ => D (c p.2) p.1.val.2 :=
    hDcont.comp_continuous ((continuous_circleMap a r).comp continuous_snd |>.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
      fun p => ⟨hc_mem p.2, p.1.property.2⟩
  have hf_circle : Continuous fun p : V × ℝ => f (c p.2, p.1.val.2) :=
    hc.comp_continuous ((continuous_circleMap a r).comp continuous_snd |>.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
      fun p => hmem _ (hc_mem p.2) _ (hVsub _ p.1.property)
  have hinv_cont : Continuous fun p : V × ℝ => (c p.2 - p.1.val.1)⁻¹ :=
    (((continuous_circleMap a r).comp continuous_snd).sub
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).inv₀
      fun p => hne p.2 p.1.val p.1.property
  have hG'_cont : Continuous fun p : V × ℝ => G' p.1.val p.2 := by
    refine (hcont_dc.comp continuous_snd).smul (Continuous.add ?_ ?_)
    · exact hinv_cont.smul ((ContinuousLinearMap.compL ℂ (ℂ × E) E ℂ).flip
        (ContinuousLinearMap.snd ℂ ℂ E) |>.continuous.comp hD_circle)
    · have h3 : Continuous fun p : V × ℝ => (((c p.2 - p.1.val.1) ^ 2)⁻¹ : ℂ) := by
        refine (hinv_cont.pow 2).congr fun p => ?_
        simp [inv_pow]
      exact hf_circle.smul (h3.smul (continuous_const (y := ContinuousLinearMap.fst ℂ ℂ E)))
  have hG_cont : ∀ q ∈ V, Continuous (G q) := by
    intro q hq
    have h1 := hf_circle.comp (Continuous.prodMk (continuous_const (y := (⟨q, hq⟩ : V)))
      continuous_id)
    have h2 := hinv_cont.comp (Continuous.prodMk (continuous_const (y := (⟨q, hq⟩ : V)))
      continuous_id)
    exact hcont_dc.smul (h2.smul h1)
  set B : ℝ := r * (2 / r * (8 * M / ε) + M * (4 / r ^ 2)) with hB
  have hG'_bound : ∀ θ, ∀ q ∈ V, ‖G' q θ‖ ≤ B := by
    intro θ q hq
    have hinvb : ‖(c θ - q.1)⁻¹‖ ≤ 2 / r := by
      rw [norm_inv]
      rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) (hfar θ q hq)) (by positivity)]
      calc (2 / r)⁻¹ = r / 2 := by rw [inv_div]
        _ ≤ ‖c θ - q.1‖ := hfar θ q hq
    have hinv2 : ‖(((c θ - q.1) ^ 2)⁻¹ : ℂ)‖ ≤ 4 / r ^ 2 := by
      rw [norm_inv, norm_pow]
      have h0 : 0 < ‖c θ - q.1‖ := lt_of_lt_of_le (by positivity) (hfar θ q hq)
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      calc (4 / r ^ 2)⁻¹ = (r / 2) ^ 2 := by field_simp; ring
        _ ≤ ‖c θ - q.1‖ ^ 2 := by gcongr; exact hfar θ q hq
    have hDq : ‖D (c θ) q.2‖ ≤ 8 * M / ε := hDbound _ (hc_mem θ) _ hq.2
    have hfq : ‖f (c θ, q.2)‖ ≤ M := hM _ (hc_mem θ) _
      ((mem_ball.1 hq.2).le.trans (by linarith) |> mem_closedBall.2)
    have hsnd : ‖(D (c θ) q.2).comp (ContinuousLinearMap.snd ℂ ℂ E)‖ ≤ 8 * M / ε :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by
          calc ‖D (c θ) q.2‖ * ‖ContinuousLinearMap.snd ℂ ℂ E‖ ≤ ‖D (c θ) q.2‖ * 1 := by
                gcongr; exact ContinuousLinearMap.norm_snd_le ℂ ℂ E
            _ ≤ 8 * M / ε := by rw [mul_one]; exact hDq)
    have hfst : ‖(((c θ - q.1) ^ 2)⁻¹ : ℂ) • ContinuousLinearMap.fst ℂ ℂ E‖ ≤ 4 / r ^ 2 := by
      rw [norm_smul]
      calc ‖(((c θ - q.1) ^ 2)⁻¹ : ℂ)‖ * ‖ContinuousLinearMap.fst ℂ ℂ E‖
          ≤ 4 / r ^ 2 * 1 := by
            gcongr
            exact ContinuousLinearMap.norm_fst_le ℂ ℂ E
        _ = 4 / r ^ 2 := mul_one _
    have hA : ‖(c θ - q.1)⁻¹ • (D (c θ) q.2).comp (ContinuousLinearMap.snd ℂ ℂ E)‖ ≤
        2 / r * (8 * M / ε) := by
      rw [norm_smul]; gcongr
    have hB' : ‖f (c θ, q.2) • ((((c θ - q.1) ^ 2)⁻¹ : ℂ) • ContinuousLinearMap.fst ℂ ℂ E)‖ ≤
        M * (4 / r ^ 2) := by
      rw [norm_smul]; gcongr
    calc ‖G' q θ‖ = ‖deriv c θ‖ * ‖(c θ - q.1)⁻¹ • (D (c θ) q.2).comp (ContinuousLinearMap.snd ℂ ℂ E) +
          f (c θ, q.2) • ((((c θ - q.1) ^ 2)⁻¹ : ℂ) • ContinuousLinearMap.fst ℂ ℂ E)‖ := norm_smul _ _
      _ ≤ r * (2 / r * (8 * M / ε) + M * (4 / r ^ 2)) := by
          rw [hdc_norm]
          gcongr
          exact (norm_add_le _ _).trans (add_le_add hA hB')
  -- differentiation under the integral sign
  have hΦ : ∀ q₀ ∈ V, HasFDerivAt (fun q => ∫ θ in (0 : ℝ)..2 * π, G q θ)
      (∫ θ in (0 : ℝ)..2 * π, G' q₀ θ) q₀ := by
    intro q₀ hq₀
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℂ) (s := V) (bound := fun _ => B) (hVo.mem_nhds hq₀) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Filter.eventually_of_mem (hVo.mem_nhds hq₀) fun q hq => (hG_cont q hq).aestronglyMeasurable
    · exact (hG_cont q₀ hq₀).intervalIntegrable _ _
    · have : Continuous (G' q₀) :=
        hG'_cont.comp (Continuous.prodMk continuous_const continuous_id : Continuous fun θ : ℝ =>
          ((⟨q₀, hq₀⟩ : V), θ))
      exact this.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun θ _ q hq => hG'_bound θ q hq
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun θ _ q hq => hG_diff θ q hq
  have hΦ_cont : ContinuousOn (fun q => ∫ θ in (0 : ℝ)..2 * π, G' q θ) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : V) θ => G' q θ) hG'_cont 0 (2 * π)
  have hΦ_C1 : ContDiffOn ℂ 1 (fun q => ∫ θ in (0 : ℝ)..2 * π, G q θ) V := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
      contDiffOn_succ_iff_fderiv_of_isOpen hVo]
    refine ⟨fun q hq => (hΦ q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hΦ_cont.congr fun q hq => (hΦ q hq).fderiv
  -- the Cauchy formula in the first variable
  have hcauchy : ∀ q ∈ V, f q = (2 * π * Complex.I)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, G q θ := by
    intro q hq
    have hd : DifferentiableOn ℂ (fun ξ => f (ξ, q.2)) (closedBall a r) := fun ξ hξ =>
      (h₁ (ξ, q.2) (hmem ξ hξ _ (hVsub q hq))).differentiableWithinAt
    have hq1 : q.1 ∈ ball a r := (ball_subset_ball (by linarith)) hq.1
    have := hd.circleIntegral_sub_inv_smul hq1
    change f q = (2 * π * Complex.I)⁻¹ • ∮ ξ in C(a, r), (ξ - q.1)⁻¹ • f (ξ, q.2)
    rw [this, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]
  refine ⟨V, hVo, ⟨mem_ball_self (by positivity), mem_ball_self (by positivity)⟩, ?_⟩
  refine ((hΦ_C1.const_smul ((2 * π * Complex.I)⁻¹ : ℂ)).mono inter_subset_right).congr
    fun q hq => ?_
  exact hcauchy q hq.2

/-- The splitting `ℂᵈ⁺¹ ≅ ℂ × ℂᵈ` off the first coordinate. -/
private def splitFirst (d : ℕ) : (Fin (d + 1) → ℂ) ≃L[ℂ] ℂ × (Fin d → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z 0, Fin.tail z)
      invFun := fun p => Fin.cons p.1 p.2
      map_add' := fun z w => rfl
      map_smul' := fun a z => rfl
      left_inv := fun z => Fin.cons_self_tail z
      right_inv := fun p => by simp }

/-- **Osgood's lemma**: a continuous function on an open subset of `ℂᵈ` which is holomorphic in
each coordinate separately is complex `C¹`. -/
theorem contDiffOn_of_separately_pi : ∀ (d : ℕ) {U : Set (Fin d → ℂ)}, IsOpen U →
    ∀ {f : (Fin d → ℂ) → ℂ}, ContinuousOn f U →
    (∀ z ∈ U, ∀ i, DifferentiableAt ℂ (fun t => f (Function.update z i t)) (z i)) →
    ContDiffOn ℂ 1 f U := by
  intro d
  induction d with
  | zero =>
    intro U hU f _ _
    have hf : f = fun _ => f 0 := funext fun z => congrArg f (Subsingleton.elim z 0)
    rw [hf]
    exact contDiffOn_const
  | succ d ih =>
    intro U hU f hc hsep
    set e := splitFirst d
    set g : ℂ × (Fin d → ℂ) → ℂ := f ∘ e.symm
    set U' := e.symm ⁻¹' U
    have hU' : IsOpen U' := hU.preimage e.symm.continuous
    have hg : ContDiffOn ℂ 1 g U' := by
      refine contDiffOn_of_separately_prod hU' (hc.comp e.symm.continuous.continuousOn fun _ h => h)
        (fun p hp => ?_) (fun p hp => ?_)
      · have h := hsep (Fin.cons p.1 p.2) hp 0
        simp only [Fin.update_cons_zero, Fin.cons_zero] at h
        exact h
      · let Up : Set (Fin d → ℂ) := {w | (Fin.cons p.1 w : Fin (d + 1) → ℂ) ∈ U}
        have hUp : IsOpen Up := hU.preimage (by fun_prop)
        have hpUp : p.2 ∈ Up := hp
        have hcUp : ContinuousOn (fun w => f (Fin.cons p.1 w)) Up :=
          hc.comp (by fun_prop) fun _ h => h
        have hsepUp : ∀ w ∈ Up, ∀ j, DifferentiableAt ℂ
            (fun t => f (Fin.cons p.1 (Function.update w j t))) (w j) := by
          intro w hw j
          have h := hsep (Fin.cons p.1 w) hw j.succ
          simp only [Fin.cons_succ] at h
          simpa only [Fin.cons_update] using h
        have := ih hUp hcUp hsepUp
        exact (this.differentiableOn one_ne_zero).differentiableAt (hUp.mem_nhds hpUp)
    have heq : f = g ∘ e := funext fun z => by simp [g]
    rw [heq]
    exact hg.comp_continuousLinearMap (e : (Fin (d + 1) → ℂ) →L[ℂ] ℂ × (Fin d → ℂ)) |>.mono
      fun z hz => by simpa [U'] using hz

end Osgood

end ComplexManifold

end RealizationFunctor
