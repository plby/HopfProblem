module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Osgood's lemma in two complex variables

A continuous function on an open subset of `ℂ × ℂ` that is holomorphic in each variable
separately is analytic. The proof expands the function by the Cauchy integral formula first in
the second and then in the first variable; the iterated Cauchy coefficients satisfy the Cauchy
estimates, so the resulting double power series converges absolutely on a polydisc and is
regrouped by total degree into a power series on `ℂ × ℂ`.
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
    (_hC : 0 ≤ C) (hg : ∀ z ∈ sphere c R, ‖g z‖ ≤ C) (n : ℕ) :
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
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ ζ ∈ closedBall a r, ∀ η ∈ closedBall b r, ‖f (ζ, η)‖ ≤ M := fun ζ hζ η hη =>
    (hC _ (by rw [mem_closedBall, Prod.dist_eq]; exact max_le hζ hη)).trans (le_max_left _ _)
  -- iterated Cauchy coefficients
  let c : ℕ → ℂ → ℂ := fun k ζ => cauchyCoeff (fun η => f (ζ, η)) b r k
  let B : ℕ → ℕ → ℂ := fun j k => cauchyCoeff (c k) a r j
  have hc_bound : ∀ k, ∀ ζ ∈ closedBall a r, ‖c k ζ‖ ≤ M * r⁻¹ ^ k := fun k ζ hζ =>
    norm_cauchyCoeff_le hr hM0 (fun η hη => hM ζ hζ η (sphere_subset_closedBall hη)) k
  have hB_bound : ∀ j k, ‖B j k‖ ≤ M * r⁻¹ ^ k * r⁻¹ ^ j := fun j k =>
    norm_cauchyCoeff_le hr (by positivity)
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
