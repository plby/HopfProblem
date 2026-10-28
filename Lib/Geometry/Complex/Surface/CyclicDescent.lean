/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Holomorphic functions and sections under a finite cyclic action -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry

/-- The Taylor coefficients of a cyclic eigenfunction have its character. -/
theorem cyclic_taylor_coefficients (m r : ℕ) (hm : 0 < m) (hr : r < m)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) (R : ℝ) (hR : 0 < R)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (he : ∀ z ∈ Metric.ball 0 R, f (ζ*z) = ζ^r * f z) (n : ℕ)
    (hn : n % m ≠ r) : iteratedDeriv n f 0 / n.factorial = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    (fun n => iteratedDeriv n f 0 / n.factorial)
  have hp : HasFPowerSeriesAt f p 0 :=
    (hf 0 (Metric.mem_ball_self hR)).hasFPowerSeriesAt
  let L : ℂ →L[ℂ] ℂ := ζ • ContinuousLinearMap.id ℂ ℂ
  have hpL : HasFPowerSeriesAt (f ∘ L) (p.compContinuousLinearMap L) 0 :=
    (show HasFPowerSeriesAt f p (L 0) by simpa using hp).compContinuousLinearMap
  have hpζ : HasFPowerSeriesAt (ζ^r • f) (ζ^r • p) 0 := hp.const_smul
  have eqp := hpL.eq_formalMultilinearSeries_of_eventually hpζ
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR) (fun z hz => he z hz))
  have hc := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q n (fun _ => 1)) eqp
  simp [p, L, FormalMultilinearSeries.compContinuousLinearMap,
    FormalMultilinearSeries.ofScalars, smul_eq_mul] at hc
  have hpow : ζ^n ≠ ζ^r := by
    intro h
    apply hn
    apply hζ.pow_inj (Nat.mod_lt n hm) hr
    calc
      ζ^(n % m) = ζ^n := by
        conv_rhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, hζ.pow_eq_one]
        simp
      _ = ζ^r := h
  exact (mul_eq_mul_right_iff.mp (by simpa [mul_comm] using hc)).resolve_left hpow

/-- A residue-class subseries converges on the corresponding power disc. -/
theorem residue_series_radius (m r : ℕ) (hm : 0 < m) (R : ℝ)
    (a : ℕ → ℂ)
    (hs : ∀ z ∈ Metric.ball (0 : ℂ) R, Summable (fun n => a n * z^n))
    (w : ℂ) (hw : w ∈ Metric.ball 0 (R^m)) (hR : 0 < R) :
    (‖w‖₊ : ENNReal) <
      (FormalMultilinearSeries.ofScalars ℂ (fun n => a (m*n+r))).radius := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w hm
  have hzR : ‖z‖ < R := by
    have hp : ‖z‖ ^ m < R ^ m := by simpa [← hz, norm_pow] using hw
    exact lt_of_not_ge (fun h => (not_le_of_gt hp) (pow_le_pow_left₀ hR.le h m))
  obtain ⟨t, hzt, htR⟩ := exists_between hzR
  have ht : 0 < t := (norm_nonneg z).trans_lt hzt
  have hst : Summable (fun n => ‖a n‖ * t^n) := by
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using
      (hs (t : ℂ) (by simpa [abs_of_pos ht] using htR)).norm
  have hi : Function.Injective (fun n : ℕ => m*n+r) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hij)
  have hsub := (hst.comp_injective hi).mul_right ((t^r)⁻¹)
  have hq : Summable (fun n => ‖a (m*n+r)‖ * (t^m)^n) := by
    convert! hsub using 1
    funext n
    simp only [Function.comp_apply, pow_add, pow_mul]
    field_simp
  have hle := (FormalMultilinearSeries.ofScalars ℂ (fun n => a (m*n+r))).le_radius_of_summable_norm
    (r := ⟨t^m, (pow_pos ht m).le⟩) (by
      simp only [FormalMultilinearSeries.ofScalars_norm]
      change Summable (fun n => ‖a (m*n+r)‖ * (t^m)^n)
      exact hq)
  apply lt_of_lt_of_le _ hle
  have hp : ‖w‖ < t^m := by
    rw [← hz, norm_pow]
    exact pow_lt_pow_left₀ hzt (norm_nonneg z) hm.ne'
  exact ENNReal.coe_lt_coe.mpr (show ‖w‖₊ < (⟨t^m, (pow_pos ht m).le⟩ : NNReal) from hp)

/-- A holomorphic cyclic eigenfunction descends after its character monomial is removed. -/
theorem cyclic_character_descent (m r : ℕ) (hm : 0 < m) (hr : r < m)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) (R : ℝ) (hR : 0 < R)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (he : ∀ z ∈ Metric.ball 0 R, f (ζ*z) = ζ^r * f z) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 (R^m)) ∧
      ∀ z ∈ Metric.ball 0 R, f z = z^r * F (z^m) := by
  let a : ℕ → ℂ := fun n => iteratedDeriv n f 0 / n.factorial
  let q := FormalMultilinearSeries.ofScalars ℂ (fun n => a (m*n+r))
  have hsum (z : ℂ) (hz : z ∈ Metric.ball 0 R) :
      HasSum (fun n => a n * z^n) (f z) := by
    convert! Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hz using 1
    funext n
    simp only [a, div_eq_mul_inv, sub_zero, smul_eq_mul]
    ring
  have hq (w : ℂ) (hw : w ∈ Metric.ball 0 (R^m)) : (‖w‖₊ : ENNReal) < q.radius :=
    residue_series_radius m r hm R a (fun z hz => (hsum z hz).summable) w hw hR
  refine ⟨q.sum, fun w hw => q.analyticOnNhd w ?_, ?_⟩
  · simpa only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using hq w hw
  intro z hz
  have hzm : z^m ∈ Metric.ball (0 : ℂ) (R^m) := by
    simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hz ⊢
    exact pow_lt_pow_left₀ hz (norm_nonneg z) hm.ne'
  have hqs : HasSum (fun n => a (m*n+r) * (z^m)^n) (q.sum (z^m)) := by
    have hball := q.hasFPowerSeriesOnBall ((bot_le : (0 : ENNReal) ≤ ‖z^m‖₊).trans_lt (hq _ hzm))
    simpa [q, FormalMultilinearSeries.ofScalars, smul_eq_mul] using
      hball.hasSum (by simpa only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using hq _ hzm)
  have hi : Function.Injective (fun n : ℕ => m*n+r) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hij)
  have hzero (n : ℕ) (hn : n ∉ Set.range (fun j : ℕ => m*j+r)) : a n * z^n = 0 := by
    have hnr : n % m ≠ r := by
      intro h
      apply hn
      exact ⟨n / m, by dsimp; have := Nat.mod_add_div n m; omega⟩
    rw [show a n = 0 from cyclic_taylor_coefficients m r hm hr ζ hζ R hR f hf he n hnr,
      zero_mul]
  apply (hsum z hz).unique
  apply (hi.hasSum_iff hzero).mp
  convert! hqs.mul_left (z^r) using 1
  funext n
  simp only [Function.comp_apply, pow_add, pow_mul]
  ring

/-- A fibrewise affine map over a rotation. -/
def cyclicAffineMap (ζ : ℂ) (a b : ℂ → ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (ζ*p.1,a p.1*p.2+b p.1)

/-- The base coordinate of an iterated affine rotation. -/
theorem cyclicAffineMap_iterate_fst (ζ : ℂ) (a b : ℂ → ℂ) (n : ℕ) (p : ℂ × ℂ) :
    ((cyclicAffineMap ζ a b)^[n] p).1 = ζ^n*p.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [cyclicAffineMap, ih, pow_succ]
    ring

/-- Iterating an affine rotation preserves holomorphic constant sections. -/
theorem cyclicAffineMap_iterate_analytic (ζ : ℂ) (hζ : ‖ζ‖ = 1) (R : ℝ)
    (a b : ℂ → ℂ) (ha : AnalyticOnNhd ℂ a (Metric.ball 0 R))
    (hb : AnalyticOnNhd ℂ b (Metric.ball 0 R)) (c : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (fun w => ((cyclicAffineMap ζ a b)^[n] (w,c)).2)
      (Metric.ball 0 R) := by
  induction n with
  | zero => exact analyticOnNhd_const
  | succ n ih =>
    intro w hw
    have hmem : ζ^n*w ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, norm_mul, norm_pow, hζ] using hw
    have hlin : AnalyticAt ℂ (fun w : ℂ => ζ^n*w) w := analyticAt_const.mul analyticAt_id
    have hh := ((ha _ hmem).comp hlin).mul (ih w hw) |>.add ((hb _ hmem).comp hlin)
    convert! hh using 1
    funext w
    rw [Function.iterate_succ_apply']
    simp only [cyclicAffineMap, cyclicAffineMap_iterate_fst,
      Pi.add_apply, Pi.mul_apply, Function.comp_apply]

/-- The average of a constant section under a finite affine action is invariant. -/
theorem cyclic_affine_average (m : ℕ) (hm : 0 < m) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ m) (R : ℝ) (a b : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ a (Metric.ball 0 R)) (hb : AnalyticOnNhd ℂ b (Metric.ball 0 R))
    (hcycle : ∀ p : ℂ × ℂ, p.1 ∈ Metric.ball 0 R → (cyclicAffineMap ζ a b)^[m] p = p)
    (c : ℂ) :
    let f := fun w => (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
      ((cyclicAffineMap ζ a b)^[j] ((ζ^j)⁻¹*w,c)).2
    AnalyticOnNhd ℂ f (Metric.ball 0 R) ∧
      ∀ w ∈ Metric.ball 0 R, f (ζ*w) = a w*f w+b w := by
  have hnorm := hζ.norm'_eq_one hm.ne'
  have hz : ζ ≠ 0 := by intro h; simp [h] at hnorm
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let g := fun j w => ((cyclicAffineMap ζ a b)^[j] ((ζ^j)⁻¹*w,c)).2
  have hg (j : ℕ) : AnalyticOnNhd ℂ (g j) (Metric.ball 0 R) := by
    intro w hw
    have hw' : (ζ^j)⁻¹*w ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, norm_mul, norm_inv, norm_pow, hnorm] using hw
    exact (cyclicAffineMap_iterate_analytic ζ hnorm R a b ha hb c j _ hw').comp
      (analyticAt_const.mul analyticAt_id)
  have hrec (j : ℕ) (w : ℂ) : g (j+1) (ζ*w) = a w*g j w+b w := by
    have hi : (ζ^(j+1))⁻¹*(ζ*w) = (ζ^j)⁻¹*w := by
      simp only [pow_succ, mul_inv_rev]
      field_simp
    dsimp only [g]
    rw [hi, Function.iterate_succ_apply']
    simp only [cyclicAffineMap, cyclicAffineMap_iterate_fst]
    have hbase : ζ^j*((ζ^j)⁻¹*w) = w := by field_simp
    rw [hbase]
  have hlast (w : ℂ) (hw : w ∈ Metric.ball 0 R) : g m w = c := by
    dsimp only [g]
    rw [hζ.pow_eq_one, inv_one, one_mul, hcycle (w,c) hw]
  dsimp only
  change AnalyticOnNhd ℂ (fun w => (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, g j w)
      (Metric.ball 0 R) ∧ _
  constructor
  · exact analyticOnNhd_const.mul (fun w hw => Finset.analyticAt_fun_sum (Finset.range m) (fun j _ => hg j w hw))
  intro w hw
  have hzw : ζ*w ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, norm_mul, hnorm] using hw
  have hshift : (∑ j ∈ Finset.range m, g j (ζ*w)) =
      ∑ j ∈ Finset.range m, g (j+1) (ζ*w) := by
    have h := Finset.sum_range_succ' (fun j => g j (ζ*w)) m
    rw [Finset.sum_range_succ, hlast _ hzw] at h
    have hg0 : g 0 (ζ*w) = c := rfl
    rw [hg0] at h
    linear_combination h
  change (m : ℂ)⁻¹ * (∑ j ∈ Finset.range m, g j (ζ*w)) =
    a w * ((m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, g j w) + b w
  rw [hshift]
  simp only [hrec, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp

/-- A finite affine action has the invariant section given by averaging the zero section. -/
theorem cyclic_affine_invariant_section (m : ℕ) (hm : 0 < m) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ m) (R : ℝ) (hR : 0 < R) (a b : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ a (Metric.ball 0 R)) (hb : AnalyticOnNhd ℂ b (Metric.ball 0 R))
    (hcycle : ∀ p : ℂ × ℂ, p.1 ∈ Metric.ball 0 R → (cyclicAffineMap ζ a b)^[m] p = p) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball 0 R) ∧
      (∀ w ∈ Metric.ball 0 R, f (ζ*w) = a w*f w+b w) ∧
      ∀ w ∈ Metric.ball 0 R,
        f w = (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
          ((cyclicAffineMap ζ a b)^[j] ((ζ^j)⁻¹*w,0)).2 := by
  exact ⟨_, (cyclic_affine_average m hm ζ hζ R a b ha hb hcycle 0).1,
    (cyclic_affine_average m hm ζ hζ R a b ha hb hcycle 0).2, fun _ _ => rfl⟩

/-- The product of a line multiplier around a cyclic orbit. -/
def cyclicLineNorm (m : ℕ) (ζ : ℂ) (a : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∏ j ∈ Finset.range m, a (ζ^j*w)

/-- Iteration of a line multiplier is the product along the orbit. -/
theorem cyclicAffineMap_iterate_linear (ζ ξ : ℂ) (a : ℂ → ℂ) (n : ℕ) (p : ℂ × ℂ) :
    ((cyclicAffineMap ζ (fun w => ξ*a w) (fun _ => 0))^[n] p).2 =
      ξ^n * cyclicLineNorm n ζ a p.1 * p.2 := by
  induction n with
  | zero => simp [cyclicLineNorm]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [cyclicAffineMap, cyclicAffineMap_iterate_fst, ih, cyclicLineNorm,
      Finset.prod_range_succ, pow_succ]
    ring

/-- A cyclic line multiplier admits a nonvanishing holomorphic eigenframe near the origin. -/
theorem cyclic_line_eigenframe (m r : ℕ) (hm : 0 < m) (hr : r < m)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) (R : ℝ) (hR : 0 < R)
    (a : ℂ → ℂ) (ha : AnalyticOnNhd ℂ a (Metric.ball 0 R))
    (ha0 : a 0 = ζ^r) (hcycle : ∀ w ∈ Metric.ball 0 R, cyclicLineNorm m ζ a w = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ e : ℂ → ℂ,
      AnalyticOnNhd ℂ e (Metric.ball 0 ρ) ∧ e 0 = 1 ∧
      (∀ w ∈ Metric.ball 0 ρ, e w ≠ 0) ∧
      (∀ w ∈ Metric.ball 0 ρ, a w * e w = ζ^r * e (ζ*w)) ∧
      ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball 0 ρ) →
        (∀ w ∈ Metric.ball 0 ρ, f (ζ*w) = a w * f w) →
        ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 (ρ^m)) ∧
          (∀ w ∈ Metric.ball 0 ρ, f w = w^r * e w * F (w^m)) ∧
          (∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (ρ^m)) →
            (∀ w ∈ Metric.ball 0 ρ, f w = w^r * e w * H (w^m)) →
            EqOn H F (Metric.ball 0 (ρ^m))) := by
  have hnorm := hζ.norm'_eq_one hm.ne'
  have hz : ζ ≠ 0 := by intro h; simp [h] at hnorm
  have hzr : ζ^r ≠ 0 := pow_ne_zero _ hz
  let A := cyclicAffineMap ζ (fun w => (ζ^r)⁻¹*a w) (fun _ => 0)
  have hAm (p : ℂ × ℂ) (hp : p.1 ∈ Metric.ball 0 R) : A^[m] p = p := by
    apply Prod.ext
    · simpa [A, hζ.pow_eq_one] using
        cyclicAffineMap_iterate_fst ζ (fun w => (ζ^r)⁻¹*a w) (fun _ => 0) m p
    · rw [cyclicAffineMap_iterate_linear, hcycle p.1 hp]
      have hpow : ((ζ^r)⁻¹)^m = 1 := by
        rw [inv_pow, ← pow_mul, Nat.mul_comm r m, pow_mul, hζ.pow_eq_one]
        simp
      simp [hpow]
  let e := fun w => (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
    (A^[j] ((ζ^j)⁻¹*w,1)).2
  have he := cyclic_affine_average m hm ζ hζ R (fun w => (ζ^r)⁻¹*a w) (fun _ => 0)
    (analyticOnNhd_const.mul ha) analyticOnNhd_const hAm 1
  change AnalyticOnNhd ℂ e (Metric.ball 0 R) ∧ _ at he
  have he0 : e 0 = 1 := by
    have hfix : A (0,1) = (0,1) := by simp [A, cyclicAffineMap, ha0, hzr]
    have hit (j : ℕ) : A^[j] (0,1) = (0,1) := Function.iterate_fixed hfix j
    simp [e, hit, Nat.cast_ne_zero.mpr hm.ne']
  have hne : ∀ᶠ w in 𝓝 (0 : ℂ), e w ≠ 0 :=
    (he.1 0 (Metric.mem_ball_self hR)).continuousAt.eventually_ne (by simp [he0])
  obtain ⟨ε, hε, hεe⟩ := Metric.eventually_nhds_iff.mp hne
  let ρ := min ε R
  have hρ : 0 < ρ := lt_min hε hR
  have hρR : ρ ≤ R := min_le_right _ _
  have hemem (w : ℂ) (hw : w ∈ Metric.ball 0 ρ) : e w ≠ 0 :=
    hεe (lt_of_lt_of_le hw (min_le_left _ _))
  have hehol : AnalyticOnNhd ℂ e (Metric.ball 0 ρ) := he.1.mono (Metric.ball_subset_ball hρR)
  have hrot (w : ℂ) (hw : w ∈ Metric.ball 0 ρ) : ζ*w ∈ Metric.ball (0 : ℂ) ρ := by
    simpa [Metric.mem_ball, norm_mul, hnorm] using hw
  have hecov (w : ℂ) (hw : w ∈ Metric.ball 0 ρ) : a w*e w = ζ^r*e (ζ*w) := by
    have h := he.2 w (Metric.ball_subset_ball hρR hw)
    change e (ζ*w) = (ζ^r)⁻¹*a w*e w+0 at h
    rw [h]
    field_simp
    ring
  refine ⟨ρ, hρ, hρR, e, hehol, he0, hemem, hecov, ?_⟩
  intro f hf hfrot
  have hg : AnalyticOnNhd ℂ (fun w => f w/e w) (Metric.ball 0 ρ) := by
    intro w hw
    exact (hf w hw).div (hehol w hw) (hemem w hw)
  have hgrot (w : ℂ) (hw : w ∈ Metric.ball 0 ρ) :
      f (ζ*w)/e (ζ*w) = ζ^r*(f w/e w) := by
    rw [hfrot w hw]
    have hh := hecov w hw
    rw [← mul_div_assoc]
    apply (div_eq_div_iff (hemem _ (hrot _ hw)) (hemem _ hw)).mpr
    linear_combination f w * hh
  obtain ⟨F, hF, hFeq⟩ := cyclic_character_descent m r hm hr ζ hζ ρ hρ
    (fun w => f w/e w) hg hgrot
  have hfactor (w : ℂ) (hw : w ∈ Metric.ball 0 ρ) :
      f w = w^r*e w*F (w^m) := by
    have hh := (div_eq_iff (hemem w hw)).mp (hFeq w hw)
    linear_combination hh
  refine ⟨F, hF, hfactor, ?_⟩
  intro H hH hHeq
  apply hH.eqOn_of_preconnected_of_frequently_eq hF (convex_ball (0 : ℂ) (ρ^m)).isPreconnected
    (Metric.mem_ball_self (pow_pos hρ m))
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (pow_pos hρ m))] with z hz0 hzball
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hm
  have hwρ : w ∈ Metric.ball (0 : ℂ) ρ := by
    have hp : ‖w‖^m < ρ^m := by simpa [← hw, norm_pow] using hzball
    simpa only [Metric.mem_ball, dist_zero_right] using
      lt_of_not_ge (fun h => (not_le_of_gt hp) (pow_le_pow_left₀ hρ.le h m))
  have hw0 : w ≠ 0 := by
    intro h
    apply hz0
    simpa [h, hm.ne'] using hw.symm
  have hc : w^r*e w ≠ 0 := mul_ne_zero (pow_ne_zero _ hw0) (hemem w hwρ)
  have hEq := (hHeq w hwρ).symm.trans (hfactor w hwρ)
  rw [hw] at hEq
  exact mul_left_cancel₀ hc hEq

end ComplexGeometry
end

noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace ComplexGeometry

/-- The character-weighted average `m⁻¹ ∑_{j<m} ξ^{-j} g^j` of the iterates of a germ. -/
def cyclicAverage (g : ℂ → ℂ) (m : ℕ) (ξ w : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, ξ^(-(j : ℤ)) * g^[j] w

/-- The iterates of an analytic germ fixing zero are analytic germs fixing zero, with derivative
the corresponding power of the derivative. -/
private theorem iterate_germ (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (j : ℕ) :
    AnalyticAt ℂ g^[j] 0 ∧ g^[j] 0 = 0 ∧ deriv g^[j] 0 = deriv g 0 ^ j := by
  induction j with
  | zero => exact ⟨analyticAt_id, rfl, by simp⟩
  | succ j ih =>
    obtain ⟨ha, h0, hd⟩ := ih
    rw [Function.iterate_succ]
    have ha' : AnalyticAt ℂ g^[j] (g 0) := by rwa [hg0]
    refine ⟨ha'.comp hg, by simp [hg0, h0], ?_⟩
    rw [deriv_comp 0 ha'.differentiableAt hg.differentiableAt, hg0, hd, pow_succ]

/-- Linearization of a finite-order holomorphic germ: the character-weighted average of its
iterates has derivative one, intertwines the germ with multiplication by its derivative, and is
a biholomorphic chart near zero. -/
theorem finite_germ_linearization (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) (m : ℕ) (hm : 0 < m) (hgm : g^[m] =ᶠ[𝓝 (0 : ℂ)] id)
    (ξ : ℂ) (hξ : IsPrimitiveRoot ξ m) (hd : deriv g 0 = ξ) :
    deriv (cyclicAverage g m ξ) 0 = 1 ∧
    (fun w => cyclicAverage g m ξ (g w)) =ᶠ[𝓝 (0 : ℂ)] (fun w => ξ*cyclicAverage g m ξ w) ∧
    ∃ e : OpenPartialHomeomorph ℂ ℂ, 0 ∈ e.source ∧ e 0 = 0 ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      e =ᶠ[𝓝 (0 : ℂ)] cyclicAverage g m ξ := by
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hm.ne'
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hit := iterate_germ g hg hg0
  -- analyticity and derivative of the average
  have hA : AnalyticAt ℂ (cyclicAverage g m ξ) 0 := by
    have : cyclicAverage g m ξ = fun w =>
        (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, ξ^(-(j : ℤ)) * g^[j] w := rfl
    rw [this]
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul (hit j).1
  have hD : HasDerivAt (cyclicAverage g m ξ) 1 0 := by
    have hs : HasDerivAt (fun w => ∑ j ∈ Finset.range m, ξ^(-(j : ℤ)) * g^[j] w)
        (∑ j ∈ Finset.range m, ξ^(-(j : ℤ)) * deriv g 0 ^ j) 0 := by
      apply HasDerivAt.fun_sum
      intro j _
      have h := ((hit j).1.differentiableAt.hasDerivAt).const_mul (ξ^(-(j : ℤ)))
      rwa [(hit j).2.2] at h
    have h1 := hs.const_mul ((m : ℂ)⁻¹)
    have hval : (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, ξ^(-(j : ℤ)) * deriv g 0 ^ j = 1 := by
      rw [hd]
      have : ∀ j ∈ Finset.range m, ξ^(-(j : ℤ)) * ξ ^ j = 1 := by
        intro j _
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hξ0)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hm0]
    rw [hval] at h1
    exact h1
  refine ⟨hD.deriv, ?_, ?_⟩
  · -- equivariance
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    filter_upwards [hgm] with w hw
    have hw' : g^[k+1] w = w := hw
    have hξk : ξ ^ (k + 1) = 1 := hξ.pow_eq_one
    simp only [cyclicAverage]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hterm : ∀ j ∈ Finset.range k, ξ^(-(j : ℤ)) * g^[j] (g w) =
        ξ * (ξ^(-((j + 1 : ℕ) : ℤ)) * g^[j + 1] w) := by
      intro j _
      rw [← Function.iterate_succ_apply, ← mul_assoc]
      congr 1
      rw [show (-((j + 1 : ℕ) : ℤ)) = -(j : ℤ) + -1 by push_cast; ring, zpow_add₀ hξ0,
        zpow_neg_one]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Function.iterate_succ_apply, hw']
    have hlast : ξ^(-(k : ℤ)) = ξ := by
      rw [zpow_neg, zpow_natCast]
      exact inv_eq_of_mul_eq_one_left (by rw [← pow_succ']; exact hξk)
    rw [hlast]
    simp only [Nat.cast_zero, neg_zero, zpow_zero, Function.iterate_zero, id_eq, one_mul]
    ring
  · -- the inverse function theorem
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hA.eventually_analyticAt
    have hAon : AnalyticOnNhd ℂ (cyclicAverage g m ξ) (Metric.ball 0 ε) := fun y hy => hball y hy
    obtain ⟨ψ, hψ, h0, hsub, hinv⟩ := holomorphic_inverse_chart Metric.isOpen_ball
      (hAon.contDiffOn Metric.isOpen_ball.uniqueDiffOn) (Metric.mem_ball_self hε) (by rw [hD.deriv]; exact one_ne_zero)
    refine ⟨ψ, h0, ?_, ?_, ?_, ?_⟩
    · rw [hψ]
      simp [cyclicAverage, (hit _).2.1]
    · rw [hψ]
      exact hAon.mono hsub
    · exact (hinv.differentiableOn one_ne_zero).analyticOnNhd ψ.open_target
    · rw [hψ]

/-- A holomorphic germ invariant under a primitive rotation of order `m` is a holomorphic function
of `w^m`, uniquely, and its order is `m` times the order downstairs. -/
theorem cyclic_holomorphic_descent (m : ℕ) (hm : 0 < m) (ξ : ℂ)
    (hξ : IsPrimitiveRoot ξ m) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hinv : (fun w => f (ξ*w)) =ᶠ[𝓝 (0 : ℂ)] f) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      f =ᶠ[𝓝 (0 : ℂ)] (fun w => F (w^m)) ∧
      (∀ F' : ℂ → ℂ, AnalyticAt ℂ F' 0 →
        f =ᶠ[𝓝 (0 : ℂ)] (fun w => F' (w^m)) → F' =ᶠ[𝓝 (0 : ℂ)] F) ∧
      (analyticOrderAt f 0 ≠ ⊤ → analyticOrderAt f 0 = m*analyticOrderAt F 0) := by
  obtain ⟨R₁, hR₁, h₁⟩ := Metric.eventually_nhds_iff_ball.mp (hinv.and hf.eventually_analyticAt)
  have hfR : AnalyticOnNhd ℂ f (Metric.ball 0 R₁) := fun z hz => (h₁ z hz).2
  have he : ∀ z ∈ Metric.ball (0 : ℂ) R₁, f (ξ*z) = ξ^0 * f z := fun z hz => by
    rw [pow_zero, one_mul]; exact (h₁ z hz).1
  obtain ⟨F, hF, hfF⟩ := cyclic_character_descent m 0 hm hm ξ hξ R₁ hR₁ f hfR he
  have hFa : AnalyticAt ℂ F 0 := hF 0 (Metric.mem_ball_self (pow_pos hR₁ m))
  have hfeq : f =ᶠ[𝓝 (0 : ℂ)] (fun w => F (w^m)) := by
    filter_upwards [Metric.ball_mem_nhds 0 hR₁] with z hz
    rw [hfF z hz, pow_zero, one_mul]
  have hpow : Tendsto (fun w : ℂ => w^m) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hm.ne'] using ((continuous_pow m).tendsto (0 : ℂ))
  refine ⟨F, hFa, hfeq, ?_, ?_⟩
  · intro F' _ hF'
    obtain ⟨ε, hε, hεe⟩ := Metric.eventually_nhds_iff_ball.mp (hF'.symm.trans hfeq)
    filter_upwards [Metric.ball_mem_nhds 0 (pow_pos hε m)] with u hu
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u hm
    have hwε : w ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢
      rw [← hw, norm_pow] at hu
      exact (pow_lt_pow_iff_left₀ (norm_nonneg w) hε.le hm.ne').mp hu
    have := hεe w hwε
    simpa [hw] using this
  · intro htop
    rw [analyticOrderAt_congr hfeq] at htop ⊢
    cases hk : analyticOrderAt F 0 with
    | top =>
      exfalso
      apply htop
      rw [analyticOrderAt_eq_top] at hk ⊢
      exact hpow.eventually hk
    | coe k =>
      obtain ⟨H, hH, hH0, hFH⟩ := (hFa.analyticOrderAt_eq_natCast).mp hk
      have hp0 : AnalyticAt ℂ (fun w : ℂ => w^m) 0 := (differentiable_pow m).analyticAt 0
      have hcomp : AnalyticAt ℂ (fun w : ℂ => H (w^m)) 0 :=
        AnalyticAt.comp_of_eq hH hp0 (by simp [zero_pow hm.ne'])
      have hcomp0 : H (0^m) ≠ 0 := by simpa [zero_pow hm.ne'] using hH0
      have hord : analyticOrderAt (fun w => F (w^m)) 0 = ((m * k : ℕ) : ℕ∞) := by
        apply ((AnalyticAt.comp_of_eq hFa hp0 (by simp [zero_pow hm.ne'])).analyticOrderAt_eq_natCast).mpr
        refine ⟨fun w => H (w^m), hcomp, hcomp0, ?_⟩
        filter_upwards [hpow.eventually hFH] with w hw
        simp only [Function.comp_apply, smul_eq_mul, sub_zero] at hw ⊢
        rw [hw, pow_mul]
      rw [hord]
      push_cast
      rfl

/-- The leading coefficient of a germ transformed by a rotation through a holomorphic unit
multiplier: if `f(ξ w) = a(w) f(w)` and `f` has order `n`, then `ξ^n = a(0)`. -/
theorem varying_character_order (f a : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (ha : AnalyticAt ℂ a 0) (ha0 : a 0 ≠ 0) (ξ : ℂ) (hξ : ξ ≠ 0) (n : ℕ)
    (hn : analyticOrderAt f 0 = n)
    (heq : (fun w => f (ξ*w)) =ᶠ[𝓝 (0 : ℂ)] (fun w => a w*f w)) : ξ^n = a 0 := by
  obtain ⟨h, hh, hh0, hfh⟩ := (hf.analyticOrderAt_eq_natCast).mp hn
  have hmul : Tendsto (fun w : ℂ => ξ * w) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul ξ).tendsto (0 : ℂ)
  have hloc : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ξ^n * h (ξ * w) = a w * h w := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), (ξ * w)^n * h (ξ * w) = a w * (w^n * h w) := by
      filter_upwards [heq, hfh, hmul.eventually hfh] with w hw1 hw2 hw3
      simp only [smul_eq_mul, sub_zero] at hw2 hw3
      rw [← hw3, ← hw2]
      exact hw1
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hw0
    have hwn : w ^ n ≠ 0 := pow_ne_zero _ hw0
    rw [mul_pow] at hw
    apply mul_left_cancel₀ hwn
    linear_combination hw
  have hL : Tendsto (fun w => ξ^n * h (ξ * w)) (𝓝[≠] (0 : ℂ)) (𝓝 (ξ^n * h 0)) := by
    have : Tendsto (fun w => h (ξ * w)) (𝓝 (0 : ℂ)) (𝓝 (h 0)) := by
      exact hh.continuousAt.tendsto.comp hmul
    exact (this.const_mul _).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun w => a w * h w) (𝓝[≠] (0 : ℂ)) (𝓝 (a 0 * h 0)) :=
    ((ha.continuousAt.tendsto).mul hh.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique (hL.congr' hloc) hR
  exact mul_right_cancel₀ hh0 this

universe u

/-- Identity theorem on a connected complex curve: a holomorphic function vanishing near one point
vanishes everywhere. -/
theorem holomorphic_zero_germ {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X)
    (f : X → ℂ) (hf : ComplexGeometry.Hol a.charts
      ComplexGeometry.complexCharts f) (p : X)
    (hp : f =ᶠ[𝓝 p] (fun _ => 0)) : ∀ x, f x = 0 := by
  let := a.charts
  let := a.manifold
  have hmer : CurveMeromorphic a f := by
    intro x
    have hi := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 (modelWithCornersSelf ℂ ℂ)) x
    have hsi := contMDiffAt_symm_of_mem_maximalAtlas hi (mem_chart_target ℂ x)
    have hc := contMDiffAt_iff_contDiffAt.mp
      ((hf ((chartAt ℂ x).symm (chartAt ℂ x x))).comp (chartAt ℂ x x) hsi)
    have han : AnalyticAt ℂ (curveLocalFunction a f x) (chartAt ℂ x x) :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        ((hc.eventually (by norm_num)).mono fun _ hw => hw.differentiableAt one_ne_zero)
    exact han.meromorphicNFAt
  have h0 : CurveMeromorphic a (fun _ => (0 : ℂ)) := fun _ => analyticAt_const.meromorphicNFAt
  have he := curveMeromorphic_eq_of_eventuallyEq a f _ hmer h0 p hp
  exact fun x => congrFun he x

end ComplexGeometry
end
