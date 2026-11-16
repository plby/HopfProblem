/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Lib.Analysis.Complex.Osgood

/-!
# The odd Jacobi theta function with unit periods

The odd theta function `odd x T = -i ∑ (-1)^n exp(πi(n+1/2)²T + 2πi(n+1/2)x)` with full lattice
periods `1, T` (the unit-period form of `θ₁`, DLMF 20.2.1), its Gaussian bounds, normal
convergence, joint analyticity, termwise differentiation, and its expressions through Mathlib's
`jacobiTheta₂` and through the sine series.
-/

@[expose] public noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace JacobiTheta

/-- The `n`-th term of the odd theta series, differentiated `j` times in the first argument and
`k` times in the period. -/
def oddTerm (j k : ℕ) (n : ℤ) (x T : ℂ) : ℂ :=
  -Complex.I * (-1 : ℂ)^n *
    (2 * Real.pi * Complex.I * ((n : ℂ) + 1/2))^j *
    (Real.pi * Complex.I * ((n : ℂ) + 1/2)^2)^k *
    Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1/2)^2 * T +
      2 * Real.pi * Complex.I * ((n : ℂ) + 1/2) * x)

/-- The odd theta function with unit periods `1, T`. -/
def odd (x T : ℂ) : ℂ := ∑' n : ℤ, oddTerm 0 0 n x T

/-- The derivative of the odd theta function in its first argument at the origin. -/
def oddDerivative (T : ℂ) : ℂ := deriv (fun x => odd x T) 0

private lemma neg_one_zpow_eq_exp (n : ℤ) :
    (-1 : ℂ)^n = Complex.exp (n * (Real.pi * Complex.I)) := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma oddTerm_zero_eq (n : ℤ) (x T : ℂ) :
    oddTerm 0 0 n x T = -Complex.I * Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x) *
      jacobiTheta₂_term n (x+(T+1)/2) T := by
  simp only [oddTerm, pow_zero, mul_one, jacobiTheta₂_term, neg_one_zpow_eq_exp]
  rw [mul_assoc (-Complex.I), mul_assoc (-Complex.I), ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

private lemma oddTerm_eq (j k : ℕ) (n : ℤ) (x T : ℂ) :
    oddTerm j k n x T = (2 * Real.pi * Complex.I * ((n : ℂ) + 1/2))^j *
      (Real.pi * Complex.I * ((n : ℂ) + 1/2)^2)^k * oddTerm 0 0 n x T := by
  simp only [oddTerm, pow_zero, mul_one]
  ring

private lemma norm_oddTerm (j k : ℕ) (n : ℤ) (x T : ℂ) :
    ‖oddTerm j k n x T‖ = (2 * Real.pi * |(n : ℝ) + 1/2|)^j *
      (Real.pi * ((n : ℝ) + 1/2)^2)^k *
      Real.exp (-Real.pi * ((n : ℝ) + 1/2)^2 * T.im - 2 * Real.pi * ((n : ℝ) + 1/2) * x.im) := by
  have hr : ((n : ℂ) + 1/2) = (((n : ℝ) + 1/2 : ℝ) : ℂ) := by push_cast; ring
  rw [oddTerm, hr, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow, norm_pow, Complex.norm_exp]
  congr 1
  · congr 1
    · congr 1
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      ring
    · congr 1
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, sq_abs]
      ring
  · congr 1
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, pow_two]
    ring

/-- Uniform Gaussian bound for the differentiated odd theta terms on a compact subset of
`ℂ × {Im T > 0}`. -/
theorem odd_gaussian_bound (K : Set (ℂ × ℂ)) (hK : IsCompact K)
    (hH : ∀ p ∈ K, 0 < p.2.im) (j k : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ p ∈ K, ∀ n : ℤ,
      ‖oddTerm j k n p.1 p.2‖ ≤ C * (1 + |(n : ℝ)|)^(j+2*k) *
        Real.exp (-ε*(n : ℝ)^2+C*|(n : ℝ)|+C) := by
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, δ ≤ p.2.im := by
    rcases K.eq_empty_or_nonempty with hKe | hKn
    · exact ⟨1, one_pos, by simp [hKe]⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hKn
        (Complex.continuous_im.comp continuous_snd).continuousOn
      exact ⟨p₀.2.im, hH p₀ hp₀, fun p hp => hmin hp⟩
  obtain ⟨S₀, hS₀⟩ := hK.exists_bound_of_continuousOn
    (Complex.continuous_im.comp continuous_fst).continuousOn
  set S := max S₀ 0
  have hS : 0 ≤ S := le_max_right _ _
  have hSK : ∀ p ∈ K, |p.1.im| ≤ S := fun p hp =>
    (by simpa [Real.norm_eq_abs] using hS₀ p hp : |p.1.im| ≤ S₀).trans (le_max_left _ _)
  set C := max ((2 * Real.pi)^j * Real.pi^k)
    (max (Real.pi * δ + 2 * Real.pi * S) (max (Real.pi * S) 1))
  have hC1 : 1 ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨Real.pi * δ, C, mul_pos Real.pi_pos hδ, by linarith, ?_⟩
  intro p hp n
  rw [norm_oddTerm]
  set r : ℝ := (n : ℝ) + 1/2
  have hr : |r| ≤ 1 + |(n : ℝ)| := by
    calc |r| ≤ |(n : ℝ)| + |(1/2 : ℝ)| := abs_add_le _ _
      _ ≤ 1 + |(n : ℝ)| := by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; linarith
  have hr2 : r^2 ≤ (1 + |(n : ℝ)|)^2 := by
    rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hr2' : (n : ℝ)^2 - |(n : ℝ)| ≤ r^2 := by
    have : (n : ℝ) ≥ -|(n : ℝ)| := neg_abs_le _
    have hrr : r^2 = (n : ℝ)^2 + n + 1/4 := by simp only [r]; ring
    rw [hrr]; linarith
  have hpre : (2 * Real.pi * |r|)^j * (Real.pi * r^2)^k ≤
      ((2 * Real.pi)^j * Real.pi^k) * (1 + |(n : ℝ)|)^(j+2*k) := by
    calc (2 * Real.pi * |r|)^j * (Real.pi * r^2)^k
        ≤ (2 * Real.pi * (1 + |(n : ℝ)|))^j * (Real.pi * (1 + |(n : ℝ)|)^2)^k := by
          gcongr
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add]; ring
  have hexp : -Real.pi * r^2 * p.2.im - 2 * Real.pi * r * p.1.im ≤
      -(Real.pi * δ) * (n : ℝ)^2 + C * |(n : ℝ)| + C := by
    have hT := hδK p hp
    have hx := hSK p hp
    have e1 : -Real.pi * r^2 * p.2.im ≤ -Real.pi * δ * ((n : ℝ)^2 - |(n : ℝ)|) := by
      have : Real.pi * δ * ((n : ℝ)^2 - |(n : ℝ)|) ≤ Real.pi * r^2 * p.2.im := by
        calc Real.pi * δ * ((n : ℝ)^2 - |(n : ℝ)|) ≤ Real.pi * δ * r^2 := by
              gcongr
          _ ≤ Real.pi * r^2 * p.2.im := by
              have h0 : 0 ≤ Real.pi * r^2 := by positivity
              have := mul_le_mul_of_nonneg_left hT h0
              linarith
      linarith
    have e2 : -2 * Real.pi * r * p.1.im ≤ 2 * Real.pi * S * (|(n : ℝ)| + 1/2) := by
      have : |r * p.1.im| ≤ (|(n : ℝ)| + 1/2) * S := by
        rw [abs_mul]
        have hr' : |r| ≤ |(n : ℝ)| + 1/2 := by
          calc |r| ≤ |(n : ℝ)| + |(1/2 : ℝ)| := abs_add_le _ _
            _ = |(n : ℝ)| + 1/2 := by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
        exact mul_le_mul hr' hx (abs_nonneg _) (by positivity)
      have := neg_abs_le (r * p.1.im)
      have hpi := Real.pi_pos
      nlinarith
    have hCa : Real.pi * δ + 2 * Real.pi * S ≤ C :=
      le_max_of_le_right (le_max_left _ _)
    have hCb : Real.pi * S ≤ C :=
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    have habs := abs_nonneg (n : ℝ)
    nlinarith
  have hC0 : (2 * Real.pi)^j * Real.pi^k ≤ C := le_max_left _ _
  calc (2 * Real.pi * |r|)^j * (Real.pi * r^2)^k *
        Real.exp (-Real.pi * r^2 * p.2.im - 2 * Real.pi * r * p.1.im)
      ≤ ((2 * Real.pi)^j * Real.pi^k) * (1 + |(n : ℝ)|)^(j+2*k) *
          Real.exp (-(Real.pi * δ) * (n : ℝ)^2 + C * |(n : ℝ)| + C) := by
        gcongr
    _ ≤ C * (1 + |(n : ℝ)|)^(j+2*k) *
          Real.exp (-(Real.pi * δ) * (n : ℝ)^2 + C * |(n : ℝ)| + C) := by
        gcongr

private lemma one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (a : ℕ) :
    (1 + t)^a ≤ 2^a * (1 + t^a) := by
  rcases le_total t 1 with h | h
  · calc (1 + t)^a ≤ 2^a := pow_le_pow_left₀ (by linarith) (by linarith) a
      _ ≤ 2^a * (1 + t^a) := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (by positivity))
  · calc (1 + t)^a ≤ (2 * t)^a := pow_le_pow_left₀ (by linarith) (by linarith) a
      _ = 2^a * t^a := mul_pow _ _ _
      _ ≤ 2^a * (1 + t^a) := by gcongr; linarith

private lemma summable_bound (a : ℕ) (ε C : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℤ => C * (1 + |(n : ℝ)|)^a * Real.exp (-ε*(n : ℝ)^2+C*|(n : ℝ)|+C)) := by
  have hT : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  have key (k : ℕ) : Summable (fun n : ℤ => |(n : ℝ)|^k *
      Real.exp (-ε*(n : ℝ)^2+C*|(n : ℝ)|)) := by
    have := summable_pow_mul_jacobiTheta₂_term_bound (C / (2 * Real.pi)) hT k
    refine this.congr fun n => ?_
    congr 1
    · simp [Int.cast_abs]
    · congr 1
      simp only [Int.cast_abs]
      field_simp
      ring
  have hs : Summable (fun n : ℤ => |C| * Real.exp C * 2^a *
      (|(n : ℝ)|^0 * Real.exp (-ε*(n : ℝ)^2+C*|(n : ℝ)|) +
        |(n : ℝ)|^a * Real.exp (-ε*(n : ℝ)^2+C*|(n : ℝ)|))) :=
    ((key 0).add (key a)).mul_left _
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + |(n : ℝ)|)^a), Real.exp_add]
  have h1 := one_add_pow_le |(n : ℝ)| (abs_nonneg _) a
  have hE : 0 < Real.exp (-ε*(n : ℝ)^2+C*|(n : ℝ)|) := Real.exp_pos _
  calc |C| * (1 + |(n : ℝ)|)^a * (Real.exp (-ε*(n : ℝ)^2+C*|(n : ℝ)|) * Real.exp C)
      ≤ |C| * (2^a * (1 + |(n : ℝ)|^a)) * (Real.exp (-ε*(n : ℝ)^2+C*|(n : ℝ)|) * Real.exp C) := by
        gcongr
    _ = _ := by ring

/-- The differentiated odd theta series converges absolutely for `Im T > 0`. -/
theorem odd_summable (x T : ℂ) (hT : 0 < T.im) (j k : ℕ) :
    Summable (fun n : ℤ => oddTerm j k n x T) := by
  obtain ⟨ε, C, hε, -, hb⟩ := odd_gaussian_bound {(x, T)} isCompact_singleton
    (by simpa using hT) j k
  exact Summable.of_norm_bounded (summable_bound (j+2*k) ε C hε)
    fun n => hb (x, T) rfl n

/-- The odd theta function through Mathlib's `jacobiTheta₂`. -/
theorem odd_eq_jacobiTheta₂ (x T : ℂ) :
    odd x T = -Complex.I * Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x) *
      jacobiTheta₂ (x+(T+1)/2) T := by
  rw [odd, jacobiTheta₂]
  simp_rw [oddTerm_zero_eq]
  rw [tsum_mul_left]

private lemma odd_fun_eq (T : ℂ) :
    (fun x => odd x T) = fun x => -Complex.I *
      Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x) * jacobiTheta₂ (x+(T+1)/2) T :=
  funext fun x => odd_eq_jacobiTheta₂ x T

/-- The odd theta function is entire in its first argument. -/
theorem odd_entire (T : ℂ) (hT : 0 < T.im) : Differentiable ℂ (fun x => odd x T) := by
  rw [odd_fun_eq T]
  intro x
  apply DifferentiableAt.mul (by fun_prop)
  exact (differentiableAt_jacobiTheta₂_fst (x+(T+1)/2) hT).comp x
    (f := fun y : ℂ => y+(T+1)/2) (by fun_prop)

private lemma odd_differentiableAt (p : ℂ × ℂ) (hp : 0 < p.2.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => odd p.1 p.2) p := by
  have hU : IsOpen {p : ℂ × ℂ | 0 < p.2.im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)
  have heq : (fun p : ℂ × ℂ => odd p.1 p.2) =ᶠ[𝓝 p] (fun p : ℂ × ℂ => -Complex.I *
      Complex.exp (Real.pi*Complex.I*p.2/4+Real.pi*Complex.I*p.1) *
        jacobiTheta₂ (p.1+(p.2+1)/2) p.2) :=
    Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => odd_eq_jacobiTheta₂ q.1 q.2
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  apply DifferentiableAt.mul (by fun_prop)
  have h := (hasFDerivAt_jacobiTheta₂ (p.1+(p.2+1)/2) (τ := p.2) hp).differentiableAt
  exact h.comp p (f := fun q : ℂ × ℂ => (q.1+(q.2+1)/2, q.2)) (by fun_prop)

/-- The odd theta function is jointly analytic on `ℂ × {Im T > 0}`. -/
theorem odd_analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => odd p.1 p.2)
    {p | 0 < p.2.im} := by
  have hU : IsOpen {p : ℂ × ℂ | 0 < p.2.im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)
  refine ComplexGeometry.analyticOnNhd_of_separately_holomorphic hU
    (fun p hp => (odd_differentiableAt p hp).continuousAt.continuousWithinAt) ?_ ?_
  · intro p hp
    exact (odd_differentiableAt p hp).comp p.1 (f := fun z : ℂ => (z, p.2)) (by fun_prop)
  · intro p hp
    exact (odd_differentiableAt p hp).comp p.2 (f := fun w : ℂ => (p.1, w)) (by fun_prop)

private lemma hasDerivAt_oddTerm_fst (j k : ℕ) (n : ℤ) (x T : ℂ) :
    HasDerivAt (fun y => oddTerm j k n y T) (oddTerm (j+1) k n x T) x := by
  set B := 2 * Real.pi * Complex.I * ((n : ℂ) + 1/2)
  have h : HasDerivAt (fun y => Real.pi * Complex.I * ((n : ℂ) + 1/2)^2 * T + B * y) B x := by
    simpa using ((hasDerivAt_id x).const_mul B).const_add (Real.pi * Complex.I * ((n : ℂ) + 1/2)^2 * T)
  have h2 := h.cexp.const_mul (-Complex.I * (-1 : ℂ)^n * B^j *
    (Real.pi * Complex.I * ((n : ℂ) + 1/2)^2)^k)
  exact h2.congr_deriv (by simp only [oddTerm, pow_succ, B]; ring)

private lemma hasDerivAt_oddTerm_snd (j k : ℕ) (n : ℤ) (x T : ℂ) :
    HasDerivAt (fun S => oddTerm j k n x S) (oddTerm j (k+1) n x T) T := by
  set B := Real.pi * Complex.I * ((n : ℂ) + 1/2)^2
  have h : HasDerivAt (fun S => B * S + 2 * Real.pi * Complex.I * ((n : ℂ) + 1/2) * x) B T := by
    simpa using ((hasDerivAt_id T).const_mul B).add_const (2 * Real.pi * Complex.I * ((n : ℂ) + 1/2) * x)
  have h2 := h.cexp.const_mul (-Complex.I * (-1 : ℂ)^n *
    (2 * Real.pi * Complex.I * ((n : ℂ) + 1/2))^j * B^k)
  exact h2.congr_deriv (by simp only [oddTerm, pow_succ, B]; ring)

private lemma iteratedDeriv_odd_fst (T : ℂ) (hT : 0 < T.im) (j : ℕ) :
    iteratedDeriv j (fun y => odd y T) = fun y => ∑' n : ℤ, oddTerm j 0 n y T := by
  induction j with
  | zero => funext y; simp [odd]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    obtain ⟨ε, C, hε, -, hb⟩ := odd_gaussian_bound (Metric.closedBall y 1 ×ˢ {T})
      ((isCompact_closedBall y 1).prod isCompact_singleton)
      (fun p hp => by rw [(Set.mem_singleton_iff.mp hp.2)]; exact hT) j 0
    have hs := Complex.hasSum_deriv_of_summable_norm (summable_bound (j+2*0) ε C hε)
      (F := fun n w => oddTerm j 0 n w T) (U := Metric.ball y 1)
      (fun n w _ => (hasDerivAt_oddTerm_fst j 0 n w T).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
      (fun n w hw => hb (w, T) ⟨Metric.ball_subset_closedBall hw, rfl⟩ n)
      (Metric.mem_ball_self one_pos)
    rw [← hs.tsum_eq]
    exact tsum_congr fun n => (hasDerivAt_oddTerm_fst j 0 n y T).deriv

private lemma iteratedDeriv_odd_snd (x : ℂ) (j m : ℕ) (S : ℂ) (hS : 0 < S.im) :
    iteratedDeriv m (fun S => ∑' n : ℤ, oddTerm j 0 n x S) S = ∑' n : ℤ, oddTerm j m n x S := by
  have hU : IsOpen {S : ℂ | 0 < S.im} := isOpen_lt continuous_const Complex.continuous_im
  induction m generalizing S with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m (fun S => ∑' n : ℤ, oddTerm j 0 n x S) =ᶠ[𝓝 S]
        (fun S => ∑' n : ℤ, oddTerm j m n x S) :=
      Filter.eventually_of_mem (hU.mem_nhds hS) fun R hR => ih R hR
    rw [heq.deriv_eq]
    set r := S.im / 2
    have hr : 0 < r := by positivity
    have hK : ∀ q ∈ Metric.closedBall S r, 0 < q.im := by
      intro q hq
      have h1 : |q.im - S.im| ≤ ‖q - S‖ := by
        rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
      have h2 : ‖q - S‖ ≤ r := by rw [← dist_eq_norm]; exact hq
      have := neg_abs_le (q.im - S.im)
      simp only [r] at h2
      linarith
    obtain ⟨ε, C, hε, -, hb⟩ := odd_gaussian_bound ({x} ×ˢ Metric.closedBall S r)
      (isCompact_singleton.prod (isCompact_closedBall S r))
      (fun p hp => hK p.2 hp.2) j m
    have hs := Complex.hasSum_deriv_of_summable_norm (summable_bound (j+2*m) ε C hε)
      (F := fun n w => oddTerm j m n x w) (U := Metric.ball S r)
      (fun n w _ => (hasDerivAt_oddTerm_snd j m n x w).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
      (fun n w hw => hb (x, w) ⟨rfl, Metric.ball_subset_closedBall hw⟩ n)
      (Metric.mem_ball_self hr)
    rw [← hs.tsum_eq]
    exact tsum_congr fun n => (hasDerivAt_oddTerm_snd j m n x S).deriv

/-- Termwise differentiation of the odd theta series, `j` times in the first argument and `k`
times in the period. -/
theorem odd_termwise (x T : ℂ) (hT : 0 < T.im) (j k : ℕ) :
    iteratedDeriv k (fun S => iteratedDeriv j (fun y => odd y S) x) T =
      ∑' n : ℤ, oddTerm j k n x T := by
  have hU : IsOpen {S : ℂ | 0 < S.im} := isOpen_lt continuous_const Complex.continuous_im
  have heq : (fun S => iteratedDeriv j (fun y => odd y S) x) =ᶠ[𝓝 T]
      (fun S => ∑' n : ℤ, oddTerm j 0 n x S) :=
    Filter.eventually_of_mem (hU.mem_nhds hT) fun S hS => by
      simp only [iteratedDeriv_odd_fst S hS j]
  rw [heq.iteratedDeriv_eq]
  exact iteratedDeriv_odd_snd x j k T hT

private lemma neg_one_zpow_neg_succ (n : ℕ) :
    (-1 : ℂ)^(-((n : ℤ) + 1)) = -(-1 : ℂ)^n := by
  rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    pow_succ, mul_inv, ← inv_pow, inv_neg, inv_one]
  ring

/-- The odd theta function as a sine series. -/
theorem odd_eq_sine_series (x T : ℂ) (hT : 0 < T.im) :
    odd x T = 2 * ∑' n : ℕ, (-1 : ℂ)^n *
      Complex.exp (Real.pi*Complex.I*((n : ℂ)+1/2)^2*T) *
      Complex.sin ((2*(n : ℂ)+1)*Real.pi*x) := by
  rw [odd, ← tsum_nat_add_neg_add_one (odd_summable x T hT 0 0), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [oddTerm, pow_zero, mul_one, Int.cast_natCast, Int.cast_neg, Int.cast_add,
    Int.cast_one, zpow_natCast, neg_one_zpow_neg_succ, Complex.sin]
  have e1 : Real.pi * Complex.I * ((n : ℂ) + 1/2)^2 * T + 2 * Real.pi * Complex.I *
      ((n : ℂ) + 1/2) * x = Real.pi*Complex.I*((n : ℂ)+1/2)^2*T +
        ((2*(n : ℂ)+1)*Real.pi*x) * Complex.I := by ring
  have e2 : Real.pi * Complex.I * (-((n : ℂ) + 1) + 1/2)^2 * T + 2 * Real.pi * Complex.I *
      (-((n : ℂ) + 1) + 1/2) * x = Real.pi*Complex.I*((n : ℂ)+1/2)^2*T +
        (-((2*(n : ℂ)+1)*Real.pi*x)) * Complex.I := by ring
  rw [e1, e2, Complex.exp_add, Complex.exp_add]
  ring

/-- The first-argument derivative of the odd theta function at the origin through
`jacobiTheta₂` and its derivative `jacobiTheta₂'`. -/
theorem oddDerivative_eq_jacobiTheta₂ (T : ℂ) (hT : 0 < T.im) :
    oddDerivative T = -Complex.I*Complex.exp (Real.pi*Complex.I*T/4)*
      (Real.pi*Complex.I*jacobiTheta₂ ((T+1)/2) T + jacobiTheta₂' ((T+1)/2) T) := by
  rw [oddDerivative, odd_fun_eq T]
  have hθ : HasDerivAt (fun x : ℂ => jacobiTheta₂ (x+(T+1)/2) T) (jacobiTheta₂' ((T+1)/2) T) 0 := by
    have := (hasDerivAt_jacobiTheta₂_fst ((0 : ℂ)+(T+1)/2) hT).comp_add_const 0 ((T+1)/2)
    simpa only [zero_add] using this
  have he : HasDerivAt (fun x : ℂ => Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x))
      (Complex.exp (Real.pi*Complex.I*T/4) * (Real.pi*Complex.I)) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi*Complex.I)).const_add
      (Real.pi*Complex.I*T/4)).cexp
    simpa using this
  have h : HasDerivAt (fun x : ℂ => -Complex.I *
      Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x) * jacobiTheta₂ (x+(T+1)/2) T) _ 0 :=
    (he.const_mul (-Complex.I)).mul hθ
  rw [h.deriv]
  simp only [mul_zero, add_zero, zero_add]
  ring

end JacobiTheta
namespace JacobiTheta

private lemma neg_one_zpow_neg_add_one (m : ℤ) : (-1 : ℂ)^(-(m+1)) = -(-1 : ℂ)^m := by
  rcases Int.even_or_odd m with hm | hm
  · have : Odd (-(m+1)) := hm.add_one.neg
    rw [this.neg_one_zpow, hm.neg_one_zpow]
  · have : Even (-(m+1)) := hm.add_one.neg
    rw [this.neg_one_zpow, hm.neg_one_zpow, neg_neg]

/-- The odd theta function is odd in its first argument. -/
theorem odd_neg (x T : ℂ) : odd (-x) T = -odd x T := by
  let e : ℤ ≃ ℤ := (Equiv.addRight 1).trans (Equiv.neg ℤ)
  rw [odd, odd, ← e.tsum_eq, ← tsum_neg]
  refine tsum_congr fun m => ?_
  simp only [e, Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply, oddTerm, pow_zero,
    mul_one, neg_one_zpow_neg_add_one, Int.cast_neg, Int.cast_add, Int.cast_one]
  have : Real.pi * Complex.I * (-((m : ℂ) + 1) + 1/2)^2 * T + 2 * Real.pi * Complex.I *
      (-((m : ℂ) + 1) + 1/2) * -x = Real.pi * Complex.I * ((m : ℂ) + 1/2)^2 * T +
        2 * Real.pi * Complex.I * ((m : ℂ) + 1/2) * x := by ring
  rw [this]
  ring

/-- The odd theta function changes sign under translation of its first argument by `1`. -/
theorem odd_add_one (x T : ℂ) : odd (x+1) T = -odd x T := by
  rw [odd, odd, ← tsum_neg]
  refine tsum_congr fun n => ?_
  simp only [oddTerm, pow_zero, mul_one]
  have : Real.pi * Complex.I * ((n : ℂ) + 1/2)^2 * T + 2 * Real.pi * Complex.I *
      ((n : ℂ) + 1/2) * (x+1) = (Real.pi * Complex.I * ((n : ℂ) + 1/2)^2 * T +
        2 * Real.pi * Complex.I * ((n : ℂ) + 1/2) * x) +
          ((n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_add _ ((n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I),
    Complex.exp_add ((n : ℂ) * (2 * Real.pi * Complex.I)), Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I]
  ring

/-- Translation of the first argument by the period `T`. -/
theorem odd_add_period (x T : ℂ) :
    odd (x+T) T = -Complex.exp (-Real.pi*Complex.I*T-2*Real.pi*Complex.I*x)*odd x T := by
  rw [odd, odd, ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => oddTerm 0 0 n x T),
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight, oddTerm, pow_zero, mul_one, Int.cast_add, Int.cast_one]
  rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have : Real.pi * Complex.I * ((n : ℂ) + 1/2)^2 * T + 2 * Real.pi * Complex.I *
      ((n : ℂ) + 1/2) * (x+T) = (-Real.pi*Complex.I*T-2*Real.pi*Complex.I*x) +
        (Real.pi * Complex.I * ((n : ℂ) + 1 + 1/2)^2 * T +
          2 * Real.pi * Complex.I * ((n : ℂ) + 1 + 1/2) * x) := by ring
  rw [this, Complex.exp_add]
  ring

end JacobiTheta
end
