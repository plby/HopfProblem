/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Jacobi triple product

The finite `q`-binomial theorem `∏_{j<M} (1 + y Q^j) = ∑_k Q^{k(k-1)/2} [M choose k]_Q y^k`,
its centered form, and the bilateral Jacobi triple product
`∑_n Q^{n(n-1)/2} z^n = (Q;Q)_∞ ∏_{j≥0} (1 + z Q^j) ∏_{j≥1} (1 + z⁻¹ Q^j)` for `0 < |Q| < 1`,
`z ≠ 0`, obtained as the limit of the centered finite identity.
-/

@[expose] public noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace JacobiTheta

/-- The `q`-Pochhammer symbol `(Q;Q)_k = ∏_{j<k} (1 - Q^{j+1})`. -/
def qPochhammer (Q : ℂ) (k : ℕ) : ℂ := ∏ j ∈ Finset.range k, (1-Q^(j+1))

/-- The Gaussian binomial coefficient `[M choose k]_Q`, zero for `k > M`. -/
def qBinomial (Q : ℂ) (M k : ℕ) : ℂ :=
  if k ≤ M then qPochhammer Q M / (qPochhammer Q k * qPochhammer Q (M-k)) else 0

/-- The centered coefficient `[2N choose N+n]_Q` for `|n| ≤ N`, zero otherwise. -/
def centeredCoefficient (Q : ℂ) (N : ℕ) (n : ℤ) : ℂ :=
  if -(N : ℤ) ≤ n ∧ n ≤ N then qBinomial Q (2*N) (n+N).toNat else 0

/-- The `q`-Pochhammer symbol does not vanish inside the unit disc. -/
theorem qPochhammer_ne_zero (Q : ℂ) (hQ : ‖Q‖ < 1) (k : ℕ) : qPochhammer Q k ≠ 0 := by
  rw [qPochhammer, Finset.prod_ne_zero_iff]
  intro j _ h
  have h1 : Q^(j+1) = 1 := (sub_eq_zero.mp h).symm
  have : ‖Q^(j+1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (Nat.succ_ne_zero j)
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

private lemma qPochhammer_succ (Q : ℂ) (k : ℕ) :
    qPochhammer Q (k+1) = qPochhammer Q k * (1-Q^(k+1)) := by
  rw [qPochhammer, Finset.prod_range_succ]; rfl

private lemma qPochhammer_zero (Q : ℂ) : qPochhammer Q 0 = 1 := by simp [qPochhammer]

private lemma qBinomial_zero_right (Q : ℂ) (hQ : ‖Q‖ < 1) (M : ℕ) : qBinomial Q M 0 = 1 := by
  rw [qBinomial, if_pos (Nat.zero_le _), qPochhammer_zero, one_mul, Nat.sub_zero,
    div_self (qPochhammer_ne_zero Q hQ M)]

private lemma qBinomial_of_lt (Q : ℂ) (M k : ℕ) (h : M < k) : qBinomial Q M k = 0 := by
  rw [qBinomial, if_neg (by omega)]

/-- Pascal's recurrence for the Gaussian binomial coefficients. -/
theorem qBinomial_recurrence (Q : ℂ) (hQ : ‖Q‖ < 1) (M k : ℕ) (hk : k ≤ M) :
    qBinomial Q (M+1) (k+1) = qBinomial Q M (k+1) + Q^(M-k)*qBinomial Q M k := by
  have hP := qPochhammer_ne_zero Q hQ
  rcases Nat.lt_or_ge k M with hlt | hge
  · obtain ⟨d, rfl⟩ : ∃ d, M = k + 1 + d := ⟨M - (k+1), by omega⟩
    rw [qBinomial, qBinomial, qBinomial, if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    rw [show k + 1 + d + 1 - (k + 1) = d + 1 by omega, show k + 1 + d - (k + 1) = d by omega,
      show k + 1 + d - k = d + 1 by omega]
    rw [qPochhammer_succ Q (k+1+d), qPochhammer_succ Q k, qPochhammer_succ Q d]
    have h1 : (1 : ℂ) - Q^(k+1) ≠ 0 := by
      have := hP (k+1); rw [qPochhammer_succ] at this; exact right_ne_zero_of_mul this
    have h2 : (1 : ℂ) - Q^(d+1) ≠ 0 := by
      have := hP (d+1); rw [qPochhammer_succ] at this; exact right_ne_zero_of_mul this
    have h3 := hP k
    have h4 := hP d
    field_simp
    rw [show k + 1 + d + 1 = (d + 1) + (k + 1) by omega, pow_add]
    ring
  · have hkM : k = M := le_antisymm hk hge
    subst hkM
    rw [qBinomial_of_lt Q k (k+1) (Nat.lt_succ_self k), zero_add, Nat.sub_self, pow_zero,
      one_mul, qBinomial, qBinomial, if_pos le_rfl, if_pos le_rfl, Nat.sub_self, Nat.sub_self,
      qPochhammer_zero, mul_one, mul_one, div_self (hP _), div_self (hP _)]

private lemma tri_succ (i : ℕ) : (i+1)*(i+1-1)/2 = i*(i-1)/2 + i := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right]
  ring

/-- The finite `q`-binomial theorem. -/
theorem finite_qBinomial (Q y : ℂ) (hQ : ‖Q‖ < 1) (M : ℕ) :
    (∏ j ∈ Finset.range M, (1+y*Q^j)) =
      ∑ k ∈ Finset.range (M+1), Q^(k*(k-1)/2)*qBinomial Q M k*y^k := by
  induction M with
  | zero => simp [qBinomial_zero_right Q hQ]
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_range_succ' _ (M+1)]
    have hrec : ∀ i ∈ Finset.range (M+1),
        Q^((i+1)*(i+1-1)/2)*qBinomial Q (M+1) (i+1)*y^(i+1) =
          Q^((i+1)*(i+1-1)/2)*qBinomial Q M (i+1)*y^(i+1) +
            y*Q^M*(Q^(i*(i-1)/2)*qBinomial Q M i*y^i) := by
      intro i hi
      have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [qBinomial_recurrence Q hQ M i hiM, tri_succ]
      have : Q^(i*(i-1)/2+i) * Q^(M-i) = Q^(i*(i-1)/2) * Q^M := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination (qBinomial Q M i * y^(i+1)) * this
    rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_range_succ (fun i => Q^((i+1)*(i+1-1)/2)*qBinomial Q M (i+1)*y^(i+1)),
      qBinomial_of_lt Q M (M+1) (Nat.lt_succ_self M),
      Finset.sum_range_succ' (fun k => Q^(k*(k-1)/2)*qBinomial Q M k*y^k),
      qBinomial_zero_right Q hQ, qBinomial_zero_right Q hQ]
    ring

private lemma two_mul_tri_nat (k : ℕ) : 2 * (((k*(k-1)/2 : ℕ)) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  have h := Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
  rcases k with _ | k
  · simp
  · have h' : ((k+1)*(k+1-1)/2 : ℕ) * 2 = (k+1)*k := by simpa using h
    have : (((k+1)*(k+1-1)/2 : ℕ) : ℤ) * 2 = ((k : ℤ)+1)*k := by exact_mod_cast h'
    rw [show ((k+1 : ℕ) : ℤ) = (k : ℤ)+1 by push_cast; ring]
    linear_combination this

private lemma two_mul_tri_int (m : ℤ) : 2 * (m*(m-1)/2) = m*(m-1) := by
  rw [mul_comm]; exact Int.ediv_mul_cancel (Int.even_mul_pred_self m).two_dvd

private lemma sum_succ_mul_two (N : ℕ) :
    2 * (((∑ j ∈ Finset.range N, (j+1) : ℕ)) : ℤ) = (N : ℤ) * ((N : ℤ) + 1) := by
  have h := Finset.sum_range_id_mul_two N
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rcases N with _ | N
  · simp
  · have : ((∑ i ∈ Finset.range (N+1), i : ℕ) : ℤ) * 2 = ((N : ℤ)+1) * N := by
      exact_mod_cast (by simpa using h)
    simp only [Nat.cast_add, Nat.cast_one]
    linear_combination this

/-- The centered finite `q`-binomial identity: the finite triple product. -/
theorem centered_product (Q z : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) (N : ℕ) :
    (∏ j ∈ Finset.range N, (1+z*Q^j)) *
      (∏ j ∈ Finset.range N, (1+z⁻¹*Q^(j+1))) =
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, Q^(n*(n-1)/2)*centeredCoefficient Q N n*z^n := by
  set y := z * Q^(-(N : ℤ))
  have hfin := finite_qBinomial Q y hQ (2*N)
  set s := ∑ j ∈ Finset.range N, (j+1)
  -- the left side of the finite identity
  have hlow : ∀ j ∈ Finset.range N, 1 + y * Q^(N-1-j) =
      z * (Q^(j+1))⁻¹ * (1 + z⁻¹*Q^(j+1)) := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have : y * Q^(N-1-j) = z * (Q^(j+1))⁻¹ := by
      simp only [y]
      rw [mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hQ0]
      congr 2
      rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + j ≤ N)]
      push_cast
      ring
    rw [this]
    field_simp
    ring
  have hhigh : ∀ j ∈ Finset.range N, 1 + y * Q^(N+j) = 1 + z*Q^j := by
    intro j _
    simp only [y]
    rw [mul_assoc, ← zpow_natCast Q (N+j), ← zpow_add₀ hQ0,
      show (-(N : ℤ)) + ((N+j : ℕ) : ℤ) = (j : ℤ) by push_cast; ring, zpow_natCast]
  have hL : (∏ j ∈ Finset.range (2*N), (1+y*Q^j)) =
      z^N * (Q^s)⁻¹ * ((∏ j ∈ Finset.range N, (1+z⁻¹*Q^(j+1))) *
        ∏ j ∈ Finset.range N, (1+z*Q^j)) := by
    rw [two_mul, Finset.prod_range_add, ← Finset.prod_range_reflect (fun j => 1 + y*Q^j) N,
      Finset.prod_congr rfl hlow, Finset.prod_congr rfl hhigh, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_inv_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  rw [hL] at hfin
  have hQs : Q^s ≠ 0 := pow_ne_zero _ hQ0
  have hzN : z^N ≠ 0 := pow_ne_zero _ hz
  have hAB : (∏ j ∈ Finset.range N, (1+z*Q^j)) * (∏ j ∈ Finset.range N, (1+z⁻¹*Q^(j+1))) =
      ∑ k ∈ Finset.range (2*N+1), (z^N)⁻¹ * Q^s * (Q^(k*(k-1)/2)*qBinomial Q (2*N) k*y^k) := by
    rw [← Finset.mul_sum, ← hfin]
    field_simp
  rw [hAB]
  apply Finset.sum_nbij' (fun k : ℕ => (k : ℤ) - N) (fun n : ℤ => (n + N).toNat)
  · intro k hk
    have := Finset.mem_range.mp hk
    simp only [Finset.mem_Icc]; omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_range]; omega
  · intro k _; simp
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    show (((n + N).toNat : ℕ) : ℤ) - N = n
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    have hcc : centeredCoefficient Q N ((k : ℤ) - N) = qBinomial Q (2*N) k := by
      rw [centeredCoefficient, if_pos (by omega)]
      congr 1; omega
    rw [hcc]
    simp only [y]
    -- exponents
    have he : ((k : ℤ) - N) * ((k : ℤ) - N - 1) / 2 =
        (s : ℤ) + ((k*(k-1)/2 : ℕ) : ℤ) - N * k := by
      apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
      rw [two_mul_tri_int]
      have h1 := two_mul_tri_nat k
      have h2 := sum_succ_mul_two N
      linear_combination -h1 - h2
    rw [he, mul_pow, ← zpow_natCast (Q^(-(N : ℤ))) k, ← zpow_mul, ← zpow_natCast Q s,
      ← zpow_natCast Q (k*(k-1)/2), ← zpow_natCast z N, ← zpow_natCast z k,
      zpow_sub₀ hQ0, zpow_add₀ hQ0, zpow_sub₀ hz]
    rw [show (-(N : ℤ)) * (k : ℤ) = -(N * k) by ring, zpow_neg]
    field_simp


/-- The infinite `q`-Pochhammer symbol `(Q;Q)_∞ = ∏_{j≥0} (1 - Q^{j+1})`. -/
def qPochhammerInfinity (Q : ℂ) : ℂ := ∏' j : ℕ, (1-Q^(j+1))

private lemma summable_norm_pow_succ (Q : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (fun j : ℕ => ‖-Q^(j+1)‖) := by
  simp only [norm_neg, norm_pow]
  exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hQ)

private lemma multipliable_qPochhammer (Q : ℂ) (hQ : ‖Q‖ < 1) :
    Multipliable (fun j : ℕ => 1-Q^(j+1)) := by
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable (summable_norm_pow_succ Q hQ)

private lemma qPochhammerInfinity_ne_zero (Q : ℂ) (hQ : ‖Q‖ < 1) : qPochhammerInfinity Q ≠ 0 := by
  have h := tprod_one_add_ne_zero_of_summable (f := fun j : ℕ => -Q^(j+1)) (fun j => by
      have := qPochhammer_ne_zero Q hQ (j+1)
      rw [qPochhammer_succ] at this
      simpa [sub_eq_add_neg] using right_ne_zero_of_mul this) (summable_norm_pow_succ Q hQ)
  simpa [qPochhammerInfinity, sub_eq_add_neg] using h

private lemma qPochhammer_tendsto (Q : ℂ) (hQ : ‖Q‖ < 1) :
    Tendsto (qPochhammer Q) atTop (𝓝 (qPochhammerInfinity Q)) :=
  (multipliable_qPochhammer Q hQ).tendsto_prod_tprod_nat

private lemma exp_neg_le_one_sub (x : ℝ) (hx1 : x < 1) :
    Real.exp (-(x/(1-x))) ≤ 1 - x := by
  have h1 : 0 < 1 - x := by linarith
  have h := Real.add_one_le_exp (x/(1-x))
  have h2 : x/(1-x) + 1 = (1-x)⁻¹ := by field_simp; ring
  rw [h2] at h
  rw [Real.exp_neg]
  calc (Real.exp (x/(1-x)))⁻¹ ≤ ((1-x)⁻¹)⁻¹ := inv_anti₀ (by positivity) h
    _ = 1 - x := inv_inv _

private lemma norm_qPochhammer_bounds (Q : ℂ) (hQ : ‖Q‖ < 1) (k : ℕ) :
    Real.exp (-(‖Q‖/(1-‖Q‖)/(1-‖Q‖))) ≤ ‖qPochhammer Q k‖ ∧
      ‖qPochhammer Q k‖ ≤ Real.exp (‖Q‖/(1-‖Q‖)) := by
  have hr0 : 0 ≤ ‖Q‖ := norm_nonneg _
  have h1r : 0 < 1 - ‖Q‖ := by linarith
  have hgeom : ∑ j ∈ Finset.range k, ‖Q‖^(j+1) ≤ ‖Q‖/(1-‖Q‖) := by
    have h := Summable.sum_le_tsum (Finset.range k) (fun j _ => by positivity)
      (summable_geometric_of_lt_one hr0 hQ)
    rw [tsum_geometric_of_lt_one hr0 hQ] at h
    calc ∑ j ∈ Finset.range k, ‖Q‖^(j+1) = ‖Q‖ * ∑ j ∈ Finset.range k, ‖Q‖^j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ‖Q‖ * (1-‖Q‖)⁻¹ := by gcongr
      _ = ‖Q‖/(1-‖Q‖) := by rw [div_eq_mul_inv]
  rw [qPochhammer, norm_prod]
  constructor
  · calc Real.exp (-(‖Q‖/(1-‖Q‖)/(1-‖Q‖)))
        ≤ Real.exp (∑ j ∈ Finset.range k, -(‖Q‖^(j+1)/(1-‖Q‖))) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_neg_distrib, ← Finset.sum_div]
          exact neg_le_neg (div_le_div_of_nonneg_right hgeom h1r.le)
      _ = ∏ j ∈ Finset.range k, Real.exp (-(‖Q‖^(j+1)/(1-‖Q‖))) := Real.exp_sum _ _
      _ ≤ ∏ j ∈ Finset.range k, ‖1 - Q^(j+1)‖ := by
          apply Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le)
          intro j _
          have hx1 : ‖Q‖^(j+1) < 1 := pow_lt_one₀ hr0 hQ (Nat.succ_ne_zero j)
          have hxr : ‖Q‖^(j+1) ≤ ‖Q‖ := pow_le_of_le_one hr0 hQ.le (Nat.succ_ne_zero j)
          calc Real.exp (-(‖Q‖^(j+1)/(1-‖Q‖))) ≤ Real.exp (-(‖Q‖^(j+1)/(1-‖Q‖^(j+1)))) := by
                apply Real.exp_le_exp.mpr; apply neg_le_neg
                exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
            _ ≤ 1 - ‖Q‖^(j+1) := exp_neg_le_one_sub _ hx1
            _ = ‖(1:ℂ)‖ - ‖Q^(j+1)‖ := by rw [norm_one, norm_pow]
            _ ≤ ‖1 - Q^(j+1)‖ := norm_sub_norm_le _ _
  · calc ∏ j ∈ Finset.range k, ‖1 - Q^(j+1)‖ ≤ ∏ j ∈ Finset.range k, Real.exp (‖Q‖^(j+1)) := by
          apply Finset.prod_le_prod (fun j _ => norm_nonneg _)
          intro j _
          calc ‖1 - Q^(j+1)‖ ≤ ‖(1:ℂ)‖ + ‖Q^(j+1)‖ := norm_sub_le _ _
            _ = ‖Q‖^(j+1) + 1 := by rw [norm_one, norm_pow]; ring
            _ ≤ Real.exp (‖Q‖^(j+1)) := Real.add_one_le_exp _
      _ = Real.exp (∑ j ∈ Finset.range k, ‖Q‖^(j+1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (‖Q‖/(1-‖Q‖)) := Real.exp_le_exp.mpr hgeom

/-- The centered Gaussian binomial coefficients are bounded uniformly in `N` and `n`. -/
theorem centeredCoefficient_bound (Q : ℂ) (hQ : ‖Q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N n, ‖centeredCoefficient Q N n‖ ≤ C := by
  have hL : 0 < Real.exp (-(‖Q‖/(1-‖Q‖)/(1-‖Q‖))) := Real.exp_pos _
  have hU : 0 < Real.exp (‖Q‖/(1-‖Q‖)) := Real.exp_pos _
  refine ⟨Real.exp (‖Q‖/(1-‖Q‖)) / Real.exp (-(‖Q‖/(1-‖Q‖)/(1-‖Q‖)))^2,
    div_pos hU (pow_pos hL 2), fun N n => ?_⟩
  have hC : 0 ≤ Real.exp (‖Q‖/(1-‖Q‖)) / Real.exp (-(‖Q‖/(1-‖Q‖)/(1-‖Q‖)))^2 :=
    (div_pos hU (pow_pos hL 2)).le
  unfold centeredCoefficient
  split_ifs with h
  · unfold qBinomial
    split_ifs with h'
    · rw [norm_div, norm_mul, sq]
      obtain ⟨-, h2⟩ := norm_qPochhammer_bounds Q hQ (2*N)
      obtain ⟨h3, -⟩ := norm_qPochhammer_bounds Q hQ (n+N).toNat
      obtain ⟨h4, -⟩ := norm_qPochhammer_bounds Q hQ (2*N - (n+N).toNat)
      exact div_le_div₀ hU.le h2 (mul_pos hL hL) (mul_le_mul h3 h4 hL.le (norm_nonneg _))
    · simpa using hC
  · simpa using hC

/-- For fixed `n`, the centered coefficients tend to `(Q;Q)_∞⁻¹`. -/
theorem centeredCoefficient_limit (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℤ) :
    Filter.Tendsto (fun N => centeredCoefficient Q N n) Filter.atTop
      (𝓝 (qPochhammerInfinity Q)⁻¹) := by
  have hP := qPochhammer_tendsto Q hQ
  have hne := qPochhammerInfinity_ne_zero Q hQ
  have hg1 : Tendsto (fun N : ℕ => (n+N).toNat) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; exact ⟨b + n.natAbs, fun N hN => by omega⟩
  have hg2 : Tendsto (fun N : ℕ => 2*N - (n+N).toNat) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; exact ⟨b + n.natAbs, fun N hN => by omega⟩
  have hg0 : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; exact ⟨b, fun N hN => by omega⟩
  have hlim := (hP.comp hg0).div ((hP.comp hg1).mul (hP.comp hg2)) (mul_ne_zero hne hne)
  have h1 : qPochhammerInfinity Q / (qPochhammerInfinity Q * qPochhammerInfinity Q) =
      (qPochhammerInfinity Q)⁻¹ := by field_simp
  rw [h1] at hlim
  refine hlim.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨n.natAbs, fun N hN => ?_⟩
  simp only [Function.comp_apply, centeredCoefficient, qBinomial]
  rw [if_pos (by omega), if_pos (by omega)]
  rfl

private lemma summable_gauss_majorant (Q : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (R : ℝ) (hR : 0 < R) :
    Summable (fun n : ℤ => ‖Q^(n*(n-1)/2)‖ * R^n.natAbs) := by
  have hr : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have ha : 0 < -Real.log ‖Q‖ := by linarith [Real.log_neg hr hQ]
  have hT : 0 < -Real.log ‖Q‖/(2*Real.pi) := by positivity
  have hs := summable_pow_mul_jacobiTheta₂_term_bound
    ((-Real.log ‖Q‖/2+|Real.log R|)/(2*Real.pi)) hT 0
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  rw [norm_zpow, pow_zero, one_mul, ← Real.rpow_intCast, Real.rpow_def_of_pos hr,
    ← Real.rpow_natCast, Real.rpow_def_of_pos hR, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := Int.ediv_mul_cancel (Int.even_mul_pred_self n).two_dvd
  have he : ((n*(n-1)/2 : ℤ) : ℝ) * 2 = (n : ℝ)*((n : ℝ)-1) := by exact_mod_cast h
  have hab : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by simp [Nat.cast_natAbs, Int.cast_abs]
  rw [hab, Int.cast_abs]
  have hpi := Real.pi_pos
  have hrhs : -Real.pi * (-Real.log ‖Q‖/(2*Real.pi) * (n : ℝ)^2 -
      2 * ((-Real.log ‖Q‖/2+|Real.log R|)/(2*Real.pi)) * |(n : ℝ)|) =
      Real.log ‖Q‖/2 * (n : ℝ)^2 + (-Real.log ‖Q‖/2+|Real.log R|) * |(n : ℝ)| := by
    field_simp; ring
  rw [hrhs]
  have h1 : Real.log ‖Q‖ * ((n*(n-1)/2 : ℤ) : ℝ) =
      Real.log ‖Q‖/2 * (n : ℝ)^2 - Real.log ‖Q‖/2 * n := by
    linear_combination (Real.log ‖Q‖/2) * he
  have h2 : -Real.log ‖Q‖/2 * (n : ℝ) ≤ -Real.log ‖Q‖/2 * |(n : ℝ)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
  have h3 : Real.log R * |(n : ℝ)| ≤ |Real.log R| * |(n : ℝ)| :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
  rw [h1, mul_comm (Real.log R)]
  linarith

private lemma norm_zpow_le (z : ℂ) (hz : z ≠ 0) (R : ℝ) (h1 : ‖z‖ ≤ R) (h2 : ‖z‖⁻¹ ≤ R)
    (n : ℤ) : ‖z^n‖ ≤ R^n.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, norm_pow, Int.natAbs_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 m
  · rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, Int.natAbs_neg, Int.natAbs_natCast,
      ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) h2 m

/-- The bilateral theta series `∑ Q^{n(n-1)/2} z^n` converges absolutely. -/
theorem tripleProduct_summable (Q z : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    Summable (fun n : ℤ => Q^(n*(n-1)/2)*z^n) := by
  set R := max ‖z‖ ‖z‖⁻¹
  have hR : 0 < R := lt_max_of_lt_left (norm_pos_iff.mpr hz)
  refine Summable.of_norm_bounded (summable_gauss_majorant Q hQ0 hQ R hR) fun n => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_zpow_le z hz R (le_max_left _ _) (le_max_right _ _) n) (norm_nonneg _)

/-- The centered finite sums converge locally uniformly on `ℂ \ {0}` to
`(Q;Q)_∞⁻¹ ∑ Q^{n(n-1)/2} z^n`. -/
theorem centeredProduct_limit (Q : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    TendstoLocallyUniformlyOn
      (fun (N : ℕ) z => ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        Q^(n*(n-1)/2)*centeredCoefficient Q N n*z^n)
      (fun z : ℂ => (qPochhammerInfinity Q)⁻¹ * ∑' n : ℤ, Q^(n*(n-1)/2)*z^n)
      Filter.atTop {z | z ≠ 0} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ne]
  intro K hKs hK
  obtain ⟨R, hR, hRK⟩ : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ K, ‖z‖ ≤ R ∧ ‖z‖⁻¹ ≤ R := by
    obtain ⟨R1, hR1⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
    have hcont : ContinuousOn (fun z : ℂ => ‖z‖⁻¹) K :=
      continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.mpr (hKs hz)
    obtain ⟨R2, hR2⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max (max R1 R2) 1, lt_max_of_lt_right one_pos, fun z hz => ⟨?_, ?_⟩⟩
    · exact ((Real.le_norm_self _).trans (hR1 z hz)).trans
        (le_max_of_le_left (le_max_left _ _))
    · exact ((Real.le_norm_self _).trans (hR2 z hz)).trans
        (le_max_of_le_left (le_max_right _ _))
  have hu := summable_gauss_majorant Q hQ0 hQ R hR
  obtain ⟨C, hC, hCb⟩ := centeredCoefficient_bound Q hQ
  set P := (qPochhammerInfinity Q)⁻¹
  have hbd : ∀ N n, ‖centeredCoefficient Q N n - P‖ * (‖Q^(n*(n-1)/2)‖ * R^n.natAbs) ≤
      (C + ‖P‖) * (‖Q^(n*(n-1)/2)‖ * R^n.natAbs) := fun N n =>
    mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hCb N n) le_rfl))
      (by positivity)
  have hδ : Tendsto (fun N : ℕ => ∑' n : ℤ, ‖centeredCoefficient Q N n - P‖ *
      (‖Q^(n*(n-1)/2)‖ * R^n.natAbs)) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun N n => ‖centeredCoefficient Q N n - P‖ * (‖Q^(n*(n-1)/2)‖ * R^n.natAbs))
      (g := fun _ => (0 : ℝ)) (bound := fun n => (C + ‖P‖) * (‖Q^(n*(n-1)/2)‖ * R^n.natAbs))
      (hu.mul_left _) ?_ ?_
    · simpa using h
    · intro n
      have h1 := ((centeredCoefficient_limit Q hQ n).sub_const P).norm.mul_const
        (‖Q^(n*(n-1)/2)‖ * R^n.natAbs)
      simpa [P] using h1
    · refine Eventually.of_forall fun N n => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hbd N n
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hδ.eventually (gt_mem_nhds hε)] with N hN z hz
  have hz0 : z ≠ 0 := hKs hz
  have ha : ∀ n : ℤ, ‖Q^(n*(n-1)/2)*z^n‖ ≤ ‖Q^(n*(n-1)/2)‖ * R^n.natAbs := fun n => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_zpow_le z hz0 R (hRK z hz).1 (hRK z hz).2 n) (norm_nonneg _)
  have hsa : Summable (fun n : ℤ => Q^(n*(n-1)/2)*z^n) := Summable.of_norm_bounded hu ha
  have hsc : Summable (fun n : ℤ => centeredCoefficient Q N n * (Q^(n*(n-1)/2)*z^n)) :=
    Summable.of_norm_bounded (hu.mul_left C) fun n => by
      rw [norm_mul]; exact mul_le_mul (hCb N n) (ha n) (norm_nonneg _) hC.le
  have hF : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, Q^(n*(n-1)/2)*centeredCoefficient Q N n*z^n =
      ∑' n : ℤ, centeredCoefficient Q N n * (Q^(n*(n-1)/2)*z^n) := by
    rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N)]
    · exact Finset.sum_congr rfl fun n _ => by ring
    · intro n hn
      rw [centeredCoefficient, if_neg (by simpa [Finset.mem_Icc] using hn), zero_mul]
  have hdiff : P * ∑' n : ℤ, Q^(n*(n-1)/2)*z^n -
      ∑' n : ℤ, centeredCoefficient Q N n * (Q^(n*(n-1)/2)*z^n) =
      ∑' n : ℤ, (P - centeredCoefficient Q N n) * (Q^(n*(n-1)/2)*z^n) := by
    rw [← tsum_mul_left, ← (hsa.mul_left P).tsum_sub hsc]
    exact tsum_congr fun n => by ring
  have hsg : Summable (fun n : ℤ => ‖centeredCoefficient Q N n - P‖ *
      (‖Q^(n*(n-1)/2)‖ * R^n.natAbs)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (hbd N) (hu.mul_left _)
  rw [dist_eq_norm, hF, hdiff]
  refine lt_of_le_of_lt (tsum_of_norm_bounded hsg.hasSum fun n => ?_) hN
  rw [norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _)

/-- The **Jacobi triple product**
`∑_n Q^{n(n-1)/2} z^n = (Q;Q)_∞ ∏_{j≥0} (1 + z Q^j) ∏_{j≥0} (1 + z⁻¹ Q^{j+1})`. -/
theorem triple_product (Q z : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    (∑' n : ℤ, Q^(n*(n-1)/2)*z^n) = qPochhammerInfinity Q *
      (∏' j : ℕ, (1+z*Q^j)) * (∏' j : ℕ, (1+z⁻¹*Q^(j+1))) := by
  have hne := qPochhammerInfinity_ne_zero Q hQ
  have hA : Multipliable (fun j : ℕ => 1+z*Q^j) := by
    apply multipliable_one_add_of_summable
    simp only [norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left _
  have hB : Multipliable (fun j : ℕ => 1+z⁻¹*Q^(j+1)) := by
    apply multipliable_one_add_of_summable
    simp only [norm_mul, norm_pow]
    exact ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg _) hQ)).mul_left _
  have hlimL := (hA.tendsto_prod_tprod_nat.mul hB.tendsto_prod_tprod_nat).congr
    (fun N => centered_product Q z hQ0 hQ hz N)
  have hlimR := (centeredProduct_limit Q hQ0 hQ).tendsto_at (show z ∈ {z : ℂ | z ≠ 0} from hz)
  have h := tendsto_nhds_unique hlimL hlimR
  rw [mul_assoc, h]
  field_simp

end JacobiTheta
end
