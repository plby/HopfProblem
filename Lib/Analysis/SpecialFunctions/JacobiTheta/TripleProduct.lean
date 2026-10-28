module
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The Jacobi triple product

The finite `q`-binomial theorem `∏_{j<M} (1 + y Q^j) = ∑_k Q^{k(k-1)/2} [M choose k]_Q y^k`,
and its centered form.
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

end JacobiTheta
end
