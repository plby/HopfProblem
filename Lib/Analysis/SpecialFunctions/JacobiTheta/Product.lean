/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module
public import Lib.Analysis.SpecialFunctions.JacobiTheta.Odd
public import Lib.Analysis.SpecialFunctions.JacobiTheta.TripleProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn


/-!
# The Jacobi product of the odd theta function

The normalized Jacobi product `A(x, Q) = ∏ (1 - Q^j)(1 - Q^j e^{2πix})(1 - Q^j e^{-2πix})` is
jointly analytic for `|Q| < 1` with `A(x, 0) = 1`, and `odd x T = 2 e^{πiT/4} sin(πx) A(x, e^{2πiT})`
(DLMF 20.5.1). Consequently the zeros of `odd · T` are exactly the simple zeros at `ℤ + Tℤ`, the
first derivative at the origin is `2π e^{πiT/4} ∏ (1 - Q^j)^3`, and the holomorphic quotient
`odd^12 / odd'(0)^4` has the exact cusp factor `256 π^{-4} Q sin^12(πx) A^12 / B^4`.
-/

@[expose] public noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace JacobiTheta

/-- The nome `e^{2πiT}` of a period `T`. -/
def nome (T : ℂ) : ℂ := Complex.exp (2*Real.pi*Complex.I*T)

/-- The normalized Jacobi product `∏_{j ≥ 1} (1 - Q^j)(1 - Q^j e^{2πix})(1 - Q^j e^{-2πix})`. -/
def normalizedProduct (x Q : ℂ) : ℂ := ∏' j : ℕ,
  (1-Q^(j+1))*(1-Q^(j+1)*Complex.exp (2*Real.pi*Complex.I*x))*
    (1-Q^(j+1)*Complex.exp (-2*Real.pi*Complex.I*x))

private lemma norm_nome_lt_one (T : ℂ) (hT : 0 < T.im) : ‖nome T‖ < 1 := by
  rw [nome, Complex.norm_exp]
  have : (2*Real.pi*Complex.I*T).re = -(2*Real.pi*T.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this]
  calc Real.exp (-(2*Real.pi*T.im)) < Real.exp 0 :=
        Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
    _ = 1 := Real.exp_zero

private lemma nome_ne_zero (T : ℂ) : nome T ≠ 0 := Complex.exp_ne_zero _

/-- The factor of the normalized product minus one. -/
private def productDefect (x Q : ℂ) (j : ℕ) : ℂ :=
  (1-Q^(j+1))*(1-Q^(j+1)*Complex.exp (2*Real.pi*Complex.I*x))*
    (1-Q^(j+1)*Complex.exp (-2*Real.pi*Complex.I*x)) - 1

private lemma norm_exp_two_pi_le (x : ℂ) (S : ℝ) (hS : |x.im| ≤ S) :
    ‖Complex.exp (2*Real.pi*Complex.I*x)‖ ≤ Real.exp (2*Real.pi*S) ∧
    ‖Complex.exp (-2*Real.pi*Complex.I*x)‖ ≤ Real.exp (2*Real.pi*S) := by
  have h1 : (2*Real.pi*Complex.I*x).re = -(2*Real.pi*x.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  have h2 : (-2*Real.pi*Complex.I*x).re = 2*Real.pi*x.im := by
    simp [Complex.mul_re, Complex.mul_im]
  have hpi := Real.pi_pos
  have hx1 : -(2*Real.pi*x.im) ≤ 2*Real.pi*S := by
    have := neg_abs_le x.im; nlinarith
  have hx2 : 2*Real.pi*x.im ≤ 2*Real.pi*S := by
    have := le_abs_self x.im; nlinarith
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_exp, h1]; exact Real.exp_le_exp.mpr hx1
  · rw [Complex.norm_exp, h2]; exact Real.exp_le_exp.mpr hx2

/-- A uniform bound for the defect of the product factors. -/
private lemma norm_productDefect_le (x Q : ℂ) (r S : ℝ) (hr : r < 1) (hQ : ‖Q‖ ≤ r)
    (hS : |x.im| ≤ S) (j : ℕ) :
    ‖productDefect x Q j‖ ≤ 7 * Real.exp (2*Real.pi*S)^3 * r^(j+1) := by
  obtain ⟨he1, he2⟩ := norm_exp_two_pi_le x S hS
  set M := Real.exp (2*Real.pi*S)
  have hM : 1 ≤ M := by
    apply Real.one_le_exp; have := abs_nonneg x.im; have := Real.pi_pos; nlinarith
  have hr0 : 0 ≤ r := (norm_nonneg Q).trans hQ
  set ρ := r^(j+1)
  have hρ : 0 ≤ ρ := pow_nonneg hr0 _
  have hρ1 : ρ ≤ 1 := pow_le_one₀ hr0 hr.le
  have hq : ‖Q^(j+1)‖ ≤ ρ := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hQ _
  set a := Q^(j+1)
  set b := Q^(j+1)*Complex.exp (2*Real.pi*Complex.I*x)
  set c := Q^(j+1)*Complex.exp (-2*Real.pi*Complex.I*x)
  have ha : ‖a‖ ≤ M * ρ := hq.trans (le_mul_of_one_le_left hρ hM)
  have hb : ‖b‖ ≤ M * ρ := by
    rw [norm_mul]; calc ‖a‖ * _ ≤ ρ * M := mul_le_mul hq he1 (norm_nonneg _) hρ
      _ = M * ρ := mul_comm _ _
  have hc : ‖c‖ ≤ M * ρ := by
    rw [norm_mul]; calc ‖a‖ * _ ≤ ρ * M := mul_le_mul hq he2 (norm_nonneg _) hρ
      _ = M * ρ := mul_comm _ _
  have hMρ : M * ρ ≤ M := mul_le_of_le_one_right (by linarith) hρ1
  have hexp : productDefect x Q j = -(a+b+c) + (a*b+b*c+c*a) - a*b*c := by
    simp only [productDefect, a, b, c]; ring
  rw [hexp]
  have hM0 : 0 ≤ M := by linarith
  have hab : ‖a*b‖ ≤ M * (M * ρ) := by
    rw [norm_mul]; exact mul_le_mul (ha.trans hMρ) hb (norm_nonneg _) hM0
  have hbc : ‖b*c‖ ≤ M * (M * ρ) := by
    rw [norm_mul]; exact mul_le_mul (hb.trans hMρ) hc (norm_nonneg _) hM0
  have hca : ‖c*a‖ ≤ M * (M * ρ) := by
    rw [norm_mul]; exact mul_le_mul (hc.trans hMρ) ha (norm_nonneg _) hM0
  have habc : ‖a*b*c‖ ≤ M * (M * (M * ρ)) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (ha.trans hMρ) (hb.trans hMρ) (norm_nonneg _) hM0) hc
      (norm_nonneg _) (by positivity) |>.trans (by nlinarith)
  have key : ‖-(a+b+c) + (a*b+b*c+c*a) - a*b*c‖ ≤
      (‖a‖ + ‖b‖ + ‖c‖) + (‖a*b‖ + ‖b*c‖ + ‖c*a‖) + ‖a*b*c‖ := by
    calc _ ≤ ‖-(a+b+c) + (a*b+b*c+c*a)‖ + ‖a*b*c‖ := norm_sub_le _ _
      _ ≤ ‖-(a+b+c)‖ + ‖a*b+b*c+c*a‖ + ‖a*b*c‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by
          rw [norm_neg]
          gcongr
          · exact norm_add₃_le
          · exact norm_add₃_le
  have h1 : M * ρ ≤ M^3 * ρ :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hM (by norm_num)) hρ
  have h2 : M * (M * ρ) ≤ M^3 * ρ := by
    have : M^2 ≤ M^3 := pow_le_pow_right₀ hM (by norm_num)
    calc M * (M * ρ) = M^2 * ρ := by ring
      _ ≤ M^3 * ρ := mul_le_mul_of_nonneg_right this hρ
  have h3 : M * (M * (M * ρ)) = M^3 * ρ := by ring
  linarith

private lemma compact_bounds (K : Set (ℂ × ℂ)) (hK : IsCompact K) (hKU : ∀ p ∈ K, ‖p.2‖ < 1) :
    ∃ r S : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ p ∈ K, ‖p.2‖ ≤ r ∧ |p.1.im| ≤ S := by
  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn
    (Complex.continuous_im.comp continuous_fst).continuousOn
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · exact ⟨0, S, le_rfl, one_pos, by simp [hKe]⟩
  obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hKn (continuous_norm.comp continuous_snd).continuousOn
  refine ⟨‖p₀.2‖, S, norm_nonneg _, hKU p₀ hp₀, fun p hp => ⟨hmax hp, ?_⟩⟩
  simpa [Real.norm_eq_abs] using hS p hp

private lemma productDefect_bound (K : Set (ℂ × ℂ)) (hK : IsCompact K)
    (hKU : ∀ p ∈ K, ‖p.2‖ < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ j, ∀ p ∈ K, ‖productDefect p.1 p.2 j‖ ≤ u j := by
  obtain ⟨r, S, hr0, hr1, hb⟩ := compact_bounds K hK hKU
  refine ⟨fun j => 7 * Real.exp (2*Real.pi*S)^3 * r^(j+1), ?_, fun j p hp =>
    norm_productDefect_le p.1 p.2 r S hr1 (hb p hp).1 (hb p hp).2 j⟩
  exact (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left
    (7 * Real.exp (2*Real.pi*S)^3)).congr fun j => by ring

private lemma productDefect_continuous (j : ℕ) :
    Continuous (fun p : ℂ × ℂ => productDefect p.1 p.2 j) := by
  unfold productDefect; fun_prop

private lemma normalizedProduct_eq (x Q : ℂ) :
    normalizedProduct x Q = ∏' j : ℕ, (1 + productDefect x Q j) := by
  unfold normalizedProduct productDefect; congr 1; funext j; ring

private lemma summable_productDefect (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (fun j => ‖productDefect x Q j‖) := by
  obtain ⟨u, hu, hb⟩ := productDefect_bound {(x, Q)} isCompact_singleton (by simpa using hQ)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hb j (x, Q) rfl) hu

private lemma hasProd_compact (K : Set (ℂ × ℂ)) (hK : IsCompact K)
    (hKU : ∀ p ∈ K, ‖p.2‖ < 1) :
    HasProdUniformlyOn (fun j (p : ℂ × ℂ) => 1 + productDefect p.1 p.2 j)
      (fun p => ∏' j : ℕ, (1 + productDefect p.1 p.2 j)) K := by
  obtain ⟨u, hu, hb⟩ := productDefect_bound K hK hKU
  exact hu.hasProdUniformlyOn_nat_one_add hK (Filter.Eventually.of_forall fun j p hp => hb j p hp)
    fun j => (productDefect_continuous j).continuousOn

/-- The normalized Jacobi product is jointly analytic for `|Q| < 1`. -/
theorem normalizedProduct_analytic : AnalyticOnNhd ℂ
    (fun p : ℂ × ℂ => normalizedProduct p.1 p.2) {p | ‖p.2‖ < 1} := by
  have hU : IsOpen {p : ℂ × ℂ | ‖p.2‖ < 1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hfun : (fun p : ℂ × ℂ => normalizedProduct p.1 p.2) =
      fun p => ∏' j : ℕ, (1 + productDefect p.1 p.2 j) := funext fun p => normalizedProduct_eq _ _
  rw [hfun]
  have hloc : HasProdLocallyUniformlyOn (fun j (p : ℂ × ℂ) => 1 + productDefect p.1 p.2 j)
      (fun p => ∏' j : ℕ, (1 + productDefect p.1 p.2 j)) {p | ‖p.2‖ < 1} :=
    hasProdLocallyUniformlyOn_of_forall_compact hU fun K hKU hK =>
      hasProd_compact K hK fun p hp => hKU hp
  have hcont : ContinuousOn (fun p : ℂ × ℂ => ∏' j : ℕ, (1 + productDefect p.1 p.2 j))
      {p | ‖p.2‖ < 1} := by
    have hl : TendstoLocallyUniformlyOn
        (fun (s : Finset ℕ) (p : ℂ × ℂ) => ∏ i ∈ s, (1 + productDefect p.1 p.2 i))
        (fun p => ∏' j : ℕ, (1 + productDefect p.1 p.2 j)) atTop {p | ‖p.2‖ < 1} := hloc
    refine hl.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall fun s => ?_))
    exact (continuous_finsetProd s fun i _ => continuous_const.add
      (productDefect_continuous i)).continuousOn
  refine ComplexGeometry.analyticOnNhd_of_separately_holomorphic hU hcont ?_ ?_
  · intro p hp
    have hl : TendstoLocallyUniformlyOn
        (fun (s : Finset ℕ) (z : ℂ) => ∏ i ∈ s, (1 + productDefect z p.2 i))
        (fun z => ∏' j : ℕ, (1 + productDefect z p.2 j)) atTop Set.univ :=
      hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK => by
        obtain ⟨u, hu, hb⟩ := productDefect_bound (K ×ˢ {p.2}) (hK.prod isCompact_singleton)
          (fun q hq => by rw [Set.mem_singleton_iff.mp hq.2]; exact hp)
        exact hu.hasProdUniformlyOn_nat_one_add hK
          (Filter.Eventually.of_forall fun j z hz => hb j (z, p.2) ⟨hz, rfl⟩)
          fun j => ((productDefect_continuous j).comp
            (continuous_id.prodMk continuous_const)).continuousOn
    have hd := hl.differentiableOn (Filter.Eventually.of_forall fun s =>
      by simp only [productDefect]; fun_prop) isOpen_univ
    exact (hd p.1 (Set.mem_univ _)).differentiableAt (Filter.univ_mem)
  · intro p hp
    have hp' : p.2 ∈ Metric.ball (0 : ℂ) 1 := by simpa using hp
    have hl : TendstoLocallyUniformlyOn
        (fun (s : Finset ℕ) (Q : ℂ) => ∏ i ∈ s, (1 + productDefect p.1 Q i))
        (fun Q => ∏' j : ℕ, (1 + productDefect p.1 Q j)) atTop (Metric.ball 0 1) :=
      hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball fun K hKb hK => by
        obtain ⟨u, hu, hb⟩ := productDefect_bound ({p.1} ×ˢ K) (isCompact_singleton.prod hK)
          (fun q hq => by simpa using hKb hq.2)
        exact hu.hasProdUniformlyOn_nat_one_add hK
          (Filter.Eventually.of_forall fun j Q hQ => hb j (p.1, Q) ⟨rfl, hQ⟩)
          fun j => ((productDefect_continuous j).comp
            (continuous_const.prodMk continuous_id)).continuousOn
    have hd := hl.differentiableOn (Filter.Eventually.of_forall fun s =>
      by simp only [productDefect]; fun_prop) Metric.isOpen_ball
    exact (hd p.2 hp').differentiableAt (Metric.isOpen_ball.mem_nhds hp')

private lemma int_tri_cast (n : ℤ) : ((n*(n-1)/2 : ℤ) : ℂ) = (n : ℂ)*((n : ℂ)-1)/2 := by
  have h2 : (2 : ℤ) ∣ n*(n-1) := (Int.even_mul_pred_self n).two_dvd
  rw [Int.cast_div h2 (by norm_num)]
  push_cast; ring

private lemma summable_geom_mul (c Q : ℂ) (hQ : ‖Q‖ < 1) (k : ℕ) :
    Summable (fun j : ℕ => ‖c * Q^(j+k)‖) := by
  have := (summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left (‖c‖ * ‖Q‖^k)
  exact this.congr fun j => by rw [norm_mul, norm_pow, pow_add]; ring

private lemma oddTerm_eq_triple (n : ℤ) (x T : ℂ) :
    oddTerm 0 0 n x T = -Complex.I * Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x) *
      ((nome T)^(n*(n-1)/2) * (-(nome T * Complex.exp (2*Real.pi*Complex.I*x)))^n) := by
  have hQn : ∀ m : ℤ, (nome T)^m = Complex.exp (m * (2*Real.pi*Complex.I*T)) := fun m => by
    rw [Complex.exp_int_mul]; rfl
  have hEn : (Complex.exp (2*Real.pi*Complex.I*x))^n =
      Complex.exp (n * (2*Real.pi*Complex.I*x)) := by rw [Complex.exp_int_mul]
  have hz : (-(nome T * Complex.exp (2*Real.pi*Complex.I*x)))^n =
      (-1 : ℂ)^n * (nome T)^n * (Complex.exp (2*Real.pi*Complex.I*x))^n := by
    rw [neg_eq_neg_one_mul, mul_zpow, mul_zpow]; ring
  rw [hz, hQn, hQn, hEn, int_tri_cast]
  simp only [oddTerm, pow_zero, mul_one]
  have e : Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1/2)^2 * T +
      2 * Real.pi * Complex.I * ((n : ℂ) + 1/2) * x) =
      Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x) *
        Complex.exp ((n : ℂ)*((n : ℂ)-1)/2 * (2*Real.pi*Complex.I*T)) *
        Complex.exp ((n : ℂ) * (2*Real.pi*Complex.I*T)) *
        Complex.exp ((n : ℂ) * (2*Real.pi*Complex.I*x)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  rw [e]; ring

private lemma odd_eq_triple_series (x T : ℂ) :
    odd x T = -Complex.I * Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x) *
      ∑' n : ℤ, (nome T)^(n*(n-1)/2) * (-(nome T * Complex.exp (2*Real.pi*Complex.I*x)))^n := by
  rw [odd, ← tsum_mul_left]
  exact tsum_congr fun n => oddTerm_eq_triple n x T

private lemma multipliable_one_sub (c Q : ℂ) (hQ : ‖Q‖ < 1) :
    Multipliable (fun j : ℕ => 1 - Q^(j+1)*c) := by
  have := multipliable_one_add_of_summable (summable_geom_mul (-c) Q hQ 1)
  exact this.congr fun j => by ring

private lemma normalizedProduct_split (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    normalizedProduct x Q = qPochhammerInfinity Q *
      (∏' j : ℕ, (1-Q^(j+1)*Complex.exp (2*Real.pi*Complex.I*x))) *
      ∏' j : ℕ, (1-Q^(j+1)*Complex.exp (-2*Real.pi*Complex.I*x)) := by
  have hm1 : Multipliable (fun j : ℕ => 1-Q^(j+1)) :=
    (multipliable_one_sub 1 Q hQ).congr fun j => by ring
  have hm2 := multipliable_one_sub (Complex.exp (2*Real.pi*Complex.I*x)) Q hQ
  have hm3 := multipliable_one_sub (Complex.exp (-2*Real.pi*Complex.I*x)) Q hQ
  rw [normalizedProduct, qPochhammerInfinity, (hm1.mul hm2).tprod_mul hm3, hm1.tprod_mul hm2]

private lemma inverse_side (Q E E' : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hEE' : E * E' = 1) :
    (∏' j : ℕ, (1+(-(Q*E))⁻¹*Q^(j+1))) = (1 - E') * ∏' j : ℕ, (1-Q^(j+1)*E') := by
  have hE' : E⁻¹ = E' := (eq_inv_of_mul_eq_one_right hEE').symm
  have hzinv : ∀ j : ℕ, (-(Q*E))⁻¹*Q^(j+1) = -(E'*Q^j) := by
    intro j
    rw [inv_neg, mul_inv, hE', pow_succ]
    have h : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ0
    calc -(Q⁻¹ * E') * (Q ^ j * Q) = -(E' * Q ^ j) * (Q⁻¹ * Q) := by ring
      _ = -(E' * Q ^ j) := by rw [h, mul_one]
  have hmult : Multipliable (fun j : ℕ => 1+(-(Q*E))⁻¹*Q^(j+1+1)) :=
    multipliable_one_add_of_summable (summable_geom_mul (-(Q*E))⁻¹ Q hQ 2)
  rw [tprod_eq_zero_mul' (f := fun j : ℕ => 1+(-(Q*E))⁻¹*Q^(j+1)) hmult]
  have h0 : 1 + (-(Q*E))⁻¹*Q^(0+1) = 1 - E' := by rw [hzinv 0]; ring
  have h1 : ∀ j : ℕ, 1 + (-(Q*E))⁻¹*Q^(j+1+1) = 1 - Q^(j+1)*E' := fun j => by
    rw [hzinv (j+1)]; ring
  rw [h0, tprod_congr h1]

/-- The Jacobi product formula `odd x T = 2 e^{πiT/4} sin(πx) A(x, e^{2πiT})`. -/
theorem odd_product (x T : ℂ) (hT : 0 < T.im) :
    odd x T = 2*Complex.exp (Real.pi*Complex.I*T/4)*Complex.sin (Real.pi*x)*
      normalizedProduct x (nome T) := by
  have hQ0 : nome T ≠ 0 := nome_ne_zero T
  have hQ1 : ‖nome T‖ < 1 := norm_nome_lt_one T hT
  have hEE' : Complex.exp (2*Real.pi*Complex.I*x) * Complex.exp (-2*Real.pi*Complex.I*x) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hz0 : -(nome T * Complex.exp (2*Real.pi*Complex.I*x)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hQ0 (Complex.exp_ne_zero _))
  have htp := triple_product (nome T) _ hQ0 hQ1 hz0
  have hA : (∏' j : ℕ, (1+(-(nome T * Complex.exp (2*Real.pi*Complex.I*x)))*(nome T)^j)) =
      ∏' j : ℕ, (1-(nome T)^(j+1)*Complex.exp (2*Real.pi*Complex.I*x)) :=
    tprod_congr fun j => by rw [pow_succ]; ring
  rw [odd_eq_triple_series, htp, hA, inverse_side _ _ _ hQ0 hQ1 hEE',
    normalizedProduct_split x _ hQ1, Complex.sin]
  have hx2 : Complex.exp ((Real.pi*x)*Complex.I) * Complex.exp (-2*Real.pi*Complex.I*x) =
      Complex.exp (-(Real.pi*x)*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hx1 : Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x) =
      Complex.exp (Real.pi*Complex.I*T/4) * Complex.exp ((Real.pi*x)*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hx1]
  linear_combination (Complex.I * Complex.exp (Real.pi*Complex.I*T/4) * qPochhammerInfinity (nome T) *
    (∏' j : ℕ, (1-(nome T)^(j+1)*Complex.exp (2*Real.pi*Complex.I*x))) *
    (∏' j : ℕ, (1-(nome T)^(j+1)*Complex.exp (-2*Real.pi*Complex.I*x)))) * hx2

/-- At zero nome the normalized product is one. -/
theorem normalizedProduct_zero (x : ℂ) : normalizedProduct x 0 = 1 := by
  simp [normalizedProduct]

end JacobiTheta
namespace JacobiTheta

/-- The period lattice `ℤ + Tℤ`. -/
def unitLattice (T : ℂ) : Set ℂ := {x | ∃ m n : ℤ, x = m+n*T}

/-- The product `B(Q) = ∏_{j ≥ 1} (1 - Q^j)^3`. -/
def derivativeProduct (Q : ℂ) : ℂ := ∏' j : ℕ, (1-Q^(j+1))^3

private lemma derivativeProduct_eq (Q : ℂ) : derivativeProduct Q = normalizedProduct 0 Q := by
  unfold derivativeProduct normalizedProduct
  refine tprod_congr fun j => ?_
  simp only [mul_zero, Complex.exp_zero, mul_one]
  ring

private lemma normalizedProduct_slice_differentiableAt (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    DifferentiableAt ℂ (fun y => normalizedProduct y Q) x :=
  ((normalizedProduct_analytic (x, Q) hQ).differentiableAt).comp x
    (f := fun y : ℂ => (y, Q)) (by fun_prop)

private lemma pow_succ_ne_one (Q : ℂ) (hQ : ‖Q‖ < 1) (j : ℕ) : Q^(j+1) ≠ 1 := by
  intro h
  have : ‖Q^(j+1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (Nat.succ_ne_zero j)
  rw [h, norm_one] at this
  exact lt_irrefl _ this

private lemma normalizedProduct_eq_zero_iff (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    normalizedProduct x Q = 0 ↔ ∃ j : ℕ, Q^(j+1)*Complex.exp (2*Real.pi*Complex.I*x) = 1 ∨
      Q^(j+1)*Complex.exp (-2*Real.pi*Complex.I*x) = 1 := by
  have hfac : ∀ j : ℕ, (1-Q^(j+1))*(1-Q^(j+1)*Complex.exp (2*Real.pi*Complex.I*x))*
      (1-Q^(j+1)*Complex.exp (-2*Real.pi*Complex.I*x)) = 0 ↔
      Q^(j+1)*Complex.exp (2*Real.pi*Complex.I*x) = 1 ∨
        Q^(j+1)*Complex.exp (-2*Real.pi*Complex.I*x) = 1 := by
    intro j
    have h1 : 1 - Q^(j+1) ≠ 0 := sub_ne_zero.mpr (pow_succ_ne_one Q hQ j).symm
    simp only [mul_eq_zero, h1, false_or, sub_eq_zero, eq_comm (a := (1 : ℂ))]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hne' : ∀ j : ℕ, 1 + productDefect x Q j ≠ 0 := by
      intro j hj
      have : (1-Q^(j+1))*(1-Q^(j+1)*Complex.exp (2*Real.pi*Complex.I*x))*
          (1-Q^(j+1)*Complex.exp (-2*Real.pi*Complex.I*x)) = 0 := by
        rw [← hj]; simp only [productDefect]; ring
      rcases (hfac j).mp this with h' | h'
      · exact (hne j).1 h'
      · exact (hne j).2 h'
    exact tprod_one_add_ne_zero_of_summable hne' (summable_productDefect x Q hQ)
      ((normalizedProduct_eq x Q).symm.trans h)
  · rintro ⟨j, hj⟩
    exact tprod_of_exists_eq_zero ⟨j, (hfac j).mpr hj⟩

private lemma nome_pow_mul_exp (T x : ℂ) (j : ℕ) :
    nome T^(j+1)*Complex.exp (2*Real.pi*Complex.I*x) =
      Complex.exp (2*Real.pi*Complex.I*(((j+1 : ℕ) : ℂ)*T+x)) := by
  rw [nome, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring

private lemma nome_pow_mul_exp' (T x : ℂ) (j : ℕ) :
    nome T^(j+1)*Complex.exp (-2*Real.pi*Complex.I*x) =
      Complex.exp (2*Real.pi*Complex.I*(((j+1 : ℕ) : ℂ)*T-x)) := by
  rw [nome, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring

private lemma exp_two_pi_eq_one_iff (w : ℂ) :
    Complex.exp (2*Real.pi*Complex.I*w) = 1 ↔ ∃ m : ℤ, w = m := by
  rw [Complex.exp_eq_one_iff]
  have hπ : (2*Real.pi*Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, mul_left_cancel₀ hπ (by rw [hm]; ring)⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

/-- The zeros of the odd theta function are exactly the lattice points `ℤ + Tℤ`. -/
theorem odd_zero_iff (x T : ℂ) (hT : 0 < T.im) : odd x T = 0 ↔ x ∈ unitLattice T := by
  rw [odd_product x T hT]
  have h2 : (2 : ℂ)*Complex.exp (Real.pi*Complex.I*T/4) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  rw [mul_assoc, mul_eq_zero, or_iff_right h2, mul_eq_zero,
    normalizedProduct_eq_zero_iff x _ (norm_nome_lt_one T hT), Complex.sin_eq_zero_iff]
  simp only [nome_pow_mul_exp, nome_pow_mul_exp', exp_two_pi_eq_one_iff]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro (⟨k, hk⟩ | ⟨j, ⟨m, hm⟩ | ⟨m, hm⟩⟩)
    · exact ⟨k, 0, by
        have := mul_left_cancel₀ hπ (by rw [hk]; ring : (Real.pi : ℂ) * x = Real.pi * k)
        rw [this]; push_cast; ring⟩
    · exact ⟨m, -((j+1 : ℕ) : ℤ), by
        have : x = m - ((j+1 : ℕ) : ℂ)*T := by rw [← hm]; ring
        rw [this]; push_cast; ring⟩
    · exact ⟨-m, ((j+1 : ℕ) : ℤ), by
        have : x = ((j+1 : ℕ) : ℂ)*T - m := by rw [← hm]; ring
        rw [this]; push_cast; ring⟩
  · rintro ⟨m, n, rfl⟩
    rcases lt_trichotomy n 0 with hn | hn | hn
    · right
      obtain ⟨j, hj⟩ : ∃ j : ℕ, n = -((j+1 : ℕ) : ℤ) := ⟨(-n).toNat - 1, by omega⟩
      refine ⟨j, Or.inl ⟨m, ?_⟩⟩
      rw [hj]; push_cast; ring
    · left
      exact ⟨m, by rw [hn]; push_cast; ring⟩
    · right
      obtain ⟨j, hj⟩ : ∃ j : ℕ, n = ((j+1 : ℕ) : ℤ) := ⟨n.toNat - 1, by omega⟩
      refine ⟨j, Or.inr ⟨-m, ?_⟩⟩
      rw [hj]; push_cast; ring

/-- The odd theta function vanishes at the origin. -/
theorem odd_zero (T : ℂ) : odd 0 T = 0 := by
  have h := odd_neg 0 T
  rw [neg_zero] at h
  linear_combination h / 2

private lemma odd_integer_shift (T : ℂ) (m : ℤ) (y : ℂ) :
    odd (y + m) T = (-1 : ℂ)^m * odd y T := by
  induction m using Int.induction_on generalizing y with
  | zero => simp
  | succ k ih =>
    have e : y + (((k : ℤ) + 1 : ℤ) : ℂ) = (y + ((k : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [e, odd_add_one _ T, ih, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring
  | pred k ih =>
    have h := odd_add_one (y + ((-(k : ℤ) - 1 : ℤ) : ℂ)) T
    have e : y + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = y + ((-(k : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [e, ih] at h
    rw [zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    linear_combination h

private lemma odd_period_shift (T : ℂ) (n : ℤ) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ y, odd (y + n*T) T = a * Complex.exp (b*y) * odd y T := by
  induction n using Int.induction_on with
  | zero => exact ⟨1, 0, one_ne_zero, fun y => by simp⟩
  | succ k ih =>
    obtain ⟨a, b, ha, h⟩ := ih
    refine ⟨-Complex.exp (-Real.pi*Complex.I*T-2*Real.pi*Complex.I*(((k : ℤ) : ℂ)*T)) * a,
      b - 2*Real.pi*Complex.I, mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) ha,
      fun y => ?_⟩
    have e : y + (((k : ℤ) + 1 : ℤ) : ℂ)*T = (y + ((k : ℤ) : ℂ)*T) + T := by push_cast; ring
    rw [e, odd_add_period _ T, h]
    have : Complex.exp (-Real.pi*Complex.I*T-2*Real.pi*Complex.I*(y+((k : ℤ) : ℂ)*T)) *
        Complex.exp (b*y) =
        Complex.exp (-Real.pi*Complex.I*T-2*Real.pi*Complex.I*(((k : ℤ) : ℂ)*T)) *
          Complex.exp ((b - 2*Real.pi*Complex.I)*y) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination (-a * odd y T) * this
  | pred k ih =>
    obtain ⟨a, b, ha, h⟩ := ih
    refine ⟨-Complex.exp (Real.pi*Complex.I*T+2*Real.pi*Complex.I*
      ((((-(k : ℤ) - 1 : ℤ)) : ℂ)*T)) * a, b + 2*Real.pi*Complex.I,
      mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) ha, fun y => ?_⟩
    have hp := odd_add_period (y + (((-(k : ℤ) - 1 : ℤ)) : ℂ)*T) T
    have e : y + (((-(k : ℤ) - 1 : ℤ)) : ℂ)*T + T = y + (((-(k : ℤ) : ℤ)) : ℂ)*T := by
      push_cast; ring
    rw [e, h] at hp
    have hZ : Complex.exp (-Real.pi*Complex.I*T-2*Real.pi*Complex.I*
        (y + (((-(k : ℤ) - 1 : ℤ)) : ℂ)*T)) * Complex.exp (Real.pi*Complex.I*T+2*Real.pi*Complex.I*
        (y + (((-(k : ℤ) - 1 : ℤ)) : ℂ)*T)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    have hw : odd (y + (((-(k : ℤ) - 1 : ℤ)) : ℂ)*T) T = -(a*Complex.exp (b*y)*odd y T) *
        Complex.exp (Real.pi*Complex.I*T+2*Real.pi*Complex.I*(y + (((-(k : ℤ) - 1 : ℤ)) : ℂ)*T)) := by
      linear_combination Complex.exp (Real.pi*Complex.I*T+2*Real.pi*Complex.I*
        (y + (((-(k : ℤ) - 1 : ℤ)) : ℂ)*T)) * hp - odd (y + (((-(k : ℤ) - 1 : ℤ)) : ℂ)*T) T * hZ
    have hXY : Complex.exp (b*y) * Complex.exp (Real.pi*Complex.I*T+2*Real.pi*Complex.I*
        (y + (((-(k : ℤ) - 1 : ℤ)) : ℂ)*T)) = Complex.exp (Real.pi*Complex.I*T+2*Real.pi*Complex.I*
        ((((-(k : ℤ) - 1 : ℤ)) : ℂ)*T)) * Complex.exp ((b + 2*Real.pi*Complex.I)*y) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hw]
    linear_combination (-(a * odd y T)) * hXY
/-- The first derivative of the odd theta function at the origin is
`2π e^{πiT/4} B(e^{2πiT})`. -/
theorem oddDerivative_product (T : ℂ) (hT : 0 < T.im) :
    oddDerivative T = 2*Real.pi*Complex.exp (Real.pi*Complex.I*T/4)*derivativeProduct (nome T) := by
  have hfun : (fun x => odd x T) = fun x => 2*Complex.exp (Real.pi*Complex.I*T/4)*
      Complex.sin (Real.pi*x)*normalizedProduct x (nome T) := funext fun x => odd_product x T hT
  have hN := (normalizedProduct_slice_differentiableAt 0 (nome T) (norm_nome_lt_one T hT)).hasDerivAt
  have hs : HasDerivAt (fun x : ℂ => Complex.sin (Real.pi*x)) (Complex.cos (Real.pi*0) * Real.pi) 0 :=
    (Complex.hasDerivAt_sin _).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ) |>.congr_deriv
      (by simp))
  have h := (hs.const_mul (2*Complex.exp (Real.pi*Complex.I*T/4))).mul hN
  rw [oddDerivative, hfun]
  have h' : HasDerivAt (fun x : ℂ => 2*Complex.exp (Real.pi*Complex.I*T/4)*
      Complex.sin (Real.pi*x)*normalizedProduct x (nome T)) _ 0 := h
  rw [h'.deriv, derivativeProduct_eq]
  simp only [mul_zero, Complex.sin_zero, Complex.cos_zero, zero_mul, add_zero, one_mul]
  ring

/-- The normalized derivative product is analytic on the unit disc. -/
theorem derivativeProduct_analytic : AnalyticOnNhd ℂ derivativeProduct {Q | ‖Q‖ < 1} := by
  intro Q hQ
  have h : derivativeProduct = fun Q => normalizedProduct 0 Q := funext derivativeProduct_eq
  rw [h]
  exact (normalizedProduct_analytic (0, Q) hQ).comp (f := fun Q : ℂ => ((0 : ℂ), Q))
    (by fun_prop) |>.congr (Filter.Eventually.of_forall fun _ => rfl)

/-- The normalized derivative product does not vanish on the unit disc. -/
theorem derivativeProduct_ne_zero (Q : ℂ) (hQ : ‖Q‖ < 1) : derivativeProduct Q ≠ 0 := by
  rw [derivativeProduct_eq, normalizedProduct_eq]
  refine tprod_one_add_ne_zero_of_summable (fun j => ?_) (summable_productDefect 0 Q hQ)
  have h : 1 + productDefect 0 Q j = (1 - Q^(j+1))^3 := by
    simp only [productDefect, mul_zero, Complex.exp_zero, mul_one]; ring
  rw [h]
  exact pow_ne_zero _ (sub_ne_zero.mpr (pow_succ_ne_one Q hQ j).symm)

/-- At zero nome the normalized derivative product is one. -/
theorem derivativeProduct_zero : derivativeProduct 0 = 1 := by
  simp [derivativeProduct]

/-- The zeros of the odd theta function are simple. -/
theorem odd_simple_zero (x T : ℂ) (hT : 0 < T.im) (hx : x ∈ unitLattice T) :
    deriv (fun y => odd y T) x ≠ 0 := by
  obtain ⟨m, n, rfl⟩ := hx
  obtain ⟨a, b, ha, h⟩ := odd_period_shift T n
  have hfun : (fun y => odd (y + ((m : ℂ) + n*T)) T) =
      fun y => (-1 : ℂ)^m * a * (Complex.exp (b*y) * odd y T) := by
    funext y
    rw [show y + ((m : ℂ) + n*T) = (y + n*T) + m by ring, odd_integer_shift T, h]
    ring
  have hd : deriv (fun y => odd y T) ((m : ℂ) + n*T) =
      deriv (fun y => odd (y + ((m : ℂ) + n*T)) T) 0 := by
    have := deriv_comp_add_const (f := fun y => odd y T) (a := (m : ℂ) + n*T) (x := 0)
    rw [zero_add] at this
    exact this.symm
  have he : HasDerivAt (fun y : ℂ => Complex.exp (b*y)) (Complex.exp (b*0) * b) 0 :=
    (Complex.hasDerivAt_exp _).comp 0 (((hasDerivAt_id (0 : ℂ)).const_mul b).congr_deriv (by simp))
  have ho := ((odd_entire T hT) 0).hasDerivAt
  have hprod : HasDerivAt (fun y => (-1 : ℂ)^m * a * (Complex.exp (b*y) * odd y T)) _ 0 :=
    (he.mul ho).const_mul ((-1 : ℂ)^m * a)
  rw [hd, hfun, hprod.deriv, odd_zero T]
  simp only [mul_zero, Complex.exp_zero, one_mul, zero_add]
  refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) ha) ?_
  have : deriv (fun x => odd x T) 0 = oddDerivative T := rfl
  rw [this, oddDerivative_product T hT]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.exp_ne_zero _))
    (derivativeProduct_ne_zero _ (norm_nome_lt_one T hT))

/-- The first derivative of the odd theta function at the origin does not vanish. -/
theorem oddDerivative_ne_zero (T : ℂ) (hT : 0 < T.im) : oddDerivative T ≠ 0 := by
  rw [oddDerivative_product T hT]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.exp_ne_zero _))
    (derivativeProduct_ne_zero _ (norm_nome_lt_one T hT))

end JacobiTheta
namespace JacobiTheta

/-- The holomorphic theta quotient `odd^12 / odd'(0)^4`. -/
def quotient (x T : ℂ) : ℂ := odd x T^12 / oddDerivative T^4
/-- The reciprocal theta quotient `odd'(0)^4 / odd^12`. -/
def reciprocal (x T : ℂ) : ℂ := oddDerivative T^4 / odd x T^12

private lemma oddDerivative_analyticAt (T : ℂ) (hT : 0 < T.im) : AnalyticAt ℂ oddDerivative T := by
  have hU : IsOpen {S : ℂ | 0 < S.im} := isOpen_lt continuous_const Complex.continuous_im
  have heq : oddDerivative =ᶠ[𝓝 T] fun S => 2*Real.pi*Complex.exp (Real.pi*Complex.I*S/4)*
      derivativeProduct (nome S) :=
    Filter.eventually_of_mem (hU.mem_nhds hT) fun S hS => oddDerivative_product S hS
  refine AnalyticAt.congr ?_ heq.symm
  have hnome : AnalyticAt ℂ nome T := by unfold nome; fun_prop
  have hB : AnalyticAt ℂ derivativeProduct (nome T) :=
    derivativeProduct_analytic _ (norm_nome_lt_one T hT)
  exact (analyticAt_const.mul (by fun_prop)).mul (hB.comp hnome)

/-- The theta quotient is jointly analytic on `ℂ × {Im T > 0}`. -/
theorem quotient_analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => quotient p.1 p.2)
    {p | 0 < p.2.im} := by
  intro p hp
  have hodd : AnalyticAt ℂ (fun p : ℂ × ℂ => odd p.1 p.2) p := odd_analytic p hp
  have hder : AnalyticAt ℂ (fun p : ℂ × ℂ => oddDerivative p.2) p :=
    (oddDerivative_analyticAt p.2 hp).comp (f := fun p : ℂ × ℂ => p.2) analyticAt_snd
  exact (hodd.pow 12).div (hder.pow 4) (pow_ne_zero _ (oddDerivative_ne_zero p.2 hp))

/-- The exact cusp factor of the theta quotient:
`quotient x T = 256 π^{-4} Q sin^12(πx) A(x, Q)^12 / B(Q)^4` with `Q = e^{2πiT}`. -/
theorem quotient_product (x T : ℂ) (hT : 0 < T.im) :
    quotient x T = 256/(Real.pi : ℂ)^4 * nome T * Complex.sin (Real.pi*x)^12 *
      normalizedProduct x (nome T)^12 / derivativeProduct (nome T)^4 := by
  rw [quotient, odd_product x T hT, oddDerivative_product T hT]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hB := derivativeProduct_ne_zero _ (norm_nome_lt_one T hT)
  have he : Complex.exp (Real.pi*Complex.I*T/4) ≠ 0 := Complex.exp_ne_zero _
  have hpow : Complex.exp (Real.pi*Complex.I*T/4)^8 = nome T := by
    rw [nome, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  field_simp
  rw [hpow]
  ring

end JacobiTheta
end
