module
public import Lib.Analysis.SpecialFunctions.JacobiTheta.Odd
public import Lib.Analysis.SpecialFunctions.JacobiTheta.TripleProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn


/-!
# The Jacobi product of the odd theta function

The normalized Jacobi product `A(x, Q) = ∏ (1 - Q^j)(1 - Q^j e^{2πix})(1 - Q^j e^{-2πix})` is
jointly analytic for `|Q| < 1` with `A(x, 0) = 1`, and `odd x T = 2 e^{πiT/4} sin(πx) A(x, e^{2πiT})`
(DLMF 20.5.1).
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
end
