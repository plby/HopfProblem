module
public import Lib.Analysis.SpecialFunctions.Elliptic.WeierstrassVariation
public import Lib.Analysis.SpecialFunctions.JacobiTheta.Product
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.NumberTheory.ZetaValues

/-!
# Degeneration of the Weierstrass function at the cusp

The partial-fraction expansion `∑ (x - m)⁻² = π² / sin² (π x)` is obtained by differentiating
Mathlib's cotangent series termwise. Grouping the Weierstrass series of the lattice `ℤ + ℤ T` by
its rows gives the row formula.
-/

@[expose] public noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace Elliptic

private lemma hasSum_of_eq {ι : Type*} {f g : ι → ℂ} {a b : ℂ} (h : HasSum f a)
    (hfg : ∀ i, f i = g i) (hab : a = b) : HasSum g b := by
  have : g = f := funext fun i => (hfg i).symm
  subst hab
  rw [this]
  exact h

/-- Uniform separation of a neighbourhood of a non-integer from the integers. -/
private lemma int_separation (x₀ : ℂ) (hx : ∀ n : ℤ, x₀ ≠ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 0 < R ∧ ∀ y ∈ Metric.ball x₀ δ,
      ‖y‖ ≤ R ∧ ∀ k : ℤ, c * |(k : ℝ)| ≤ ‖y - k‖ ∧ δ ≤ ‖y - k‖ := by
  have hxZ : x₀ ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    exact hx n hn.symm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Complex.isOpen_compl_range_intCast x₀ hxZ
  have hsep : ∀ k : ℤ, ε ≤ ‖x₀ - k‖ := by
    intro k
    by_contra h
    push Not at h
    exact hball (by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact h) ⟨k, rfl⟩
  set δ := ε / 2 with hδdef
  set R := ‖x₀‖ + δ
  have hδ : 0 < δ := by positivity
  have hR : 0 < R := by positivity
  refine ⟨δ, hδ, δ / (R + δ), by positivity, R, hR, fun y hy => ?_⟩
  have hy' : ‖y - x₀‖ < δ := by simpa [dist_eq_norm] using hy
  have hyR : ‖y‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' y x₀
    linarith
  refine ⟨hyR, fun k => ⟨?_, ?_⟩⟩
  · have h1 : δ ≤ ‖y - k‖ := by
      have := norm_sub_norm_le (x₀ - k) (x₀ - y)
      rw [show x₀ - k - (x₀ - y) = y - k by ring, norm_sub_rev x₀ y] at this
      linarith [hsep k, hδdef]
    have h2 : |(k : ℝ)| - R ≤ ‖y - k‖ := by
      have := norm_sub_norm_le (k : ℂ) y
      rw [Complex.norm_intCast, norm_sub_rev] at this
      linarith
    rcases le_or_gt |(k : ℝ)| (R + δ) with hk | hk
    · calc δ / (R + δ) * |(k : ℝ)| ≤ δ / (R + δ) * (R + δ) :=
            mul_le_mul_of_nonneg_left hk (by positivity)
        _ = δ := by field_simp
        _ ≤ ‖y - k‖ := h1
    · refine le_trans ?_ h2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
  · have := norm_sub_norm_le (x₀ - k) (x₀ - y)
    rw [show x₀ - k - (x₀ - y) = y - k by ring, norm_sub_rev x₀ y] at this
    linarith [hsep k, hδdef]

/-- The `n`-th symmetric term of the cotangent series. -/
private def cotPair (n : ℕ) (y : ℂ) : ℂ := (y - (n + 1))⁻¹ + (y + (n + 1))⁻¹

private lemma cotPair_hasDerivAt (n : ℕ) (y : ℂ) (h₁ : y - (n + 1) ≠ 0) (h₂ : y + (n + 1) ≠ 0) :
    HasDerivAt (cotPair n) (-((y - (n + 1)) ^ 2)⁻¹ - ((y + (n + 1)) ^ 2)⁻¹) y := by
  have d₁ := ((hasDerivAt_id y).sub_const ((n : ℂ) + 1)).inv h₁
  have d₂ := ((hasDerivAt_id y).add_const ((n : ℂ) + 1)).inv h₂
  exact (d₁.add d₂).congr_deriv (by simp only [id]; ring)

/-- **Partial fractions of the squared cosecant.** -/
theorem cosecant_partial_fractions (x : ℂ) (hx : ∀ n : ℤ, x ≠ n) :
    HasSum (fun m : ℤ => (x-m)^(-2 : ℤ)) ((Real.pi : ℂ)^2 / Complex.sin (Real.pi*x)^2) := by
  obtain ⟨δ, hδ, c, hc, R, hR, hsep⟩ := int_separation x hx
  have hxb : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  -- separation along the integers `±(n+1)`
  have hpos : ∀ y ∈ Metric.ball x δ, ∀ n : ℕ,
      c * (n + 1) ≤ ‖y - (n + 1)‖ ∧ c * (n + 1) ≤ ‖y + (n + 1)‖ := by
    intro y hy n
    have h1 := ((hsep y hy).2 ((n : ℤ) + 1)).1
    have h2 := ((hsep y hy).2 (-((n : ℤ) + 1))).1
    push_cast at h1 h2
    rw [show |(n : ℝ) + 1| = (n : ℝ) + 1 by rw [abs_of_pos (by positivity)]] at h1
    rw [show |-((n : ℝ) + 1)| = (n : ℝ) + 1 by rw [abs_neg, abs_of_pos (by positivity)],
      sub_neg_eq_add] at h2
    exact ⟨h1, h2⟩
  have hne : ∀ y ∈ Metric.ball x δ, ∀ n : ℕ, y - (n + 1) ≠ 0 ∧ y + (n + 1) ≠ 0 := by
    intro y hy n
    have := hpos y hy n
    have hp : 0 < c * (n + 1) := by positivity
    exact ⟨norm_pos_iff.1 (hp.trans_le this.1), norm_pos_iff.1 (hp.trans_le this.2)⟩
  have hu : Summable fun n : ℕ => 2 * R / (c ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine (h.mul_left (2 * R / c ^ 2)).congr fun n => ?_
    push_cast
    field_simp
  have hbound : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball x δ →
      ‖cotPair n y‖ ≤ 2 * R / (c ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    intro n y hy
    obtain ⟨h1, h2⟩ := hne y hy n
    obtain ⟨b1, b2⟩ := hpos y hy n
    have heq : cotPair n y = 2 * y / ((y - (n + 1)) * (y + (n + 1))) := by
      simp only [cotPair]
      field_simp
      ring
    rw [heq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    have hp : 0 < c * ((n : ℝ) + 1) := by positivity
    calc 2 * ‖y‖ / (‖y - (n + 1)‖ * ‖y + (n + 1)‖)
        ≤ 2 * R / ((c * ((n : ℝ) + 1)) * (c * ((n : ℝ) + 1))) := by
          gcongr
          exact (hsep y hy).1
      _ = 2 * R / (c ^ 2 * ((n : ℝ) + 1) ^ 2) := by ring
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (cotPair n) (Metric.ball x δ) := fun n y hy =>
    (cotPair_hasDerivAt n y (hne y hy n).1 (hne y hy n).2).differentiableAt.differentiableWithinAt
  have hderiv := Complex.hasSum_deriv_of_summable_norm hu hdiff Metric.isOpen_ball hbound hxb
  -- the cotangent series on the ball
  have hcot : (fun w => ∑' n : ℕ, cotPair n w) =ᶠ[𝓝 x]
      fun w => Real.pi * Complex.cot (Real.pi * w) - w⁻¹ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with w hw
    have hw' : w ∈ Complex.integerComplement := by
      rintro ⟨n, hn⟩
      have := (hsep w hw).2 n
      rw [hn, sub_self, norm_zero] at this
      linarith [this.2]
    have h := cot_series_rep' hw'
    simp only [one_div] at h
    rw [h]
    rfl
  have hsin : Complex.sin (Real.pi * x) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    apply hx k
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have : (Real.pi : ℂ) * (x - k) = 0 := by linear_combination hk
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hπ)
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hD : HasDerivAt (fun w : ℂ => Real.pi * Complex.cot (Real.pi * w) - w⁻¹)
      (-(Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * x) ^ 2 + (x ^ 2)⁻¹) x := by
    have hl : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.pi : ℂ)
    have hs := (Complex.hasDerivAt_sin (Real.pi * x)).comp x hl
    have hc' := (Complex.hasDerivAt_cos (Real.pi * x)).comp x hl
    have hq := (hc'.div hs hsin).const_mul (Real.pi : ℂ)
    have hi := (hasDerivAt_id x).inv hx0
    refine ((hq.sub hi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
    · simp [Complex.cot_eq_cos_div_sin, Function.comp]
    · simp only [Function.comp, id]
      field_simp
      have := Complex.sin_sq_add_cos_sq (Real.pi * x)
      linear_combination (-(Real.pi : ℂ) ^ 2 * x ^ 2) * this
  rw [hcot.deriv_eq, hD.deriv] at hderiv
  have hderiv' : HasSum (fun n : ℕ => ((x - (n + 1)) ^ 2)⁻¹ + ((x + (n + 1)) ^ 2)⁻¹)
      ((Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * x) ^ 2 - (x ^ 2)⁻¹) := by
    refine hasSum_of_eq hderiv.neg (fun n => ?_) (by ring)
    rw [(cotPair_hasDerivAt n x (hne x hxb n).1 (hne x hxb n).2).deriv]
    ring
  -- the two halves separately
  have hsumm : ∀ s : ℂ, (s = 1 ∨ s = -1) →
      Summable fun n : ℕ => ((x - s * (n + 1)) ^ 2)⁻¹ := by
    intro s hs
    refine Summable.of_norm_bounded
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two) |>.mul_left
        (c ^ 2)⁻¹) fun n => ?_
    obtain ⟨b1, b2⟩ := hpos x hxb n
    have hp : 0 < c * ((n : ℝ) + 1) := by positivity
    have hb : c * ((n : ℝ) + 1) ≤ ‖x - s * (n + 1)‖ := by
      rcases hs with rfl | rfl
      · simpa using b1
      · simpa [sub_eq_add_neg] using b2
    rw [norm_inv, norm_pow]
    calc (‖x - s * (n + 1)‖ ^ 2)⁻¹ ≤ ((c * ((n : ℝ) + 1)) ^ 2)⁻¹ := by
          gcongr
      _ = (c ^ 2)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by push_cast; field_simp
  have hA := (hsumm 1 (Or.inl rfl)).hasSum
  have hB := (hsumm (-1) (Or.inr rfl)).hasSum
  simp only [one_mul, neg_one_mul, sub_neg_eq_add] at hA hB
  have hAB := (hA.add hB).unique hderiv'
  -- assemble the sum over `ℤ`
  have h₁ : HasSum (fun n : ℕ => (x - ((n : ℤ) : ℂ)) ^ (-2 : ℤ))
      ((x ^ 2)⁻¹ + ∑' n : ℕ, ((x - (n + 1)) ^ 2)⁻¹) := by
    refine (hasSum_nat_add_iff' 1).1 (hasSum_of_eq hA (fun n => ?_) ?_)
    · push_cast
      rw [zpow_neg, zpow_ofNat]
    · simp
  have h₂ : HasSum (fun n : ℕ => (x - (Int.cast (-((n : ℤ) + 1)) : ℂ)) ^ (-2 : ℤ))
      (∑' n : ℕ, ((x + (n + 1)) ^ 2)⁻¹) := by
    refine hasSum_of_eq hB (fun n => ?_) rfl
    push_cast
    rw [zpow_neg, zpow_ofNat, sub_neg_eq_add]
  refine hasSum_of_eq (HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => (x - m) ^ (-2 : ℤ)) h₁ h₂)
    (fun m => rfl) ?_
  rw [add_assoc, hAB]
  ring

/-- The constant term: `∑_{m ≠ 0} m⁻² = π² / 3`. -/
private lemma hasSum_int_inv_sq :
    HasSum (fun m : ℤ => if m = 0 then (0 : ℂ) else (m : ℂ)^(-2 : ℤ)) ((Real.pi : ℂ)^2/3) := by
  have hz := Complex.hasSum_ofReal.2 hasSum_zeta_two
  have h₁ : HasSum (fun n : ℕ => (fun m : ℤ => if m = 0 then (0 : ℂ) else (m : ℂ)^(-2 : ℤ)) n)
      ((Real.pi : ℂ) ^ 2 / 6) := by
    refine hasSum_of_eq hz (fun n => ?_) (by push_cast; ring)
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, zpow_neg]
  have h₂ : HasSum (fun n : ℕ => (fun m : ℤ => if m = 0 then (0 : ℂ) else (m : ℂ)^(-2 : ℤ))
      (-(n + 1))) ((Real.pi : ℂ) ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hz
    refine hasSum_of_eq h (fun n => ?_) (by simp)
    have : (-((n : ℤ) + 1)) ≠ 0 := by omega
    simp only [this, if_false, zpow_neg, zpow_ofNat]
    push_cast
    rw [neg_sq, one_div]
  exact hasSum_of_eq (HasSum.of_nat_of_neg_add_one
    (f := fun m : ℤ => if m = 0 then (0 : ℂ) else (m : ℂ)^(-2 : ℤ)) h₁ h₂) (fun m => rfl) (by ring)

/-- The sum of the inverse squares of the nonzero integers. -/
theorem integer_inverse_square_sum :
    (∑' m : ℤ, if m = 0 then (0 : ℂ) else (m : ℂ)^(-2 : ℤ)) = (Real.pi : ℂ)^2/3 :=
  hasSum_int_inv_sq.tsum_eq
end Elliptic
namespace Elliptic
/-- The Weierstrass function of the lattice `ℤ + ℤ T`. -/
def unitWeierstrass (x T : ℂ) : ℂ := weierstrass (1,T) x

/-- **Row formula**: the Weierstrass series grouped by the coefficient of `T`. -/
theorem weierstrass_rows (x T : ℂ) (hT : 0 < T.im) (hx : x ∉ JacobiTheta.unitLattice T) :
    unitWeierstrass x T = (Real.pi : ℂ)^2 / Complex.sin (Real.pi*x)^2-(Real.pi : ℂ)^2/3 +
      (Real.pi : ℂ)^2 * ∑' n : ℤ, if n = 0 then 0 else
        1/Complex.sin (Real.pi*(x-n*T))^2-1/Complex.sin (Real.pi*n*T)^2 := by
  have hind : independentPeriods (1, T) := by
    unfold independentPeriods
    rw [LinearIndependent.pair_iff]
    intro s t h
    simp only [Complex.real_smul, mul_one] at h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_add, Complex.zero_im] at him
    have ht : t = 0 := by
      rcases mul_eq_zero.1 him with h' | h'
      · exact h'
      · linarith
    subst ht
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_eq_zero] at h
    exact ⟨h, rfl⟩
  have hreg : ∀ n : ℤ × ℤ, x ≠ latticePoint (1, T) n := fun n h =>
    hx ⟨n.1, n.2, by simp [h, latticePoint]⟩
  have hS := (weierstrass_summable (1, T) hind x hreg).hasSum
  have hS' : HasSum (fun p : ℤ × ℤ => summand (1, T) x (p.2, p.1)) (unitWeierstrass x T) :=
    hasSum_of_eq ((Equiv.prodComm ℤ ℤ).hasSum_iff.2 hS) (fun p => rfl) rfl
  have hxZ : ∀ k : ℤ, x ≠ k := fun k h => hx ⟨k, 0, by simp [h]⟩
  have hπ2 : ∀ z : ℂ, Complex.sin (Real.pi * (-z)) ^ 2 = Complex.sin (Real.pi * z) ^ 2 := by
    intro z
    rw [mul_neg, Complex.sin_neg, neg_sq]
  let g : ℤ → ℂ := fun n => if n = 0 then
      (Real.pi : ℂ)^2 / Complex.sin (Real.pi*x)^2-(Real.pi : ℂ)^2/3 else
      (Real.pi : ℂ)^2 / Complex.sin (Real.pi*(x-n*T))^2 -
        (Real.pi : ℂ)^2 / Complex.sin (Real.pi*n*T)^2
  have hfib : ∀ n : ℤ, HasSum (fun m : ℤ => summand (1, T) x (m, n)) (g n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      refine hasSum_of_eq ((cosecant_partial_fractions x hxZ).sub hasSum_int_inv_sq)
        (fun m => ?_) (by simp [g])
      simp only [summand, latticePoint, Int.cast_zero, zero_mul, add_zero, mul_one]
      by_cases hm : m = 0
      · simp [hm]
      · simp [hm, zpow_neg]
    · have hA := cosecant_partial_fractions (x - n * T) (fun k h => hx ⟨k, n, by
        linear_combination h⟩)
      have hB := cosecant_partial_fractions (-(n * T)) (fun k h => by
        have him := congrArg Complex.im h
        simp only [Complex.neg_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
          zero_mul, add_zero, neg_eq_zero] at him
        rcases mul_eq_zero.1 him with h' | h'
        · exact hn (by exact_mod_cast h')
        · linarith)
      refine hasSum_of_eq (hA.sub hB) (fun m => ?_) ?_
      · simp only [summand, latticePoint, mul_one, zpow_neg, zpow_ofNat, one_div]
        congr 2 <;> ring
      · simp only [g, hn, if_false]
        rw [hπ2, mul_assoc]
  have hg := hS'.prod_fiberwise hfib
  set g₀ : ℂ := (Real.pi : ℂ)^2 / Complex.sin (Real.pi*x)^2-(Real.pi : ℂ)^2/3
  have hsplit : ∀ n : ℤ, g n = (if n = 0 then g₀ else 0) + (Real.pi : ℂ)^2 * (if n = 0 then 0
      else 1/Complex.sin (Real.pi*(x-n*T))^2-1/Complex.sin (Real.pi*n*T)^2) := by
    intro n
    by_cases hn : n = 0
    · simp [g, hn, g₀]
    · simp only [g, hn, if_false]
      ring
  have hπh : HasSum (fun n : ℤ => (Real.pi : ℂ)^2 * (if n = 0 then 0
      else 1/Complex.sin (Real.pi*(x-n*T))^2-1/Complex.sin (Real.pi*n*T)^2))
      (unitWeierstrass x T - g₀) :=
    hasSum_of_eq (hg.sub (hasSum_ite_eq (0 : ℤ) g₀)) (fun n => by rw [hsplit n]; ring) rfl
  have h := hπh.tsum_eq
  rw [tsum_mul_left] at h
  linear_combination -h

end Elliptic

end
