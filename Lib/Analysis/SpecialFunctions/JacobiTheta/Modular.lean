module
public import Lib.Analysis.SpecialFunctions.JacobiTheta.Product
public import Lib.Analysis.SpecialFunctions.Gaussian.TwistedPoisson
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Modular transformations of the odd theta function

The two modular transformations of the odd theta function with unit periods,
`ϑ(x; T+1) = e^{πi/4} ϑ(x; T)` and `ϑ(x/T; -1/T) = -i(-iT)^{1/2} e^{πix²/T} ϑ(x; T)`
(DLMF 20.7.26 and 20.7.30), the transformation of the first-argument derivative at the origin,
and the root-free transformation laws of the quotient `ϑ(x; T)^{12} / ϑ'(0; T)^4` and of its
reciprocal.
-/

@[expose] public noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace JacobiTheta

/-- Translation of the period by `1` multiplies the odd theta function by `e^{πi/4}`. -/
theorem odd_parameter_add_one (x T : ℂ) (hT : 0 < T.im) :
    odd x (T+1) = Complex.exp (Real.pi*Complex.I/4)*odd x T := by
  rw [odd, odd, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  have hk' : ((n : ℂ))^2 + n = 2 * (k : ℂ) := by
    have := congrArg (fun m : ℤ => (m : ℂ)) hk
    push_cast at this
    linear_combination this
  simp only [oddTerm, pow_zero, mul_one]
  have : Real.pi * Complex.I * ((n : ℂ) + 1/2)^2 * (T+1) + 2 * Real.pi * Complex.I *
      ((n : ℂ) + 1/2) * x = (Real.pi * Complex.I * ((n : ℂ) + 1/2)^2 * T +
        2 * Real.pi * Complex.I * ((n : ℂ) + 1/2) * x) +
          (Real.pi*Complex.I/4 + (k : ℂ) * (2 * Real.pi * Complex.I)) := by
    linear_combination (Real.pi * Complex.I) * hk'
  rw [this, Complex.exp_add, Complex.exp_add (Real.pi*Complex.I/4),
    Complex.exp_int_mul_two_pi_mul_I]
  ring

private lemma exp_neg_pi_div_two_mul_I :
    Complex.exp (-(Real.pi/2) * Complex.I) = -Complex.I := by
  rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

private lemma sqrt_ne_zero (T : ℂ) (hT : T ≠ 0) : (-Complex.I*T) ^ (1/2 : ℂ) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  intro h
  exact hT (by simpa [Complex.I_ne_zero] using h.1)

private lemma inv_im_pos (T : ℂ) (hT : 0 < T.im) : 0 < (-1/T).im := by
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hT (Complex.normSq_pos.mpr (fun h => by simp [h] at hT))

/-- The inversion law of the odd theta function. -/
theorem odd_inversion (x T : ℂ) (hT : 0 < T.im) :
    odd (x/T) (-1/T) = -Complex.I*(-Complex.I*T) ^ (1/2 : ℂ)*
      Complex.exp (Real.pi*Complex.I*x^2/T)*odd x T := by
  have hT0 : T ≠ 0 := fun h => by simp [h] at hT
  rw [odd_eq_jacobiTheta₂ _ _ (inv_im_pos T hT), odd_eq_jacobiTheta₂ x T hT]
  set z := x+(T+1)/2 with hz
  have hw : x/T + (-1/T+1)/2 = z/T + (-1/T) := by rw [hz]; field_simp; ring
  rw [hw, jacobiTheta₂_add_left']
  have hfe := jacobiTheta₂_functional_equation z T
  have hq := sqrt_ne_zero T hT0
  have h2 : jacobiTheta₂ (z/T) (-1/T) =
      (-Complex.I*T) ^ (1/2 : ℂ) * Complex.exp (Real.pi*Complex.I*z^2/T) * jacobiTheta₂ z T := by
    have he : Complex.exp (Real.pi*Complex.I*z^2/T) * Complex.exp (-Real.pi*Complex.I*z^2/T) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    rw [hfe, one_div ((-Complex.I*T) ^ (1/2 : ℂ))]
    calc jacobiTheta₂ (z/T) (-1/T)
        = ((-Complex.I*T) ^ (1/2 : ℂ) * ((-Complex.I*T) ^ (1/2 : ℂ))⁻¹) *
            (Complex.exp (Real.pi*Complex.I*z^2/T) * Complex.exp (-Real.pi*Complex.I*z^2/T)) *
              jacobiTheta₂ (z/T) (-1/T) := by rw [mul_inv_cancel₀ hq, he]; ring
      _ = _ := by ring
  rw [h2]
  have hexp : Complex.exp (Real.pi*Complex.I*(-1/T)/4+Real.pi*Complex.I*(x/T)) *
      Complex.exp (-Real.pi*Complex.I*(-1/T+2*(z/T))) * Complex.exp (Real.pi*Complex.I*z^2/T) =
      -Complex.I * Complex.exp (Real.pi*Complex.I*x^2/T) *
        Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x) := by
    rw [← exp_neg_pi_div_two_mul_I, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    rw [hz]
    field_simp
    ring
  linear_combination (-Complex.I * (-Complex.I*T) ^ (1/2 : ℂ) * jacobiTheta₂ z T) * hexp

private lemma odd_zero (T : ℂ) (hT : 0 < T.im) : odd 0 T = 0 := by
  have h := odd_neg 0 T hT
  rw [neg_zero] at h
  linear_combination h / 2

private lemma oddDerivative_hasDerivAt (T : ℂ) (hT : 0 < T.im) :
    HasDerivAt (fun x => odd x T) (oddDerivative T) 0 :=
  ((odd_entire T hT) 0).hasDerivAt

/-- The inversion law of the first-argument derivative at the origin. -/
theorem oddDerivative_inversion (T : ℂ) (hT : 0 < T.im) :
    oddDerivative (-1/T) = T*(-Complex.I*(-Complex.I*T) ^ (1/2 : ℂ))*oddDerivative T := by
  have hT0 : T ≠ 0 := fun h => by simp [h] at hT
  set c := -Complex.I*(-Complex.I*T) ^ (1/2 : ℂ)
  have hfun : (fun y => odd y (-1/T)) = fun y =>
      c * Complex.exp (Real.pi*Complex.I*(y*T)^2/T) * odd (y*T) T := by
    funext y
    rw [← odd_inversion (y*T) T hT]
    congr 1
    field_simp
  have hE : DifferentiableAt ℂ (fun y : ℂ => Complex.exp (Real.pi*Complex.I*(y*T)^2/T)) 0 := by
    fun_prop
  have hO : HasDerivAt (fun y : ℂ => odd (y*T) T) (oddDerivative T * T) 0 := by
    have h1 := oddDerivative_hasDerivAt T hT
    rw [show (0 : ℂ) = 0 * T by ring] at h1
    exact h1.comp (0 : ℂ) (hasDerivAt_mul_const T)
  have h := (hE.hasDerivAt.mul hO).const_mul c
  rw [oddDerivative, hfun]
  have h' := h.congr_of_eventuallyEq
    (f₁ := fun y => c * Complex.exp (Real.pi*Complex.I*(y*T)^2/T) * odd (y*T) T)
    (Filter.Eventually.of_forall fun y => by simp only [Pi.mul_apply]; ring)
  rw [h'.deriv]
  simp only [zero_mul, odd_zero T hT, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, Complex.exp_zero, one_mul]
  ring

private lemma oddDerivative_parameter_add_one (T : ℂ) (hT : 0 < T.im) :
    oddDerivative (T+1) = Complex.exp (Real.pi*Complex.I/4) * oddDerivative T := by
  have hfun : (fun x => odd x (T+1)) = fun x => Complex.exp (Real.pi*Complex.I/4) * odd x T :=
    funext fun x => odd_parameter_add_one x T hT
  rw [oddDerivative, hfun, ((oddDerivative_hasDerivAt T hT).const_mul _).deriv]

private lemma exp_eighth_pow : Complex.exp (Real.pi*Complex.I/4)^8 = 1 := by
  rw [← Complex.exp_nat_mul]
  have : ((8 : ℕ) : ℂ) * (Real.pi*Complex.I/4) = (1 : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma inversion_factor_pow (T : ℂ) :
    (-Complex.I*(-Complex.I*T) ^ (1/2 : ℂ))^8 = T^4 := by
  have hs : ((-Complex.I*T) ^ (1/2 : ℂ))^2 = -Complex.I*T := by
    have := Complex.cpow_nat_inv_pow (-Complex.I*T) (n := 2) two_ne_zero
    simp only [one_div]; exact_mod_cast this
  have : (-Complex.I*(-Complex.I*T) ^ (1/2 : ℂ))^8 =
      ((-Complex.I)^2 * ((-Complex.I*T) ^ (1/2 : ℂ))^2)^4 := by ring
  rw [this, hs]
  ring_nf
  rw [show Complex.I^12 = (Complex.I^4)^3 by ring, Complex.I_pow_four]
  ring

/-- The root-free transformation laws of the theta quotient `ϑ(x; T)^{12} / ϑ'(0; T)^4`; they
hold at the zeros of the numerator as well. -/
theorem quotient_laws (x T : ℂ) (hT : 0 < T.im) :
    quotient x (T+1) = quotient x T ∧ quotient (-x) T = quotient x T ∧
    quotient (x+1) T = quotient x T ∧
    quotient (x/T) (-1/T) = Complex.exp (12*Real.pi*Complex.I*x^2/T)*quotient x T := by
  have hT0 : T ≠ 0 := fun h => by simp [h] at hT
  set e := Complex.exp (Real.pi*Complex.I/4)
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  set c := -Complex.I*(-Complex.I*T) ^ (1/2 : ℂ)
  have hc0 : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (sqrt_ne_zero T hT0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quotient, quotient, odd_parameter_add_one x T hT, oddDerivative_parameter_add_one T hT]
    rw [mul_pow, mul_pow, show e^12 = e^4 * e^8 by ring, exp_eighth_pow, mul_one,
      mul_div_mul_left _ _ (pow_ne_zero 4 he0)]
  · rw [quotient, quotient, odd_neg x T hT]; ring
  · rw [quotient, quotient, odd_add_one x T hT]; ring
  · rw [quotient, quotient, odd_inversion x T hT, oddDerivative_inversion T hT]
    have h12 : Complex.exp (12*Real.pi*Complex.I*x^2/T) =
        Complex.exp (Real.pi*Complex.I*x^2/T)^12 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h12]
    have h8 := inversion_factor_pow T
    have : (c * Complex.exp (Real.pi*Complex.I*x^2/T) * odd x T)^12 =
        (T*c)^4 * (Complex.exp (Real.pi*Complex.I*x^2/T)^12 * odd x T^12) := by
      calc (c * Complex.exp (Real.pi*Complex.I*x^2/T) * odd x T)^12
          = c^4 * c^8 * (Complex.exp (Real.pi*Complex.I*x^2/T)^12 * odd x T^12) := by ring
        _ = _ := by rw [h8]; ring
    rw [this, mul_pow (T*c), mul_div_mul_left _ _ (pow_ne_zero 4 (mul_ne_zero hT0 hc0))]
    ring

/-- The transformation laws of the reciprocal theta quotient `ϑ'(0; T)^4 / ϑ(x; T)^{12}` off the
zeros of the theta function. -/
theorem reciprocal_laws (x T : ℂ) (hT : 0 < T.im) (hx : odd x T ≠ 0) :
    reciprocal x (T+1) = reciprocal x T ∧ reciprocal (-x) T = reciprocal x T ∧
    reciprocal (x+1) T = reciprocal x T ∧
    reciprocal (x/T) (-1/T) = Complex.exp (-12*Real.pi*Complex.I*x^2/T)*reciprocal x T := by
  have hT0 : T ≠ 0 := fun h => by simp [h] at hT
  set e := Complex.exp (Real.pi*Complex.I/4)
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  set c := -Complex.I*(-Complex.I*T) ^ (1/2 : ℂ)
  have hc0 : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (sqrt_ne_zero T hT0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reciprocal, reciprocal, odd_parameter_add_one x T hT, oddDerivative_parameter_add_one T hT]
    rw [mul_pow, mul_pow, show e^12 = e^4 * e^8 by ring, exp_eighth_pow, mul_one,
      mul_div_mul_left _ _ (pow_ne_zero 4 he0)]
  · rw [reciprocal, reciprocal, odd_neg x T hT]; ring
  · rw [reciprocal, reciprocal, odd_add_one x T hT]; ring
  · rw [reciprocal, reciprocal, odd_inversion x T hT, oddDerivative_inversion T hT]
    set E := Complex.exp (Real.pi*Complex.I*x^2/T)
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    have h12 : Complex.exp (-12*Real.pi*Complex.I*x^2/T) = (E^12)⁻¹ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
    rw [h12]
    have h8 := inversion_factor_pow T
    have : (c * E * odd x T)^12 = (T*c)^4 * (E^12 * odd x T^12) := by
      calc (c * E * odd x T)^12 = c^4 * c^8 * (E^12 * odd x T^12) := by ring
        _ = _ := by rw [h8]; ring
    rw [this, mul_pow (T*c), mul_div_mul_left _ _ (pow_ne_zero 4 (mul_ne_zero hT0 hc0))]
    field_simp

end JacobiTheta
end
