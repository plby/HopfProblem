module
public import Lib.Analysis.SpecialFunctions.JacobiTheta.Product
public import Lib.Analysis.SpecialFunctions.Gaussian.TwistedPoisson
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Modular transformations of the odd theta function

The two modular transformations of the odd theta function with unit periods,
`ϑ(x; T+1) = e^{πi/4} ϑ(x; T)` and `ϑ(x/T; -1/T) = -i(-iT)^{1/2} e^{πix²/T} ϑ(x; T)`
(DLMF 20.7.26 and 20.7.30).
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

end JacobiTheta
end
