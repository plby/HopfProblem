/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Twisted Poisson summation and the Fourier transform of a complex Gaussian

For a Schwartz function `f` and real `a, b`,
`∑ₙ e^{2πibn} f(n + a) = e^{-2πiba} ∑ₖ e^{2πika} f̂(k - b)`, where
`f̂(ξ) = ∫ f(y) e^{-2πiξy} dy`. The complex Gaussian `y ↦ exp(-πi(y - x)²/T)` with `Im T > 0`
is a Schwartz function with Fourier transform `(-iT)^{1/2} exp(πiTξ² - 2πiξx)`, and the
translates of each of its derivatives are summable over the integers.
-/

@[expose] public noncomputable section
open Set Filter Topology
open scoped BigOperators FourierTransform SchwartzMap
set_option autoImplicit false
namespace JacobiTheta

/-- The Fourier transform `f̂(ξ) = ∫ f(y) e^{-2πiξy} dy` on the real line. -/
def fourier (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ y : ℝ, f y * Complex.exp (-2*Real.pi*Complex.I*ξ*y)
/-- The complex Gaussian `y ↦ exp(-πi(y - x)²/T)` on the real line. -/
def gaussian (x T : ℂ) (y : ℝ) : ℂ := Complex.exp (-Real.pi*Complex.I*((y : ℂ)-x)^2/T)

/-- The Fourier transform above is the Fourier transform of Mathlib. -/
private theorem fourier_eq_fourierIntegral (f : ℝ → ℂ) (ξ : ℝ) : fourier f ξ = 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, fourier]
  congr 1
  funext y
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- **Twisted Poisson summation** for a Schwartz function. -/
theorem twisted_poisson (f : SchwartzMap ℝ ℂ) (a b : ℝ) :
    (∑' n : ℤ, Complex.exp (2*Real.pi*Complex.I*b*n)*f (n+a)) =
    Complex.exp (-2*Real.pi*Complex.I*b*a) *
      ∑' k : ℤ, Complex.exp (2*Real.pi*Complex.I*k*a)*fourier f (k-b) := by
  let g : ℝ → ℂ := fun y => Complex.exp (2*Real.pi*Complex.I*b*y) * f y
  have hgc : Continuous g := by
    have := f.continuous
    fun_prop
  have hnorm (y : ℝ) : ‖g y‖ = ‖f y‖ := by
    simp only [g, norm_mul]
    rw [show (2*Real.pi*Complex.I*b*y : ℂ) = ((2*Real.pi*b*y : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hgO : g =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    have h := f.isBigO_cocompact_rpow (-2)
    simp only [Real.norm_eq_abs] at h
    exact (Asymptotics.isBigO_of_le _ fun y => (hnorm y).le).trans h
  have hFg : 𝓕 g = fun t => 𝓕 (f : ℝ → ℂ) (t - b) := by
    funext t
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    funext v
    simp only [g, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hFgO : 𝓕 g =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    rw [hFg]
    have h := (SchwartzMap.compSubConstCLM ℂ b (𝓕 f)).isBigO_cocompact_rpow (-2)
    simp only [Real.norm_eq_abs] at h
    have heq : (fun t => 𝓕 (f : ℝ → ℂ) (t - b)) =
        ⇑(SchwartzMap.compSubConstCLM ℂ b (𝓕 f)) := by
      funext t
      rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.fourier_coe]
    rw [heq]
    exact h
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay hgc one_lt_two hgO hFgO a
  have hL : (∑' n : ℤ, g (a + n)) = Complex.exp (2*Real.pi*Complex.I*b*a) *
      ∑' n : ℤ, Complex.exp (2*Real.pi*Complex.I*b*n)*f (n+a) := by
    rw [← tsum_mul_left]
    congr 1
    funext n
    simp only [g, add_comm (a : ℝ) n, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hR : (∑' n : ℤ, 𝓕 g n * _root_.fourier n (a : UnitAddCircle)) =
      ∑' k : ℤ, Complex.exp (2*Real.pi*Complex.I*k*a)*fourier f (k-b) := by
    congr 1
    funext k
    rw [hFg, fourier_coe_apply, fourier_eq_fourierIntegral, mul_comm]
    congr 2
    push_cast
    ring
  rw [hL, hR] at hP
  rw [← hP, ← mul_assoc, ← Complex.exp_add]
  simp

/-- The coefficients of the polynomials in the iterated derivatives of `exp(-by² + cy + d)`. -/
private def gaussPoly (b c : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | n+1 => Polynomial.derivative (gaussPoly b c n) +
      gaussPoly b c n * (Polynomial.C (-2*b) * Polynomial.X + Polynomial.C c)

/-- The exponential of a complex quadratic polynomial of a real variable. -/
private def quad (b c d : ℂ) (y : ℝ) : ℂ := Complex.exp (-b*(y : ℂ)^2+c*y+d)

private theorem quad_hasDerivAt (b c d : ℂ) (y : ℝ) :
    HasDerivAt (quad b c d) ((-2*b*y+c) * quad b c d y) y := by
  have h0 : HasDerivAt (fun z : ℂ => -b*z^2+c*z+d) (-2*b*y+c) (y:ℂ) := by
    have := (((hasDerivAt_id' (y:ℂ)).pow 2).const_mul (-b)).add
      ((hasDerivAt_id' (y:ℂ)).const_mul c) |>.add_const d
    refine this.congr_deriv ?_
    norm_num; ring
  exact h0.cexp.comp_ofReal.congr_deriv (mul_comm _ _)

private theorem iteratedDeriv_quad (b c d : ℂ) (n : ℕ) :
    iteratedDeriv n (quad b c d) =
      fun y : ℝ => (gaussPoly b c n).eval (y : ℂ) * quad b c d y := by
  induction n with
  | zero => funext y; simp [gaussPoly]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have hP := ((gaussPoly b c n).hasDerivAt (y : ℂ)).comp_ofReal
    have := (hP.mul (quad_hasDerivAt b c d y)).deriv
    change deriv ((fun y : ℝ => Polynomial.eval (↑y) (gaussPoly b c n)) * quad b c d) y = _
    rw [this]
    simp only [gaussPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring

private theorem norm_quad (b c d : ℂ) (y : ℝ) :
    ‖quad b c d y‖ = Real.exp (-b.re*y^2+c.re*y+d.re) := by
  rw [quad, Complex.norm_exp]
  congr 1
  simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]

private theorem poly_norm_le (P : Polynomial ℂ) (y : ℝ) :
    ‖P.eval (y : ℂ)‖ ≤ (∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i‖) *
      (1+|y|)^P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc |y| ^ i ≤ (1+|y|)^i := pow_le_pow_left₀ (abs_nonneg y) (by linarith) i
    _ ≤ (1+|y|)^P.natDegree := pow_le_pow_right₀ (by linarith [abs_nonneg y]) hi'

private theorem weight_le (β γ δ : ℝ) (hβ : 0 < β) (M : ℕ) (y : ℝ) :
    (1+|y|)^M * Real.exp (-β*y^2+γ*y+δ) ≤
      M.factorial * Real.exp (1 + (1+|γ|)^2/(4*β) + δ) := by
  have h1 : (1+|y|)^M ≤ M.factorial * Real.exp (1+|y|) := by
    have := Real.pow_div_factorial_le_exp (1+|y|) (by positivity) M
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : Real.exp (1+|y|) * Real.exp (-β*y^2+γ*y+δ) ≤ Real.exp (1 + (1+|γ|)^2/(4*β) + δ) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hγ : γ * y ≤ |γ| * |y| := by
      rw [← abs_mul]; exact le_abs_self _
    have hsq : y^2 = |y|^2 := (sq_abs y).symm
    have key : (1+|γ|)*|y| - β*|y|^2 ≤ (1+|γ|)^2/(4*β) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((1+|γ|) - 2*β*|y|)]
    generalize (1+|γ|)^2/(4*β) = K at key ⊢
    rw [hsq]
    nlinarith
  calc (1+|y|)^M * Real.exp (-β*y^2+γ*y+δ)
      ≤ (M.factorial * Real.exp (1+|y|)) * Real.exp (-β*y^2+γ*y+δ) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = M.factorial * (Real.exp (1+|y|) * Real.exp (-β*y^2+γ*y+δ)) := by ring
    _ ≤ M.factorial * Real.exp (1 + (1+|γ|)^2/(4*β) + δ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem quad_bound (b c d : ℂ) (hb : 0 < b.re) (P : Polynomial ℂ) (M : ℕ) :
    ∃ C : ℝ, ∀ y : ℝ, (1+|y|)^M * ‖P.eval (y : ℂ)‖ * ‖quad b c d y‖ ≤ C := by
  set A := ∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨A * ((M + P.natDegree).factorial *
    Real.exp (1 + (1+|c.re|)^2/(4*b.re) + d.re)), fun y => ?_⟩
  have hw := weight_le b.re c.re d.re hb (M + P.natDegree) y
  have hp := poly_norm_le P y
  rw [norm_quad]
  calc (1+|y|)^M * ‖P.eval (y : ℂ)‖ * Real.exp (-b.re*y^2+c.re*y+d.re)
      ≤ (1+|y|)^M * (A * (1+|y|)^P.natDegree) * Real.exp (-b.re*y^2+c.re*y+d.re) := by
        gcongr
    _ = A * ((1+|y|)^(M + P.natDegree) * Real.exp (-b.re*y^2+c.re*y+d.re)) := by
        rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw hA

/-- The exponential of a complex quadratic polynomial with decaying leading term as a Schwartz
function. -/
private def quadSchwartz (b c d : ℂ) (hb : 0 < b.re) : SchwartzMap ℝ ℂ where
  toFun := quad b c d
  smooth' := by
    have h : ContDiff ℝ ⊤ (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.contDiff
    have hq : ContDiff ℝ ⊤ (fun y : ℝ => -b*(y : ℂ)^2+c*y+d) :=
      (((contDiff_const (c := -b)).mul (h.pow 2)).add ((contDiff_const (c := c)).mul h)).add
        contDiff_const
    exact (Complex.contDiff_exp.comp hq).of_le le_top
  decay' := by
    intro k n
    obtain ⟨C, hC⟩ := quad_bound b c d hb (gaussPoly b c n) k
    refine ⟨C, fun y => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_quad, Real.norm_eq_abs]
    refine le_trans ?_ (hC y)
    have hy : |y|^k ≤ (1+|y|)^k := pow_le_pow_left₀ (abs_nonneg y) (by linarith [abs_nonneg y]) k
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy (norm_nonneg _)) (norm_nonneg _)

/-- The complex Gaussian is a complex quadratic exponential. -/
private theorem gaussian_eq_quad (x T : ℂ) (hT : T ≠ 0) :
    gaussian x T = quad (Real.pi*Complex.I/T) (2*Real.pi*Complex.I*x/T)
      (-Real.pi*Complex.I*x^2/T) := by
  funext y
  rw [gaussian, quad]
  congr 1
  field_simp
  ring

private theorem gaussian_re_pos (T : ℂ) (hT : 0 < T.im) : 0 < (Real.pi*Complex.I/T).re := by
  have hT0 : T ≠ 0 := by intro h; rw [h] at hT; simp at hT
  rw [Complex.div_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_zero, Complex.mul_im, zero_mul, add_zero, zero_div, zero_add]
  have : 0 < Complex.normSq T := Complex.normSq_pos.mpr hT0
  positivity

/-- The Fourier transform of the complex Gaussian. -/
theorem gaussian_fourier (x T : ℂ) (hT : 0 < T.im) (ξ : ℝ) :
    fourier (gaussian x T) ξ = (-Complex.I*T) ^ (1/2 : ℂ)*
      Complex.exp (Real.pi*Complex.I*T*(ξ : ℂ)^2-2*Real.pi*Complex.I*ξ*x) := by
  have hT0 : T ≠ 0 := by intro h; rw [h] at hT; simp at hT
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set B : ℂ := -(Real.pi*Complex.I/T)
  have hB : B.re < 0 := by simp only [B, Complex.neg_re]; linarith [gaussian_re_pos T hT]
  have hI : fourier (gaussian x T) ξ = ∫ y : ℝ, Complex.exp (B*(y : ℂ)^2 +
      (2*Real.pi*Complex.I*x/T - 2*Real.pi*Complex.I*ξ)*y + (-Real.pi*Complex.I*x^2/T)) := by
    rw [fourier]
    congr 1
    funext y
    rw [gaussian, ← Complex.exp_add]
    congr 1
    simp only [B]
    field_simp
    ring
  rw [hI, integral_cexp_quadratic hB]
  have hB0 : B ≠ 0 := by
    intro h; rw [h] at hB; simp at hB
  congr 1
  · congr 1
    simp only [B]
    field_simp
    rw [Complex.I_sq]; ring
  · congr 1
    simp only [B]
    field_simp
    ring

/-- The complex Gaussian is a Schwartz function. -/
theorem gaussian_schwartz (x T : ℂ) (hT : 0 < T.im) :
    ∃ f : SchwartzMap ℝ ℂ, ∀ y, f y = gaussian x T y := by
  have hT0 : T ≠ 0 := by intro h; rw [h] at hT; simp at hT
  refine ⟨quadSchwartz (Real.pi*Complex.I/T) (2*Real.pi*Complex.I*x/T)
    (-Real.pi*Complex.I*x^2/T) (gaussian_re_pos T hT), fun y => ?_⟩
  rw [gaussian_eq_quad x T hT0]
  rfl

/-- The integer translates of every derivative of the complex Gaussian are summable. -/
theorem gaussian_derivatives_summable (x T : ℂ) (hT : 0 < T.im) (a : ℝ) (j : ℕ) :
    Summable (fun n : ℤ => iteratedDeriv j (gaussian x T) (n+a)) := by
  have hT0 : T ≠ 0 := by intro h; rw [h] at hT; simp at hT
  rw [gaussian_eq_quad x T hT0, iteratedDeriv_quad]
  obtain ⟨C, hC⟩ := quad_bound _ _ _ (gaussian_re_pos T hT)
    (gaussPoly (Real.pi*Complex.I/T) (2*Real.pi*Complex.I*x/T) j) 2
  have hsum : Summable (fun n : ℤ => C * (1+|a|)^2 * (1/(1+|(n:ℝ)|)^2)) := by
    apply Summable.mul_left
    have hnat : Summable (fun n : ℕ => 1/(1+|(n:ℝ)|)^2) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      have heq : (fun n : ℕ => 1/(1+|(n:ℝ)|)^2) = fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)^2 := by
        funext n
        push_cast
        rw [abs_of_nonneg (Nat.cast_nonneg n), add_comm]
      rw [heq]
      exact h
    apply Summable.of_nat_of_neg
    · simpa using hnat
    · simpa using hnat
  refine Summable.of_norm_bounded hsum fun n => ?_
  have hb := hC (n + a)
  have hpos : 0 < (1+|(n:ℝ)+a|)^2 := by positivity
  have hle : (1+|(n:ℝ)|) ≤ (1+|a|) * (1+|(n:ℝ)+a|) := by
    have : |(n:ℝ)| ≤ |(n:ℝ)+a| + |a| := by
      calc |(n:ℝ)| = |((n:ℝ)+a) + (-a)| := by ring_nf
        _ ≤ |(n:ℝ)+a| + |-a| := abs_add_le _ _
        _ = |(n:ℝ)+a| + |a| := by rw [abs_neg]
    have h2 : 0 ≤ |a| * |(n:ℝ)+a| := mul_nonneg (abs_nonneg a) (abs_nonneg _)
    have h3 : (1+|a|) * (1+|(n:ℝ)+a|) = 1 + |(n:ℝ)+a| + |a| + |a| * |(n:ℝ)+a| := by ring
    rw [h3]
    linarith only [this, h2]
  rw [norm_mul]
  have hq : ‖(gaussPoly (Real.pi*Complex.I/T) (2*Real.pi*Complex.I*x/T) j).eval
      (((n:ℝ)+a : ℝ) : ℂ)‖ * ‖quad (Real.pi*Complex.I/T) (2*Real.pi*Complex.I*x/T)
        (-Real.pi*Complex.I*x^2/T) ((n:ℝ)+a)‖ ≤ C / (1+|(n:ℝ)+a|)^2 := by
    rw [le_div_iff₀ hpos, mul_comm, ← mul_assoc]; exact hb
  have hC0 : 0 ≤ C := le_trans (by positivity) hb
  have hkey : 1/(1+|(n:ℝ)+a|)^2 ≤ (1+|a|)^2 * (1/(1+|(n:ℝ)|)^2) := by
    rw [div_le_iff₀ hpos]
    rw [show (1+|a|)^2 * (1/(1+|(n:ℝ)|)^2) * (1+|(n:ℝ)+a|)^2 =
      ((1+|a|)*(1+|(n:ℝ)+a|))^2/(1+|(n:ℝ)|)^2 by ring]
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ (by positivity) hle 2
  calc _ ≤ C / (1+|(n:ℝ)+a|)^2 := hq
    _ = C * (1/(1+|(n:ℝ)+a|)^2) := by ring
    _ ≤ C * ((1+|a|)^2 * (1/(1+|(n:ℝ)|)^2)) := mul_le_mul_of_nonneg_left hkey hC0
    _ = C * (1+|a|)^2 * (1/(1+|(n:ℝ)|)^2) := by ring

/-- The principal square root of `-i · i = 1` is `1`. -/
theorem sqrt_branch : (-Complex.I*Complex.I) ^ (1/2 : ℂ) = 1 := by
  rw [neg_mul, Complex.I_mul_I, neg_neg, Complex.one_cpow]

end JacobiTheta

end
