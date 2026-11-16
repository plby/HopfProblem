/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The radial exponential is not holomorphic

The map `t ↦ e^{-a/|t|} t/|t|` of an annulus changes the modulus by a function which is not linear,
so it is not holomorphic: `t ↦ e^{-a/|t|}/|t|` would be a real-valued holomorphic function, whose
derivative vanishes in the imaginary direction by symmetry and does not vanish in the real direction
at a radius different from `a`.
-/

public noncomputable section
open Set Function Topology

namespace ComplexGeometry.CuspFilling

/-- The real profile `x ↦ e^{-a/x}/x` has a nonzero derivative away from `x = a`. -/
private theorem profile_hasDerivAt (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => Real.exp (-a/x)/x) (Real.exp (-a/x)*(a-x)/x^3) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have h1 : HasDerivAt (fun x : ℝ => -a/x) (a/x^2) x := by
    have h0 := (hasDerivAt_inv hx0).const_mul (-a)
    have hf : (fun x : ℝ => -a/x)=fun y => -a*y⁻¹ := funext fun y => div_eq_mul_inv _ _
    rw [hf]
    exact h0.congr_deriv (by ring)
  have h2 := (h1.exp).div (hasDerivAt_id x) hx0
  exact h2.congr_deriv (by simp only [id]; field_simp)

theorem radial_exponential_not_holomorphic (a r s : ℝ) (ha : 0 < a)
    (hr : 0 < r) (hrs : r < s) :
    ¬ DifferentiableOn ℂ (fun t : ℂ => (Real.exp (-a/‖t‖)/‖t‖ : ℝ)*t)
      {t : ℂ | r < ‖t‖ ∧ ‖t‖ < s} := by
  intro hd
  -- a radius in the annulus different from `a`
  obtain ⟨ρ,hρr,hρs,hρa⟩ : ∃ ρ : ℝ, r < ρ ∧ ρ < s ∧ ρ ≠ a := by
    by_cases h : (2*r+s)/3=a
    · exact ⟨(r+2*s)/3,by linarith,by linarith,by intro h'; linarith⟩
    · exact ⟨(2*r+s)/3,by linarith,by linarith,h⟩
  have hρ0 : 0 < ρ := hr.trans hρr
  let A : Set ℂ := {t | r < ‖t‖ ∧ ‖t‖ < s}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hρA : (ρ:ℂ) ∈ A := by
    simp only [A,mem_ofPred_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ0]
    exact ⟨hρr,hρs⟩
  -- the real-valued quotient is holomorphic at `ρ`
  let F : ℂ → ℂ := fun t => ((Real.exp (-a/‖t‖)/‖t‖ : ℝ) : ℂ)
  have hFd : DifferentiableAt ℂ F ρ := by
    have h1 : DifferentiableAt ℂ (fun t : ℂ => (Real.exp (-a/‖t‖)/‖t‖ : ℝ)*t) ρ :=
      (hd _ hρA).differentiableAt (hA.mem_nhds hρA)
    have h2 : DifferentiableAt ℂ (fun t : ℂ => ((Real.exp (-a/‖t‖)/‖t‖ : ℝ)*t)/t) ρ :=
      h1.div differentiableAt_id (by exact_mod_cast hρ0.ne')
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds (show (ρ:ℂ) ≠ 0 by exact_mod_cast hρ0.ne')] with t ht
    simp only [F]
    rw [mul_div_assoc,div_self ht,mul_one]
  set d := deriv F ρ
  have hF : HasDerivAt F d ρ := hFd.hasDerivAt
  -- the imaginary direction: an even function of `y`
  have himag : d*Complex.I=0 := by
    have h1 : HasDerivAt (fun y : ℝ => F (ρ+Complex.I*y)) (d*Complex.I) 0 := by
      have hl : HasDerivAt (fun y : ℂ => (ρ:ℂ)+Complex.I*y) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0:ℂ)).const_mul Complex.I).const_add (ρ:ℂ)
      have hF' : HasDerivAt F d ((ρ:ℂ)+Complex.I*0) := by simpa using hF
      have := hF'.comp (0:ℂ) hl
      exact this.comp_ofReal
    have heven : (fun y : ℝ => F (ρ+Complex.I*y))=fun y : ℝ => F (ρ+Complex.I*(-y:ℝ)) := by
      funext y
      have : ‖(ρ:ℂ)+Complex.I*y‖=‖(ρ:ℂ)+Complex.I*((-y:ℝ):ℂ)‖ := by
        rw [← Complex.norm_conj ((ρ:ℂ)+Complex.I*((-y:ℝ):ℂ))]
        congr 1
        simp [map_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
      simp only [F,this]
    have h2 : HasDerivAt (fun y : ℝ => F (ρ+Complex.I*(-y:ℝ))) (-(d*Complex.I)) 0 := by
      have h1' : HasDerivAt (fun y : ℝ => F (ρ+Complex.I*y)) (d*Complex.I) (-0) := by simpa using h1
      have := h1'.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ))
      simpa [Function.comp_def] using this
    rw [← heven] at h2
    have := h1.unique h2
    linear_combination (this)/2
  have hd0 : d=0 := by
    rcases mul_eq_zero.1 himag with h | h
    · exact h
    · exact absurd h Complex.I_ne_zero
  -- the real direction: the profile has a nonzero derivative
  have hreal : HasDerivAt (fun x : ℝ => F x) d ρ := hF.comp_ofReal
  have hprof : HasDerivAt (fun x : ℝ => F x)
      (((Real.exp (-a/ρ)*(a-ρ)/ρ^3 : ℝ)) : ℂ) ρ := by
    have h1 := (profile_hasDerivAt a ρ hρ0).ofReal_comp
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hρ0] with x hx
    simp only [F,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  have := hreal.unique hprof
  rw [hd0] at this
  have h3 : Real.exp (-a/ρ)*(a-ρ)/ρ^3=0 := by exact_mod_cast this.symm
  have h4 : a-ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρa)
  have h5 : Real.exp (-a/ρ)*(a-ρ)/ρ^3 ≠ 0 :=
    div_ne_zero (mul_ne_zero (Real.exp_pos _).ne' h4) (pow_ne_zero _ hρ0.ne')
  exact h5 h3

end ComplexGeometry.CuspFilling
end
