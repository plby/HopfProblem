/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.Fan
import Lib.Geometry.Complex.Surface.RealValued
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

def nativeRadialBaseChange (R : ℝ) (t : ℂ) : ℂ :=
  (Real.exp (-4*Real.pi*R/‖t‖)/‖t‖ : ℝ)*t

theorem nativeRadialBaseChange_not_holomorphic (R ρ : ℝ) (hR : 0 < R) (hρ : 0 < ρ) :
    ¬ DifferentiableOn ℂ (nativeRadialBaseChange R) {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ < ρ} := by
  intro hf
  let r := ρ/2
  have hr : 0 < r := half_pos hρ
  let U := Metric.ball (r:ℂ) r
  have hU : U ⊆ {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ < ρ} := by
    intro t ht
    have ht' : ‖t-(r:ℂ)‖ < r := by simpa [U,Metric.mem_ball,dist_eq_norm] using ht
    have hnorm : ‖(r:ℂ)‖=r := by simp [abs_of_pos hr]
    refine ⟨norm_pos_iff.mpr (fun he => ?_),?_⟩
    · rw [he,zero_sub,norm_neg,hnorm] at ht'
      exact (lt_irrefl r ht')
    · have h := norm_le_norm_sub_add t (r:ℂ)
      rw [hnorm] at h
      dsimp [r] at ht' h
      linarith
  let F : ℂ → ℂ := fun t => nativeRadialBaseChange R t/t
  have heF (t : ℂ) (ht : t ∈ U) : F t=(Real.exp (-4*Real.pi*R/‖t‖)/‖t‖ : ℝ) := by
    dsimp [F,nativeRadialBaseChange]
    exact mul_div_cancel_right₀ _ ((norm_pos_iff.mp (hU ht).1))
  have hF : AnalyticOnNhd ℂ F U :=
    ((hf.mono hU).div differentiableOn_id (fun t ht => norm_pos_iff.mp (hU ht).1)).analyticOnNhd Metric.isOpen_ball
  obtain ⟨C,hC⟩ := hF.eq_const_of_im_eq_const (c₀ := 0)
    (fun t ht => by rw [heF t ht]; exact Complex.ofReal_im _) Metric.isOpen_ball
    ((convex_ball (r:ℂ) r).isConnected ⟨r,Metric.mem_ball_self hr⟩)
  have hmem (t : ℝ) (ht : 0 < t) (htr : t ≤ r) : (t:ℂ) ∈ U := by
    change dist (t:ℂ) (r:ℂ)<r
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr htr)]
    linarith
  have hval (t : ℝ) (ht : 0 < t) (htr : t ≤ r) :
      (Real.exp (-4*Real.pi*R/t)/t : ℂ)=C := by
    have h := hC (t:ℂ) (hmem t ht htr)
    rw [heF _ (hmem t ht htr)] at h
    simpa [abs_of_pos ht] using h
  have h₂ : Real.exp (-4*Real.pi*R/r)/r=Real.exp (-4*Real.pi*R/(r/2))/(r/2) := by
    exact_mod_cast (hval r hr le_rfl).trans (hval (r/2) (half_pos hr) (half_le_self hr.le)).symm
  have h₄ : Real.exp (-4*Real.pi*R/r)/r=Real.exp (-4*Real.pi*R/(r/4))/(r/4) := by
    exact_mod_cast (hval r hr le_rfl).trans (hval (r/4) (by positivity) (by linarith)).symm
  let E := Real.exp (-4*Real.pi*R/r)
  have hE : 0 < E := Real.exp_pos _
  have he₂ : Real.exp (-4*Real.pi*R/(r/2))=E^2 := by
    rw [show -4*Real.pi*R/(r/2)=(-4*Real.pi*R/r)+(-4*Real.pi*R/r) by ring,Real.exp_add]
    simp only [E,pow_two]
  have he₄ : Real.exp (-4*Real.pi*R/(r/4))=E^4 := by
    rw [show -4*Real.pi*R/(r/4)=(-4*Real.pi*R/(r/2))+(-4*Real.pi*R/(r/2)) by ring,Real.exp_add,he₂]
    ring
  rw [he₂] at h₂
  rw [he₄] at h₄
  change E/r=E^2/(r/2) at h₂
  change E/r=E^4/(r/4) at h₄
  field_simp [ne_of_gt hr] at h₂ h₄
  have he : E*(2*E-1)=0 := by nlinarith [h₂]
  have hhalf : E=1/2 := by
    have he' := (mul_eq_zero.mp he).resolve_left (ne_of_gt hE)
    linarith
  norm_num [hhalf] at h₄

theorem nativeNilpotent_indefinite (x : Fin 4 → ℂ) :
    nativeForm x (nativeNilpotentOperator x)=x 1^2-6*x 0^2 := by
  simp [nativeForm,nativeNilpotentOperator_apply,nativeNilpotent,Center.Native.M₀,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.one_apply,Matrix.sub_apply]
  ring

theorem nativeSymmetricPeriod_cusp (c : ℂ) : ∃ Y K : ℝ, 0 ≤ K ∧
    ∀ z, Y < (cuspParameter z).im →
      ∀ i j : Fin 2,
        |((nativeSymmetricPeriod (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)).map Complex.im -
          Matrix.diagonal ![-(cuspParameter z).im,(cuspParameter z).im/6]) i j| ≤ K := by
  obtain ⟨r₁,K,hr,hrD,hK,hbound,_⟩ := native_quantitative_radius c
  refine ⟨-Real.log r₁/(2*Real.pi),K,hK,?_⟩
  intro z hz
  have hq : ‖cuspExponential z‖ < r₁ := by
    have he : ‖cuspExponential z‖=Real.exp (-2*Real.pi*(cuspParameter z).im) := by
      rw [cuspExponential,Complex.norm_exp]
      congr 1
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.re_ofNat,Complex.im_ofNat,Complex.I_re,Complex.I_im]
      ring
    rw [he,← Real.exp_log hr,Real.exp_lt_exp]
    have hh := (div_lt_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).mp hz
    nlinarith
  obtain ⟨ht,hm,hv⟩ := (nativeCuspData c).expansion z (hq.trans hrD)
  have hH := hbound (cuspExponential z) hq.le 0 1
  have hM := hbound (cuspExponential z) hq.le 1 1
  have hB := hbound (cuspExponential z) hq.le 1 0
  simp only [nativeCuspCorrection,Matrix.of_apply] at hH hM hB
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeSymmetricPeriod,ht,hm,hv]
  · simpa using hH
  · exact hM
  · exact hM
  · have hsmall : |((nativeCuspData c).b (cuspExponential z)-(nativeCuspData c).h (cuspExponential z)).im|/6 ≤ K := by
      change |((nativeCuspData c).b (cuspExponential z)-(nativeCuspData c).h (cuspExponential z)).im| ≤ K at hB
      linarith
    calc
      _ = |((nativeCuspData c).b (cuspExponential z)-(nativeCuspData c).h (cuspExponential z)).im/6| := by
        congr 1
        simp only [Complex.sub_im]
        ring
      _ = |((nativeCuspData c).b (cuspExponential z)-(nativeCuspData c).h (cuspExponential z)).im|/6 := by
        rw [abs_div]
        norm_num
      _ ≤ K := hsmall

end Center.Native.Complex
end
