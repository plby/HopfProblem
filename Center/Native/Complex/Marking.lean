/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.Geometry

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex

/-- The native cusp coordinate, scaled to unit translation length. -/
def cuspParameter (z : UpperHalfPlane) : ℂ := 2 * (Center.Native.cuspCoord z : ℂ)
/-- The exponential of the native cusp coordinate. -/
def cuspExponential (z : UpperHalfPlane) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * cuspParameter z)
theorem cuspParameter_formula (z : UpperHalfPlane) :
    cuspParameter z = -2 / ((z : ℂ) - (1 + Real.sqrt 2)) := by
  rw [cuspParameter,Center.Native.coe_cuspCoord]
  simp only [Center.Native.c₁,Complex.ofReal_add,Complex.ofReal_one]
  ring

theorem cuspParameter_positive (z : UpperHalfPlane) : 0 < (cuspParameter z).im :=
  (nativeTriangleCusp z).im_pos

theorem cuspParameter_holomorphic :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 cuspParameter := by
  change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z : UpperHalfPlane => (nativeTriangleCusp z : ℂ))
  exact UpperHalfPlane.contMDiff_coe.comp nativeTriangleCusp_biholomorphic.1

theorem cuspParameter_shift (z : UpperHalfPlane) :
    cuspParameter (Center.Native.a₀ • z) = cuspParameter z + 1 := nativeTriangleCusp_shift z

theorem cuspExponential_shift (z : UpperHalfPlane) :
    cuspExponential (Center.Native.a₀ • z) = cuspExponential z := by
  rw [cuspExponential,cuspParameter_shift,mul_add,mul_one,Complex.exp_add,
    Complex.exp_two_pi_mul_I,mul_one]
  rfl
end Center.Native.Complex

namespace Center.Native.Complex
open ComplexGeometry

/-- The Möbius formula of the first native generator. -/
def nativeFirstMobius (z : ℂ) : ℂ :=
  (1+Real.sqrt 2)*(z+3*(1+Real.sqrt 2))/((1+Real.sqrt 2)-z)
/-- The Möbius formula of the second native generator. -/
def nativeSecondMobius (z : ℂ) : ℂ := (z+1)/(1-z)
/-- The reflection in the imaginary axis. -/
def nativeReflectionS (z : ℂ) : ℂ := -conj z
/-- The reflection in the circle about `-(1+√2)` of radius `2(1+√2)`. -/
def nativeReflectionU (z : ℂ) : ℂ := -(1+Real.sqrt 2)+4*(1+Real.sqrt 2)^2/(conj z+(1+Real.sqrt 2))
/-- The reflection in the circle about `1` of radius `√2`. -/
def nativeReflectionV (z : ℂ) : ℂ := 1+2/(conj z-1)

/-- The native Möbius transformations in the real center-radius notation. -/
theorem nativeMobius_formulas (z : UpperHalfPlane) :
    nativeFirstMobius z = (Center.Native.c₁ : ℂ)*((z:ℂ)+3*Center.Native.c₁)/
      (Center.Native.c₁-(z:ℂ)) ∧ nativeSecondMobius z = ((z:ℂ)+1)/(1-(z:ℂ)) := by
  simp only [nativeFirstMobius,nativeSecondMobius,Center.Native.c₁,Complex.ofReal_add,Complex.ofReal_one,
    and_self]

theorem native_generator_formulas (z : UpperHalfPlane) :
    ((Center.Native.a₁ • z : UpperHalfPlane) : ℂ) = nativeFirstMobius z ∧
    ((Center.Native.a₂ • z : UpperHalfPlane) : ℂ) = nativeSecondMobius z ∧
    nativeFirstMobius z = nativeReflectionU (nativeReflectionS z) ∧
    nativeSecondMobius z = nativeReflectionS (nativeReflectionV z) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [Center.Native.a₁_smul,Center.Native.ell₁_smul_coe',(nativeMobius_formulas z).1]
  · rw [Center.Native.a₂_smul,Center.Native.ell₂_smul_coe,(nativeMobius_formulas z).2]
  · have hd := Center.Native.c₁_sub_coe_ne z
    simp only [Center.Native.c₁,Complex.ofReal_add,Complex.ofReal_one] at hd
    simp only [nativeFirstMobius,nativeReflectionU,nativeReflectionS,map_neg,Complex.conj_conj]
    have he : -(z:ℂ)+(1+Real.sqrt 2) = (1+Real.sqrt 2)-(z:ℂ) := by ring
    rw [he]
    field_simp
    ring
  · have hd := Center.Native.one_sub_coe_ne z
    simp only [nativeSecondMobius,nativeReflectionS,nativeReflectionV,map_add,map_div₀,map_sub,
      map_one,map_ofNat,Complex.conj_conj]
    have hn : (z:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hd).symm
    field_simp
    ring

/-- The literal side-reflection formulas agree with the reflected triangle. -/
theorem nativeTriangle_reflections (z : UpperHalfPlane) :
    (nativeTriangle.reflection 0 z : ℂ) = nativeReflectionU z ∧
    (nativeTriangle.reflection 1 z : ℂ) = nativeReflectionS z ∧
    (nativeTriangle.reflection 2 z : ℂ) = nativeReflectionV z := by
  have hd : conj (z:ℂ)+(Center.Native.c₁:ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im,Complex.conj_im,Complex.ofReal_im,Complex.zero_im,add_zero] at hi
    have hp : 0 < (z:ℂ).im := z.im_pos
    linarith
  have hn : conj (z:ℂ)-1 ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.conj_im,Complex.one_im,Complex.zero_im,sub_zero] at hi
    have hp : 0 < (z:ℂ).im := z.im_pos
    linarith
  change ((nativeSideReflection 0 z : UpperHalfPlane) : ℂ) = nativeReflectionU z ∧
    ((nativeSideReflection 1 z : UpperHalfPlane) : ℂ) = nativeReflectionS z ∧
      ((nativeSideReflection 2 z : UpperHalfPlane) : ℂ) = nativeReflectionV z
  rw [(nativeSideReflection_coe z).1,(nativeSideReflection_coe z).2.1,(nativeSideReflection_coe z).2.2]
  have hc : (1:ℂ)+Real.sqrt 2 = (Center.Native.c₁:ℂ) := by simp [Center.Native.c₁]
  simp only [nativeReflectionU,nativeReflectionS,nativeReflectionV,hc]
  refine ⟨?_,True.intro,?_⟩ <;> field_simp <;> ring

/-- The normalized cusp homeomorphism. -/
def nativeCuspHomeomorph : UpperHalfPlane ≃ₜ UpperHalfPlane := nativeTriangleCusp

theorem nativeCuspHomeomorph_apply (z : UpperHalfPlane) :
    (nativeCuspHomeomorph z : ℂ) = cuspParameter z ∧ nativeTriangle.cusp z = nativeCuspHomeomorph z := ⟨rfl,rfl⟩

theorem nativeCuspHomeomorph_biholomorphic : Bihol baseAtlas.charts baseAtlas.charts nativeCuspHomeomorph :=
  nativeTriangleCusp_biholomorphic

/-- Integer cusp loops give integer translations in the normalized coordinate. -/
theorem cuspParameter_zpow (n : ℤ) (z : UpperHalfPlane) :
    cuspParameter (Center.Native.a₀^n • z) = cuspParameter z+n := by
  rw [cuspParameter,Center.Native.Γ_smul_def,(Center.Native.actsAs_a₀_zpow n).transl_coe,cuspParameter]
  push_cast
  ring

theorem nativeCusp_primitive : ∀ g : Center.Native.Γ, ∀ t : ℝ,
    (∀ z, cuspParameter (g • z) = cuspParameter z+t) ↔
      ∃ n : ℤ, g = Center.Native.a₀^n ∧ t = n := by
  intro g t
  constructor
  · intro h
    let w : UpperHalfPlane := ⟨3*Complex.I,by norm_num⟩
    let z := nativeTriangleCusp.symm w
    have him : (cuspParameter z).im = 3 := by
      change (nativeTriangleCusp (nativeTriangleCusp.symm w) : ℂ).im = 3
      rw [nativeTriangleCusp.apply_symm_apply]
      norm_num [w]
    have hgim : (cuspParameter (g • z)).im = 3 := by rw [h]; simpa using him
    have hg := nativeTriangleCusp_precisely_invariant g ⟨z,by change 2 < (cuspParameter z).im; rw [him]; norm_num,
      by change 2 < (cuspParameter (g • z)).im; rw [hgim]; norm_num⟩
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hg
    change Center.Native.a₀^n = g at hn
    refine ⟨n,hn.symm,?_⟩
    have he := h UpperHalfPlane.I
    rw [← hn,cuspParameter_zpow] at he
    have ht := congrArg Complex.re (add_left_cancel he)
    simpa using ht.symm
  · rintro ⟨n,rfl,rfl⟩ z
    exact cuspParameter_zpow n z

theorem nativeTriangle_cusp_strip : ∃ Y : ℝ, ∀ z : UpperHalfPlane, Y < (cuspParameter z).im →
    (z ∈ nativeTriangle.chamber ↔ 1/(2*(1+Real.sqrt 2)) < (cuspParameter z).re ∧
      (cuspParameter z).re < 1/Real.sqrt 2) := by
  refine ⟨2,fun z hz => ?_⟩
  have h := nativeTriangleCusp_strip z hz
  have hL : 2*Center.Native.stripLeft = 1/(2*(1+Real.sqrt 2)) := by
    have hn : 1+Real.sqrt 2 ≠ 0 := by positivity
    unfold Center.Native.stripLeft Center.Native.c₁
    field_simp
    ring
  have hR : 2*Center.Native.stripLeft+1/2 = 1/Real.sqrt 2 := by
    have hw := nativeTriangle_strip_width
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hn : Real.sqrt 2 ≠ 0 := by positivity
    have he : 2*Center.Native.stripRight = 1/Real.sqrt 2 := by
      unfold Center.Native.stripRight
      field_simp
      nlinarith
    linarith
  rw [hR,hL] at h
  exact h
/-- The exponential of the primitive order-three angle. -/
theorem nativeFirst_character : Complex.exp (2*Real.pi*Complex.I/3) =
    (-1+(Real.sqrt 3:ℂ)*Complex.I)/2 := by
  have he : (2:ℂ)*Real.pi*Complex.I/3 = ((2*Real.pi/3:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_mul_I]
  have ht : 2*Real.pi/3 = Real.pi-Real.pi/3 := by ring
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin,ht,Real.cos_pi_sub,Real.sin_pi_sub,
    Real.cos_pi_div_three,Real.sin_pi_div_three]
  push_cast
  ring

/-- The derivative of the first native Möbius transformation at its elliptic point. -/
theorem nativeFirstMobius_deriv : deriv nativeFirstMobius nativeFirstPoint =
    Complex.exp (2*Real.pi*Complex.I/3) := by
  let c : ℂ := 1+Real.sqrt 2
  have hc : c = (Center.Native.c₁:ℂ) := by simp [c,Center.Native.c₁]
  have hn : c-(nativeFirstPoint:ℂ) ≠ 0 := hc ▸ Center.Native.c₁_sub_coe_ne nativeFirstPoint
  have hnum := ((hasDerivAt_id (nativeFirstPoint:ℂ)).add_const (3*c)).const_mul c
  have hden := (hasDerivAt_const (nativeFirstPoint:ℂ) c).sub (hasDerivAt_id (nativeFirstPoint:ℂ))
  have hd := (hnum.div hden hn).deriv
  change deriv nativeFirstMobius nativeFirstPoint = _ at hd
  rw [hd,nativeFirst_character]
  simp only [mul_one,Pi.sub_apply,id_eq,zero_sub]
  have hs : (Real.sqrt 3:ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hp : (nativeFirstPoint:ℂ) = (Real.sqrt 3:ℂ)*c*Complex.I := rfl
  rw [div_eq_iff (pow_ne_zero 2 hn)]
  rw [hp]
  ring_nf
  have hs3 : (Real.sqrt 3:ℂ)^3 = 3*(Real.sqrt 3:ℂ) := by rw [pow_succ,hs]
  simp only [Complex.I_sq,Complex.I_pow_three,hs,hs3]
  ring

/-- The derivative of the second native Möbius transformation at its elliptic point. -/
theorem nativeSecondMobius_deriv : deriv nativeSecondMobius nativeSecondPoint = Complex.I := by
  have hn := Center.Native.one_sub_coe_ne nativeSecondPoint
  have hnum := (hasDerivAt_id (nativeSecondPoint:ℂ)).add_const (1:ℂ)
  have hden := (hasDerivAt_const (nativeSecondPoint:ℂ) (1:ℂ)).sub (hasDerivAt_id (nativeSecondPoint:ℂ))
  have hd := (hnum.div hden hn).deriv
  change deriv nativeSecondMobius nativeSecondPoint = _ at hd
  rw [hd]
  change (1*(1-Complex.I)-(Complex.I+1)*(0-1))/(1-Complex.I)^2 = Complex.I
  change 1-Complex.I ≠ 0 at hn
  rw [div_eq_iff (pow_ne_zero 2 hn)]
  linear_combination (2-Complex.I)*Complex.I_sq

theorem native_fixed_point_characters :
    Center.Native.a₁ • nativeFirstPoint = nativeFirstPoint ∧
    Center.Native.a₂ • nativeSecondPoint = nativeSecondPoint ∧
    deriv nativeFirstMobius nativeFirstPoint = Complex.exp (2*Real.pi*Complex.I/3) ∧
    deriv nativeSecondMobius nativeSecondPoint = Complex.I :=
  ⟨nativeVertices_fixed.1,nativeVertices_fixed.2,nativeFirstMobius_deriv,nativeSecondMobius_deriv⟩

end Center.Native.Complex
end
