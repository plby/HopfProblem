/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.Uniformization.ModularTriangle
import Unused.Lib.Analysis.Complex.StripCompactification

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry

/-- A real shear straightening the circular side of the modular triangle. -/
private def modularStripMap : ℂ ≃ₜ ℂ where
  toFun z := ((-2*z.re:ℝ):ℂ) + ((z.im-Real.sqrt (1-z.re^2):ℝ):ℂ)*Complex.I
  invFun w := ((-w.re/2:ℝ):ℂ) + ((w.im+Real.sqrt (1-(-w.re/2)^2):ℝ):ℂ)*Complex.I
  left_inv z := by
    apply Complex.ext <;> simp <;> ring
  right_inv w := by
    apply Complex.ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem modularStripMap_re (z : ℂ) : (modularStripMap z).re = -2*z.re := by simp [modularStripMap]
private theorem modularStripMap_im (z : ℂ) : (modularStripMap z).im = z.im-Real.sqrt (1-z.re^2) := by simp [modularStripMap]

/-- The open modular half-domain in the upper half-plane. -/
private def modularTriangleChamber : TopologicalSpace.Opens UpperHalfPlane :=
  ⟨{z | -(1/2:ℝ) < (z:ℂ).re ∧ (z:ℂ).re < 0 ∧ 1 < ‖(z:ℂ)‖},
    (isOpen_lt continuous_const (Complex.continuous_re.comp UpperHalfPlane.continuous_coe)).inter
      ((isOpen_lt (Complex.continuous_re.comp UpperHalfPlane.continuous_coe) continuous_const).inter
        (isOpen_lt continuous_const UpperHalfPlane.continuous_coe.norm))⟩

/-- The closed modular half-domain. -/
private def modularClosedHalf : Set UpperHalfPlane :=
  {z | -(1/2:ℝ) ≤ (z:ℂ).re ∧ (z:ℂ).re ≤ 0 ∧ 1 ≤ ‖(z:ℂ)‖}

private theorem modular_norm_sqrt (z : UpperHalfPlane) (h₀ : -(1/2:ℝ) ≤ (z:ℂ).re)
    (h₁ : (z:ℂ).re ≤ 0) :
    (1 ≤ ‖(z:ℂ)‖ ↔ Real.sqrt (1-(z:ℂ).re^2) ≤ (z:ℂ).im) ∧
    (1 < ‖(z:ℂ)‖ ↔ Real.sqrt (1-(z:ℂ).re^2) < (z:ℂ).im) := by
  have hs : 0 ≤ 1-(z:ℂ).re^2 := by nlinarith
  have hsq := Real.sq_sqrt hs
  have hn := norm_nonneg (z:ℂ)
  have hi : 0 < (z:ℂ).im := z.im_pos
  have he := Complex.sq_norm (z:ℂ)
  rw [Complex.normSq_apply] at he
  have hp := Real.sqrt_nonneg (1-(z:ℂ).re^2)
  constructor <;> constructor <;> intro h <;> nlinarith

private theorem modularTriangleChamber_strip (z : UpperHalfPlane) :
    z ∈ modularTriangleChamber ↔
      0 < (modularStripMap (z:ℂ)).re ∧ (modularStripMap (z:ℂ)).re < 1 ∧
        0 < (modularStripMap (z:ℂ)).im := by
  rw [modularStripMap_re,modularStripMap_im]
  change (_ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨h₀,h₁,h₂⟩
    exact ⟨by linarith,by linarith,sub_pos.mpr ((modular_norm_sqrt z h₀.le h₁.le).2.mp h₂)⟩
  · rintro ⟨h₀,h₁,h₂⟩
    have h₀' : -(1/2:ℝ) < (z:ℂ).re := by linarith
    have h₁' : (z:ℂ).re < 0 := by linarith
    exact ⟨h₀',h₁',(modular_norm_sqrt z h₀'.le h₁'.le).2.mpr (sub_pos.mp h₂)⟩

private theorem modularClosedHalf_strip (z : UpperHalfPlane) :
    z ∈ modularClosedHalf ↔
      0 ≤ (modularStripMap (z:ℂ)).re ∧ (modularStripMap (z:ℂ)).re ≤ 1 ∧
        0 ≤ (modularStripMap (z:ℂ)).im := by
  rw [modularStripMap_re,modularStripMap_im]
  change (_ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨h₀,h₁,h₂⟩
    exact ⟨by linarith,by linarith,sub_nonneg.mpr ((modular_norm_sqrt z h₀ h₁).1.mp h₂)⟩
  · rintro ⟨h₀,h₁,h₂⟩
    have h₀' : -(1/2:ℝ) ≤ (z:ℂ).re := by linarith
    have h₁' : (z:ℂ).re ≤ 0 := by linarith
    exact ⟨h₀',h₁',(modular_norm_sqrt z h₀' h₁').1.mpr (sub_nonneg.mp h₂)⟩

/-- The closure of the modular triangle is its three weak inequalities. -/
private theorem modularTriangleChamber_closure : closure (modularTriangleChamber : Set UpperHalfPlane) = modularClosedHalf := by
  let f : UpperHalfPlane → ℝ × ℝ := fun z => Complex.equivRealProdCLM (modularStripMap (z:ℂ))
  have hf : Continuous f := Complex.equivRealProdCLM.continuous.comp
    (modularStripMap.continuous.comp UpperHalfPlane.continuous_coe)
  have ho : IsOpenMap f := Complex.equivRealProdCLM.toHomeomorph.isOpenMap.comp
    (modularStripMap.isOpenMap.comp UpperHalfPlane.isOpenEmbedding_coe.isOpenMap)
  have he : (modularTriangleChamber : Set UpperHalfPlane) = f ⁻¹' (Set.Ioo 0 1 ×ˢ Set.Ioi 0) := by
    ext z
    change (z ∈ modularTriangleChamber ↔ (0 < (modularStripMap (z:ℂ)).re ∧
      (modularStripMap (z:ℂ)).re < 1) ∧ 0 < (modularStripMap (z:ℂ)).im)
    simpa only [and_assoc] using modularTriangleChamber_strip z
  rw [he,← ho.preimage_closure_eq_closure_preimage hf,closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ) ≠ 1),closure_Ioi]
  ext z
  change ((0 ≤ (modularStripMap (z:ℂ)).re ∧ (modularStripMap (z:ℂ)).re ≤ 1) ∧
    0 ≤ (modularStripMap (z:ℂ)).im ↔ z ∈ modularClosedHalf)
  simpa only [and_assoc] using (modularClosedHalf_strip z).symm

/-- The straightened upper-half-plane coordinate. -/
private abbrev modularStrip (z : UpperHalfPlane) : ℂ := modularStripMap (z:ℂ)

private theorem modularStrip_embedding : Topology.IsEmbedding modularStrip := modularStripMap.isEmbedding.comp UpperHalfPlane.isEmbedding_coe

/-- Every point of the closed half-strip comes from the modular half-domain. -/
private theorem modularStrip_surjective (ξ : ℂ) (h₀ : 0 ≤ ξ.re) (h₁ : ξ.re ≤ 1) (h₂ : 0 ≤ ξ.im) :
    ∃ z ∈ modularClosedHalf, modularStrip z = ξ := by
  have hs : 0 < 1-(-ξ.re/2)^2 := by nlinarith
  have hi : 0 < (modularStripMap.symm ξ).im := by
    change 0 < (((-ξ.re/2:ℝ):ℂ)+((ξ.im+Real.sqrt (1-(-ξ.re/2)^2):ℝ):ℂ)*Complex.I).im
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
    exact add_pos_of_nonneg_of_pos h₂ (Real.sqrt_pos.mpr hs)
  let z : UpperHalfPlane := ⟨modularStripMap.symm ξ,hi⟩
  have he : modularStrip z = ξ := modularStripMap.apply_symm_apply ξ
  refine ⟨z,?_,he⟩
  rw [modularClosedHalf_strip]
  change 0 ≤ (modularStrip z).re ∧ (modularStrip z).re ≤ 1 ∧ 0 ≤ (modularStrip z).im
  rw [he]
  exact ⟨h₀,h₁,h₂⟩

/-- The straightening of the closed modular half-domain onto the closed half-strip of width one. -/
private def modularHalfStrip : HalfStripStraightening (modularTriangleChamber : Set UpperHalfPlane) where
  closed := modularClosedHalf
  map := modularStrip
  width := 1
  width_pos := one_pos
  embedding := modularStrip_embedding
  closed_iff := modularClosedHalf_strip
  open_iff := modularTriangleChamber_strip
  surjective := modularStrip_surjective
  closure_eq := modularTriangleChamber_closure


#print axioms modularHalfStrip

end ComplexGeometry
end
