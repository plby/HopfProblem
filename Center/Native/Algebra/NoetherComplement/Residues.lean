/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.ExteriorForm
import Center.Native.Algebra.SquareZeroQuotient
import Center.Native.Algebra.NoetherComplement.Nonsplitting
import Center.Native.Algebra.NoetherComplement.FormDivisors
import Lib.Data.ZMod.SignedChineseRemainder

/-!
# Residues of the finite marks

The admissible marks of the two finite factors are `v₁ + r δ̃` and `v₂ + r δ̃`
(`admissible_vectors`). The shear `x ↦ x - z γ(x) δ̃` commutes with the homology representation,
fixes `ker γ`, preserves `Q_Λ` and moves the residues `r` by `-z` resp. `+z`
(`residueShear_preserves`). The residues are therefore determined modulo `3` and `4` jointly,
i.e. modulo `12` (`residue_orbit`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

private theorem γ_eδ : γ eδ = 0 := by decide

/-- The residue shear `x ↦ x - z γ(x) δ̃`. -/
def residueShear (z : ℤ) : Λ ≃ₗ[ℤ] Λ where
  toFun x := x - (z * γ x) • eδ
  invFun x := x + (z * γ x) • eδ
  map_add' x y := by rw [map_add, mul_add, add_smul]; abel
  map_smul' c x := by
    rw [map_zsmul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    ring_nf
  left_inv x := by
    simp only [map_sub, map_zsmul, γ_eδ, sub_zero, smul_eq_mul, mul_zero]
    abel
  right_inv x := by
    simp only [map_add, map_zsmul, γ_eδ, add_zero, smul_eq_mul, mul_zero]
    abel

theorem residueShear_apply (z : ℤ) (x : Λ) : residueShear z x = x - (z * γ x) • eδ :=
  rfl

/-- The invariant vectors of charge `±1` of the two finite factors. -/
theorem admissible_vectors (x : Λ) :
    (A₁.mulVec x = x ∧ γ x = 1 ↔ ∃ r : ℤ, x = v₁+r • eδ) ∧
    (A₂.mulVec x = x ∧ γ x = -1 ↔ ∃ r : ℤ, x = v₂+r • eδ) := by
  obtain ⟨k1, k2, -⟩ := fixed_lattices x
  refine ⟨⟨fun ⟨hA, hγ⟩ => ?_, ?_⟩, ⟨fun ⟨hA, hγ⟩ => ?_, ?_⟩⟩
  · obtain ⟨a, d, rfl⟩ := k1.mp hA
    have ha : a = 1 := by
      rw [map_add, map_zsmul, map_zsmul, γ_v₁, γ_eδ] at hγ
      simpa using hγ
    exact ⟨d, by rw [ha, one_smul]⟩
  · rintro ⟨r, rfl⟩
    refine ⟨k1.mpr ⟨1, r, by rw [one_smul]⟩, ?_⟩
    rw [map_add, map_zsmul, γ_v₁, γ_eδ, smul_zero, add_zero]
  · obtain ⟨a, d, rfl⟩ := k2.mp hA
    have ha : a = -1 := by
      rw [map_add, map_zsmul, map_zsmul, map_neg, γ_v₂, γ_eδ] at hγ
      simpa using hγ
    exact ⟨d, by rw [ha, neg_one_smul, neg_neg]⟩
  · rintro ⟨r, rfl⟩
    refine ⟨k2.mpr ⟨-1, r, by rw [neg_one_smul, neg_neg]⟩, ?_⟩
    rw [map_add, map_zsmul, γ_v₂, γ_eδ, smul_zero, add_zero]

/-- The residue shear is equivariant, fixes `ker γ`, preserves `Q_Λ`, and shifts the residues. -/
theorem residueShear_preserves (z : ℤ) :
    (∀ g x, residueShear z (nativeAction g x) = nativeAction g (residueShear z x)) ∧
    (∀ x, γ x = 0 → residueShear z x = x) ∧
    (∀ x y, dotProduct (residueShear z x) (nativeQLambda.mulVec (residueShear z y)) =
      dotProduct x (nativeQLambda.mulVec y)) ∧
    (∀ r : ℤ, residueShear z (v₁+r • eδ) = v₁+(r-z) • eδ) ∧
    (∀ r : ℤ, residueShear z (v₂+r • eδ) = v₂+(r+z) • eδ) := by
  have hδ : ∀ g, nativeAction g eδ = eδ := fun g => by
    rw [nativeAction_apply]
    have := ((fixed_lattices eδ).2.2).mpr ⟨1, by rw [one_smul]⟩ g
    exact this
  refine ⟨fun g x => ?_, fun x hx => ?_, fun x y => ?_, fun r => ?_, fun r => ?_⟩
  · rw [residueShear_apply, residueShear_apply, map_sub, map_zsmul, hδ, γ_nativeAction]
  · rw [residueShear_apply, hx, mul_zero, zero_smul, sub_zero]
  · simp only [residueShear_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_four, nativeQLambda, γ,
      eδ, LinearMap.proj_apply]
    simp
    ring
  · rw [residueShear_apply, map_add, map_zsmul, γ_v₁, γ_eδ, smul_zero, add_zero, mul_one,
      add_sub_assoc, ← sub_smul]
  · rw [residueShear_apply, map_add, map_zsmul, γ_v₂, γ_eδ, smul_zero, add_zero, mul_neg_one,
      neg_smul, sub_neg_eq_add, add_assoc, ← add_smul]

/-- The residue orbits: a common shift moves the residues by multiples of `3` and `4`, and a shift
fixing both residues is a multiple of `12`. -/
theorem residue_orbit (a b : ℤ) :
    ((a-(4*a+3*b) : ℤ) : ZMod 3) = 0 ∧
    ((b+(4*a+3*b) : ℤ) : ZMod 4) = 0 ∧
    (∀ z : ℤ, ((z : ZMod 3) = 0 ∧ (z : ZMod 4) = 0) ↔ (12 : ℤ) ∣ z) := by
  obtain ⟨h₃, h₄⟩ := ZMod.signed_bezout_normalizer 3 4 (-1) 1 a b (by norm_num)
  have hz : (1 * ((4 : ℕ) : ℤ) * a - -1 * ((3 : ℕ) : ℤ) * b) = 4*a+3*b := by push_cast; ring
  rw [hz] at h₃ h₄
  refine ⟨by push_cast at h₃ ⊢; exact h₃, by push_cast at h₄ ⊢; exact h₄, fun z => ?_⟩
  simpa using (ZMod.signed_crt 3 4 (by decide) 0 0).2 z

end
end Center.Native.Algebra.NoetherComplement
