/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MappingTorusTranslations
import Center.Native.Algebra.NoetherComplement.PuncturedCap
import Center.Native.Algebra.NoetherComplement.InnerEnd
import Lib.Topology.Gluing.EqualWinding

/-!
# Native gluings of equal winding

Transported to the cusp mapping torus, a radial family of fibre translations defines a self-map of
the collar (`nativeFamilyTranslation`). Two families with equal defects give homeomorphic closed
gluings of the open center to the toric cap, by a homeomorphism which is the identity outside the
inner cusp end and a height-preserving cap homeomorphism inside (`native_equal_winding`,
`native_equal_winding_piece_equations`): this is the general equal-winding comparison for the
radial cap structure of the toric cap, read through the identification of the affine mapping
torus with the cusp mapping torus.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open scoped BigOperators ContDiff Manifold

open _root_.Center.Native.Algebra.MappingTorusTranslations

/-- A radial family of fibre translations on the cusp mapping torus. -/
def nativeFamilyTranslation (f : C(ℝ × Collar,nativeData.Fibre))
    (hf : ∀ s r, f (s+1,r) = nativeData.fibreMonodromy (f (s,r))) :
    (MappingTorus × Collar) ≃ₜ (MappingTorus × Collar) :=
    (nativeHomeomorph.symm.prodCongr (Homeomorph.refl Collar)).trans
      ((MappingTorus.RadialTranslation.familyTranslation nativeData paperData.cuspShift f hf).trans
        (nativeHomeomorph.prodCongr (Homeomorph.refl Collar)))

/-- The identification of the affine collar with the cusp collar. -/
private abbrev collarEquiv :
    (nativeData.Total paperData.cuspShift × Collar) ≃ₜ (MappingTorus × Collar) :=
  nativeHomeomorph.prodCongr (Homeomorph.refl Collar)

/-- The toric cap as a radial cap over the affine mapping torus. -/
private def affineCap : RadialCap.Data (nativeData.Total paperData.cuspShift) ToricCap.Cap where
  height := nativeRadialCap.height
  nonneg := nativeRadialCap.nonneg
  lt_one := nativeRadialCap.lt_one
  collar := ToricCap.collar ∘ collarEquiv
  embedding := ToricCap.collar_isOpenEmbedding.comp collarEquiv.isOpenEmbedding
  range_collar := by
    rw [Set.range_comp, collarEquiv.surjective.range_eq, Set.image_univ, ← nativeRadialCap.range_collar]
    rfl
  height_collar z := nativeRadialCap.height_collar (collarEquiv z)

private theorem image_collarEquiv (ρ : ℝ) :
    collarEquiv '' {z | (z.2 : ℝ) ≤ ρ} = {z | (z.2 : ℝ) ≤ ρ} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    exact ⟨collarEquiv.symm z, hz, collarEquiv.apply_symm_apply z⟩

/-- The comparison of the cusp gluing with the affine gluing. -/
private def reparam (f : C(ℝ × Collar,nativeData.Fibre))
    (hf : ∀ s r, f (s+1,r) = nativeData.fibreMonodromy (f (s,r))) :
    Glue toricCuspCap.cuspEnd (ToricCap.collar ∘ (nativeFamilyTranslation f hf).symm) ≃ₜ
      Glue (toricCuspCap.cuspEnd ∘ collarEquiv)
        (affineCap.collar ∘ (MappingTorus.RadialTranslation.familyTranslation nativeData
          paperData.cuspShift f hf).symm) :=
  Glue.diagramHomeomorph _ _ _ _ collarEquiv.symm.toEquiv (Homeomorph.refl _) (Homeomorph.refl _)
    (fun a => by
      change toricCuspCap.cuspEnd a = toricCuspCap.cuspEnd (collarEquiv (collarEquiv.symm a))
      rw [Homeomorph.apply_symm_apply])
    (fun a => rfl)

theorem native_equal_winding_piece_equations (f g : C(ℝ × Collar,nativeData.Fibre))
    (hf : ∀ s r, f (s+1,r) = nativeData.fibreMonodromy (f (s,r)))
    (hg : ∀ s r, g (s+1,r) = nativeData.fibreMonodromy (g (s,r))) (r : Collar)
    (heq : nativeData.defect (nativeData.familySection f hf r) =
      nativeData.defect (nativeData.familySection g hg r)) :
    ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ r₀ < r₁ ∧ r₁ < 1 ∧
    ∃ psi : ToricCap.Cap ≃ₜ ToricCap.Cap,
    ∃ H : Glue toricCuspCap.cuspEnd (ToricCap.collar ∘ (nativeFamilyTranslation f hf).symm) ≃ₜ
      Glue toricCuspCap.cuspEnd (ToricCap.collar ∘ (nativeFamilyTranslation g hg).symm),
      (∀ y, ‖ToricCap.capHeight (psi y)‖ = ‖ToricCap.capHeight y‖) ∧
      (∃ eps : ℝ, 0 < eps ∧ ∀ y, ‖ToricCap.capHeight y‖ < eps → psi y = y) ∧
      (∀ x : OpenCenter, x ∉ toricCuspCap.cuspEnd '' {z | (z.2 : ℝ) ≤ r₀} →
        H (Glue.inl _ _ x) = Glue.inl _ _ x) ∧
      (∀ y : ToricCap.Cap, ‖ToricCap.capHeight y‖ < r₁ →
        H (Glue.inr _ _ y) = Glue.inr _ _ (psi y)) ∧
      (∀ a : MappingTorus × Collar,
        r₀ < (a.2 : ℝ) → (a.2 : ℝ) < r₁ →
        psi (ToricCap.collar ((nativeFamilyTranslation f hf).symm a)) =
          ToricCap.collar ((nativeFamilyTranslation g hg).symm a)) := by
  obtain ⟨hT2, hemb, hclosed⟩ := native_inner_end
  have he : Topology.IsOpenEmbedding (toricCuspCap.cuspEnd ∘ collarEquiv) :=
    hemb.comp collarEquiv.isOpenEmbedding
  have himage : ∀ ρ : ℝ, (toricCuspCap.cuspEnd ∘ collarEquiv) '' {z | (z.2 : ℝ) ≤ ρ} =
      toricCuspCap.cuspEnd '' {z | (z.2 : ℝ) ≤ ρ} := fun ρ => by
    rw [Set.image_comp, image_collarEquiv]
  obtain ⟨r₀, r₁, h0, h01, h1, psi, H, hpsi_h, hpsi_e, hHl, hHr, hann⟩ :=
    RadialCap.equal_winding_piece_equations nativeData paperData.cuspShift
      (toricCuspCap.cuspEnd ∘ collarEquiv) he affineCap (1/2) (by norm_num) (by norm_num)
      (by rw [himage]; exact hclosed) f g hf hg r heq
  refine ⟨r₀, r₁, h0, h01, h1, psi, (reparam f hf).trans (H.trans (reparam g hg).symm), hpsi_h,
    hpsi_e, fun x hx => ?_, fun y hy => ?_, fun a ha0 ha1 => ?_⟩
  · rw [← himage] at hx
    change (reparam g hg).symm (H (Glue.inl _ _ x)) = _
    rw [hHl x hx, Homeomorph.symm_apply_eq]
    rfl
  · change (reparam g hg).symm (H (Glue.inr _ _ y)) = _
    rw [hHr y hy, Homeomorph.symm_apply_eq]
    rfl
  · have h := hann (collarEquiv.symm a) ha0 ha1
    change psi (ToricCap.collar (collarEquiv ((MappingTorus.RadialTranslation.familyTranslation
      nativeData paperData.cuspShift f hf).symm (collarEquiv.symm a)))) =
      ToricCap.collar (collarEquiv ((MappingTorus.RadialTranslation.familyTranslation
      nativeData paperData.cuspShift g hg).symm (collarEquiv.symm a)))
    exact h

theorem native_equal_winding (f g : C(ℝ × Collar,nativeData.Fibre))
    (hf : ∀ s r, f (s+1,r) = nativeData.fibreMonodromy (f (s,r)))
    (hg : ∀ s r, g (s+1,r) = nativeData.fibreMonodromy (g (s,r))) (r : Collar)
    (heq : nativeData.defect (nativeData.familySection f hf r) =
      nativeData.defect (nativeData.familySection g hg r)) :
    Nonempty (Glue toricCuspCap.cuspEnd (ToricCap.collar ∘ (nativeFamilyTranslation f hf).symm) ≃ₜ
      Glue toricCuspCap.cuspEnd (ToricCap.collar ∘ (nativeFamilyTranslation g hg).symm)) := by
  obtain ⟨-, -, -, -, -, -, H, -⟩ := native_equal_winding_piece_equations f g hf hg r heq
  exact ⟨H⟩

end
end Center.Native.Algebra.NoetherComplement
