/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Abelian.Injective.Ext

/-!
# Degree-zero Ext as morphisms

For an injective resolution `R` of `Y`, the Ext class of the augmentation cocycle
`Y ⟶ R⁰` is the identity class `Ext.mk₀ (𝟙 Y)`.  Consequently the canonical
identification `Ext⁰(P, -) ≅ Hom(P, -)` sends `Ext.mk₀ ψ` to `ψ`
(Weibel, *An Introduction to Homological Algebra*, §2.5: `Ext⁰ = Hom`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CochainComplex HomComplex

namespace CategoryTheory.InjectiveResolution
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The Ext class of the augmentation of an injective resolution is the identity class. -/
theorem extMk_augmentation_eq_mk₀_id {Y : C} (R : InjectiveResolution Y) :
    R.extMk ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 Y).inv ≫ R.ι.f 0) 1 rfl
      (by rw [Category.assoc, R.ι_f_zero_comp_complex_d, Limits.comp_zero]) = Ext.mk₀ (𝟙 Y) := by
  have := HasDerivedCategory.standard C
  apply Ext.ext
  rw [extMk_hom, Ext.mk₀_hom]
  have hφ : ∀ h, Cocycle.equivHomShift.symm (Cocycle.fromSingleMk
      (((HomologicalComplex.singleObjXSelf (.up ℕ) 0 Y).inv ≫ R.ι.f 0) ≫
        (R.cochainComplexXIso (0 : ℕ) 0 rfl).inv) (zero_add _) ((1 : ℕ) : ℤ) (by lia) h) =
      ShiftedHom.mk₀ ((0 : ℕ) : ℤ) rfl R.ι' := by
    intro h
    ext n
    by_cases hn : n = 0
    · subst hn
      simp [Cocycle.equivHomShift_symm_apply, ShiftedHom.mk₀, ι'_f_zero, Cochain.rightShift_v,
        shiftFunctorZero', CochainComplex.shiftFunctorZero_inv_app_f]
      rw [show (𝟙 Y ≫ R.ι.f 0 : Y ⟶ R.cocomplex.X 0) = R.ι.f 0 from Category.id_comp _]
      rfl
    · apply IsZero.eq_of_src
      exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
  rw [hφ]
  erw [ShiftedHom.map_mk₀]
  rw [ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀]
  simp

end CategoryTheory.InjectiveResolution

namespace CategoryTheory.Abelian
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
local instance : HasExt.{v} C := hasExt_of_enoughInjectives.{v, v, u} C

/-- The canonical identification `Ext⁰(P, A) ≅ Hom(P, A)` inverts `Ext.mk₀`. -/
theorem extFunctorObjZeroIsoCoyoneda_hom_app_mk₀ (P : C) {A : C} (ψ : P ⟶ A) :
    (extFunctorObjZeroIsoCoyoneda P).hom.app A (Ext.mk₀ ψ) = ψ := by
  let I := injectiveResolution A
  let ι₀ : A ⟶ I.cocomplex.X 0 := (HomologicalComplex.singleObjXSelf (.up ℕ) 0 A).inv ≫ I.ι.f 0
  have hι : ι₀ ≫ I.cocomplex.d 0 1 = 0 := by
    simp only [ι₀, Category.assoc, I.ι_f_zero_comp_complex_d, Limits.comp_zero]
  have hψ : (ψ ≫ ι₀) ≫ I.cocomplex.d 0 1 = 0 := by
    rw [Category.assoc, hι, Limits.comp_zero]
  have h1 : I.extMk (ψ ≫ ι₀) 1 rfl hψ = Ext.mk₀ ψ := by
    rw [← I.mk₀_comp_extMk ι₀ 1 rfl hι ψ, I.extMk_augmentation_eq_mk₀_id, Ext.mk₀_comp_mk₀,
      Category.comp_id]
  have h2 := InjectiveResolution.extFunctorObjZeroIsoCoyoneda_hom_app_extMk P I (ψ ≫ ι₀) hψ
  rw [h1] at h2
  let j : A ⟶ I.cocomplex.X 0 := I.ι.f 0
  have : Mono j := (inferInstance : Mono (I.ι.f 0))
  refine (cancel_mono j).1 (h2.trans ?_)
  simp [ι₀, j]
  exact congrArg (fun k => ψ ≫ k) (Category.id_comp (I.ι.f 0))

end CategoryTheory.Abelian
