/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Topology.Sheaves.Cohomology.AcyclicResolutionH1
import Lib.Topology.Sheaves.StalkwiseSectionRange
import Mathlib.RingTheory.Ideal.IsPrincipal
import W4W1.CenterCuspPositiveGlobalRange
import W4W1.CenterFiniteHigherGlobalGerms
import W4W1.CenterHigherNearbyUnitMonicity

/-!
# Whole-base degree-two and degree-three sections of the zero-center family

At the cusp, finite freeness and monicity put a nonzero multiple of each primitive regular
character in the genuine open-restriction-unit image.  Doubling those coordinates also meets the
exact range condition at both finite punctures.  The stalkwise range criterion therefore glues
the local lifts to nonzero actual whole-base sections of `R² f_* ℤ` and `R³ f_* ℤ`.

Restriction embeds each whole-base section group in its primitive regular integer coordinate.
Its nonzero image is an integral ideal, hence is abstractly free of rank one.  The canonical
degree-zero sheaf-cohomology/global-sections isomorphism gives the literal unconditional
coordinates `E₂^{0,2} ≃ ℤ` and `E₂^{0,3} ≃ ℤ`.

No unit surjectivity, defect sheaf, positive-degree base cohomology, differential, spectral
sequence, convergence datum, filtration, abutment, or world arrow is asserted.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterHigherGlobalSections

open TopCat.Sheaf.OpenRestriction
open W4W1.CenterCuspPositiveGlobalGerms
open W4W1.CenterCuspPositiveGlobalRange
open W4W1.CenterCuspPositiveTargetStalk
open W4W1.CenterCuspPositiveUnitMonicity
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterFiniteHigherGlobalGerms
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterHigherNearbyUnitMonicity

/-- The compactified zero-center base. -/
abbrev Base := W4W1.CenterFiniteHigherGlobalGerms.Base

/-- Literal whole-base sections of the actual second higher direct image. -/
abbrev GlobalSectionsTwo :=
  ((R2.obj.obj (op (⊤ : Opens (TopCat.of Base)))) : Type)

/-- The canonical open-restriction unit for the actual second higher direct image. -/
def restrictionUnitTwo : R2 ⟶ NearbyR2 := restrictionUnitPositive 1

/-- Restriction of an actual whole-base degree-two section in the primitive regular integer
coordinate. -/
def globalRestrictionTwo : GlobalSectionsTwo →ₗ[ℤ] ℤ :=
  nearbyGlobalSectionsTwoEquivInt.toLinearMap.comp
    (restrictionUnitTwo.hom.app (op (⊤ : Opens (TopCat.of Base)))).hom.toIntLinearMap

/-- The actual degree-two open-restriction unit is a monomorphism on the whole base. -/
theorem restrictionUnitTwo_mono : Mono restrictionUnitTwo := by
  apply (TopCat.Presheaf.mono_iff_stalk_mono restrictionUnitTwo).mpr
  intro x
  by_cases hx : x ∈ regularOpen
  · letI : IsIso (nearbyStalkUnit regularOpen R2 x) :=
      nearbyStalkUnit_isIso_of_mem regularOpen R2 x hx
    change Mono (nearbyStalkUnit regularOpen R2 x)
    infer_instance
  · obtain ⟨i, rfl⟩ := (SpecialPeriods.Threefold.not_mem_regularPatch_iff x).mp hx
    cases i with
    | none => exact restrictionUnitTwo_cusp_stalk_mono
    | some j => exact normalizedFiniteNearbyUnitTwo_mono j

/-- The primitive regular coordinate is injective on actual whole-base degree-two sections. -/
theorem globalRestrictionTwo_injective : Function.Injective globalRestrictionTwo := by
  intro a b hab
  have happ :
      restrictionUnitTwo.hom.app (op (⊤ : Opens (TopCat.of Base))) a =
        restrictionUnitTwo.hom.app (op (⊤ : Opens (TopCat.of Base))) b :=
    nearbyGlobalSectionsTwoEquivInt.injective hab
  apply TopCat.Presheaf.section_ext R2 (⊤ : Opens (TopCat.of Base)) a b
  intro x hx
  letI : Mono restrictionUnitTwo := restrictionUnitTwo_mono
  letI : Mono
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map restrictionUnitTwo.hom) :=
    TopCat.Presheaf.stalk_mono_of_mono restrictionUnitTwo x
  apply (AddCommGrpCat.mono_iff_injective
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map restrictionUnitTwo.hom)).mp
      inferInstance
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact congrArg (fun s ↦ NearbyR2.presheaf.germ
    (⊤ : Opens (TopCat.of Base)) x hx s) happ

/-- Doubling commutes with the inverse primitive coordinate on degree-two nearby sections. -/
theorem nearbyGlobalSectionsTwoEquivInt_symm_two_mul (z : ℤ) :
    nearbyGlobalSectionsTwoEquivInt.symm (2 * z) =
      (2 : ℤ) • nearbyGlobalSectionsTwoEquivInt.symm z := by
  apply nearbyGlobalSectionsTwoEquivInt.injective
  rw [nearbyGlobalSectionsTwoEquivInt.apply_symm_apply, map_zsmul,
    nearbyGlobalSectionsTwoEquivInt.apply_symm_apply]
  simp

/-- Some nonzero even regular degree-two coordinate has a cusp germ lifting through the genuine
cusp-stalk unit. -/
theorem exists_ne_zero_even_cusp_global_germ_two_preimage :
    ∃ k : ℤ, k ≠ 0 ∧ (2 : ℤ) ∣ k ∧
      ∃ a : ((TopCat.Presheaf.stalk (C := AddCommGrpCat) R2.obj cuspPoint) : Type),
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map
            restrictionUnitTwo.hom) a =
          NearbyR2.presheaf.germ (⊤ : Opens (TopCat.of Base)) cuspPoint trivial
            (nearbyGlobalSectionsTwoEquivInt.symm k) := by
  obtain ⟨z, hz, a, ha⟩ :=
    exists_ne_zero_smul_mem_restrictionUnitCuspPeripheralEndomorphismPositive_range 1
      commonCharacterTwoCuspPeripheral
  let k : ℤ := 2 * z
  refine ⟨k, mul_ne_zero (by norm_num) hz, ⟨z, rfl⟩,
    (sourceCuspStalkEquivPeripheralPositive 1).symm ((2 : ℤ) • a), ?_⟩
  apply (cuspTargetStalkEquivPeripheralPositive 1
    (SpecialPeriods.Threefold.specialBaseCover.radius none)
    (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)).injective
  calc
    _ = restrictionUnitCuspPeripheralEndomorphismPositive 1
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)
          ((2 : ℤ) • a) := rfl
    _ = (2 : ℤ) • restrictionUnitCuspPeripheralEndomorphismPositive 1
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _) a := by
      rw [map_zsmul]
    _ = (2 : ℤ) • (z • commonCharacterTwoCuspPeripheral) := congrArg _ ha
    _ = k • commonCharacterTwoCuspPeripheral := by simp only [smul_smul, k]
    _ = cuspTargetStalkEquivPeripheralPositive 1
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)
          (NearbyR2.presheaf.germ (⊤ : Opens (TopCat.of Base)) cuspPoint trivial
            (nearbyGlobalSectionsTwoEquivInt.symm k)) := by
      apply Subtype.ext
      change k • W4W1.CenterRegularHigherMonodromy.commonCharacterTwo =
        ((cuspTargetStalkEquivPeripheralPositive 1
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)
          ((JStarRPositive 1).presheaf.germ
            (⊤ : Opens SpecialPeriods.TriangleCompactifiedOrbitSpace) cuspPoint trivial
            (actualRegularSectionsTwoEquivInt.symm k)) : CuspPeripheralInvariantPositive 1) :
              Module.Dual ℤ (W4W1.CenterRegularHigherMonodromy.FibreHomology 2))
      rw [cuspTargetStalkEquivPeripheralPositive_globalGerm_two,
        actualRegularSectionsTwoEquivInt.apply_symm_apply]

/-- A nonzero actual whole-base degree-two section exists. -/
theorem exists_globalSectionTwo_coordinate_ne_zero :
    ∃ a : GlobalSectionsTwo, globalRestrictionTwo a ≠ 0 := by
  obtain ⟨k, hk, heven, acusp, hacusp⟩ :=
    exists_ne_zero_even_cusp_global_germ_two_preimage
  let s : NearbyGlobalSectionsTwo := nearbyGlobalSectionsTwoEquivInt.symm k
  have hfinite := exists_both_finiteStalkPreimages_globalGerm_two_of_even s (by
    simpa only [s, nearbyGlobalSectionsTwoEquivInt.apply_symm_apply] using heven)
  letI : Mono restrictionUnitTwo := restrictionUnitTwo_mono
  obtain ⟨a, ha⟩ :=
    (TopCat.Presheaf.app_exists_preimage_iff_stalkwise_exists_preimage
      restrictionUnitTwo (⊤ : Opens (TopCat.of Base)) s).mpr (by
        intro x hx
        by_cases hreg : x ∈ regularOpen
        · letI : IsIso (nearbyStalkUnit regularOpen R2 x) :=
            nearbyStalkUnit_isIso_of_mem regularOpen R2 x hreg
          letI : IsIso
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
                restrictionUnitTwo.hom) := by
            change IsIso (nearbyStalkUnit regularOpen R2 x)
            infer_instance
          exact (ConcreteCategory.bijective_of_isIso
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
              restrictionUnitTwo.hom)).2
              (NearbyR2.presheaf.germ (⊤ : Opens (TopCat.of Base)) x hx s)
        · obtain ⟨i, rfl⟩ :=
            (SpecialPeriods.Threefold.not_mem_regularPatch_iff x).mp hreg
          cases i with
          | none => exact ⟨acusp, hacusp⟩
          | some j => exact hfinite j)
  refine ⟨a, ?_⟩
  intro hzero
  apply hk
  rw [← nearbyGlobalSectionsTwoEquivInt.apply_symm_apply k]
  change nearbyGlobalSectionsTwoEquivInt s = 0
  rw [← ha]
  exact hzero

/-- The image ideal of the whole-base degree-two coordinate is nonzero. -/
theorem globalRestrictionTwo_range_ne_bot :
    LinearMap.range globalRestrictionTwo ≠ ⊥ := by
  obtain ⟨a, ha⟩ := exists_globalSectionTwo_coordinate_ne_zero
  intro hrange
  apply ha
  have hmem : globalRestrictionTwo a ∈ (⊥ : Submodule ℤ ℤ) := by
    rw [← hrange]
    exact LinearMap.mem_range_self globalRestrictionTwo a
  simpa only [Submodule.mem_bot] using hmem

/-- Actual whole-base sections of `R² f_* ℤ` form a free integral module of rank one. -/
def globalSectionsTwoEquivInt : GlobalSectionsTwo ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofInjective globalRestrictionTwo globalRestrictionTwo_injective).trans
    (Ideal.isoBaseOfIsPrincipal globalRestrictionTwo_range_ne_bot).symm

/-- The literal outer source `E₂^{0,2} = H⁰(B,R² f_* ℤ)` is a free rank-one integral module. -/
def centerE₂ZeroTwoEquivInt :
    W4W1.CenterPageEntrance.E₂ 0 0 2 ≃ₗ[ℤ] ℤ := by
  let _ : AddCommGroup (CategoryTheory.Sheaf.H.{0} R2 0) :=
    CategoryTheory.Sheaf.instAddCommGroupH R2 0
  exact (TopCat.SheafH1.h0GlobalIso R2).addCommGroupIsoToAddEquiv.toIntLinearEquiv.trans
    globalSectionsTwoEquivInt

/-! ## Degree three -/

/-- Literal whole-base sections of the actual third higher direct image. -/
abbrev GlobalSectionsThree :=
  ((R3.obj.obj (op (⊤ : Opens (TopCat.of Base)))) : Type)

/-- The canonical open-restriction unit for the actual third higher direct image. -/
def restrictionUnitThree : R3 ⟶ NearbyR3 := restrictionUnitPositive 2

/-- Restriction of an actual whole-base degree-three section in the primitive regular integer
coordinate. -/
def globalRestrictionThree : GlobalSectionsThree →ₗ[ℤ] ℤ :=
  nearbyGlobalSectionsThreeEquivInt.toLinearMap.comp
    (restrictionUnitThree.hom.app (op (⊤ : Opens (TopCat.of Base)))).hom.toIntLinearMap

/-- The actual degree-three open-restriction unit is a monomorphism on the whole base. -/
theorem restrictionUnitThree_mono : Mono restrictionUnitThree := by
  apply (TopCat.Presheaf.mono_iff_stalk_mono restrictionUnitThree).mpr
  intro x
  by_cases hx : x ∈ regularOpen
  · letI : IsIso (nearbyStalkUnit regularOpen R3 x) :=
      nearbyStalkUnit_isIso_of_mem regularOpen R3 x hx
    change Mono (nearbyStalkUnit regularOpen R3 x)
    infer_instance
  · obtain ⟨i, rfl⟩ := (SpecialPeriods.Threefold.not_mem_regularPatch_iff x).mp hx
    cases i with
    | none => exact restrictionUnitThree_cusp_stalk_mono
    | some j => exact normalizedFiniteNearbyUnitThree_mono j

/-- The primitive regular coordinate is injective on actual whole-base degree-three sections. -/
theorem globalRestrictionThree_injective : Function.Injective globalRestrictionThree := by
  intro a b hab
  have happ :
      restrictionUnitThree.hom.app (op (⊤ : Opens (TopCat.of Base))) a =
        restrictionUnitThree.hom.app (op (⊤ : Opens (TopCat.of Base))) b :=
    nearbyGlobalSectionsThreeEquivInt.injective hab
  apply TopCat.Presheaf.section_ext R3 (⊤ : Opens (TopCat.of Base)) a b
  intro x hx
  letI : Mono restrictionUnitThree := restrictionUnitThree_mono
  letI : Mono
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map restrictionUnitThree.hom) :=
    TopCat.Presheaf.stalk_mono_of_mono restrictionUnitThree x
  apply (AddCommGrpCat.mono_iff_injective
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map restrictionUnitThree.hom)).mp
      inferInstance
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact congrArg (fun s ↦ NearbyR3.presheaf.germ
    (⊤ : Opens (TopCat.of Base)) x hx s) happ

/-- Doubling commutes with the inverse primitive coordinate on degree-three nearby sections. -/
theorem nearbyGlobalSectionsThreeEquivInt_symm_two_mul (z : ℤ) :
    nearbyGlobalSectionsThreeEquivInt.symm (2 * z) =
      (2 : ℤ) • nearbyGlobalSectionsThreeEquivInt.symm z := by
  apply nearbyGlobalSectionsThreeEquivInt.injective
  rw [nearbyGlobalSectionsThreeEquivInt.apply_symm_apply, map_zsmul,
    nearbyGlobalSectionsThreeEquivInt.apply_symm_apply]
  simp

/-- Some nonzero even regular degree-three coordinate has a cusp germ lifting through the genuine
cusp-stalk unit. -/
theorem exists_ne_zero_even_cusp_global_germ_three_preimage :
    ∃ k : ℤ, k ≠ 0 ∧ (2 : ℤ) ∣ k ∧
      ∃ a : ((TopCat.Presheaf.stalk (C := AddCommGrpCat) R3.obj cuspPoint) : Type),
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map
            restrictionUnitThree.hom) a =
          NearbyR3.presheaf.germ (⊤ : Opens (TopCat.of Base)) cuspPoint trivial
            (nearbyGlobalSectionsThreeEquivInt.symm k) := by
  obtain ⟨z, hz, a, ha⟩ :=
    exists_ne_zero_smul_mem_restrictionUnitCuspPeripheralEndomorphismPositive_range 2
      commonCharacterThreeCuspPeripheral
  let k : ℤ := 2 * z
  refine ⟨k, mul_ne_zero (by norm_num) hz, ⟨z, rfl⟩,
    (sourceCuspStalkEquivPeripheralPositive 2).symm ((2 : ℤ) • a), ?_⟩
  apply (cuspTargetStalkEquivPeripheralPositive 2
    (SpecialPeriods.Threefold.specialBaseCover.radius none)
    (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)).injective
  calc
    _ = restrictionUnitCuspPeripheralEndomorphismPositive 2
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)
          ((2 : ℤ) • a) := rfl
    _ = (2 : ℤ) • restrictionUnitCuspPeripheralEndomorphismPositive 2
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _) a := by
      rw [map_zsmul]
    _ = (2 : ℤ) • (z • commonCharacterThreeCuspPeripheral) := congrArg _ ha
    _ = k • commonCharacterThreeCuspPeripheral := by simp only [smul_smul, k]
    _ = cuspTargetStalkEquivPeripheralPositive 2
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)
          (NearbyR3.presheaf.germ (⊤ : Opens (TopCat.of Base)) cuspPoint trivial
            (nearbyGlobalSectionsThreeEquivInt.symm k)) := by
      apply Subtype.ext
      change k • W4W1.CenterRegularHigherMonodromy.commonCharacterThree =
        ((cuspTargetStalkEquivPeripheralPositive 2
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)
          ((JStarRPositive 2).presheaf.germ
            (⊤ : Opens SpecialPeriods.TriangleCompactifiedOrbitSpace) cuspPoint trivial
            (actualRegularSectionsThreeEquivInt.symm k)) : CuspPeripheralInvariantPositive 2) :
              Module.Dual ℤ (W4W1.CenterRegularHigherMonodromy.FibreHomology 3))
      rw [cuspTargetStalkEquivPeripheralPositive_globalGerm_three,
        actualRegularSectionsThreeEquivInt.apply_symm_apply]

/-- A nonzero actual whole-base degree-three section exists. -/
theorem exists_globalSectionThree_coordinate_ne_zero :
    ∃ a : GlobalSectionsThree, globalRestrictionThree a ≠ 0 := by
  obtain ⟨k, hk, heven, acusp, hacusp⟩ :=
    exists_ne_zero_even_cusp_global_germ_three_preimage
  let s : NearbyGlobalSectionsThree := nearbyGlobalSectionsThreeEquivInt.symm k
  have hfinite := exists_both_finiteStalkPreimages_globalGerm_three_of_even s (by
    simpa only [s, nearbyGlobalSectionsThreeEquivInt.apply_symm_apply] using heven)
  letI : Mono restrictionUnitThree := restrictionUnitThree_mono
  obtain ⟨a, ha⟩ :=
    (TopCat.Presheaf.app_exists_preimage_iff_stalkwise_exists_preimage
      restrictionUnitThree (⊤ : Opens (TopCat.of Base)) s).mpr (by
        intro x hx
        by_cases hreg : x ∈ regularOpen
        · letI : IsIso (nearbyStalkUnit regularOpen R3 x) :=
            nearbyStalkUnit_isIso_of_mem regularOpen R3 x hreg
          letI : IsIso
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
                restrictionUnitThree.hom) := by
            change IsIso (nearbyStalkUnit regularOpen R3 x)
            infer_instance
          exact (ConcreteCategory.bijective_of_isIso
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
              restrictionUnitThree.hom)).2
              (NearbyR3.presheaf.germ (⊤ : Opens (TopCat.of Base)) x hx s)
        · obtain ⟨i, rfl⟩ :=
            (SpecialPeriods.Threefold.not_mem_regularPatch_iff x).mp hreg
          cases i with
          | none => exact ⟨acusp, hacusp⟩
          | some j => exact hfinite j)
  refine ⟨a, ?_⟩
  intro hzero
  apply hk
  rw [← nearbyGlobalSectionsThreeEquivInt.apply_symm_apply k]
  change nearbyGlobalSectionsThreeEquivInt s = 0
  rw [← ha]
  exact hzero

/-- The image ideal of the whole-base degree-three coordinate is nonzero. -/
theorem globalRestrictionThree_range_ne_bot :
    LinearMap.range globalRestrictionThree ≠ ⊥ := by
  obtain ⟨a, ha⟩ := exists_globalSectionThree_coordinate_ne_zero
  intro hrange
  apply ha
  have hmem : globalRestrictionThree a ∈ (⊥ : Submodule ℤ ℤ) := by
    rw [← hrange]
    exact LinearMap.mem_range_self globalRestrictionThree a
  simpa only [Submodule.mem_bot] using hmem

/-- Actual whole-base sections of `R³ f_* ℤ` form a free integral module of rank one. -/
def globalSectionsThreeEquivInt : GlobalSectionsThree ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofInjective globalRestrictionThree globalRestrictionThree_injective).trans
    (Ideal.isoBaseOfIsPrincipal globalRestrictionThree_range_ne_bot).symm

/-- The literal outer source `E₂^{0,3} = H⁰(B,R³ f_* ℤ)` is a free rank-one integral module. -/
def centerE₂ZeroThreeEquivInt :
    W4W1.CenterPageEntrance.E₂ 0 0 3 ≃ₗ[ℤ] ℤ := by
  let _ : AddCommGroup (CategoryTheory.Sheaf.H.{0} R3 0) :=
    CategoryTheory.Sheaf.instAddCommGroupH R3 0
  exact (TopCat.SheafH1.h0GlobalIso R3).addCommGroupIsoToAddEquiv.toIntLinearEquiv.trans
    globalSectionsThreeEquivInt

end W4W1.CenterHigherGlobalSections
