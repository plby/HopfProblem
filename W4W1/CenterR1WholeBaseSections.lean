/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.LinearAlgebra.FreeModule.Finite.FullRankImage
import Lib.Topology.Sheaves.Cohomology.AcyclicResolutionH1
import Mathlib.RingTheory.Ideal.IsPrincipal
import W4W1.CenterCuspH1GlobalGerms
import W4W1.CenterCuspH1UnitMonicity
import W4W1.CenterFiniteH1GlobalGerms

/-!
# Whole-base degree-one sections of the zero-center family

The monic cusp unit is transported between two independently established copies of the native
cusp-invariant lattice.  Since that lattice is finite free, a nonzero multiple of the primitive
regular global character lies in the actual cusp-unit image.  Multiplying once more by twelve
meets the two finite-puncture divisibility conditions, and the stalkwise range criterion produces
a nonzero whole-base section.

Consequently the actual whole-base section group is abstractly a free integral module of rank
one.  No unit surjectivity, proper base change, local-system extension theorem, Leray-page
identification, spectral sequence, convergence, abutment, differential, filtration, or world
arrow is asserted.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterR1WholeBaseSections

open W4W1.CenterCuspCofinalEvaluation
open W4W1.CenterCuspH1ExtensionRange
open W4W1.CenterCuspH1GlobalGerms
open W4W1.CenterCuspH1MonodromyBridge
open W4W1.CenterCuspH1RadiusComparison
open W4W1.CenterCuspH1UnitMonicity
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterCuspRadiusSections
open W4W1.CenterFiniteH1GlobalGerms
open W4W1.CenterH1CuspSpecialization
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterR1OpenRestriction
open W4W1.CenterRegularH1GlobalSectionsActual
open W4W1.CenterRegularHigherMonodromy

/-- The actual source cusp stalk in the native cusp-invariant coordinate. -/
def sourceCuspStalkEquivNative :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat) R1.obj cuspPoint) : Type) ≃ₗ[ℤ]
      NativeCuspInvariant :=
  ((stalkToFilling 0 ≪≫ cuspCohomologyIsoInvariants).addCommGroupIsoToAddEquiv).toIntLinearEquiv

/-- The geometric peripheral-invariant lattice, regarded as an integral module. -/
abbrev PeripheralCuspInvariant := cuspPeripheralInvariantAddSubgroup

/-- The actual source cusp stalk in the geometric peripheral-invariant coordinate. -/
def sourceCuspStalkEquivPeripheral :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat) R1.obj cuspPoint) : Type) ≃ₗ[ℤ]
      PeripheralCuspInvariant :=
  sourceCuspStalkEquivNative.trans peripheralInvariantEquivNative.symm.toIntLinearEquiv

/-- The actual open-restriction target cusp stalk in the geometric peripheral coordinate. -/
def targetCuspStalkEquivPeripheral
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat) JStarR1.obj cuspPoint) : Type) ≃ₗ[ℤ]
      PeripheralCuspInvariant := by
  letI : IsIso (cuspTargetPeripheralCoordinateOne r hr hrsmall) :=
    cuspTargetPeripheralCoordinateOne_isIso r hr hrsmall
  exact (asIso (cuspTargetPeripheralCoordinateOne r hr hrsmall)).addCommGroupIsoToAddEquiv
    |>.toIntLinearEquiv

@[simp]
theorem targetCuspStalkEquivPeripheral_apply
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (x : ((TopCat.Presheaf.stalk (C := AddCommGrpCat) JStarR1.obj cuspPoint) : Type)) :
    targetCuspStalkEquivPeripheral r hr hrsmall x =
      cuspTargetPeripheralCoordinateOne r hr hrsmall x := by
  rfl

/-- Integral-linear form of the actual cusp-stalk open-restriction unit. -/
def restrictionUnitCuspLinear :
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).obj R1.obj : Type) →ₗ[ℤ]
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).obj JStarR1.obj : Type) :=
  ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map
    restrictionUnit.hom).hom.toIntLinearMap

/-- The actual cusp unit transported to an endomorphism of the peripheral invariant lattice. -/
def restrictionUnitCuspPeripheralEndomorphism
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    PeripheralCuspInvariant →ₗ[ℤ] PeripheralCuspInvariant :=
  (targetCuspStalkEquivPeripheral r hr hrsmall).toLinearMap.comp
    (restrictionUnitCuspLinear.comp sourceCuspStalkEquivPeripheral.symm.toLinearMap)

/-- The transported peripheral cusp-unit endomorphism is injective. -/
theorem restrictionUnitCuspPeripheralEndomorphism_injective
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    Function.Injective (restrictionUnitCuspPeripheralEndomorphism r hr hrsmall) := by
  intro x y hxy
  apply sourceCuspStalkEquivPeripheral.symm.injective
  apply restrictionUnit_cusp_stalk_injective
  apply (targetCuspStalkEquivPeripheral r hr hrsmall).injective
  change restrictionUnitCuspPeripheralEndomorphism r hr hrsmall x =
    restrictionUnitCuspPeripheralEndomorphism r hr hrsmall y
  exact hxy

/-- The primitive regular global character in the peripheral invariant lattice. -/
abbrev commonCharacterCuspPeripheral : PeripheralCuspInvariant :=
  ⟨commonCharacterOne,
    (mem_cuspPeripheralInvariantAddSubgroup_iff_native commonCharacterOne).mpr
      commonCharacterOne_cusp_fixed⟩

/-- Some nonzero multiple of the primitive regular character lies in the actual cusp-unit image. -/
theorem exists_ne_zero_smul_commonCharacter_mem_cuspUnit_range :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ a : PeripheralCuspInvariant,
      restrictionUnitCuspPeripheralEndomorphism
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _) a =
        z • commonCharacterCuspPeripheral := by
  let nearbyFree : Module.Free ℤ NearbyH1 :=
    Module.Free.of_equiv PeriodFamily.FlatTorus.singularH1Equiv.symm
  let _ : Module.Free ℤ NearbyH1 := nearbyFree
  let nearbyFinite : Module.Finite ℤ NearbyH1 :=
    Module.Finite.equiv PeriodFamily.FlatTorus.singularH1Equiv.symm
  let _ : Module.Finite ℤ NearbyH1 := nearbyFinite
  let b := Submodule.basisOfPid
    (Module.Free.chooseBasis ℤ (Module.Dual ℤ NearbyH1))
    cuspPeripheralInvariantAddSubgroup.toIntSubmodule
  let _ : Module.Free ℤ PeripheralCuspInvariant := Module.Free.of_basis b.2
  let _ : Module.Finite ℤ PeripheralCuspInvariant := Module.Finite.of_basis b.2
  obtain ⟨z, hz, a, ha⟩ := LinearMap.exists_ne_zero_smul_mem_range_of_injective
    (restrictionUnitCuspPeripheralEndomorphism
      (SpecialPeriods.Threefold.specialBaseCover.radius none)
      (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _))
    (restrictionUnitCuspPeripheralEndomorphism_injective
      (SpecialPeriods.Threefold.specialBaseCover.radius none)
      (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _))
    commonCharacterCuspPeripheral
  exact ⟨z, hz, a, ha⟩

set_option maxHeartbeats 50000 in
/-- In the peripheral coordinate, a regular global germ is its integer coordinate times the
primitive cusp invariant. -/
theorem targetCuspStalkEquivPeripheral_globalGerm
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : ActualRegularH1Sections) :
    targetCuspStalkEquivPeripheral r hr hrsmall
        (JStarR1.presheaf.germ
          (⊤ : Opens W4W1.CenterR1OpenRestriction.Base) cuspPoint trivial s) =
      (actualRegularH1GlobalSectionsEquivInt s) • commonCharacterCuspPeripheral := by
  calc
    _ = cuspTargetPeripheralCoordinateOne r hr hrsmall
        (JStarR1.presheaf.germ
          (⊤ : Opens W4W1.CenterR1OpenRestriction.Base) cuspPoint trivial s) :=
      targetCuspStalkEquivPeripheral_apply r hr hrsmall _
    _ = _ := by
      apply Subtype.val_injective
      rw [Submodule.coe_smul]
      exact cuspTargetPeripheralCoordinateOne_globalGerm r hr hrsmall s

set_option maxHeartbeats 50000 in
/-- A nonzero regular integer coordinate has a cusp germ that lifts through the actual cusp
open-restriction unit. -/
theorem exists_ne_zero_cusp_global_germ_preimage :
    ∃ z : ℤ, z ≠ 0 ∧
      ∃ a : ((TopCat.Presheaf.stalk (C := AddCommGrpCat) R1.obj cuspPoint) : Type),
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map restrictionUnit.hom) a =
          JStarR1.presheaf.germ
            (⊤ : Opens W4W1.CenterR1OpenRestriction.Base) cuspPoint trivial
            (actualRegularH1GlobalSectionsEquivInt.symm z) := by
  obtain ⟨z, hz, a, ha⟩ := exists_ne_zero_smul_commonCharacter_mem_cuspUnit_range
  refine ⟨z, hz, sourceCuspStalkEquivPeripheral.symm a, ?_⟩
  apply (targetCuspStalkEquivPeripheral
    (SpecialPeriods.Threefold.specialBaseCover.radius none)
    (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)).injective
  calc
    _ = restrictionUnitCuspPeripheralEndomorphism
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _) a := rfl
    _ = z • commonCharacterCuspPeripheral := ha
    _ = targetCuspStalkEquivPeripheral
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)
          (JStarR1.presheaf.germ
            (⊤ : Opens W4W1.CenterR1OpenRestriction.Base) cuspPoint trivial
            (actualRegularH1GlobalSectionsEquivInt.symm z)) := by
      rw [targetCuspStalkEquivPeripheral_globalGerm,
        actualRegularH1GlobalSectionsEquivInt.apply_symm_apply]

/-- After multiplying by twelve, a still-nonzero cusp-liftable coordinate also meets both finite
puncture divisibility conditions. -/
theorem exists_ne_zero_twelve_dvd_cusp_global_germ_preimage :
    ∃ k : ℤ, k ≠ 0 ∧ (12 : ℤ) ∣ k ∧
      ∃ a : ((TopCat.Presheaf.stalk (C := AddCommGrpCat) R1.obj cuspPoint) : Type),
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map restrictionUnit.hom) a =
          JStarR1.presheaf.germ
            (⊤ : Opens W4W1.CenterR1OpenRestriction.Base) cuspPoint trivial
            (actualRegularH1GlobalSectionsEquivInt.symm k) := by
  obtain ⟨z, hz, a, ha⟩ := exists_ne_zero_smul_commonCharacter_mem_cuspUnit_range
  let k : ℤ := 12 * z
  have hk : k ≠ 0 := mul_ne_zero (by norm_num) hz
  have hkdiv : (12 : ℤ) ∣ k := ⟨z, rfl⟩
  refine ⟨k, hk, hkdiv, sourceCuspStalkEquivPeripheral.symm ((12 : ℤ) • a), ?_⟩
  apply (targetCuspStalkEquivPeripheral
    (SpecialPeriods.Threefold.specialBaseCover.radius none)
    (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)).injective
  calc
    _ = restrictionUnitCuspPeripheralEndomorphism
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)
          ((12 : ℤ) • a) := rfl
    _ = (12 : ℤ) • restrictionUnitCuspPeripheralEndomorphism
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _) a := by
      rw [map_zsmul]
    _ = (12 : ℤ) • (z • commonCharacterCuspPeripheral) := congrArg _ ha
    _ = k • commonCharacterCuspPeripheral := by
      simp only [smul_smul, k]
    _ = targetCuspStalkEquivPeripheral
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)
          (JStarR1.presheaf.germ
            (⊤ : Opens W4W1.CenterR1OpenRestriction.Base) cuspPoint trivial
            (actualRegularH1GlobalSectionsEquivInt.symm k)) := by
      rw [targetCuspStalkEquivPeripheral_globalGerm,
        actualRegularH1GlobalSectionsEquivInt.apply_symm_apply]

/-- A regular global section with nonzero integer coordinate extends across all three punctures
through the actual degree-one restriction unit. -/
theorem exists_wholeBaseSection_coordinate_ne_zero :
    ∃ a : WholeBaseSections, wholeBaseCoordinate a ≠ 0 := by
  obtain ⟨k, hk, hkdiv, acusp, hacusp⟩ :=
    exists_ne_zero_twelve_dvd_cusp_global_germ_preimage
  let s : JStarGlobalSections := actualRegularH1GlobalSectionsEquivInt.symm k
  have hfinite := (exists_both_finiteStalkPreimages_globalGerm_iff s).mpr (by
    simpa only [s, actualRegularH1GlobalSectionsEquivInt.apply_symm_apply] using hkdiv)
  obtain ⟨a, ha⟩ :=
    (exists_global_preimage_iff_stalkwise_of_cusp restrictionUnit_cusp_stalk_mono s).mpr (by
      intro x
      by_cases hx : x ∈ regularOpen
      · letI : IsIso
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map restrictionUnit.hom) :=
          restrictionUnit_regular_stalk_isIso x hx
        exact (ConcreteCategory.bijective_of_isIso
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map restrictionUnit.hom)).2
            (JStarR1.presheaf.germ
              (⊤ : Opens W4W1.CenterR1OpenRestriction.Base) x trivial s)
      · obtain ⟨i, rfl⟩ := (SpecialPeriods.Threefold.not_mem_regularPatch_iff x).mp hx
        cases i with
        | none => exact ⟨acusp, hacusp⟩
        | some j =>
            cases j with
            | three =>
                obtain ⟨a3, ha3⟩ := hfinite.1
                refine ⟨a3, ?_⟩
                rw [restrictionUnit_finite_stalk_eq]
                exact ha3
            | four =>
                obtain ⟨a4, ha4⟩ := hfinite.2
                refine ⟨a4, ?_⟩
                rw [restrictionUnit_finite_stalk_eq]
                exact ha4)
  refine ⟨a, ?_⟩
  intro hzero
  apply hk
  rw [← actualRegularH1GlobalSectionsEquivInt.apply_symm_apply k]
  change jStarGlobalSectionsEquivInt s = 0
  rw [← ha]
  exact hzero

/-- The image ideal of the whole-base integer coordinate is nonzero. -/
theorem wholeBaseCoordinate_range_ne_bot :
    LinearMap.range wholeBaseCoordinate ≠ ⊥ := by
  obtain ⟨a, ha⟩ := exists_wholeBaseSection_coordinate_ne_zero
  intro hrange
  apply ha
  have hmem : wholeBaseCoordinate a ∈ (⊥ : Submodule ℤ ℤ) := by
    rw [← hrange]
    exact LinearMap.mem_range_self wholeBaseCoordinate a
  simpa only [Submodule.mem_bot] using hmem

/-- Actual whole-base degree-one sections form a free integral module of rank one. -/
def wholeBaseSectionsEquivInt : WholeBaseSections ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofInjective wholeBaseCoordinate wholeBaseCoordinate_injective).trans
    (Ideal.isoBaseOfIsPrincipal wholeBaseCoordinate_range_ne_bot).symm

/-- The actual outer source `E₂^{0,1} = H⁰(B, R¹f_*ℤ)` at zero framing is a free rank-one
integral module. -/
def centerE₂ZeroOneEquivInt :
    W4W1.CenterPageEntrance.E₂ 0 0 1 ≃ₗ[ℤ] ℤ := by
  let _ : AddCommGroup (CategoryTheory.Sheaf.H.{0} R1 0) :=
    CategoryTheory.Sheaf.instAddCommGroupH R1 0
  exact (TopCat.SheafH1.h0GlobalIso R1).addCommGroupIsoToAddEquiv.toIntLinearEquiv.trans
    wholeBaseSectionsEquivInt

end W4W1.CenterR1WholeBaseSections
