/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.LinearAlgebra.FreeModule.Finite.FullRankImage
import W4W1.CenterCuspPositiveGlobalGerms
import W4W1.CenterCuspPositiveUnitMonicity
import W4W1.CenterHigherCuspSpecialization

/-!
# Positive-degree cusp range for regular global germs

The actual source cusp stalk and the open-restriction target cusp stalk are independently
identified with the same peripheral-invariant lattice.  Transporting the monic actual cusp unit
between those coordinates gives an injective endomorphism of a finite free integral module.
Consequently a nonzero multiple of each primitive degree-two and degree-three regular character
lies in the genuine cusp-unit image.

This file proves only cusp-stalk range statements.  It asserts no unit surjectivity, extension at
the finite punctures, whole-base section, Leray-page coordinate, spectral sequence, convergence,
abutment, differential, filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterCuspPositiveGlobalRange

open W4W1.CenterCuspCofinalEvaluation
open W4W1.CenterCuspPositiveGlobalGerms
open W4W1.CenterCuspPositiveTargetStalk
open W4W1.CenterCuspPositiveUnitMonicity
open W4W1.CenterCuspPuncturedMonodromy
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterHigherCuspSpecialization
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherMonodromy

/-- The actual positive-degree source cusp stalk in the geometric peripheral-invariant
coordinate. -/
def sourceCuspStalkEquivPeripheralPositive (q : ℕ) :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat) (RPositive q).obj cuspPoint) : Type) ≃ₗ[ℤ]
      CuspPeripheralInvariantPositive q := by
  change
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf
        (W4W1.CenterPageEntrance.centerProjection 0)
        (W4W1.CenterPageEntrance.integralCoefficients 0) (q + 1)).obj cuspPoint) : Type) ≃ₗ[ℤ]
      (regularCohomologyRepresentation (q + 1) cuspPeripheralWord).toLinearMap.fixedSubmodule
  letI : IsIso (cuspEvaluationPositive q) := cuspEvaluationPositive_isIso q
  let hfixed :
      (cuspMonodromy (q + 1)).dualMap.fixedSubmodule =
        (regularCohomologyRepresentation (q + 1)
          cuspPeripheralWord).toLinearMap.fixedSubmodule := by
    rw [cuspMonodromy_dualMap_eq_regularCohomologyRepresentation]
    rfl
  exact (((stalkToFilling q ≪≫ asIso (cuspEvaluationPositive q)).addCommGroupIsoToAddEquiv
    ).toIntLinearEquiv.trans (cuspDualEquivInvariants (q + 1))).trans
      (LinearEquiv.ofEq _ _ hfixed)

/-- Integral-linear form of the actual positive-degree cusp-stalk open-restriction unit. -/
def restrictionUnitPositiveCuspLinear (q : ℕ) :
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).obj (RPositive q).obj : Type) →ₗ[ℤ]
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).obj
        (JStarRPositive q).obj : Type) :=
  ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map
    (restrictionUnitPositive q).hom).hom.toIntLinearMap

/-- The actual positive-degree cusp unit transported to an endomorphism of the geometric
peripheral-invariant lattice. -/
def restrictionUnitCuspPeripheralEndomorphismPositive
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    CuspPeripheralInvariantPositive q →ₗ[ℤ] CuspPeripheralInvariantPositive q :=
  (cuspTargetStalkEquivPeripheralPositive q r hr hrsmall).toIntLinearEquiv.toLinearMap.comp
    (restrictionUnitPositiveCuspLinear q |>.comp
      (sourceCuspStalkEquivPeripheralPositive q).symm.toLinearMap)

/-- The transported positive-degree cusp-unit endomorphism is injective. -/
theorem restrictionUnitCuspPeripheralEndomorphismPositive_injective
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    Function.Injective
      (restrictionUnitCuspPeripheralEndomorphismPositive q r hr hrsmall) := by
  intro x y hxy
  apply (sourceCuspStalkEquivPeripheralPositive q).symm.injective
  apply restrictionUnitPositive_cusp_stalk_injective q
  apply (cuspTargetStalkEquivPeripheralPositive q r hr hrsmall).injective
  change restrictionUnitCuspPeripheralEndomorphismPositive q r hr hrsmall x =
    restrictionUnitCuspPeripheralEndomorphismPositive q r hr hrsmall y
  exact hxy

/-- Some nonzero multiple of every peripheral-invariant coefficient lies in the actual
positive-degree cusp-unit image. -/
theorem exists_ne_zero_smul_mem_restrictionUnitCuspPeripheralEndomorphismPositive_range
    (q : ℕ) (x : CuspPeripheralInvariantPositive q) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ a : CuspPeripheralInvariantPositive q,
      restrictionUnitCuspPeripheralEndomorphismPositive q
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _) a =
        z • x := by
  let _ : Module.Free ℤ (FibreHomology (q + 1)) :=
    PeriodTorusHigherHomology.realTorus_homology_free (q + 1)
  let _ : Module.Finite ℤ (FibreHomology (q + 1)) :=
    PeriodTorusHigherHomology.realTorus_homology_finite (q + 1)
  let b := Submodule.basisOfPid
    (Module.Free.chooseBasis ℤ (Module.Dual ℤ (FibreHomology (q + 1))))
    (CuspPeripheralInvariantPositive q).toIntSubmodule
  let _ : Module.Free ℤ (CuspPeripheralInvariantPositive q) := Module.Free.of_basis b.2
  let _ : Module.Finite ℤ (CuspPeripheralInvariantPositive q) := Module.Finite.of_basis b.2
  obtain ⟨z, hz, a, ha⟩ := LinearMap.exists_ne_zero_smul_mem_range_of_injective
    (restrictionUnitCuspPeripheralEndomorphismPositive q
      (SpecialPeriods.Threefold.specialBaseCover.radius none)
      (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _))
    (restrictionUnitCuspPeripheralEndomorphismPositive_injective q
      (SpecialPeriods.Threefold.specialBaseCover.radius none)
      (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)) x
  exact ⟨z, hz, a, ha⟩

/-- The primitive degree-two regular character in the geometric cusp-peripheral lattice. -/
abbrev commonCharacterTwoCuspPeripheral : CuspPeripheralInvariantPositive 1 :=
  ⟨commonCharacterTwo,
    (regularCohomologyTwo_invariant_iff commonCharacterTwo).mpr
      ⟨1, by simp⟩ cuspPeripheralWord⟩

/-- The primitive degree-three regular character in the geometric cusp-peripheral lattice. -/
abbrev commonCharacterThreeCuspPeripheral : CuspPeripheralInvariantPositive 2 :=
  ⟨commonCharacterThree,
    (regularCohomologyThree_invariant_iff commonCharacterThree).mpr
      ⟨1, by simp⟩ cuspPeripheralWord⟩

/-- A nonzero degree-two regular integer coordinate has a cusp germ in the genuine actual
open-restriction-unit image. -/
theorem exists_ne_zero_cusp_global_germ_two_preimage :
    ∃ z : ℤ, z ≠ 0 ∧
      ∃ a : ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
          (RPositive 1).obj cuspPoint) : Type),
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map
            (restrictionUnitPositive 1).hom) a =
          (JStarRPositive 1).presheaf.germ
            (⊤ : Opens SpecialPeriods.TriangleCompactifiedOrbitSpace) cuspPoint trivial
            (actualRegularSectionsTwoEquivInt.symm z) := by
  obtain ⟨z, hz, a, ha⟩ :=
    exists_ne_zero_smul_mem_restrictionUnitCuspPeripheralEndomorphismPositive_range 1
      commonCharacterTwoCuspPeripheral
  refine ⟨z, hz, (sourceCuspStalkEquivPeripheralPositive 1).symm a, ?_⟩
  apply (cuspTargetStalkEquivPeripheralPositive 1
    (SpecialPeriods.Threefold.specialBaseCover.radius none)
    (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)).injective
  calc
    _ = restrictionUnitCuspPeripheralEndomorphismPositive 1
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _) a := rfl
    _ = z • commonCharacterTwoCuspPeripheral := ha
    _ = cuspTargetStalkEquivPeripheralPositive 1
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)
          ((JStarRPositive 1).presheaf.germ
            (⊤ : Opens SpecialPeriods.TriangleCompactifiedOrbitSpace) cuspPoint trivial
            (actualRegularSectionsTwoEquivInt.symm z)) := by
      apply Subtype.ext
      rw [Submodule.coe_smul,
        cuspTargetStalkEquivPeripheralPositive_globalGerm_two,
        actualRegularSectionsTwoEquivInt.apply_symm_apply]

/-- A nonzero degree-three regular integer coordinate has a cusp germ in the genuine actual
open-restriction-unit image. -/
theorem exists_ne_zero_cusp_global_germ_three_preimage :
    ∃ z : ℤ, z ≠ 0 ∧
      ∃ a : ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
          (RPositive 2).obj cuspPoint) : Type),
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map
            (restrictionUnitPositive 2).hom) a =
          (JStarRPositive 2).presheaf.germ
            (⊤ : Opens SpecialPeriods.TriangleCompactifiedOrbitSpace) cuspPoint trivial
            (actualRegularSectionsThreeEquivInt.symm z) := by
  obtain ⟨z, hz, a, ha⟩ :=
    exists_ne_zero_smul_mem_restrictionUnitCuspPeripheralEndomorphismPositive_range 2
      commonCharacterThreeCuspPeripheral
  refine ⟨z, hz, (sourceCuspStalkEquivPeripheralPositive 2).symm a, ?_⟩
  apply (cuspTargetStalkEquivPeripheralPositive 2
    (SpecialPeriods.Threefold.specialBaseCover.radius none)
    (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)).injective
  calc
    _ = restrictionUnitCuspPeripheralEndomorphismPositive 2
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _) a := rfl
    _ = z • commonCharacterThreeCuspPeripheral := ha
    _ = cuspTargetStalkEquivPeripheralPositive 2
          (SpecialPeriods.Threefold.specialBaseCover.radius none)
          (SpecialPeriods.Threefold.specialBaseCover.radius_pos none) (le_refl _)
          ((JStarRPositive 2).presheaf.germ
            (⊤ : Opens SpecialPeriods.TriangleCompactifiedOrbitSpace) cuspPoint trivial
            (actualRegularSectionsThreeEquivInt.symm z)) := by
      apply Subtype.ext
      rw [Submodule.coe_smul,
        cuspTargetStalkEquivPeripheralPositive_globalGerm_three,
        actualRegularSectionsThreeEquivInt.apply_symm_apply]

end W4W1.CenterCuspPositiveGlobalRange
