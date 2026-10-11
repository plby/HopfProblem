/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterCuspPositiveTargetStalk

/-!
# Positive-degree regular global germs at the cusp

The actual regular comparison transports the primitive degree-two and degree-three global
coordinates to the corresponding geometric local systems.  Evaluation on the distinguished
lifted component of a small punctured cusp disc then shows that the germ of a regular global
section is its integer coordinate times the primitive common character.

This file computes only the target-stalk coordinates of regular global germs.  It asserts no
source-stalk comparison, unit monicity or surjectivity, extension across a puncture, global
section on the compactified base, Leray-page coordinate, spectral sequence, convergence,
abutment, differential, filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterCuspPositiveGlobalGerms

open W4W1.CenterCuspPositiveTargetStalk
open W4W1.CenterCuspPuncturedMonodromy
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterCuspRadiusSections
open W4W1.CenterCuspRegularCoordinateDisc
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherComparisonActual
open W4W1.CenterRegularHigherLocalSystem
open W4W1.CenterRegularHigherMonodromy

attribute [local instance]
  SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
  SpecialPeriods.Triangle.freeGroupCover_totalSpace_pathConnectedSpace
  W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction

/-- Global sections of the actual regular restriction in degree two. -/
abbrev ActualRegularSectionsTwo :=
  (((restrictedRPositive 1).obj.obj
    (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))) : Type)

/-- The primitive integral coordinate on actual regular degree-two global sections. -/
def actualRegularSectionsTwoEquivInt : ActualRegularSectionsTwo ≃ₗ[ℤ] ℤ := by
  letI : IsIso comparisonHomTwo := comparisonHomTwo_isIso
  letI : IsIso comparisonHomTwo.hom := by
    change IsIso ((CategoryTheory.sheafToPresheaf _ _).map comparisonHomTwo)
    exact CategoryTheory.Functor.map_isIso _ comparisonHomTwo
  exact
    ((AddEquiv.ofBijective
      ((comparisonHomTwo.hom.app
        (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))).hom)
      ((ConcreteCategory.isIso_iff_bijective
        (comparisonHomTwo.hom.app
          (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch)))).mp inferInstance)).trans
      regularGeometricH2GlobalSectionsEquivInt).toIntLinearEquiv

/-- Global sections of the actual regular restriction in degree three. -/
abbrev ActualRegularSectionsThree :=
  (((restrictedRPositive 2).obj.obj
    (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))) : Type)

/-- The primitive integral coordinate on actual regular degree-three global sections. -/
def actualRegularSectionsThreeEquivInt : ActualRegularSectionsThree ≃ₗ[ℤ] ℤ := by
  letI : IsIso comparisonHomThree := comparisonHomThree_isIso
  letI : IsIso comparisonHomThree.hom := by
    change IsIso ((CategoryTheory.sheafToPresheaf _ _).map comparisonHomThree)
    exact CategoryTheory.Functor.map_isIso _ comparisonHomThree
  exact
    ((AddEquiv.ofBijective
      ((comparisonHomThree.hom.app
        (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))).hom)
      ((ConcreteCategory.isIso_iff_bijective
        (comparisonHomThree.hom.app
          (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch)))).mp inferInstance)).trans
      regularGeometricH3GlobalSectionsEquivInt).toIntLinearEquiv

/-- Restricting a geometric positive-degree global section to a cusp radius and evaluating on
the distinguished component recovers its invariant coefficient. -/
theorem cuspRadiusSectionEvaluationPositive_globalRestriction
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : (((regularGeometricLocalSystem q).obj.obj
      (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))) : Type)) :
    ((cuspRadiusSectionEvaluationPositive q r hr hrsmall
      ((regularGeometricLocalSystem q).obj.map
        (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op s) :
        CuspPeripheralInvariantPositive q) :
      Module.Dual ℤ (FibreHomology (q + 1))) =
      (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap s :
          Module.Dual ℤ (FibreHomology (q + 1))) := by
  let _ : PathConnectedSpace W4W1.CenterRegularHigherComparison.CoverSource :=
    SpecialPeriods.Triangle.freeGroupCover_totalSpace_pathConnectedSpace
  change s.1 ⟨(cuspRadiusBase r hr).1, trivial⟩ = _
  exact (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients_apply
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap s
    (cuspRadiusBase r hr).1).symm

/-- Pointwise naturality of the actual positive-degree comparison between the top regular open
and a cusp radius. -/
theorem comparisonOnCuspRadiusPositive_globalRestriction
    (q : ℕ) (r : ℝ)
    (s : (((restrictedRPositive q).obj.obj
      (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))) : Type)) :
    (comparisonHomActual q).hom.app (op (regularCuspCoordinateDisc r))
        ((restrictedRPositive q).obj.map
          (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op s) =
      (regularGeometricLocalSystem q).obj.map
          (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op
        ((comparisonHomActual q).hom.app (op ⊤) s) := by
  have h := ConcreteCategory.congr_hom
    ((comparisonHomActual q).hom.naturality
      (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op) s
  simpa only [ConcreteCategory.comp_apply] using h

/-- The peripheral radius coordinate of an actual regular global section is its geometric
invariant coefficient. -/
theorem actualCuspRadiusEvaluationPositive_globalRestriction
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : (((restrictedRPositive q).obj.obj
      (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))) : Type)) :
    ((actualCuspRadiusEvaluationPositive q r hr hrsmall
      ((restrictedRPositive q).obj.map
        (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op s) :
        CuspPeripheralInvariantPositive q) :
      Module.Dual ℤ (FibreHomology (q + 1))) =
      (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap
        ((comparisonHomActual q).hom.app (op ⊤) s) :
          Module.Dual ℤ (FibreHomology (q + 1))) := by
  rw [show actualCuspRadiusEvaluationPositive q r hr hrsmall _ =
      cuspRadiusSectionEvaluationPositive q r hr hrsmall
        (comparisonOnCuspRadiusPositive q r _) from rfl]
  have hcomparison :
      comparisonOnCuspRadiusPositive q r
          ((restrictedRPositive q).obj.map
            (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op s) =
        (comparisonHomActual q).hom.app (op (regularCuspCoordinateDisc r))
          ((restrictedRPositive q).obj.map
            (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op s) := rfl
  rw [hcomparison, comparisonOnCuspRadiusPositive_globalRestriction]
  exact cuspRadiusSectionEvaluationPositive_globalRestriction q r hr hrsmall
    ((comparisonHomActual q).hom.app (op ⊤) s)

/-- In the actual target-stalk coordinate, the global germ of a regular positive-degree section
is its geometric invariant coefficient. -/
theorem cuspTargetStalkEquivPeripheralPositive_globalGerm
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : (((restrictedRPositive q).obj.obj
      (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))) : Type)) :
    ((cuspTargetStalkEquivPeripheralPositive q r hr hrsmall
      ((JStarRPositive q).presheaf.germ
        (⊤ : Opens SpecialPeriods.TriangleCompactifiedOrbitSpace) cuspPoint trivial s) :
        CuspPeripheralInvariantPositive q) :
      Module.Dual ℤ (FibreHomology (q + 1))) =
      (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap
        ((comparisonHomActual q).hom.app (op ⊤) s) :
          Module.Dual ℤ (FibreHomology (q + 1))) := by
  let i : cuspCoordinateDisc r ⟶
      (⊤ : Opens SpecialPeriods.TriangleCompactifiedOrbitSpace) := homOfLE le_top
  have hgerm := (JStarRPositive q).presheaf.germ_res_apply i cuspPoint
    (cuspPoint_mem_cuspCoordinateDisc hr) s
  rw [← hgerm, cuspTargetStalkEquivPeripheralPositive_germ]
  exact actualCuspRadiusEvaluationPositive_globalRestriction q r hr hrsmall s

/-- In degree two, the target cusp germ is the regular integer coordinate times the primitive
common character. -/
theorem cuspTargetStalkEquivPeripheralPositive_globalGerm_two
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : ActualRegularSectionsTwo) :
    ((cuspTargetStalkEquivPeripheralPositive 1 r hr hrsmall
      ((JStarRPositive 1).presheaf.germ
        (⊤ : Opens SpecialPeriods.TriangleCompactifiedOrbitSpace) cuspPoint trivial s) :
        CuspPeripheralInvariantPositive 1) : Module.Dual ℤ (FibreHomology 2)) =
      (actualRegularSectionsTwoEquivInt s) • commonCharacterTwo := by
  rw [cuspTargetStalkEquivPeripheralPositive_globalGerm]
  let phi := PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap
    ((comparisonHomActual 1).hom.app (op ⊤) s)
  have hphi := regularGeometricH2InvariantCoefficientsEquivInt.symm_apply_apply phi
  apply_fun Subtype.val at hphi
  exact hphi.symm

/-- In degree three, the target cusp germ is the regular integer coordinate times the primitive
common character. -/
theorem cuspTargetStalkEquivPeripheralPositive_globalGerm_three
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : ActualRegularSectionsThree) :
    ((cuspTargetStalkEquivPeripheralPositive 2 r hr hrsmall
      ((JStarRPositive 2).presheaf.germ
        (⊤ : Opens SpecialPeriods.TriangleCompactifiedOrbitSpace) cuspPoint trivial s) :
        CuspPeripheralInvariantPositive 2) : Module.Dual ℤ (FibreHomology 3)) =
      (actualRegularSectionsThreeEquivInt s) • commonCharacterThree := by
  rw [cuspTargetStalkEquivPeripheralPositive_globalGerm]
  let phi := PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap
    ((comparisonHomActual 2).hom.app (op ⊤) s)
  have hphi := regularGeometricH3InvariantCoefficientsEquivInt.symm_apply_apply phi
  apply_fun Subtype.val at hphi
  exact hphi.symm

end W4W1.CenterCuspPositiveGlobalGerms
