/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterCuspH1ExtensionRange
import W4W1.CenterCuspH1TargetStalk

/-!
# Actual cusp degree-one global germs

This CHARGED application owner gives the literal target stalk of the degree-one
open-restriction unit a geometric peripheral-invariant coordinate.  In that coordinate, the
cusp germ of an actual regular global section is its canonical integer multiple of the primitive
common character.  Combining this formula with the native cusp-specialization calculation
records that every such target germ has the correct actual specialization range.

The peripheral and native fixed subgroups have already been proved equal inside the same ambient
dual module; using the peripheral copy here retains the exact section-evaluation presentation and
avoids introducing a second transport into the global-germ formula.

This file computes only the target germ and its specialization range.  It does not identify
actual cusp pullback with the higher-direct-image stalk unit, prove that unit mono or iso, extend
a whole-base section, compute `E₂^{0,1}`, or construct a spectral sequence, convergence datum,
abutment, differential, filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterCuspH1GlobalGerms

open W4W1.CenterCuspH1ExtensionRange
open W4W1.CenterCuspH1RadiusComparison
open W4W1.CenterCuspH1TargetStalk
open W4W1.CenterCuspPuncturedMonodromy
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterCuspRadiusSections
open W4W1.CenterCuspRegularCoordinateDisc
open W4W1.CenterH1CuspSpecialization
open W4W1.CenterR1OpenRestriction
open W4W1.CenterRegularH1GlobalSectionsActual
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherComparisonActual
open W4W1.CenterRegularHigherMonodromy

attribute [local instance]
  SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
  W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction

/-- Actual restricted `R¹` radius sections evaluated in the geometric peripheral-fixed
coefficient subgroup. -/
def actualCuspRadiusPeripheralEvaluation
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    ActualCuspRadiusSections r →+ cuspPeripheralInvariantAddSubgroup :=
  (cuspRadiusSectionEvaluation r hr hrsmall).comp (comparisonOnCuspRadius r)

/-- Peripheral evaluation of actual restricted `R¹` radius sections is bijective. -/
theorem actualCuspRadiusPeripheralEvaluation_bijective
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    Function.Bijective (actualCuspRadiusPeripheralEvaluation r hr hrsmall) :=
  (cuspRadiusSectionEvaluation_bijective r hr hrsmall).comp
    (comparisonOnCuspRadius_bijective r)

/-- The target cusp stalk in the geometric peripheral-invariant coordinate. -/
def cuspTargetStalkEquivPeripheralInvariant
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat) JStarR1.obj cuspPoint) : Type) ≃+
      cuspPeripheralInvariantAddSubgroup :=
  (cuspTargetRadiusGermEquiv r hr hrsmall).symm.trans
    (AddEquiv.ofBijective (actualCuspRadiusPeripheralEvaluation r hr hrsmall)
      (actualCuspRadiusPeripheralEvaluation_bijective r hr hrsmall))

/-- Categorical form of the geometric peripheral-invariant target-stalk coordinate. -/
def cuspTargetPeripheralCoordinateOne
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    TopCat.Presheaf.stalk (C := AddCommGrpCat) JStarR1.obj cuspPoint ⟶
      AddCommGrpCat.of cuspPeripheralInvariantAddSubgroup :=
  (AddEquiv.toAddCommGrpIso
    (cuspTargetStalkEquivPeripheralInvariant r hr hrsmall)).hom

/-- The peripheral-invariant target-stalk coordinate is an isomorphism. -/
theorem cuspTargetPeripheralCoordinateOne_isIso
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    IsIso (cuspTargetPeripheralCoordinateOne r hr hrsmall) := by
  unfold cuspTargetPeripheralCoordinateOne
  infer_instance

/-- On a fixed cusp-radius representative, the target-stalk coordinate is the completed
peripheral radius evaluation. -/
theorem cuspTargetPeripheralCoordinateOne_germ
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : CuspTargetRadiusSections r) :
    cuspTargetPeripheralCoordinateOne r hr hrsmall
        (JStarR1.presheaf.germ (cuspCoordinateDisc r) cuspPoint
          (cuspPoint_mem_cuspCoordinateDisc hr) s) =
      actualCuspRadiusPeripheralEvaluation r hr hrsmall s := by
  have hgerm :
      JStarR1.presheaf.germ (cuspCoordinateDisc r) cuspPoint
          (cuspPoint_mem_cuspCoordinateDisc hr) s =
        cuspTargetRadiusGermEquiv r hr hrsmall s := rfl
  rw [hgerm]
  exact congrArg
    (AddEquiv.ofBijective (actualCuspRadiusPeripheralEvaluation r hr hrsmall)
      (actualCuspRadiusPeripheralEvaluation_bijective r hr hrsmall))
    ((cuspTargetRadiusGermEquiv r hr hrsmall).symm_apply_apply s)

/-- Restricting a geometric global section to a cusp radius and evaluating at the distinguished
component recovers its global invariant coefficient. -/
theorem cuspRadiusSectionEvaluation_globalRestriction
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : (((regularGeometricLocalSystem 0).obj.obj
      (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))) : Type)) :
    ((cuspRadiusSectionEvaluation r hr hrsmall
      ((regularGeometricLocalSystem 0).obj.map
        (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op s) :
        cuspPeripheralInvariantAddSubgroup) :
      Module.Dual ℤ (FibreHomology 1)) =
      (regularGeometricH1GlobalSectionsEquivInt s) • commonCharacterOne := by
  let _ : PathConnectedSpace W4W1.CenterRegularHigherComparison.CoverSource :=
    SpecialPeriods.Triangle.freeGroupCover_totalSpace_pathConnectedSpace
  change s.1 ⟨(cuspRadiusBase r hr).1, trivial⟩ = _
  rw [← PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients_apply
    W4W1.CenterRegularHigherComparison.coverProjection
    W4W1.CenterRegularHigherComparison.coverProjection_isQuotientCoveringMap s
    (cuspRadiusBase r hr).1]
  let phi : PrincipalCoverLocalSystem.invariantCoefficients
      (G := FreeGroup Bool) (M := Module.Dual ℤ (FibreHomology 1)) :=
    PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
      W4W1.CenterRegularHigherComparison.coverProjection
      W4W1.CenterRegularHigherComparison.coverProjection_isQuotientCoveringMap s
  have h := congrArg Subtype.val
    (regularGeometricH1InvariantCoefficientsEquivInt.symm_apply_apply phi)
  exact h.symm

/-- Pointwise naturality of the completed regular comparison between the top open and a cusp
radius. -/
theorem comparisonOnCuspRadius_globalRestriction
    (r : ℝ) (s : ActualRegularH1Sections) :
    (comparisonHomActual 0).hom.app (op (regularCuspCoordinateDisc r))
        ((restrictedRPositive 0).obj.map
          (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op s) =
      (regularGeometricLocalSystem 0).obj.map
          (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op
        ((comparisonHomActual 0).hom.app (op ⊤) s) := by
  have h := ConcreteCategory.congr_hom
    ((comparisonHomActual 0).hom.naturality
      (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op) s
  simpa only [ConcreteCategory.comp_apply] using h

/-- Peripheral evaluation of a top-open actual section agrees with evaluation after first
restricting its geometric comparison. -/
theorem actualCuspRadiusPeripheralEvaluation_globalRestriction
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : ActualRegularH1Sections) :
    actualCuspRadiusPeripheralEvaluation r hr hrsmall
        ((restrictedRPositive 0).obj.map
          (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op s) =
      cuspRadiusSectionEvaluation r hr hrsmall
        ((regularGeometricLocalSystem 0).obj.map
          (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op
            ((comparisonHomActual 0).hom.app (op ⊤) s)) := by
  rw [show actualCuspRadiusPeripheralEvaluation r hr hrsmall _ =
      cuspRadiusSectionEvaluation r hr hrsmall
        (comparisonOnCuspRadius r _) from rfl]
  have hcomparison :
      comparisonOnCuspRadius r
          ((restrictedRPositive 0).obj.map
            (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op s) =
        (comparisonHomActual 0).hom.app (op (regularCuspCoordinateDisc r))
          ((restrictedRPositive 0).obj.map
            (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op s) := rfl
  rw [hcomparison, comparisonOnCuspRadius_globalRestriction]

/-- The peripheral radius coordinate of an actual regular global section is its canonical
integer multiple of the primitive common character. -/
theorem actualCuspRadiusPeripheralEvaluation_globalRestriction_coe
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : ActualRegularH1Sections) :
    ((actualCuspRadiusPeripheralEvaluation r hr hrsmall
      ((restrictedRPositive 0).obj.map
        (homOfLE (show regularCuspCoordinateDisc r ≤ ⊤ from le_top)).op s) :
        cuspPeripheralInvariantAddSubgroup) : Module.Dual ℤ (FibreHomology 1)) =
      (actualRegularH1GlobalSectionsEquivInt s) • commonCharacterOne := by
  have h := congrArg Subtype.val
    (actualCuspRadiusPeripheralEvaluation_globalRestriction r hr hrsmall s)
  exact h.trans
    (cuspRadiusSectionEvaluation_globalRestriction r hr hrsmall
      (comparisonOnGlobalSections s))

/-- In the peripheral target-stalk coordinate, the global germ of an actual regular section is
its canonical integer multiple of the primitive common character. -/
theorem cuspTargetPeripheralCoordinateOne_globalGerm
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : ActualRegularH1Sections) :
    ((cuspTargetPeripheralCoordinateOne r hr hrsmall
      (JStarR1.presheaf.germ
        (⊤ : Opens W4W1.CenterR1OpenRestriction.Base) cuspPoint trivial s) :
        cuspPeripheralInvariantAddSubgroup) : Module.Dual ℤ (FibreHomology 1)) =
      (actualRegularH1GlobalSectionsEquivInt s) • commonCharacterOne := by
  let i : cuspCoordinateDisc r ⟶
      (⊤ : Opens W4W1.CenterR1OpenRestriction.Base) := homOfLE le_top
  have hgerm := JStarR1.presheaf.germ_res_apply i cuspPoint
    (cuspPoint_mem_cuspCoordinateDisc hr) s
  rw [← hgerm, cuspTargetPeripheralCoordinateOne_germ]
  exact actualCuspRadiusPeripheralEvaluation_globalRestriction_coe r hr hrsmall s

/-- Every actual regular global germ has a native cusp-filling specialization preimage in the
common ambient nearby-dual coordinate. -/
theorem cuspTargetPeripheralCoordinateOne_globalGerm_mem_specializationRange
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : ActualRegularH1Sections) :
    ((cuspTargetPeripheralCoordinateOne r hr hrsmall
      (JStarR1.presheaf.germ
        (⊤ : Opens W4W1.CenterR1OpenRestriction.Base) cuspPoint trivial s) :
        cuspPeripheralInvariantAddSubgroup) : Module.Dual ℤ (FibreHomology 1)) ∈
      LinearMap.range evaluatedCuspPullbackOne := by
  rw [cuspTargetPeripheralCoordinateOne_globalGerm]
  exact smul_commonCharacterOne_mem_evaluatedCuspPullback_range
    (actualRegularH1GlobalSectionsEquivInt s)

end W4W1.CenterCuspH1GlobalGerms
