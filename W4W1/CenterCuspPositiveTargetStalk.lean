/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Topology.Sheaves.CofinalNeighborhoodEvaluation
import W4W1.CenterCuspH1RadiusRestriction
import W4W1.CenterRegularHigherComparisonActual

/-!
# The actual positive-degree open-restriction target stalk at the cusp

This CHARGED adapter applies the released cusp cyclic-component calculation to the geometric
contragredient local system in every positive degree.  Evaluation on a distinguished lifted
component identifies sections over a small punctured cusp disc with the cusp-peripheral fixed
subgroup.  Radius restriction is bijective, both geometrically and after transport through the
actual regular higher-direct-image comparison.  Hence a fixed positive cusp disc represents the
stalk of `j_*j^*R^(q+1)` at the cusp.

This file computes only the open-restriction target stalk. It makes no source-stalk/unit
compatibility, unit-monicity, extension, Leray-page, spectral-sequence, convergence, abutment,
differential, filtration, or world-arrow claim.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace

namespace W4W1.CenterCuspPositiveTargetStalk

open TopCat.Sheaf.OpenRestriction
open W4W1.CenterCuspH1RadiusRestriction
open W4W1.CenterCuspPuncturedMonodromy
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterCuspRadiusRestriction
open W4W1.CenterCuspRadiusSections
open W4W1.CenterCuspRegularCoordinateDisc
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherComparisonActual
open W4W1.CenterRegularHigherLocalSystem
open W4W1.CenterRegularHigherMonodromy

attribute [local instance]
  SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
  SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.triangleRegularQuotientChartedSpace
  W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction

/-- Coefficients fixed by the positive cusp peripheral word in degree `q + 1`. -/
abbrev CuspPeripheralInvariantPositive (q : ℕ) :
    AddSubgroup (Module.Dual ℤ (FibreHomology (q + 1))) :=
  (regularCohomologyRepresentation (q + 1) cuspPeripheralWord).toLinearMap
    |>.fixedSubmodule.toAddSubgroup

/-- Membership in the positive-degree cusp-peripheral invariant subgroup is literal fixedness by
the free-group action used in the geometric local system. -/
theorem mem_cuspPeripheralInvariantPositive_iff
    (q : ℕ) (phi : Module.Dual ℤ (FibreHomology (q + 1))) :
    phi ∈ CuspPeripheralInvariantPositive q ↔ cuspPeripheralWord • phi = phi := by
  rfl

/-- Evaluation of a geometric positive-degree radius section on the distinguished lifted cusp
component. -/
def cuspRadiusSectionEvaluationPositive
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    PrincipalCoverLocalSystem.equivariantSections
        (M := Module.Dual ℤ (FibreHomology (q + 1)))
        W4W1.CenterCuspRadiusSections.coverProjection
        W4W1.CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
        (regularCuspCoordinateDisc r) →+
      CuspPeripheralInvariantPositive q :=
  (cuspRadiusCyclicComponentData r hr hrsmall).sectionEvaluation
    (CuspPeripheralInvariantPositive q) (mem_cuspPeripheralInvariantPositive_iff q)

/-- Positive-degree cusp-radius evaluation is bijective. -/
theorem cuspRadiusSectionEvaluationPositive_bijective
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    Function.Bijective (cuspRadiusSectionEvaluationPositive q r hr hrsmall) :=
  (cuspRadiusCyclicComponentData r hr hrsmall).sectionEvaluation_bijective
    (CuspPeripheralInvariantPositive q) (mem_cuspPeripheralInvariantPositive_iff q)

/-- Restriction from a larger positive small cusp radius to a smaller one is bijective on the
geometric positive-degree local-system sections. -/
theorem cuspRadiusRestrictionPositive_bijective
    (q : ℕ) {r' r : ℝ}
    (hr' : 0 < r') (hr : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrr : r' ≤ r) :
    Function.Bijective
      (PrincipalCoverLocalSystem.restrict
        (M := Module.Dual ℤ (FibreHomology (q + 1)))
        W4W1.CenterCuspRadiusSections.coverProjection
        W4W1.CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
        (regularCuspCoordinateDisc_mono hrr)) := by
  obtain ⟨g, c, hc, hbase, hg⟩ :=
    exists_commuting_component_transport hr' hr hr'small hrsmall hrr
  exact
    (cuspRadiusCyclicComponentData r' hr' hr'small).restrict_bijective_of_commuting_component_transport
      (cuspRadiusCyclicComponentData r hr hrsmall)
      (regularCuspCoordinateDisc_mono hrr) (CuspPeripheralInvariantPositive q)
      (mem_cuspPeripheralInvariantPositive_iff q) g c hc hbase hg

/-- Sections of the actual restricted `R^(q+1)` over a regular cusp coordinate disc. -/
abbrev ActualCuspRadiusSectionsPositive (q : ℕ) (r : ℝ) :=
  (((restrictedRPositive q).obj.obj (op (regularCuspCoordinateDisc r))) : Type)

/-- The completed actual positive-degree regular comparison on a cusp coordinate disc. -/
def comparisonOnCuspRadiusPositive (q : ℕ) (r : ℝ) :
    ActualCuspRadiusSectionsPositive q r →+
      PrincipalCoverLocalSystem.equivariantSections
        (M := Module.Dual ℤ (FibreHomology (q + 1)))
        W4W1.CenterCuspRadiusSections.coverProjection
        W4W1.CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
        (regularCuspCoordinateDisc r) :=
  ((comparisonHomActual q).hom.app (op (regularCuspCoordinateDisc r))).hom

/-- The actual positive-degree regular comparison is bijective on every cusp coordinate disc. -/
theorem comparisonOnCuspRadiusPositive_bijective (q : ℕ) (r : ℝ) :
    Function.Bijective (comparisonOnCuspRadiusPositive q r) := by
  letI : IsIso (comparisonHomActual q) := comparisonHomActual_isIso q
  letI : IsIso (comparisonHomActual q).hom := by
    change IsIso ((CategoryTheory.sheafToPresheaf _ _).map (comparisonHomActual q))
    exact CategoryTheory.Functor.map_isIso _ (comparisonHomActual q)
  exact
    (ConcreteCategory.isIso_iff_bijective
      ((comparisonHomActual q).hom.app (op (regularCuspCoordinateDisc r)))).mp inferInstance

/-- Actual restricted positive-degree radius sections evaluated in the cusp-peripheral fixed
coordinate. -/
def actualCuspRadiusEvaluationPositive
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    ActualCuspRadiusSectionsPositive q r →+ CuspPeripheralInvariantPositive q :=
  (cuspRadiusSectionEvaluationPositive q r hr hrsmall).comp
    (comparisonOnCuspRadiusPositive q r)

/-- Peripheral evaluation of actual restricted positive-degree radius sections is bijective. -/
theorem actualCuspRadiusEvaluationPositive_bijective
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    Function.Bijective (actualCuspRadiusEvaluationPositive q r hr hrsmall) :=
  (cuspRadiusSectionEvaluationPositive_bijective q r hr hrsmall).comp
    (comparisonOnCuspRadiusPositive_bijective q r)

/-- Restriction between actual positive-degree regular cusp-radius sections is bijective. -/
theorem actualCuspRadiusRestrictionPositive_bijective
    (q : ℕ) {r' r : ℝ}
    (hr' : 0 < r') (hr : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrr : r' ≤ r) :
    Function.Bijective
      ((restrictedRPositive q).obj.map
        (homOfLE (regularCuspCoordinateDisc_mono hrr)).op) := by
  apply (Function.Bijective.of_comp_iff'
    (comparisonOnCuspRadiusPositive_bijective q r') _).mp
  change Function.Bijective
    (((restrictedRPositive q).obj.map
      (homOfLE (regularCuspCoordinateDisc_mono hrr)).op ≫
        (comparisonHomActual q).hom.app
          (op (regularCuspCoordinateDisc r'))).hom)
  rw [(comparisonHomActual q).hom.naturality
    (homOfLE (regularCuspCoordinateDisc_mono hrr)).op]
  exact (cuspRadiusRestrictionPositive_bijective q
    hr' hr hr'small hrsmall hrr).comp
      (comparisonOnCuspRadiusPositive_bijective q r)

/-- Extension back to the compactified base of the actual regular restriction in degree
`q + 1`. -/
abbrev JStarRPositive (q : ℕ) : TopCat.Sheaf AddCommGrpCat
    (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace) :=
  (nearbyExtension W4W1.CenterHigherNearbyUnit.regularOpen).obj (RPositive q)

/-- Sections of the actual open-restriction target over an ambient cusp coordinate disc. -/
abbrev CuspTargetRadiusSectionsPositive (q : ℕ) (r : ℝ) :=
  ((JStarRPositive q).obj.obj (op (cuspCoordinateDisc r)) : Type)

/-- The peripheral coordinate on the actual positive-degree open-restriction target over a
small cusp disc. -/
def cuspTargetRadiusEvaluationPositive
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    CuspTargetRadiusSectionsPositive q r →+ CuspPeripheralInvariantPositive q :=
  actualCuspRadiusEvaluationPositive q r hr hrsmall

/-- The positive-degree target radius coordinate is bijective. -/
theorem cuspTargetRadiusEvaluationPositive_bijective
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    Function.Bijective (cuspTargetRadiusEvaluationPositive q r hr hrsmall) :=
  actualCuspRadiusEvaluationPositive_bijective q r hr hrsmall

/-- Restriction between actual positive-degree open-restriction target sections on nested small
cusp discs is bijective. -/
theorem cuspTargetRadiusRestrictionPositive_bijective
    (q : ℕ) {r' r : ℝ}
    (hr' : 0 < r') (hr : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrr : r' ≤ r) :
    Function.Bijective
      ((JStarRPositive q).obj.map (homOfLE (cuspCoordinateDisc_mono hrr)).op) := by
  exact actualCuspRadiusRestrictionPositive_bijective q hr' hr hr'small hrsmall hrr

/-- Germs from any fixed positive small cusp coordinate disc represent the positive-degree target
cusp stalk. -/
theorem cuspTargetRadiusGermPositive_isIso
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    IsIso ((JStarRPositive q).presheaf.germ (cuspCoordinateDisc r) cuspPoint
      (cuspPoint_mem_cuspCoordinateDisc hr)) := by
  apply TopCat.Presheaf.germ_isIso_of_cofinal_restriction
  intro V hcV
  obtain ⟨s, hs, hsmax, hsV⟩ := exists_cuspCoordinateDisc_subset V hcV
  let t := min s r
  have ht : 0 < t := lt_min hs hr
  have hts : t ≤ s := min_le_left _ _
  have htr : t ≤ r := min_le_right _ _
  refine ⟨cuspCoordinateDisc t,
    (cuspCoordinateDisc_mono hts).trans hsV,
    cuspPoint_mem_cuspCoordinateDisc ht,
    cuspCoordinateDisc_mono htr, ?_⟩
  exact cuspTargetRadiusRestrictionPositive_bijective q ht hr
    (hts.trans hsmax.le) hrsmall htr

/-- The germ map from a fixed positive small cusp radius as an additive equivalence. -/
def cuspTargetRadiusGermEquivPositive
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    CuspTargetRadiusSectionsPositive q r ≃+
      ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
        (JStarRPositive q).obj cuspPoint) : Type) := by
  letI := cuspTargetRadiusGermPositive_isIso q r hr hrsmall
  exact (asIso ((JStarRPositive q).presheaf.germ (cuspCoordinateDisc r) cuspPoint
    (cuspPoint_mem_cuspCoordinateDisc hr))).addCommGroupIsoToAddEquiv

/-- The actual positive-degree target cusp stalk in the cusp-peripheral invariant coordinate. -/
def cuspTargetStalkEquivPeripheralPositive
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
      (JStarRPositive q).obj cuspPoint) : Type) ≃+
      CuspPeripheralInvariantPositive q := by
  exact (cuspTargetRadiusGermEquivPositive q r hr hrsmall).symm.trans
    (AddEquiv.ofBijective (cuspTargetRadiusEvaluationPositive q r hr hrsmall)
      (cuspTargetRadiusEvaluationPositive_bijective q r hr hrsmall))

/-- In the target-stalk coordinate, a fixed-radius germ is evaluated by the peripheral radius
coordinate. -/
theorem cuspTargetStalkEquivPeripheralPositive_germ
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : CuspTargetRadiusSectionsPositive q r) :
    cuspTargetStalkEquivPeripheralPositive q r hr hrsmall
        ((JStarRPositive q).presheaf.germ (cuspCoordinateDisc r) cuspPoint
          (cuspPoint_mem_cuspCoordinateDisc hr) s) =
      cuspTargetRadiusEvaluationPositive q r hr hrsmall s := by
  have hgerm :
      (JStarRPositive q).presheaf.germ (cuspCoordinateDisc r) cuspPoint
          (cuspPoint_mem_cuspCoordinateDisc hr) s =
        cuspTargetRadiusGermEquivPositive q r hr hrsmall s := rfl
  rw [hgerm]
  exact congrArg
    (AddEquiv.ofBijective (cuspTargetRadiusEvaluationPositive q r hr hrsmall)
      (cuspTargetRadiusEvaluationPositive_bijective q r hr hrsmall))
    ((cuspTargetRadiusGermEquivPositive q r hr hrsmall).symm_apply_apply s)

end W4W1.CenterCuspPositiveTargetStalk
