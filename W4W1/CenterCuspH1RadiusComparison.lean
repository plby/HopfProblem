/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterCuspH1MonodromyBridge
import W4W1.CenterR1OpenRestriction

/-!
# Actual degree-one target sections on cusp coordinate discs

This CHARGED adapter composes the completed actual regular-locus `R¹` comparison with the
bijective cusp-radius evaluation. The resulting coordinate identifies sections of the actual
restricted `R¹`, equivalently sections of `j_*j^*R¹` on each positive sufficiently small ambient
cusp disc, with the native cusp-monodromy fixed submodule. Via the actual cusp-filling universal
coefficient calculation, it also records an additive equivalence with native cusp-filling
cohomology.

These are objectwise radius calculations. This file proves no compatibility with restriction
between independently chosen radii, no cusp-stalk or open-unit comparison, no extension of a
whole-base section, no Leray-page coordinate, and no spectral sequence, convergence datum,
abutment, differential, filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterCuspH1RadiusComparison

open W4W1.CenterCuspH1MonodromyBridge
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterCuspRadiusSections
open W4W1.CenterCuspRegularCoordinateDisc
open W4W1.CenterH1CuspSpecialization
open W4W1.CenterR1OpenRestriction
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherComparisonActual
open W4W1.CenterRegularHigherLocalSystem
open W4W1.CenterRegularHigherMonodromy

attribute [local instance]
  W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction

/-- The native fixed submodule of actual cusp homology monodromy. -/
abbrev NativeCuspInvariant := cuspMonodromyOne.dualMap.fixedSubmodule

/-- The geometric peripheral-fixed section target is additively equivalent to the native cusp
invariant submodule by the identity on ambient coefficients. -/
def peripheralInvariantEquivNative :
    cuspPeripheralInvariantAddSubgroup ≃+ NativeCuspInvariant where
  toFun phi :=
    ⟨phi.1, (mem_cuspPeripheralInvariantAddSubgroup_iff_native phi.1).mp phi.2⟩
  invFun phi :=
    ⟨phi.1, (mem_cuspPeripheralInvariantAddSubgroup_iff_native phi.1).mpr phi.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Evaluation of a geometric degree-one radius section in native cusp-invariant coordinates. -/
def cuspRadiusNativeEvaluation
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    PrincipalCoverLocalSystem.equivariantSections
        (M := Module.Dual ℤ (FibreHomology 1))
        W4W1.CenterCuspRadiusSections.coverProjection
        W4W1.CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
        (regularCuspCoordinateDisc r) →+
      NativeCuspInvariant :=
  peripheralInvariantEquivNative.toAddMonoidHom.comp
    (cuspRadiusSectionEvaluation r hr hrsmall)

/-- Native-coordinate evaluation of geometric radius sections is bijective. -/
theorem cuspRadiusNativeEvaluation_bijective
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    Function.Bijective (cuspRadiusNativeEvaluation r hr hrsmall) :=
  peripheralInvariantEquivNative.bijective.comp
    (cuspRadiusSectionEvaluation_bijective r hr hrsmall)

/-- Sections of the actual restricted `R¹` over a regular cusp coordinate disc. -/
abbrev ActualCuspRadiusSections (r : ℝ) :=
  (((restrictedRPositive 0).obj.obj (op (regularCuspCoordinateDisc r))) : Type)

/-- The completed actual regular comparison evaluated on a cusp coordinate disc. -/
def comparisonOnCuspRadius (r : ℝ) :
    ActualCuspRadiusSections r →+
      PrincipalCoverLocalSystem.equivariantSections
        (M := Module.Dual ℤ (FibreHomology 1))
        W4W1.CenterCuspRadiusSections.coverProjection
        W4W1.CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
        (regularCuspCoordinateDisc r) :=
  ((comparisonHomActual 0).hom.app (op (regularCuspCoordinateDisc r))).hom

/-- The actual regular comparison is bijective on every cusp coordinate disc. -/
theorem comparisonOnCuspRadius_bijective (r : ℝ) :
    Function.Bijective (comparisonOnCuspRadius r) := by
  letI : IsIso (comparisonHomActual 0) := comparisonHomActual_isIso 0
  letI : IsIso (comparisonHomActual 0).hom := by
    change IsIso ((CategoryTheory.sheafToPresheaf _ _).map (comparisonHomActual 0))
    exact CategoryTheory.Functor.map_isIso _ (comparisonHomActual 0)
  exact
    (ConcreteCategory.isIso_iff_bijective
      ((comparisonHomActual 0).hom.app (op (regularCuspCoordinateDisc r)))).mp inferInstance

/-- Actual restricted `R¹` radius sections evaluated in native cusp-invariant coordinates. -/
def actualCuspRadiusEvaluation
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    ActualCuspRadiusSections r →+ NativeCuspInvariant :=
  (cuspRadiusNativeEvaluation r hr hrsmall).comp (comparisonOnCuspRadius r)

/-- Native-coordinate evaluation of actual restricted `R¹` radius sections is bijective. -/
theorem actualCuspRadiusEvaluation_bijective
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    Function.Bijective (actualCuspRadiusEvaluation r hr hrsmall) :=
  (cuspRadiusNativeEvaluation_bijective r hr hrsmall).comp
    (comparisonOnCuspRadius_bijective r)

/-- Native cusp-monodromy invariants are additively equivalent to actual cusp-filling
degree-one cohomology. -/
def nativeCuspInvariantEquivCuspCohomology :
    NativeCuspInvariant ≃+ CuspCohomologyOne :=
  cuspCohomologyIsoInvariants.addCommGroupIsoToAddEquiv.symm

/-- Objectwise, actual restricted `R¹` sections on a positive small cusp disc are additively
equivalent to actual cusp-filling degree-one cohomology. -/
def actualCuspRadiusSectionsEquivCuspCohomology
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    ActualCuspRadiusSections r ≃+ CuspCohomologyOne :=
  (AddEquiv.ofBijective (actualCuspRadiusEvaluation r hr hrsmall)
    (actualCuspRadiusEvaluation_bijective r hr hrsmall)).trans
      nativeCuspInvariantEquivCuspCohomology

/-- Sections of the actual open-restriction target `j_*j^*R¹` on an ambient cusp coordinate
disc. -/
abbrev CuspTargetRadiusSections (r : ℝ) :=
  ((JStarR1.obj.obj (op (cuspCoordinateDisc r))) : Type)

/-- The same native invariant coordinate, written on the actual open-restriction target. -/
def cuspTargetRadiusEvaluation
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    CuspTargetRadiusSections r →+ NativeCuspInvariant :=
  actualCuspRadiusEvaluation r hr hrsmall

/-- Native-coordinate evaluation of the actual open-restriction target is bijective on every
positive small cusp coordinate disc. -/
theorem cuspTargetRadiusEvaluation_bijective
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    Function.Bijective (cuspTargetRadiusEvaluation r hr hrsmall) :=
  actualCuspRadiusEvaluation_bijective r hr hrsmall

/-- Objectwise, sections of `j_*j^*R¹` on a positive small cusp disc are additively equivalent
to actual cusp-filling degree-one cohomology. -/
def cuspTargetRadiusSectionsEquivCuspCohomology
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    CuspTargetRadiusSections r ≃+ CuspCohomologyOne :=
  (AddEquiv.ofBijective (cuspTargetRadiusEvaluation r hr hrsmall)
    (cuspTargetRadiusEvaluation_bijective r hr hrsmall)).trans
      nativeCuspInvariantEquivCuspCohomology

end W4W1.CenterCuspH1RadiusComparison
