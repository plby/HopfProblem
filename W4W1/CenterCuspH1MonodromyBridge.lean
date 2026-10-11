/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterCuspRadiusSections
import W4W1.CenterH1CuspSpecialization

/-!
# Peripheral and native degree-one cusp monodromy

The positive peripheral word computed in the regular free-group cover acts contragrediently on
degree-one coefficients by the algebraic dual of the actual cusp-filling monodromy. This CHARGED
bridge identifies the two endomorphisms and their fixed subgroups exactly, in the singular-homology
coefficient convention used by the completed regular comparison.

It constructs no section evaluation, cusp-stalk comparison, open-restriction compatibility,
whole-base section, Leray-page coordinate, spectral sequence, convergence datum, abutment,
differential, filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section



namespace W4W1.CenterCuspH1MonodromyBridge

open W4W1.CenterCuspPuncturedMonodromy
open W4W1.CenterCuspRadiusSections
open W4W1.CenterH1CuspSpecialization
open W4W1.CenterRegularHigherMonodromy

/-- The inverse positive free-group peripheral word maps to the triangle cusp generator. -/
theorem sourceFreeTriangleHom_cuspPeripheralWord_inv :
    PeriodFamily.Meridians.sourceFreeTriangleHom cuspPeripheralWord⁻¹ =
      SpecialPeriods.triangleCuspGenerator := by
  simp [cuspPeripheralWord, SpecialPeriods.triangleCuspGenerator,
    PeriodFamily.Meridians.compatibleMeridianGenerator]

/-- On degree-one homology, the inverse positive peripheral word acts by the actual cusp
monodromy. -/
theorem regularHomologyRepresentation_cuspPeripheralWord_inv :
    (regularHomologyRepresentation 1 cuspPeripheralWord⁻¹).toLinearMap =
      cuspMonodromyOne := by
  unfold regularHomologyRepresentation cuspMonodromyOne
  change
    (PeriodFamily.Homology.triangleHomologyEquiv
      (PeriodFamily.Meridians.sourceFreeTriangleHom cuspPeripheralWord⁻¹) 1).toLinearMap = _
  rw [sourceFreeTriangleHom_cuspPeripheralWord_inv]
  exact (PeriodFamily.Boundary.Cusp.monodromyHomology_triangle 1).symm

/-- The geometric contragredient action of the positive peripheral word is the algebraic dual of
actual cusp monodromy. -/
theorem regularCohomologyRepresentation_cuspPeripheralWord
    (phi : Module.Dual ℤ (FibreHomology 1)) :
    regularCohomologyRepresentation 1 cuspPeripheralWord phi =
      cuspMonodromyOne.dualMap phi := by
  rw [regularCohomologyRepresentation, LinearRepresentation.contragredient]
  change (regularHomologyRepresentation 1 cuspPeripheralWord⁻¹).dualMap phi = _
  apply LinearMap.ext
  intro x
  change phi (regularHomologyRepresentation 1 cuspPeripheralWord⁻¹ x) =
    phi (cuspMonodromyOne x)
  exact congrArg phi
    (LinearMap.congr_fun regularHomologyRepresentation_cuspPeripheralWord_inv x)

/-- The geometric peripheral fixed submodule is literally the native cusp-monodromy fixed
submodule. -/
theorem cuspPeripheral_fixedSubmodule_eq_cuspMonodromy_fixedSubmodule :
    (regularCohomologyRepresentation 1 cuspPeripheralWord).toLinearMap.fixedSubmodule =
      cuspMonodromyOne.dualMap.fixedSubmodule := by
  ext phi
  change regularCohomologyRepresentation 1 cuspPeripheralWord phi = phi ↔
    cuspMonodromyOne.dualMap phi = phi
  rw [regularCohomologyRepresentation_cuspPeripheralWord]

/-- Membership in the section-evaluation target is exactly native cusp-monodromy fixedness. -/
theorem mem_cuspPeripheralInvariantAddSubgroup_iff_native
    (phi : Module.Dual ℤ (FibreHomology 1)) :
    phi ∈ cuspPeripheralInvariantAddSubgroup ↔
      phi ∈ cuspMonodromyOne.dualMap.fixedSubmodule := by
  change regularCohomologyRepresentation 1 cuspPeripheralWord phi = phi ↔
    cuspMonodromyOne.dualMap phi = phi
  rw [regularCohomologyRepresentation_cuspPeripheralWord]

/-- Additively, the cusp-radius section target and native cusp invariant submodule are equal. -/
theorem cuspPeripheralInvariantAddSubgroup_eq_native :
    cuspPeripheralInvariantAddSubgroup =
      cuspMonodromyOne.dualMap.fixedSubmodule.toAddSubgroup := by
  ext phi
  exact mem_cuspPeripheralInvariantAddSubgroup_iff_native phi

end W4W1.CenterCuspH1MonodromyBridge
