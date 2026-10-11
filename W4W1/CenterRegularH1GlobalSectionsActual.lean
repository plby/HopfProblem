/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterRegularHigherComparisonActual

/-!
# Actual regular-locus degree-one global sections

This CHARGED production owner specializes the completed all-positive regular comparison to
degree one.  In the singular-homology coefficient convention used by that comparison, it proves
that the full contragredient invariant lattice is the primitive first-coordinate line, computes
the geometric local system's global sections, and transports that coordinate to global sections
of the actual restricted `R¹` sheaf.

This is a theorem only on the regular open.  It does not extend a section across a finite puncture
or the cusp, compute a whole-base `H⁰`, construct a Leray page or spectral sequence, or prove an
abutment or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterRegularH1GlobalSectionsActual

open W4W1.CenterRegularHigherMonodromy
open W4W1.CenterRegularHigherLocalSystem
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherComparisonActual

attribute [local instance]
  SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
  SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace
  W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction

attribute [local instance]
  TrianglePeriodFamilyHomologyAlgebra.cokernelQuotientModule
  TrianglePeriodFamilyHomologyAlgebra.kernelModule

/-- The primitive degree-one character selected by the common first homology coordinate. -/
def commonCharacterOne : Module.Dual ℤ (FibreHomology 1) :=
  PeriodFamily.FlatTorus.singularH1Equiv.toLinearMap.dualMap
    TrianglePeriodFamilyHomologyLattice.functionalOdd

/-- The primitive degree-one character annihilates the two-generator presentation map. -/
theorem commonCharacterOne_sourceDifference
    (x : FibreHomology 1 × FibreHomology 1) :
    commonCharacterOne (PeriodFamily.Homology.sourceDifference 1 x) = 0 := by
  change TrianglePeriodFamilyHomologyLattice.functionalOdd
    (PeriodFamily.FlatTorus.singularH1Equiv
      (PeriodFamily.Homology.sourceDifference 1 x)) = 0
  rw [PeriodFamily.HomologyDifference.sourceDifferenceOne_coordinates]
  rcases x with ⟨b, c⟩
  rw [TrianglePeriodFamilyHomologyLattice.deltaOne_apply]
  rfl

/-- The existing degree-one presentation quotient is exactly the first homology coordinate. -/
theorem cokernelOneEquiv_mk (a : FibreHomology 1) :
    PeriodFamily.HomologyDifference.cokernelOneEquiv
        (Submodule.Quotient.mk a) =
      PeriodFamily.FlatTorus.singularH1Equiv a 0 := by
  change TrianglePeriodFamilyHomologyLattice.cokernelOneEquiv
      (PeriodFamily.HomologyDifference.cokernelOneCoordinates
        (Submodule.Quotient.mk a)) = _
  change TrianglePeriodFamilyHomologyLattice.cokernelOneEquiv
      (Submodule.Quotient.mk (PeriodFamily.FlatTorus.singularH1Equiv a)) = _
  simp [TrianglePeriodFamilyHomologyLattice.cokernelOneEquiv]
  rfl

/-- The full integral invariant lattice in degree one is the primitive first-coordinate line. -/
theorem regularCohomologyOne_invariant_iff
    (phi : Module.Dual ℤ (FibreHomology 1)) :
    (∀ g, regularCohomologyRepresentation 1 g phi = phi) ↔
      ∃ z : ℤ, phi = z • commonCharacterOne := by
  rw [LinearRepresentation.freeGroup_invariant_iff]
  constructor
  · intro h
    have hann := (generators_fixed_iff_sourceDifference_annihilated 1 phi).mp h
    obtain ⟨z, hz⟩ := dual_eq_smul_quotientCoordinate
      (PeriodFamily.Homology.sourceDifference 1)
      PeriodFamily.HomologyDifference.cokernelOneEquiv phi hann
    refine ⟨z, ?_⟩
    apply LinearMap.ext
    intro a
    rw [hz]
    change z *
        PeriodFamily.HomologyDifference.cokernelOneEquiv (Submodule.Quotient.mk a) =
      z * commonCharacterOne a
    rw [cokernelOneEquiv_mk]
    rfl
  · rintro ⟨z, rfl⟩
    apply (generators_fixed_iff_sourceDifference_annihilated
      1 (z • commonCharacterOne)).mpr
    intro x
    simp only [LinearMap.smul_apply, smul_eq_mul, commonCharacterOne_sourceDifference, mul_zero]

/-- A marked homology class on which the common character takes the value one. -/
def commonCharacterOneWitness : FibreHomology 1 :=
  PeriodFamily.FlatTorus.singularH1Equiv.symm ![1, 0, 0, 0]

@[simp]
theorem commonCharacterOne_witness :
    commonCharacterOne commonCharacterOneWitness = 1 := by
  change TrianglePeriodFamilyHomologyLattice.functionalOdd
    (PeriodFamily.FlatTorus.singularH1Equiv
      (PeriodFamily.FlatTorus.singularH1Equiv.symm ![1, 0, 0, 0])) = 1
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Invariant coefficients of the singular-homology model for geometric `H¹` form `ℤ`. -/
def regularGeometricH1InvariantCoefficientsEquivInt :
    PrincipalCoverLocalSystem.invariantCoefficients
      (G := FreeGroup Bool) (M := Module.Dual ℤ (FibreHomology 1)) ≃+ ℤ := by
  refine
    { toFun := fun phi ↦ phi.1 commonCharacterOneWitness
      invFun := fun z ↦ ⟨z • commonCharacterOne, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro g
    change regularCohomologyRepresentation 1 g (z • commonCharacterOne) =
      z • commonCharacterOne
    exact (regularCohomologyOne_invariant_iff (z • commonCharacterOne)).mpr ⟨z, rfl⟩ g
  · intro phi
    obtain ⟨z, hz⟩ := (regularCohomologyOne_invariant_iff phi.1).mp phi.2
    have hzval : phi.1 commonCharacterOneWitness = z := by
      rw [hz]
      simp
    apply Subtype.ext
    change (phi.1 commonCharacterOneWitness) • commonCharacterOne = phi.1
    rw [hzval, hz]
  · intro z
    simp
  · intro a b
    simp

/-- Global sections of the exact geometric local-system target at predecessor `q = 0` form `ℤ`. -/
def regularGeometricH1GlobalSectionsEquivInt :
    (((regularGeometricLocalSystem 0).obj.obj
      (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))) : Type) ≃+ ℤ := by
  let _ : PathConnectedSpace
      SpecialPeriods.Triangle.freeGroupCover.TotalSpace :=
    SpecialPeriods.Triangle.freeGroupCover_totalSpace_pathConnectedSpace
  exact
    (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
      coverProjection coverProjection_isQuotientCoveringMap).trans
      regularGeometricH1InvariantCoefficientsEquivInt

/-- Global sections of the actual `R¹` restriction to the regular center patch. -/
abbrev ActualRegularH1Sections :=
  (((restrictedRPositive 0).obj.obj
    (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))) : Type)

/-- The completed actual comparison evaluated on the top regular open. -/
def comparisonOnGlobalSections :
    ActualRegularH1Sections →+
      (((regularGeometricLocalSystem 0).obj.obj
        (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))) : Type) :=
  ((comparisonHomActual 0).hom.app
    (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))).hom

/-- Actual regular-locus `R¹` global sections form the primitive integral line. -/
def actualRegularH1GlobalSectionsEquivInt : ActualRegularH1Sections ≃+ ℤ := by
  letI : IsIso (comparisonHomActual 0) := comparisonHomActual_isIso 0
  letI : IsIso (comparisonHomActual 0).hom := by
    change IsIso ((CategoryTheory.sheafToPresheaf _ _).map (comparisonHomActual 0))
    exact CategoryTheory.Functor.map_isIso _ (comparisonHomActual 0)
  exact
    (AddEquiv.ofBijective comparisonOnGlobalSections
      ((ConcreteCategory.isIso_iff_bijective
        ((comparisonHomActual 0).hom.app
          (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch)))).mp
            inferInstance)).trans
      regularGeometricH1GlobalSectionsEquivInt

end W4W1.CenterRegularH1GlobalSectionsActual
