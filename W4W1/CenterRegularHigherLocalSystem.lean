/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterRegularHigherMonodromy
import W4W1.CenterRegularH1LocalSystem

/-!
# Geometric higher local systems on the regular center base

This CHARGED production owner applies the existing principal-cover construction to the actual
degree-two and degree-three contragredient monodromy.  It computes invariant coefficients and
global sections, but does not identify either sheaf with a derived higher direct image.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open Set Topology

namespace W4W1.CenterRegularHigherLocalSystem

open Opposite
open SpecialPeriods
open W4W1.CenterRegularHigherMonodromy

attribute [local instance] Triangle.discreteFreeGroup Triangle.discreteFreeGroup_discrete
attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace

/-- The distributive action underlying higher contragredient monodromy. -/
@[instance_reducible]
def regularCohomologyAction (n : ℕ) :
    DistribMulAction (FreeGroup Bool) (Module.Dual ℤ (FibreHomology n)) where
  smul g phi := regularCohomologyRepresentation n g phi
  one_smul phi := by
    change regularCohomologyRepresentation n 1 phi = phi
    rw [map_one]
    rfl
  mul_smul g h phi := by
    change regularCohomologyRepresentation n (g * h) phi = _
    rw [map_mul]
    rfl
  smul_zero g := (regularCohomologyRepresentation n g).map_zero
  smul_add g phi psi := (regularCohomologyRepresentation n g).map_add phi psi

attribute [local instance] regularCohomologyAction

/-- The representation-defined geometric degree-two local system. -/
def regularGeometricH2LocalSystem :
    TopCat.Sheaf AddCommGrpCat (TopCat.of Threefold.regularPatch) :=
  PrincipalCoverLocalSystem.sheaf
    (M := Module.Dual ℤ (FibreHomology 2))
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap

/-- The representation-defined geometric degree-three local system. -/
def regularGeometricH3LocalSystem :
    TopCat.Sheaf AddCommGrpCat (TopCat.of Threefold.regularPatch) :=
  PrincipalCoverLocalSystem.sheaf
    (M := Module.Dual ℤ (FibreHomology 3))
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap

def commonCharacterTwoWitness : FibreHomology 2 :=
  PeriodFamily.FlatTorus.singularH2Coordinates.symm ![0, 0, 0, 1, 0, 0]

def commonCharacterThreeWitness : FibreHomology 3 :=
  PeriodFamily.FlatTorus.singularH3Coordinates.symm ![1, 0, 0, 0]

@[simp]
theorem commonCharacterTwo_witness :
    commonCharacterTwo commonCharacterTwoWitness = 1 := by
  change TrianglePeriodFamilyHomologyLattice.functionalTwo
    (PeriodFamily.FlatTorus.singularH2Coordinates
      (PeriodFamily.FlatTorus.singularH2Coordinates.symm ![0, 0, 0, 1, 0, 0])) = 1
  rw [LinearEquiv.apply_symm_apply,
    TrianglePeriodFamilyHomologyLattice.functionalTwo_apply]
  decide

@[simp]
theorem commonCharacterThree_witness :
    commonCharacterThree commonCharacterThreeWitness = 1 := by
  change TrianglePeriodFamilyHomologyLattice.functionalOdd
    (PeriodFamily.FlatTorus.singularH3Coordinates
      (PeriodFamily.FlatTorus.singularH3Coordinates.symm ![1, 0, 0, 0])) = 1
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Invariant coefficients of the geometric degree-two local system form the primitive `q` line. -/
def regularGeometricH2InvariantCoefficientsEquivInt :
    PrincipalCoverLocalSystem.invariantCoefficients
      (G := FreeGroup Bool) (M := Module.Dual ℤ (FibreHomology 2)) ≃+ ℤ := by
  refine
    { toFun := fun phi ↦ phi.1 commonCharacterTwoWitness
      invFun := fun z ↦ ⟨z • commonCharacterTwo, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro g
    change regularCohomologyRepresentation 2 g (z • commonCharacterTwo) =
      z • commonCharacterTwo
    exact (regularCohomologyTwo_invariant_iff (z • commonCharacterTwo)).mpr ⟨z, rfl⟩ g
  · intro phi
    obtain ⟨z, hz⟩ := (regularCohomologyTwo_invariant_iff phi.1).mp phi.2
    have hzval : phi.1 commonCharacterTwoWitness = z := by
      rw [hz]
      simp
    apply Subtype.ext
    change (phi.1 commonCharacterTwoWitness) • commonCharacterTwo = phi.1
    rw [hzval, hz]
  · intro z
    simp
  · intro a b
    simp

/-- Invariant coefficients of the geometric degree-three local system form the primitive
`γ∧u∧w` line. -/
def regularGeometricH3InvariantCoefficientsEquivInt :
    PrincipalCoverLocalSystem.invariantCoefficients
      (G := FreeGroup Bool) (M := Module.Dual ℤ (FibreHomology 3)) ≃+ ℤ := by
  refine
    { toFun := fun phi ↦ phi.1 commonCharacterThreeWitness
      invFun := fun z ↦ ⟨z • commonCharacterThree, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro g
    change regularCohomologyRepresentation 3 g (z • commonCharacterThree) =
      z • commonCharacterThree
    exact (regularCohomologyThree_invariant_iff (z • commonCharacterThree)).mpr ⟨z, rfl⟩ g
  · intro phi
    obtain ⟨z, hz⟩ := (regularCohomologyThree_invariant_iff phi.1).mp phi.2
    have hzval : phi.1 commonCharacterThreeWitness = z := by
      rw [hz]
      simp
    apply Subtype.ext
    change (phi.1 commonCharacterThreeWitness) • commonCharacterThree = phi.1
    rw [hzval, hz]
  · intro z
    simp
  · intro a b
    simp

/-- Global sections of the geometric regular degree-two local system form `ℤ·q`. -/
def regularGeometricH2GlobalSectionsEquivInt :
    ((regularGeometricH2LocalSystem.obj.obj
      (op (⊤ : TopologicalSpace.Opens Threefold.regularPatch))) : Type) ≃+ ℤ := by
  let _ : PathConnectedSpace Triangle.freeGroupCover.TotalSpace :=
    Triangle.freeGroupCover_totalSpace_pathConnectedSpace
  exact
    (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
      W4W1.CenterRegularH1LocalSystem.regularCoverProjection
      W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap).trans
      regularGeometricH2InvariantCoefficientsEquivInt

/-- Global sections of the geometric regular degree-three local system form `ℤ·(γ∧u∧w)`. -/
def regularGeometricH3GlobalSectionsEquivInt :
    ((regularGeometricH3LocalSystem.obj.obj
      (op (⊤ : TopologicalSpace.Opens Threefold.regularPatch))) : Type) ≃+ ℤ := by
  let _ : PathConnectedSpace Triangle.freeGroupCover.TotalSpace :=
    Triangle.freeGroupCover_totalSpace_pathConnectedSpace
  exact
    (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
      W4W1.CenterRegularH1LocalSystem.regularCoverProjection
      W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap).trans
      regularGeometricH3InvariantCoefficientsEquivInt

end W4W1.CenterRegularHigherLocalSystem
