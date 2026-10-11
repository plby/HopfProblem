/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Lib.Topology.Covering.QuotientConnectedness
import Lib.Topology.Sheaves.PrincipalCoverLocalSystem
import Hopf.Proof.LCP.BoundaryTopology
import W4W1.CenterRegularH1Monodromy

/-!
# The geometric degree-one local system on the regular center base

This CHARGED file applies the generic principal-cover sheaf construction to the actual free-group
cover of the center's regular base and the geometric integral `H¹` monodromy representation
already computed in `W4W1.CenterRegularH1Monodromy`.  It proves that the resulting associated
local system has invariant coefficients, and hence global sections, additively equivalent to
`ℤ` through the primitive `gammaVector` coordinate.

This representation-defined geometric `H¹` local system is **not** identified here with the
restriction of the actual derived sheaf `R¹ f_* ℤ`.  No proper-base-change, fibre-cohomology,
specialization, or natural sheaf-comparison theorem is asserted.
-/

noncomputable section

open Set Topology

namespace SpecialPeriods.Triangle

attribute [local instance] discreteFreeGroup discreteFreeGroup_discrete

private theorem twicePuncturedPlane_pathConnectedSpace :
    PathConnectedSpace TwicePuncturedPlane := by
  let D := meridianSlitCover
  have joined_base (z : TwicePuncturedPlane) : Joined D.base z := by
    have hz : z ∈ D.U ∨ z ∈ D.V := by
      have : z ∈ (D.U : Set TwicePuncturedPlane) ∪ D.V := by
        rw [D.cover]
        trivial
      exact this
    rcases hz with hz | hz
    · exact ⟨D.pathU z hz⟩
    · exact ⟨D.pathV z hz⟩
  exact
    { nonempty := ⟨D.base⟩
      joined := fun a b ↦ (joined_base a).symm.trans (joined_base b) }

/-- The actual free-group cover of the twice-punctured parameter plane has path-connected total
space. -/
theorem freeGroupCover_totalSpace_pathConnectedSpace :
    PathConnectedSpace freeGroupCover.TotalSpace := by
  let _ : PathConnectedSpace TwicePuncturedPlane :=
    twicePuncturedPlane_pathConnectedSpace
  let e := freeGroupCover.basepointU meridianBasepoint freeGroupCover_basepoint_mem.1
  apply
    freeGroupCover.isQuotientCoveringMap
      |>.pathConnectedSpace_of_fundamentalGroupToMulOpposite_surjective e
  intro g
  let w : FreeGroup Bool := (MulEquiv.inv' (FreeGroup Bool)).symm g
  let γ := twicePuncturedFundamentalGroupFreeEquiv.symm w
  refine ⟨γ, ?_⟩
  apply (MulEquiv.inv' (FreeGroup Bool)).symm.injective
  change meridianFreeWordHom γ = w
  exact twicePuncturedFundamentalGroupFreeEquiv.apply_symm_apply w

end SpecialPeriods.Triangle

namespace W4W1.CenterRegularH1LocalSystem

open Opposite
open SpecialPeriods
open W4W1.CenterRegularH1Monodromy

attribute [local instance] Triangle.discreteFreeGroup Triangle.discreteFreeGroup_discrete
attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace

/-- The base identification used to present the regular free-group cover over the actual regular
patch. -/
def regularCoverBaseHomeomorph :
    Triangle.TwicePuncturedPlane ≃ₜ Threefold.regularPatch :=
  Triangle.triangleRegularPlaneHomeomorph.symm.trans
    Threefold.regularBiholomorph.toHomeomorph

/-- Projection of the actual free-group cover onto the regular center patch. -/
def regularCoverProjection :
    Triangle.freeGroupCover.TotalSpace → Threefold.regularPatch :=
  regularCoverBaseHomeomorph ∘ Triangle.freeGroupCover.proj

/-- The displayed projection is a principal free-group covering map. -/
theorem regularCoverProjection_isQuotientCoveringMap :
    IsQuotientCoveringMap regularCoverProjection (FreeGroup Bool) :=
  Triangle.freeGroupCover.isQuotientCoveringMap.homeomorph_comp regularCoverBaseHomeomorph

/-- The distributive action underlying the geometric contragredient integral `H¹`
representation. -/
@[instance_reducible]
def regularCohomologyAction :
    DistribMulAction (FreeGroup Bool) (Module.Dual ℤ PeriodLattice) where
  smul g phi := regularCohomologyRepresentation g phi
  one_smul phi := by
    change regularCohomologyRepresentation 1 phi = phi
    rw [map_one]
    rfl
  mul_smul g h phi := by
    change regularCohomologyRepresentation (g * h) phi = _
    rw [map_mul]
    rfl
  smul_zero g := (regularCohomologyRepresentation g).map_zero
  smul_add g phi psi := (regularCohomologyRepresentation g).map_add phi psi

attribute [local instance] regularCohomologyAction

/-- The associated local system of the geometric regular-center `H¹` representation.

This definition does not assert that the sheaf is the restriction of a derived `R¹`. -/
def regularGeometricH1LocalSystem :
    TopCat.Sheaf AddCommGrpCat (TopCat.of Threefold.regularPatch) :=
  PrincipalCoverLocalSystem.sheaf (M := Module.Dual ℤ PeriodLattice) regularCoverProjection
    regularCoverProjection_isQuotientCoveringMap

/-- The invariant coefficients of the geometric regular-center `H¹` representation are the
primitive integral gamma line. -/
def regularGeometricH1InvariantCoefficientsEquivInt :
    PrincipalCoverLocalSystem.invariantCoefficients
        (G := FreeGroup Bool) (M := Module.Dual ℤ PeriodLattice) ≃+ ℤ := by
  refine
    { toFun := fun phi ↦ cohomologyCoordinates phi.1 0
      invFun := fun z ↦ ⟨cohomologyCoordinates.symm (z • gammaVector), ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro g
    exact
      (regularCohomologyRepresentation_invariant_iff
        (cohomologyCoordinates.symm (z • gammaVector))).mpr
        ⟨z, cohomologyCoordinates.apply_symm_apply _⟩ g
  · intro phi
    apply Subtype.ext
    apply cohomologyCoordinates.injective
    rw [cohomologyCoordinates.apply_symm_apply]
    have h :=
      (regularCohomologyRepresentation_invariant_iff phi.1).mp phi.2
    obtain ⟨z, hz⟩ := h
    have hz0 : cohomologyCoordinates phi.1 0 = z := by
      have h0 := congrFun hz (0 : Fin 4)
      simpa [gammaVector] using h0
    calc
      (cohomologyCoordinates phi.1 0) • gammaVector = z • gammaVector := by rw [hz0]
      _ = cohomologyCoordinates phi.1 := hz.symm
  · intro z
    simp [gammaVector]
  · intro a b
    simp

/-- Global sections of the representation-defined geometric regular-center `H¹` local system
form the primitive integral gamma line.

This is not a statement about global sections of the actual derived `R¹ f_* ℤ`. -/
def regularGeometricH1GlobalSectionsEquivInt :
    ((regularGeometricH1LocalSystem.obj.obj
        (op (⊤ : TopologicalSpace.Opens Threefold.regularPatch))) : Type) ≃+ ℤ := by
  let _ : PathConnectedSpace Triangle.freeGroupCover.TotalSpace :=
    Triangle.freeGroupCover_totalSpace_pathConnectedSpace
  exact
    (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients regularCoverProjection
      regularCoverProjection_isQuotientCoveringMap).trans
      regularGeometricH1InvariantCoefficientsEquivInt

end W4W1.CenterRegularH1LocalSystem
