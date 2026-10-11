/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Hopf.Proof.LCP.BoundaryTopology
import Lib.Topology.Homotopy.EquivariantCoveringLift
import W4W1.FreeGroupCoverSimplyConnected

/-!
# The equivariant lift from the marked free cover to the regular triangle cover

The universal free-group cover of the twice-punctured plane maps to the geometric regular-point
cover through the plane/regular-quotient homeomorphism.  This file constructs the unique based
lift and proves that it intertwines the free deck action with
`PeriodFamily.Meridians.sourceFreeTriangleHom`.
-/

noncomputable section

open Function Set Topology Filter

namespace SpecialPeriods.Triangle

open SpecialPeriods

attribute [local instance] discreteFreeGroup discreteFreeGroup_discrete

/-- The canonical source point over `meridianBasepoint` used to normalize `freeCoverLift`. -/
def freeCoverLiftSourceBasepoint : freeGroupCover.TotalSpace :=
  (freeGroupCover.basepointU meridianBasepoint freeGroupCover_basepoint_mem.1).1

@[simp]
theorem freeCoverLiftSourceBasepoint_project :
    freeGroupCover.proj freeCoverLiftSourceBasepoint = meridianBasepoint :=
  (freeGroupCover.basepointU meridianBasepoint freeGroupCover_basepoint_mem.1).2

/-- The opaque construction owner for the based lift, bundled with its two defining equations.

Keeping the choice opaque while exposing its specification lets `freeCoverLift` remain a
transparent projection without exposing any implementation-only declaration. -/
opaque freeCoverLiftConstruction :
    { F : C(freeGroupCover.TotalSpace, TriangleRegularPoint) //
      F freeCoverLiftSourceBasepoint =
          PeriodFamily.Meridians.normalizedRegularMeridianBasepoint ∧
        ∀ e, triangleRegularProject (F e) =
          triangleRegularPlaneHomeomorph.symm (freeGroupCover.proj e) } := by
  let baseMap : C(freeGroupCover.TotalSpace, TriangleRegularQuotient) :=
    ⟨fun e ↦ triangleRegularPlaneHomeomorph.symm (freeGroupCover.proj e),
      triangleRegularPlaneHomeomorph.symm.continuous.comp freeGroupCover.isCoveringMap.continuous⟩
  have hbase :
      baseMap freeCoverLiftSourceBasepoint =
        triangleRegularProject PeriodFamily.Meridians.normalizedRegularMeridianBasepoint := by
    change
      triangleRegularPlaneHomeomorph.symm meridianBasepoint =
        triangleRegularProject PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
    apply triangleRegularPlaneHomeomorph.injective
    rw [triangleRegularPlaneHomeomorph.apply_symm_apply]
    exact PeriodFamily.Meridians.normalizedRegularMeridianBasepoint_coordinate.symm
  let _ : LocallyPathConnectedSpace TwicePuncturedPlane :=
    twicePuncturedPlaneDomain.isOpen.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace freeGroupCover.TotalSpace :=
    freeGroupCover.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  let _ : SimplyConnectedSpace freeGroupCover.TotalSpace :=
    freeGroupCover_totalSpace_simplyConnectedSpace
  let hexists :=
    triangleRegularProject_covering.isCoveringMap.existsUnique_continuousMap_lifts
      baseMap freeCoverLiftSourceBasepoint
      PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
      hbase.symm
  refine ⟨hexists.choose, hexists.choose_spec.1.1, ?_⟩
  intro e
  have he := congrFun hexists.choose_spec.1.2 e
  change
    triangleRegularProject (hexists.choose e) =
      triangleRegularPlaneHomeomorph.symm (freeGroupCover.proj e) at he
  exact he

/-- The unique based lift from the universal free-group cover to the geometric triangle cover. -/
def freeCoverLift : C(freeGroupCover.TotalSpace, TriangleRegularPoint) :=
  freeCoverLiftConstruction.1

@[simp]
theorem freeCoverLift_basepoint :
    freeCoverLift freeCoverLiftSourceBasepoint =
      PeriodFamily.Meridians.normalizedRegularMeridianBasepoint :=
  freeCoverLiftConstruction.property.1

/-- `freeCoverLift` covers the inverse plane coordinate of the free-cover projection. -/
theorem freeCoverLift_project (e : freeGroupCover.TotalSpace) :
    triangleRegularProject (freeCoverLift e) =
      triangleRegularPlaneHomeomorph.symm (freeGroupCover.proj e) :=
  freeCoverLiftConstruction.property.2 e

private theorem compatiblePlanarMeridian_freeWord (b : Bool) :
    meridianFreeWordHom
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk
            (PeriodFamily.Meridians.compatiblePlanarMeridian b))) =
      FreeGroup.of b := by
  rw [PeriodFamily.Meridians.compatiblePlanarMeridian_class,
    PeriodFamily.Boundary.normalizationReversesMeridians_false]
  exact meridianFreeWordHom_meridianClass b

private theorem freeCover_monodromy_compatibleMeridian (b : Bool) :
    (freeGroupCover.isCoveringMap.monodromy
          (Path.Homotopic.Quotient.mk
            (PeriodFamily.Meridians.compatiblePlanarMeridian b))
          ⟨freeCoverLiftSourceBasepoint, rfl⟩ : freeGroupCover.TotalSpace) =
      (FreeGroup.of b)⁻¹ • freeCoverLiftSourceBasepoint := by
  have htransport := compatiblePlanarMeridian_freeWord b
  change
    ((freeGroupCover.fundamentalGroupToMulOpposite
          meridianBasepoint freeGroupCover_basepoint_mem.1
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk
              (PeriodFamily.Meridians.compatiblePlanarMeridian b)))).unop)⁻¹ =
      FreeGroup.of b at htransport
  have hunop :
      (freeGroupCover.fundamentalGroupToMulOpposite
          meridianBasepoint freeGroupCover_basepoint_mem.1
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk
              (PeriodFamily.Meridians.compatiblePlanarMeridian b)))).unop =
        (FreeGroup.of b)⁻¹ := by
    calc
      _ = (((freeGroupCover.fundamentalGroupToMulOpposite
          meridianBasepoint freeGroupCover_basepoint_mem.1
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk
              (PeriodFamily.Meridians.compatiblePlanarMeridian b)))).unop)⁻¹)⁻¹ :=
        (inv_inv _).symm
      _ = (FreeGroup.of b)⁻¹ := congrArg Inv.inv htransport
  have hmon :=
    freeGroupCover.isQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul
      (e := freeGroupCover.basepointU meridianBasepoint freeGroupCover_basepoint_mem.1)
      (γ := FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk
          (PeriodFamily.Meridians.compatiblePlanarMeridian b)))
  change
    (freeGroupCover.fundamentalGroupToMulOpposite
          meridianBasepoint freeGroupCover_basepoint_mem.1
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk
              (PeriodFamily.Meridians.compatiblePlanarMeridian b)))).unop •
        freeCoverLiftSourceBasepoint =
      (freeGroupCover.isCoveringMap.monodromy
          (Path.Homotopic.Quotient.mk
            (PeriodFamily.Meridians.compatiblePlanarMeridian b))
          ⟨freeCoverLiftSourceBasepoint, rfl⟩ : freeGroupCover.TotalSpace) at hmon
  rw [hunop] at hmon
  exact hmon.symm

private def freeCoverCompatibleMeridianLift (b : Bool) :
    C(unitInterval, freeGroupCover.TotalSpace) :=
  freeGroupCover.isCoveringMap.liftPath
    (PeriodFamily.Meridians.compatiblePlanarMeridian b) freeCoverLiftSourceBasepoint (by simp)

@[simp]
private theorem freeCoverCompatibleMeridianLift_zero (b : Bool) :
    freeCoverCompatibleMeridianLift b 0 = freeCoverLiftSourceBasepoint :=
  freeGroupCover.isCoveringMap.liftPath_zero _ _ _

private theorem freeCoverCompatibleMeridianLift_project (b : Bool) :
    freeGroupCover.proj ∘ freeCoverCompatibleMeridianLift b =
      PeriodFamily.Meridians.compatiblePlanarMeridian b :=
  freeGroupCover.isCoveringMap.liftPath_lifts _ _ _

private theorem freeCoverCompatibleMeridianLift_one (b : Bool) :
    freeCoverCompatibleMeridianLift b 1 =
      (FreeGroup.of b)⁻¹ • freeCoverLiftSourceBasepoint := by
  have h := freeCover_monodromy_compatibleMeridian b
  change freeCoverCompatibleMeridianLift b 1 = _ at h
  exact h

private theorem freeCoverLift_compatibleMeridianLift (b : Bool) (t : unitInterval) :
    freeCoverLift (freeCoverCompatibleMeridianLift b t) =
      PeriodFamily.Meridians.compatibleMeridianLift b t := by
  have hleft : Continuous
      (fun s : unitInterval ↦ freeCoverLift (freeCoverCompatibleMeridianLift b s)) :=
    freeCoverLift.continuous.comp (freeCoverCompatibleMeridianLift b).continuous
  have hright : Continuous
      (fun s : unitInterval ↦ PeriodFamily.Meridians.compatibleMeridianLift b s) :=
    (PeriodFamily.Meridians.compatibleMeridianLift b).continuous
  have hproj :
      triangleRegularProject ∘
          (fun s : unitInterval ↦ freeCoverLift (freeCoverCompatibleMeridianLift b s)) =
        triangleRegularProject ∘
          (fun s : unitInterval ↦ PeriodFamily.Meridians.compatibleMeridianLift b s) := by
    funext s
    apply triangleRegularPlaneHomeomorph.injective
    rw [Function.comp_apply, Function.comp_apply, freeCoverLift_project,
      PeriodFamily.Meridians.compatibleMeridianLift_coordinate]
    rw [triangleRegularPlaneHomeomorph.apply_symm_apply]
    exact congrFun (freeCoverCompatibleMeridianLift_project b) s
  have hzero :
      freeCoverLift (freeCoverCompatibleMeridianLift b 0) =
        PeriodFamily.Meridians.compatibleMeridianLift b 0 := by
    rw [freeCoverCompatibleMeridianLift_zero, freeCoverLift_basepoint]
    exact (PeriodFamily.Meridians.compatibleMeridianLift b).source.symm
  exact congrFun
    (triangleRegularProject_covering.isCoveringMap.eq_of_comp_eq
      hleft hright hproj 0 hzero) t

private theorem freeCoverLift_inverseGenerator_basepoint (b : Bool) :
    freeCoverLift ((FreeGroup.of b)⁻¹ • freeCoverLiftSourceBasepoint) =
      PeriodFamily.Meridians.sourceFreeTriangleHom ((FreeGroup.of b)⁻¹) •
        PeriodFamily.Meridians.normalizedRegularMeridianBasepoint := by
  rw [← freeCoverCompatibleMeridianLift_one b, freeCoverLift_compatibleMeridianLift, map_inv,
    PeriodFamily.Meridians.sourceFreeTriangleHom_of]
  exact (PeriodFamily.Meridians.compatibleMeridianLift b).target

private theorem freeCoverLift_inverseGenerator_equivariant (b : Bool)
    (e : freeGroupCover.TotalSpace) :
    freeCoverLift ((FreeGroup.of b)⁻¹ • e) =
      PeriodFamily.Meridians.sourceFreeTriangleHom ((FreeGroup.of b)⁻¹) •
        freeCoverLift e := by
  let _ : PathConnectedSpace freeGroupCover.TotalSpace :=
    freeGroupCover_totalSpace_pathConnectedSpace
  have hcover : ∀ x : freeGroupCover.TotalSpace,
      triangleRegularProject (freeCoverLift x) =
        triangleRegularPlaneHomeomorph.symm (freeGroupCover.proj x) :=
    freeCoverLift_project
  exact
    freeGroupCover.isQuotientCoveringMap.lift_eq_smul_of_eq_at
      triangleRegularProject_covering triangleRegularPlaneHomeomorph.symm freeCoverLift hcover
      PeriodFamily.Meridians.sourceFreeTriangleHom ((FreeGroup.of b)⁻¹)
      freeCoverLiftSourceBasepoint e (by
        simpa only [freeCoverLift_basepoint] using
          freeCoverLift_inverseGenerator_basepoint b)

private theorem freeCoverLift_generator_equivariant (b : Bool)
    (e : freeGroupCover.TotalSpace) :
    freeCoverLift (FreeGroup.of b • e) =
      PeriodFamily.Meridians.sourceFreeTriangleHom (FreeGroup.of b) • freeCoverLift e := by
  have h := freeCoverLift_inverseGenerator_equivariant b (FreeGroup.of b • e)
  have h' := congrArg
    (fun z : TriangleRegularPoint ↦
      PeriodFamily.Meridians.sourceFreeTriangleHom (FreeGroup.of b) • z) h
  simpa only [inv_smul_smul, map_inv, smul_inv_smul] using h'.symm

/-- The based lift intertwines the free-cover deck action with the marked geometric triangle
action. -/
theorem freeCoverLift_equivariant (g : FreeGroup Bool) (e : freeGroupCover.TotalSpace) :
    freeCoverLift (g • e) =
      PeriodFamily.Meridians.sourceFreeTriangleHom g • freeCoverLift e := by
  suffices h : ∀ w : FreeGroup Bool, ∀ x : freeGroupCover.TotalSpace,
      freeCoverLift (w • x) =
        PeriodFamily.Meridians.sourceFreeTriangleHom w • freeCoverLift x by
    exact h g e
  intro w
  refine FreeGroup.induction_on
    (C := fun v ↦ ∀ x : freeGroupCover.TotalSpace,
      freeCoverLift (v • x) =
        PeriodFamily.Meridians.sourceFreeTriangleHom v • freeCoverLift x)
    w ?_ ?_ ?_ ?_
  · intro x
    simp only [one_smul, map_one]
  · intro b
    exact freeCoverLift_generator_equivariant b
  · intro b _
    exact freeCoverLift_inverseGenerator_equivariant b
  · intro x y hx hy z
    rw [mul_smul, hx, hy, map_mul, mul_smul]

end SpecialPeriods.Triangle
