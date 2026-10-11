/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterHigherNearbyRegularRadiusBridge
import W4W1.CenterRegularHigherProductConstancy
import Lib.Topology.Sheaves.OpenRestriction.NearbyRestrictionGerm

/-!
# Native radius compatibility seam for the zero center

This CHARGED production owner defines the coherently marked regular-fibre route and the finite
central route inside a common coordinate-disc preimage, and records their homotopy as an explicit
remaining proposition. It separately states the exact native-coordinate identity after the live
open-restriction stalk cancellation, and derives the degree-two and degree-three native fields
conditionally from an inhabitant of that identity.

The owner constructs neither the marked-fibre homotopy nor the native-coordinate identity, and it
does not claim that the former implies the latter.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT
open scoped ContinuousMap

namespace W4W1.CenterHigherNearbyNativeRadius

open CategoryTheory.Sheaf.Leray
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization
open TopCat.Sheaf.OpenRestriction
open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterFiniteFibreComparison
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherNearbyCompatibility
open W4W1.CenterHigherNearbyRegularRadiusBridge
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterPuncturedRadiusSections
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherNearbyModels
open W4W1.CenterRegularHigherProductConstancy
open W4W1.CenterRegularLocalProductZero
open W4W1.CoreAH1LocalSystem.ZeroFibreMarking

/-- The literal regular fibre over a lifted coordinate-disc point, included in the same
coordinate-disc preimage used by the finite route. -/
def regularFibreIntoCoordinatePreimage
    (j : Elliptic.Kind) (r : ℝ) (base : RadiusLiftedOpen j r) :
    C(Fibre (W4W1.CenterRegularHigherComparison.coverProjection base.1),
      (Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r)) where
  toFun x := ⟨x.1, by
    change W4W1.CenterFamily.projection 0 x.1 ∈ finiteCoordinateDisc j r
    have hx : W4W1.CenterFamily.projection 0 x.1 =
        (W4W1.CenterRegularHigherComparison.coverProjection base.1).1 :=
      Set.mem_singleton_iff.mp x.2
    rw [hx]
    have hb := base.2
    change (W4W1.CenterRegularHigherComparison.coverProjection base.1).1 ∈
      finiteCoordinateDisc j r at hb
    exact hb⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The regular fibre, parameterized by the coherent torus marking attached to the chosen
free-cover lift, as a map into the coordinate-disc preimage. -/
def markedRegularFibreIntoCoordinatePreimage
    (j : Elliptic.Kind) (r : ℝ) (base : RadiusLiftedOpen j r) :
    C(RealTorus₄,
      (Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r)) :=
  (regularFibreIntoCoordinatePreimage j r base).comp
    ⟨(coherentZeroFibreHomeomorph
      (W4W1.CenterRegularHigherComparison.coverProjection base.1) (sourceLift base.1)
      (sourceLift_baseQuotient base.1)).symm,
      (coherentZeroFibreHomeomorph
        (W4W1.CenterRegularHigherComparison.coverProjection base.1) (sourceLift base.1)
        (sourceLift_baseQuotient base.1)).symm.continuous⟩

/-- The finite-side map whose contravariant singular pullback is exactly
`coordinateNativeToNearby`: nearby torus to the filling, back to the special fibre along the
chosen homotopy inverse, then into the same coordinate-disc preimage. -/
def finiteRouteIntoCoordinatePreimage
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) :
    C(RealTorus₄,
      (Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r)) := by
  let i := fibreInclusion
    (W4W1.CenterPageEntrance.centerProjection 0) (finitePoint j)
  let W := (Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
    (finiteCoordinateDisc j r)
  let hW := fibre_mem_preimage i
    (W4W1.CenterPageEntrance.centerProjection 0) (finitePoint j)
    (map_fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) (finitePoint j))
    (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr)
  exact (induced i W hW).hom.comp
    ((specialFibreFillingHomotopyEquiv 0 j).invFun.comp
      (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j)))

/-- Exact geometric remainder: the coherently marked regular fibre and the finite central
route are homotopic *inside the same radius coordinate preimage*. -/
def RequiredRadiusMarkedFibreHomotopy
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (base : RadiusLiftedOpen j r) : Prop :=
  (markedRegularFibreIntoCoordinatePreimage j r base).Homotopic
    (finiteRouteIntoCoordinatePreimage j r hr)

set_option backward.isDefEq.respectTransparency false in
/-- The open-restriction stalk inverse cancels the literal restriction-unit section on the
coordinate disc. -/
theorem stalkIso_inv_restrictedCoordinateSection_germ
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ)
    (base : RadiusLiftedOpen j r)
    (s : (RPositive q).obj.obj (op (finiteCoordinateDisc j r))) :
    (stalkIso regularOpen (RPositive q)
      (W4W1.CenterRegularHigherComparison.coverProjection base.1)).inv
        ((restrictedRPositive q).presheaf.germ (regularCoordinateDisc j r)
          (W4W1.CenterRegularHigherComparison.coverProjection base.1) base.2
          (restrictedCoordinateSection q j r s)) =
      (RPositive q).presheaf.germ (finiteCoordinateDisc j r)
        (W4W1.CenterRegularHigherComparison.coverProjection base.1) base.2 s := by
  exact stalkIso_inv_germ_nearbyRestrictionUnit regularOpen (RPositive q)
    (finiteCoordinateDisc j r)
    (W4W1.CenterRegularHigherComparison.coverProjection base.1) base.2 s

/-- Exact native-coordinate remainder after all sheaf and open-restriction normalization has
been removed.  The left side is the literal invariant-valued punctured-radius evaluation; the
right side is the finite central route, compared only after the fixed torus Kronecker
coordinate. -/
def RequiredRadiusNativeCoordinateIdentity
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (base : RadiusLiftedOpen j r) (H : RadiusComponentStabilizer j r base) : Prop :=
  ∀ (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0)
        W4W1.CenterHigherCohomologySpecialization.A) (q + 1)
      ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r))),
    (radiusSectionEvaluation (q + 1) j hrpos hradius base H
      (comparedCoordinateSection q j r
        (coordinateHigherDirectImageSection 0 q j r a))).1 =
      torusNativeToDual q
        (coordinateNativeToNearby 0 q j r hrpos
          (coordinateIntrinsicOpenClass 0 q j r a))

set_option backward.isDefEq.respectTransparency false in
/-- The native-coordinate identity supplies the degree-two radius record's final field. -/
theorem degreeTwo_native_of_radiusNativeCoordinateIdentity
    (j : Elliptic.Kind) (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (base : RadiusLiftedOpen j r) (H : RadiusComponentStabilizer j r base)
    (h : RequiredRadiusNativeCoordinateIdentity 1 j r hrpos hradius base H)
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0)
        W4W1.CenterHigherCohomologySpecialization.A) 2
      ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r))) :
    localInvariantTwoToNearby j
        (radiusH2PushforwardEvaluation j hrpos hradius base H
          (comparedCoordinateSection 1 j r
            (coordinateHigherDirectImageSection 0 1 j r a))) =
      coordinateNativeToNearby 0 1 j r hrpos
        (coordinateIntrinsicOpenClass 0 1 j r a) := by
  letI : IsIso nearbyEvaluationTwo := nearbyEvaluationTwo_isIso
  apply (AddCommGrpCat.mono_iff_injective nearbyEvaluationTwo).mp inferInstance
  have heval := ConcreteCategory.congr_hom
    (localInvariantTwoToNearby_evaluation j)
    (radiusH2PushforwardEvaluation j hrpos hradius base H
      (comparedCoordinateSection 1 j r
        (coordinateHigherDirectImageSection 0 1 j r a)))
  simp only [ConcreteCategory.comp_apply] at heval
  rw [heval]
  exact h a

set_option backward.isDefEq.respectTransparency false in
/-- Degree-three analogue. -/
theorem degreeThree_native_of_radiusNativeCoordinateIdentity
    (j : Elliptic.Kind) (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (base : RadiusLiftedOpen j r) (H : RadiusComponentStabilizer j r base)
    (h : RequiredRadiusNativeCoordinateIdentity 2 j r hrpos hradius base H)
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0)
        W4W1.CenterHigherCohomologySpecialization.A) 3
      ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r))) :
    localInvariantThreeToNearby j
        (radiusH3PushforwardEvaluation j hrpos hradius base H
          (comparedCoordinateSection 2 j r
            (coordinateHigherDirectImageSection 0 2 j r a))) =
      coordinateNativeToNearby 0 2 j r hrpos
        (coordinateIntrinsicOpenClass 0 2 j r a) := by
  letI : IsIso nearbyEvaluationThree := nearbyEvaluationThree_isIso
  apply (AddCommGrpCat.mono_iff_injective nearbyEvaluationThree).mp inferInstance
  have heval := ConcreteCategory.congr_hom
    (localInvariantThreeToNearby_evaluation j)
    (radiusH3PushforwardEvaluation j hrpos hradius base H
      (comparedCoordinateSection 2 j r
        (coordinateHigherDirectImageSection 0 2 j r a)))
  simp only [ConcreteCategory.comp_apply] at heval
  rw [heval]
  exact h a

end W4W1.CenterHigherNearbyNativeRadius
