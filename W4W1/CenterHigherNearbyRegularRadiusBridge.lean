/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterHigherNearbyCompatibilityZero
import W4W1.CenterPuncturedRadiusSections

/-!
# Radius evaluation of the canonical zero-center regular comparison

This CHARGED production adapter identifies the puncture lane's explicit cyclic-component section
evaluation after the fixed principal-cover comparison with the comparison's supplied cover-stalk
map. Its records retain the compatible evaluation, induced stalk-map isomorphism, radius lifts and
stabilizer facts, evaluation formula, and native identity explicitly; it constructs no
radius-output inhabitant.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterHigherNearbyRegularRadiusBridge

open TopCat.Sheaf.OpenRestriction
open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterHigherNearbyCompatibility
open W4W1.CenterHigherNearbyCompatibilityZero
open W4W1.CenterHigherNearbyRemainder
open W4W1.CenterPuncturedRadiusSections
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherComparisonActual
open W4W1.CenterRegularHigherNearbyModels
open W4W1.CenterRegularHigherLocalSystem

/-- Restriction of one actual ambient higher-direct-image section to the punctured coordinate
disc. -/
def restrictedCoordinateSection
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ)
    (s : (RPositive q).obj.obj (op (finiteCoordinateDisc j r))) :
    (restrictedRPositive q).obj.obj (op (regularCoordinateDisc j r)) :=
  ((nearbyRestrictionUnit regularOpen).app (RPositive q)).hom.app
    (op (finiteCoordinateDisc j r)) s

/-- The same section after the fixed actual principal-cover comparison. -/
def comparedCoordinateSection
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ)
    (s : (RPositive q).obj.obj (op (finiteCoordinateDisc j r))) :
    (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      (regularGeometricLocalSystem q)).obj.obj (op (finiteCoordinateDisc j r))) :=
  (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
      (comparisonHomActual q)).hom).app (op (finiteCoordinateDisc j r))
    (((nearbyRestrictionUnit regularOpen).app (RPositive q)).hom.app
      (op (finiteCoordinateDisc j r)) s)

set_option backward.isDefEq.respectTransparency false in
/-- Cyclic-component evaluation of the compared section is exactly the supplied actual
cover-stalk comparison at the chosen lift. -/
theorem radiusSectionEvaluation_comparedCoordinateSection_val
    (q : ℕ) (j : Elliptic.Kind) {r : ℝ} (hrpos : 0 < r)
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (base : RadiusLiftedOpen j r) (H : RadiusComponentStabilizer j r base)
    (s : (RPositive q).obj.obj (op (finiteCoordinateDisc j r))) :
    (radiusSectionEvaluation (q + 1) j hrpos hr base H
      (comparedCoordinateSection q j r s)).1 =
      coverStalkMap q base.1
        ((restrictedRPositive q).presheaf.germ (regularCoordinateDisc j r)
          (W4W1.CenterRegularHigherComparison.coverProjection base.1) base.2
          (restrictedCoordinateSection q j r s)) := by
  rfl

/-! ## Exact puncture-lane consumer records -/

/-- Degree-two output in the form naturally produced by the radius-section construction.  The
`evaluation_app` field is its exact coordinate-disc characterization; `native` is the sole
remaining family-specific coordinate identity after the regular comparison has been rewritten
by `radiusSectionEvaluation_comparedCoordinateSection_val`. -/
structure RequiredDegreeTwoRadiusOutput (j : Elliptic.Kind) where
  evaluation : TopCat.Presheaf.CompatibleNeighborhoodEvaluation
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      regularGeometricH2LocalSystem).obj
    (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j))
  evaluation_stalkMap_isIso : IsIso
    (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
      ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
        regularGeometricH2LocalSystem).obj
      (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j)) evaluation)
  base : ∀ (r : ℝ) (_hrpos : 0 < r)
    (_hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    RadiusLiftedOpen j r
  stabilizer : ∀ (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    RadiusComponentStabilizer j r (base r hrpos hradius)
  evaluation_app : ∀ (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    evaluation.app ⟨finiteCoordinateDisc j r,
        finitePoint_mem_finiteCoordinateDisc j hrpos⟩ =
      AddCommGrpCat.ofHom (radiusH2PushforwardEvaluation j hrpos hradius
        (base r hrpos hradius) (stabilizer r hrpos hradius))
  native : ∀ (r : ℝ) (hrpos : 0 < r)
      (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
      (a : CategoryTheory.Sheaf.H'.{0}
        (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0)
          W4W1.CenterHigherCohomologySpecialization.A) 2
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
          (finiteCoordinateDisc j r))),
    localInvariantTwoToNearby j
        (radiusH2PushforwardEvaluation j hrpos hradius
          (base r hrpos hradius) (stabilizer r hrpos hradius)
          (comparedCoordinateSection 1 j r
            (coordinateHigherDirectImageSection 0 1 j r a))) =
      coordinateNativeToNearby 0 1 j r hrpos
        (coordinateIntrinsicOpenClass 0 1 j r a)

/-- Degree-three radius-output analogue. -/
structure RequiredDegreeThreeRadiusOutput (j : Elliptic.Kind) where
  evaluation : TopCat.Presheaf.CompatibleNeighborhoodEvaluation
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      regularGeometricH3LocalSystem).obj
    (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j))
  evaluation_stalkMap_isIso : IsIso
    (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
      ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
        regularGeometricH3LocalSystem).obj
      (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j)) evaluation)
  base : ∀ (r : ℝ) (_hrpos : 0 < r)
    (_hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    RadiusLiftedOpen j r
  stabilizer : ∀ (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    RadiusComponentStabilizer j r (base r hrpos hradius)
  evaluation_app : ∀ (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    evaluation.app ⟨finiteCoordinateDisc j r,
        finitePoint_mem_finiteCoordinateDisc j hrpos⟩ =
      AddCommGrpCat.ofHom (radiusH3PushforwardEvaluation j hrpos hradius
        (base r hrpos hradius) (stabilizer r hrpos hradius))
  native : ∀ (r : ℝ) (hrpos : 0 < r)
      (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
      (a : CategoryTheory.Sheaf.H'.{0}
        (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0)
          W4W1.CenterHigherCohomologySpecialization.A) 3
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
          (finiteCoordinateDisc j r))),
    localInvariantThreeToNearby j
        (radiusH3PushforwardEvaluation j hrpos hradius
          (base r hrpos hradius) (stabilizer r hrpos hradius)
          (comparedCoordinateSection 2 j r
            (coordinateHigherDirectImageSection 0 2 j r a))) =
      coordinateNativeToNearby 0 2 j r hrpos
        (coordinateIntrinsicOpenClass 0 2 j r a)

set_option backward.isDefEq.respectTransparency false in
/-- Convert the radius-shaped degree-two output to the exact zero-center puncture consumer. -/
def degreeTwoPunctureOutput (j : Elliptic.Kind)
    (h : RequiredDegreeTwoRadiusOutput j) :
    RequiredDegreeTwoPunctureOutput j where
  evaluation := h.evaluation
  evaluation_stalkMap_isIso := h.evaluation_stalkMap_isIso
  coordinate := by
    intro r hr hradius a
    change localInvariantTwoToNearby j
        (h.evaluation.app
          ⟨finiteCoordinateDisc j r, finitePoint_mem_finiteCoordinateDisc j hr⟩
          (comparedCoordinateSection 1 j r
            (coordinateHigherDirectImageSection 0 1 j r a))) = _
    rw [h.evaluation_app r hr hradius]
    exact h.native r hr hradius a

set_option backward.isDefEq.respectTransparency false in
/-- Degree-three conversion. -/
def degreeThreePunctureOutput (j : Elliptic.Kind)
    (h : RequiredDegreeThreeRadiusOutput j) :
    RequiredDegreeThreePunctureOutput j where
  evaluation := h.evaluation
  evaluation_stalkMap_isIso := h.evaluation_stalkMap_isIso
  coordinate := by
    intro r hr hradius a
    change localInvariantThreeToNearby j
        (h.evaluation.app
          ⟨finiteCoordinateDisc j r, finitePoint_mem_finiteCoordinateDisc j hr⟩
          (comparedCoordinateSection 2 j r
            (coordinateHigherDirectImageSection 0 2 j r a))) = _
    rw [h.evaluation_app r hr hradius]
    exact h.native r hr hradius a

/-- Final degree-two assembly directly from the radius-shaped puncture output. -/
def degreeTwoFinalLinks (j : Elliptic.Kind)
    (h : RequiredDegreeTwoRadiusOutput j) :
    RequiredDegreeTwoFinalLinks 0 j :=
  W4W1.CenterHigherNearbyCompatibilityZero.degreeTwoFinalLinks j
    (degreeTwoPunctureOutput j h)

/-- Final degree-three assembly directly from the radius-shaped puncture output. -/
def degreeThreeFinalLinks (j : Elliptic.Kind)
    (h : RequiredDegreeThreeRadiusOutput j) :
    RequiredDegreeThreeFinalLinks 0 j :=
  W4W1.CenterHigherNearbyCompatibilityZero.degreeThreeFinalLinks j
    (degreeThreePunctureOutput j h)

end W4W1.CenterHigherNearbyRegularRadiusBridge
