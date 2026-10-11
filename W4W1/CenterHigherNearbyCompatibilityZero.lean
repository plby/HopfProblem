/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterHigherNearbyCompatibility
import W4W1.CenterRegularHigherComparisonActual

/-!
# Final higher-nearby compatibility interface at the zero center

The unconditional regular comparison is fixed to the principal-cover comparison constructed in
`CenterRegularHigherComparisonActual`.  A producer for puncture local monodromy supplies exactly
three pieces of data in each degree:

* its compatible neighborhood evaluation;
* the fact that the induced stalk map is an isomorphism; and
* the explicit coordinate-disc section identity.

The resulting CHARGED production definitions assemble the final-link records; no arbitrary sheaf
or stalk isomorphism enters the interface, and this adapter constructs no puncture-output
inhabitant.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterHigherNearbyCompatibilityZero

open TopCat.Sheaf.OpenRestriction
open W4W1.CenterFiniteCofinalEvaluation
open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherNearbyCompatibility
open W4W1.CenterHigherNearbyRemainder
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterRegularHigherComparisonActual
open W4W1.CenterRegularHigherNearbyModels
open W4W1.CenterRegularHigherLocalSystem

/-- The exact puncture-lane output needed in degree two after the actual regular comparison has
been fixed. -/
structure RequiredDegreeTwoPunctureOutput (j : Elliptic.Kind) where
  evaluation : TopCat.Presheaf.CompatibleNeighborhoodEvaluation
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      regularGeometricH2LocalSystem).obj
    (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j))
  evaluation_stalkMap_isIso : IsIso
    (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
      ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
        regularGeometricH2LocalSystem).obj
      (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j)) evaluation)
  coordinate : ∀ (r : ℝ) (hr : 0 < r)
      (_hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
      (a : CategoryTheory.Sheaf.H'.{0}
        (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) A) 2
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
          (finiteCoordinateDisc j r))),
    (coordinateHigherDirectImageSection 0 1 j r ≫
          ((nearbyRestrictionUnit regularOpen).app (R 0 2)).hom.app
            (op (finiteCoordinateDisc j r)) ≫
          (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
            comparisonHomTwo).hom).app (op (finiteCoordinateDisc j r)) ≫
          evaluation.app
            ⟨finiteCoordinateDisc j r, finitePoint_mem_finiteCoordinateDisc j hr⟩ ≫
          localInvariantTwoToNearby j) a =
      coordinateNativeToNearby 0 1 j r hr
        (coordinateIntrinsicOpenClass 0 1 j r a)

/-- Degree-three puncture output, with the same three fields. -/
structure RequiredDegreeThreePunctureOutput (j : Elliptic.Kind) where
  evaluation : TopCat.Presheaf.CompatibleNeighborhoodEvaluation
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      regularGeometricH3LocalSystem).obj
    (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j))
  evaluation_stalkMap_isIso : IsIso
    (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
      ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
        regularGeometricH3LocalSystem).obj
      (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j)) evaluation)
  coordinate : ∀ (r : ℝ) (hr : 0 < r)
      (_hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
      (a : CategoryTheory.Sheaf.H'.{0}
        (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) A) 3
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
          (finiteCoordinateDisc j r))),
    (coordinateHigherDirectImageSection 0 2 j r ≫
          ((nearbyRestrictionUnit regularOpen).app (R 0 3)).hom.app
            (op (finiteCoordinateDisc j r)) ≫
          (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
            comparisonHomThree).hom).app (op (finiteCoordinateDisc j r)) ≫
          evaluation.app
            ⟨finiteCoordinateDisc j r, finitePoint_mem_finiteCoordinateDisc j hr⟩ ≫
          localInvariantThreeToNearby j) a =
      coordinateNativeToNearby 0 2 j r hr
        (coordinateIntrinsicOpenClass 0 2 j r a)

set_option backward.isDefEq.respectTransparency false in
/-- The three degree-two puncture outputs assemble every old final link at the zero center. -/
def degreeTwoFinalLinks (j : Elliptic.Kind)
    (h : RequiredDegreeTwoPunctureOutput j) :
    RequiredDegreeTwoFinalLinks 0 j := by
  letI : IsIso comparisonHomTwo := comparisonHomTwo_isIso
  let stalkMap := TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      regularGeometricH2LocalSystem).obj
    (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j)) h.evaluation
  letI : IsIso stalkMap := h.evaluation_stalkMap_isIso
  let sheaf : RequiredDegreeTwoSheafLinks 0 j :=
    { regularComparison := asIso comparisonHomTwo
      regularNearbyIso := asIso stalkMap }
  let D : CharacterizedRegularNearbyEvaluation (degreeTwoControl sheaf) :=
    { evaluation := h.evaluation
      iso_hom := rfl }
  apply degreeTwoFinalLinksOfSectionEvaluation
    { sheaf := sheaf
      evaluation := D
      coordinate := ?_ }
  intro r hr hradius a
  exact h.coordinate r hr hradius a

set_option backward.isDefEq.respectTransparency false in
/-- Degree-three zero-center final assembly. -/
def degreeThreeFinalLinks (j : Elliptic.Kind)
    (h : RequiredDegreeThreePunctureOutput j) :
    RequiredDegreeThreeFinalLinks 0 j := by
  letI : IsIso comparisonHomThree := comparisonHomThree_isIso
  let stalkMap := TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      regularGeometricH3LocalSystem).obj
    (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j)) h.evaluation
  letI : IsIso stalkMap := h.evaluation_stalkMap_isIso
  let sheaf : RequiredDegreeThreeSheafLinks 0 j :=
    { regularComparison := asIso comparisonHomThree
      regularNearbyIso := asIso stalkMap }
  let D : CharacterizedRegularNearbyEvaluation (degreeThreeControl sheaf) :=
    { evaluation := h.evaluation
      iso_hom := rfl }
  apply degreeThreeFinalLinksOfSectionEvaluation
    { sheaf := sheaf
      evaluation := D
      coordinate := ?_ }
  intro r hr hradius a
  exact h.coordinate r hr hradius a

end W4W1.CenterHigherNearbyCompatibilityZero
