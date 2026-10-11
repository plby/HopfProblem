/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterHigherNearbyNativeGeometry
import W4W1.CenterNormalizedRadiusEvaluationCore

/-!
# Unconditional normalized higher-nearby links at the zero center

This CHARGED convergence owner joins the normalized puncture-evaluation core to the actual
all-degree geometric native-coordinate comparison. It constructs the complete degree-two and
degree-three radius outputs and hence the final zero-center nearby-link records.

It proves no new puncture-monodromy, sheaf-comparison, or radius-geometry theorem, computes no
Leray page or differential, and establishes no world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory TopologicalSpace

namespace W4W1.CenterHigherNearbyNormalizedFinal

open W4W1.CenterHigherNearbyNativeRadius
open W4W1.CenterHigherNearbyRegularRadiusBridge

/-- The all-degree geometric identity supplies the sole native field of the normalized
degree-two radius core. -/
theorem normalizedDegreeTwoRadiusNative (j : Elliptic.Kind) :
    DegreeTwoRadiusNative j (normalizedDegreeTwoRadiusEvaluationCore j) := by
  intro r hr hrsmall a
  exact degreeTwo_native_of_radiusNativeCoordinateIdentity j r hr hrsmall
    (W4W1.CenterPuncturedRadiusSections.normalizedRadiusBase j r hr hrsmall)
    (W4W1.CenterPuncturedRadiusSections.normalizedRadiusComponentStabilizer
      j r hr hrsmall)
    (normalizedRadiusNativeCoordinateIdentity 1 j r hr hrsmall) a

/-- Complete normalized degree-two radius output. -/
def normalizedDegreeTwoRadiusOutput (j : Elliptic.Kind) :
    RequiredDegreeTwoRadiusOutput j :=
  degreeTwoRadiusOutputOfCore j (normalizedDegreeTwoRadiusEvaluationCore j)
    (normalizedDegreeTwoRadiusNative j)

/-- Complete zero-center degree-two higher-nearby record. -/
def normalizedDegreeTwoFinalLinks (j : Elliptic.Kind) :
    W4W1.CenterHigherNearbyRemainder.RequiredDegreeTwoFinalLinks 0 j :=
  degreeTwoFinalLinks j (normalizedDegreeTwoRadiusOutput j)

/-- The all-degree geometric identity supplies the sole native field of the normalized
degree-three radius core. -/
theorem normalizedDegreeThreeRadiusNative (j : Elliptic.Kind) :
    DegreeThreeRadiusNative j (normalizedDegreeThreeRadiusEvaluationCore j) := by
  intro r hr hrsmall a
  exact degreeThree_native_of_radiusNativeCoordinateIdentity j r hr hrsmall
    (W4W1.CenterPuncturedRadiusSections.normalizedRadiusBase j r hr hrsmall)
    (W4W1.CenterPuncturedRadiusSections.normalizedRadiusComponentStabilizer
      j r hr hrsmall)
    (normalizedRadiusNativeCoordinateIdentity 2 j r hr hrsmall) a

/-- Complete normalized degree-three radius output. -/
def normalizedDegreeThreeRadiusOutput (j : Elliptic.Kind) :
    RequiredDegreeThreeRadiusOutput j :=
  degreeThreeRadiusOutputOfCore j (normalizedDegreeThreeRadiusEvaluationCore j)
    (normalizedDegreeThreeRadiusNative j)

/-- Complete zero-center degree-three higher-nearby record. -/
def normalizedDegreeThreeFinalLinks (j : Elliptic.Kind) :
    W4W1.CenterHigherNearbyRemainder.RequiredDegreeThreeFinalLinks 0 j :=
  degreeThreeFinalLinks j (normalizedDegreeThreeRadiusOutput j)

end W4W1.CenterHigherNearbyNormalizedFinal
