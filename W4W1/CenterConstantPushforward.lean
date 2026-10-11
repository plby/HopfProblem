/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CenterProjectionFibres
import Lib.Topology.Sheaves.ConstantPushforward

/-!
# Constant-sheaf pushforward for the center family

This CHARGED smoke test applies the generic connected-preimage theorem to the actual center
projection.  It identifies only the canonical ordinary-pushforward sheaf map.  It makes no
statement about higher direct images, local systems, Leray differentials, coefficients of a
transgression, or a world arrow.
-/

noncomputable section

open CategoryTheory

namespace W4W1.CenterFamily



attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace

/-- The canonical map from the integral constant sheaf on the base to the pushforward of the
integral constant sheaf on the center space is an isomorphism, for every framing. -/
theorem centerProjection_integralConstant_pushforwardHom_isIso (ell : ℤ) :
    IsIso
      (TopCat.ConstantSheaf.pushforwardHom
        (AddCommGrpCat.of (ULift.{0} ℤ)) (projectionHom ell)) := by
  let : LocallyPathConnectedSpace SpecialPeriods.TriangleCompactifiedOrbitSpace :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  apply TopCat.ConstantSheaf.pushforwardHom_isIso
  intro U hU
  exact centerProjection_preimage_isConnected ell hU

end W4W1.CenterFamily
