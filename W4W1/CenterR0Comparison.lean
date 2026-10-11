/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CenterConstantPushforward
import Center.Proof.Compat.LerayDegreeZero

/-!
# Degree-zero higher direct image for the center family

This CHARGED adapter combines the actual center family's canonical constant-sheaf
ordinary-pushforward comparison with the generic degree-zero right-derived comparison.  It proves
only that the integral constant sheaf on the base is isomorphic to the literal `R⁰` of the center
projection.  It does not choose an orientation coordinate, compute `R¹` or another positive-degree
higher direct image, construct a local system or Leray page, or prove a world arrow.
-/

noncomputable section

open CategoryTheory

namespace W4W1.CenterFamily

open CategoryTheory.Sheaf.Leray

/-- The integral constant sheaf on the base is the actual degree-zero higher direct image of the
integral constant sheaf along the center projection, for every framing. -/
def centerProjection_integralConstant_r0Iso (ell : ℤ) :
    TopCat.ConstantSheaf.integralSheaf (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace) ≅
      higherDirectImageSheaf (projectionHom ell)
        (TopCat.ConstantSheaf.integralSheaf (TopCat.of (CenterSpace ell))) 0 := by
  let m := TopCat.ConstantSheaf.pushforwardHom
    (AddCommGrpCat.of (ULift.{0} ℤ)) (projectionHom ell)
  have hm : IsIso m :=
    centerProjection_integralConstant_pushforwardHom_isIso ell
  let e : _ ≅ _ := @asIso _ _ _ _ m hm
  exact e ≪≫
    (higherDirectImageZeroSheafIsoPushforward (projectionHom ell)
      (TopCat.ConstantSheaf.integralSheaf (TopCat.of (CenterSpace ell)))).symm

end W4W1.CenterFamily
