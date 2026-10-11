/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Lib.CategoryTheory.Sites.Leray.HigherDirectImageSheafification
import W4W1.CenterPageEntrance

/-!
# Resolution-presheaf model for the actual center `R¹`

This CHARGED adapter specializes the general sheafification theorem to the literal center
projection and integral coefficients.  The resulting presheaf has genuine restriction maps and
its value on an open `U` is computed by the pushed injective resolution over the actual inverse
image `f⁻¹(U)`.

This file is an entrance to the local-system computation, not that computation itself.  In
particular it makes no fibre-cohomology, proper-base-change, rank-one, specialization-index,
monodromy-matrix, or Leray-differential assertion.
-/

noncomputable section

open TopologicalSpace Opposite CategoryTheory

namespace W4W1.CenterR1ResolutionModel

open CategoryTheory.Sheaf.Leray


/-- The genuine first higher direct image of the actual integral center family. -/
abbrev R1 (ell : ℤ) : AbelianSheaf (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace) :=
  higherDirectImageSheaf (CenterPageEntrance.centerProjection ell)
    (CenterPageEntrance.integralCoefficients ell) 1

/-- Mathlib's chosen injective resolution of the literal integral coefficient sheaf. -/
abbrev integralResolution (ell : ℤ) :
    InjectiveResolution (CenterPageEntrance.integralCoefficients ell) :=
  injectiveResolution (CenterPageEntrance.integralCoefficients ell)

/-- The actual degree-one resolution-cohomology presheaf on the compactified triangle base. -/
abbrev resolutionPresheaf (ell : ℤ) :
    TopCat.Presheaf AddCommGrpCat (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace) :=
  homologyPresheaf
    (pushedResolution (CenterPageEntrance.centerProjection ell) (integralResolution ell)) 1

/-- The literal `R¹` is the sheafification of the actual resolution-cohomology presheaf. -/
def r1SheafificationIso (ell : ℤ) :
    R1 ell ≅
      (TopCat.Sheaf.sheafification (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace)).obj
        (resolutionPresheaf ell) :=
  higherDirectImageResolutionSheafificationIso
    (CenterPageEntrance.centerProjection ell) (CenterPageEntrance.integralCoefficients ell)
      (integralResolution ell) 1

/-- Restriction in the resolution model is the genuine restriction map of the resolution
presheaf, not a supplied matrix. -/
abbrev restriction {ell : ℤ}
    {U V : Opens (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace)} (i : U ⟶ V) :
    (resolutionPresheaf ell).obj (op V) ⟶ (resolutionPresheaf ell).obj (op U) :=
  (resolutionPresheaf ell).map i.op

/-- The actual regular locus of the center base. -/
abbrev regularOpen : Opens (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace) :=
  SpecialPeriods.Threefold.regularPatch

/-- Degree-one cohomology of the chosen integral resolution on the actual inverse image of the
regular locus. -/
abbrev regularResolutionCohomology (ell : ℤ) : AddCommGrpCat :=
  (inverseImageResolutionSections (CenterPageEntrance.centerProjection ell)
    (integralResolution ell) regularOpen).homology 1

/-- The regular-open value of the resolution presheaf is literally resolution cohomology on
the actual preimage of the regular locus. -/
def resolutionPresheafRegularIso (ell : ℤ) :
    (resolutionPresheaf ell).obj (op regularOpen) ≅ regularResolutionCohomology ell :=
  higherDirectImageResolutionPresheafObjIso
    (CenterPageEntrance.centerProjection ell) (integralResolution ell) 1 regularOpen

/-- Every actual `R¹` stalk is a neighborhood colimit of the same resolution-cohomology
presheaf.  No identification with the cohomology of the point fibre is made. -/
def r1StalkResolutionIso (ell : ℤ)
    (b : SpecialPeriods.TriangleCompactifiedOrbitSpace) :
    TopCat.Presheaf.stalk (R1 ell).obj b ≅
      TopCat.Presheaf.stalk (resolutionPresheaf ell) b :=
  higherDirectImageResolutionStalkIso
    (CenterPageEntrance.centerProjection ell) (CenterPageEntrance.integralCoefficients ell)
      (integralResolution ell) 1 b

end W4W1.CenterR1ResolutionModel
