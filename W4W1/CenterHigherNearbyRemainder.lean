/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterFiniteCofinalEvaluation
import W4W1.CenterRegularHigherNearbyModels

/-!
# Exact remaining higher-nearby comparison seam

Finite-center base change and comparison with the fixed filling are unconditional. On the regular
side, the geometric degree-two and degree-three local systems, their single-meridian invariant
lattices, and their tautological embeddings in native nearby cohomology are also unconditional.
This CHARGED conditional-interface owner packages exactly the remaining inputs in each degree:
the two sheaf links and the final open-unit/pullback compatibility square. It constructs no
inhabitant of either final-link structure.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory
open AlgebraicTopology.SingularCochains

namespace W4W1.CenterHigherNearbyRemainder

open TopCat.Sheaf.OpenRestriction
open W4W1.CenterFiniteCofinalEvaluation
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherNearbyComparison
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterRegularHigherNearbyModels

/-- After all unconditional finite and regular-model work, these are the exact remaining
degree-two charged links. -/
structure RequiredDegreeTwoFinalLinks (ell : ℤ) (j : Elliptic.Kind) where
  sheaf : RequiredDegreeTwoSheafLinks ell j
  compatibility :
    finiteNearbyUnit ell 2 j ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
            (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
              sheaf.regularComparison.hom).hom) ≫
        sheaf.regularNearbyIso.hom ≫ localInvariantTwoToNearby j =
      (requiredSpecialFibreComparison ell 1 j).specialStalkToFilling.hom ≫
        HomologicalComplex.homologyMap
          (pullback A
            (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) 2

/-- The exact remaining degree-three charged links. -/
structure RequiredDegreeThreeFinalLinks (ell : ℤ) (j : Elliptic.Kind) where
  sheaf : RequiredDegreeThreeSheafLinks ell j
  compatibility :
    finiteNearbyUnit ell 3 j ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
            (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
              sheaf.regularComparison.hom).hom) ≫
        sheaf.regularNearbyIso.hom ≫ localInvariantThreeToNearby j =
      (requiredSpecialFibreComparison ell 2 j).specialStalkToFilling.hom ≫
        HomologicalComplex.homologyMap
          (pullback A
            (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) 3

/-- The remaining degree-two links assemble the complete higher-nearby comparison record. -/
def degreeTwoComparison {ell : ℤ} {j : Elliptic.Kind}
    (h : RequiredDegreeTwoFinalLinks ell j) :
    RequiredDegreeTwoNearbyComparison ell j where
  special := requiredSpecialFibreComparison ell 1 j
  regular := degreeTwoControl h.sheaf
  compatibility := h.compatibility

/-- The remaining degree-three links assemble the complete higher-nearby comparison record. -/
def degreeThreeComparison {ell : ℤ} {j : Elliptic.Kind}
    (h : RequiredDegreeThreeFinalLinks ell j) :
    RequiredDegreeThreeNearbyComparison ell j where
  special := requiredSpecialFibreComparison ell 2 j
  regular := degreeThreeControl h.sheaf
  compatibility := h.compatibility

end W4W1.CenterHigherNearbyRemainder
