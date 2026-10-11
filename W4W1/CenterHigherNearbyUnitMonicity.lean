/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterHigherCohomologyMonicity
import W4W1.CenterHigherNearbyNormalizedFinal

/-!
# Finite-puncture monicity of the actual higher nearby units

The complete zero-center nearby comparisons identify the actual degree-two and degree-three
open-restriction stalk units with the finite filling pullbacks, up to explicit isomorphisms and
the invariant embedding.  Since the filling pullbacks are mono, the nearby units are mono.

Only finite punctures are handled here.  No assertion about the cusp or global
Mayer--Vietoris assembly is made.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory

namespace W4W1.CenterHigherNearbyUnitMonicity

open W4W1.CenterHigherCohomologyMonicity
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherNearbyComparison
open W4W1.CenterHigherNearbyNormalizedFinal
open W4W1.CenterHigherNearbyRemainder
open W4W1.CenterHigherNearbyUnit

theorem finiteNearbyUnitTwo_mono_of_comparison (j : Elliptic.Kind)
    (c : RequiredDegreeTwoNearbyComparison 0 j) :
    Mono (finiteNearbyUnit 0 2 j) := by
  letI : Mono (finitePullbackTwo j) := finitePullbackTwo_mono j
  let rhs := c.special.specialStalkToFilling.hom ≫ finitePullbackTwo j
  haveI : Mono rhs := by
    dsimp only [rhs]
    infer_instance
  apply mono_of_mono_fac (h := rhs)
  simpa only [rhs, finitePullbackTwo_eq_actual_pullback, Category.assoc] using c.compatibility

theorem finiteNearbyUnitThree_mono_of_comparison (j : Elliptic.Kind)
    (c : RequiredDegreeThreeNearbyComparison 0 j) :
    Mono (finiteNearbyUnit 0 3 j) := by
  letI : Mono (finitePullbackThree j) := finitePullbackThree_mono j
  let rhs := c.special.specialStalkToFilling.hom ≫ finitePullbackThree j
  haveI : Mono rhs := by
    dsimp only [rhs]
    infer_instance
  apply mono_of_mono_fac (h := rhs)
  simpa only [rhs, finitePullbackThree_eq_actual_pullback, Category.assoc] using c.compatibility

theorem normalizedFiniteNearbyUnitTwo_mono (j : Elliptic.Kind) :
    Mono (finiteNearbyUnit 0 2 j) :=
  finiteNearbyUnitTwo_mono_of_comparison j
    (degreeTwoComparison (normalizedDegreeTwoFinalLinks j))

theorem normalizedFiniteNearbyUnitThree_mono (j : Elliptic.Kind) :
    Mono (finiteNearbyUnit 0 3 j) :=
  finiteNearbyUnitThree_mono_of_comparison j
    (degreeThreeComparison (normalizedDegreeThreeFinalLinks j))

end W4W1.CenterHigherNearbyUnitMonicity
