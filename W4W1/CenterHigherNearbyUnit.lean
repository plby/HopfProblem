/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Sheaves.OpenRestriction.StalkUnit
import W4W1.CenterPageEntrance

/-!
# The actual center higher-direct-image unit toward the regular locus

On the `T₁` center base, the special-to-nearby map is the stalk of the open-immersion unit
`Rⁿ ⟶ j_*j^*Rⁿ` for the regular open immersion `j`.  Its target is the filtered colimit of
sections on punctured neighborhoods.  This file constructs that unconditional sheaf map in all
degrees and names its degree-two and degree-three instances.

No fibre-cohomology, local-system, invariant-coordinate, overlap, or Leray comparison is asserted.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open TopologicalSpace CategoryTheory CategoryTheory.Limits

namespace W4W1.CenterHigherNearbyUnit

open CategoryTheory.Sheaf.Leray

open TopCat.Sheaf.OpenRestriction

abbrev Base := SpecialPeriods.TriangleCompactifiedOrbitSpace

abbrev regularOpen : Opens (TopCat.of Base) :=
  SpecialPeriods.Threefold.regularPatch

abbrev finitePoint (j : Elliptic.Kind) : Base :=
  SpecialPeriods.Threefold.puncturePoint (Option.some j)

/-- The genuine `n`th higher direct image of the actual center projection. -/
abbrev R (ell : ℤ) (n : ℕ) : AbelianSheaf (TopCat.of Base) :=
  higherDirectImageSheaf (CenterPageEntrance.centerProjection ell)
    (CenterPageEntrance.integralCoefficients ell) n

/-- A finite point lies outside the regular open, so the target below is genuinely built from
punctured neighborhoods. -/
theorem finitePoint_not_mem_regularOpen (j : Elliptic.Kind) :
    finitePoint j ∉ regularOpen := by
  rw [SpecialPeriods.Threefold.not_mem_regularPatch_iff]
  exact ⟨Option.some j, rfl⟩

/-- The nearby-sections object of `Rⁿ` at a finite point. -/
abbrev finiteNearbySections (ell : ℤ) (n : ℕ) (j : Elliptic.Kind) : AddCommGrpCat.{0} :=
  nearbySectionsStalk regularOpen (R ell n) (finitePoint j)

/-- The correct sheaf-theoretic special-to-nearby map on a `T₁` base: the stalk of
`Rⁿ ⟶ j_*j^*Rⁿ`, not `Presheaf.stalkSpecializes` between two points. -/
def finiteNearbyUnit (ell : ℤ) (n : ℕ) (j : Elliptic.Kind) :
    TopCat.Presheaf.stalk (R ell n).obj (finitePoint j) ⟶
      finiteNearbySections ell n j :=
  nearbyStalkUnit regularOpen (R ell n) (finitePoint j)

/-- The actual degree-two open-immersion stalk unit. -/
abbrev finiteNearbyUnitTwo (ell : ℤ) (j : Elliptic.Kind) :=
  finiteNearbyUnit ell 2 j

/-- The actual degree-three open-immersion stalk unit. -/
abbrev finiteNearbyUnitThree (ell : ℤ) (j : Elliptic.Kind) :=
  finiteNearbyUnit ell 3 j

/-- The nearby target is definitionally the neighborhood colimit of the pushed regular
restriction. -/
theorem finiteNearbySections_eq_colimit (ell : ℤ) (n : ℕ) (j : Elliptic.Kind) :
    finiteNearbySections ell n j =
      colimit (nearbyNeighborhoodDiagram regularOpen (R ell n) (finitePoint j)) :=
  nearbySectionsStalk_eq_colimit regularOpen (R ell n) (finitePoint j)

end W4W1.CenterHigherNearbyUnit
