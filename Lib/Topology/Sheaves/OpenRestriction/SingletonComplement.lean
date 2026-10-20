/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Sheaves.OpenRestriction.StalkUnit
import Lib.Topology.Sheaves.OpenRestriction.StalkCriterion
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The unit `F ⟶ j_*j^*F` for an open with a single missing point

If the complement of the open `U` is the single point `p` and the unit `F ⟶ j_*j^*F` is an
isomorphism on the stalk at `p`, then it is an isomorphism of sheaves: at the points of `U` it is
always an isomorphism on stalks, and a morphism of sheaves is an isomorphism when it is one on all
stalks (Iversen, *Cohomology of Sheaves*, II.6).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open TopCat.Sheaf.OpenRestriction
universe u

/-- The stalk maps of the unit are isomorphisms at every point outside `U` when the complement
is the single point `p` where it is one. -/
theorem nearbyStalkUnit_isIso_outside_of_singleton_complement {X : TopCat.{u}} (U : Opens X)
    (p : X) (hcompl : (U : Set X)ᶜ = {p}) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (hp : IsIso (nearbyStalkUnit U F p)) (x : X) (hx : x ∉ U) :
    IsIso (nearbyStalkUnit U F x) := by
  have hxp : x = p := by
    have : x ∈ ((U : Set X)ᶜ) := hx
    rw [hcompl] at this
    exact this
  rw [hxp]
  exact hp

def nearbyRestrictionIsoOfSingletonComplement {X : TopCat.{u}} (U : Opens X) (p : X)
  (hcompl : (U : Set X)ᶜ = {p}) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
  (hp : IsIso (nearbyStalkUnit U F p)) : F ≅ (nearbyExtension U).obj F :=
  have : IsIso ((nearbyRestrictionUnit U).app F) :=
    nearbyRestrictionUnit_app_isIso_of_isIso_outside U F
      (nearbyStalkUnit_isIso_outside_of_singleton_complement U p hcompl F hp)
  asIso ((nearbyRestrictionUnit U).app F)

theorem nearbyRestrictionIsoOfSingletonComplement_hom {X : TopCat.{u}} (U : Opens X) (p : X)
  (hcompl : (U : Set X)ᶜ = {p}) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
  (hp : IsIso (nearbyStalkUnit U F p)) :
  (nearbyRestrictionIsoOfSingletonComplement U p hcompl F hp).hom = (nearbyRestrictionUnit U).app F :=
  rfl

end Geometry.Toric.A2
