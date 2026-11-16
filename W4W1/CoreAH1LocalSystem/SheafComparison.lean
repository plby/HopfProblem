/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.Comparison
import W4W1.CoreAH1LocalSystem.LocalConstancy

/-!
# The actual regular R¹/local-system comparison

Charged production adapter assembling the coherent pointwise comparison, its literal local-constancy proof,
and its exact contragredient deck variance through generic principal-cover descent.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace W4W1.CoreAH1LocalSystem.SheafComparison

open W4W1.CenterRegularH1LocalSystem
open W4W1.CoreAH1LocalSystem.CoverPointwiseComparison

attribute [local instance] SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
attribute [local instance] regularCohomologyAction

/-- All coherence data for the actual regular `R¹` comparison, with local constancy derived
from sheafification representatives and compact-product fibre independence and equivariance
derived from the based covering lift. -/
def comparisonData :
    PrincipalCoverLocalSystem.StalkComparisonData
      (M := Module.Dual ℤ PeriodLattice)
      regularCoverProjection regularCoverProjection_isQuotientCoveringMap restrictedR1 where
  stalkMap := stalkMap
  section_isLocallyConstant := W4W1.CoreAH1LocalSystem.LocalConstancy.section_isLocallyConstant
  section_equivariant := W4W1.CoreAH1LocalSystem.DeckComparison.stalkMap_section_equivariant

/-- The descended comparison from the actual regular `R¹` to the geometric H¹ local system. -/
def comparisonHom : restrictedR1 ⟶ regularGeometricH1LocalSystem :=
  comparisonData.hom

/-- The actual regular `R¹` is isomorphic to the geometric H¹ local system. -/
theorem comparisonHom_isIso : IsIso comparisonHom := by
  let _ : ∀ e : SpecialPeriods.Triangle.freeGroupCover.TotalSpace,
      IsIso (comparisonData.stalkMap e) := fun e ↦ stalkMap_isIso e
  exact comparisonData.hom_isIso

end W4W1.CoreAH1LocalSystem.SheafComparison
