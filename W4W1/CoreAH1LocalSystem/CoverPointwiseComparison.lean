/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterRegularH1LocalSystem
import W4W1.FreeCoverLift
import Lib.Topology.Sheaves.OpenRestrictionStalk
import W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison

/-!
# The coherent H¹ stalk comparison over the actual regular principal cover

This charged adapter instantiates the pointwise comparison with the based equivariant lift from the
free-group cover to the displayed triangle cover.  It is the common input to the subsequent
deck-equivariance and local-constancy proofs.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace W4W1.CoreAH1LocalSystem.CoverPointwiseComparison

open W4W1.CenterR1ResolutionModel
open W4W1.CenterRegularH1LocalSystem
open W4W1.CenterRegularLocalProductZero

attribute [local instance] SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleOrbitChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace

/-- The based lift used to mark the fibre over a point of the actual regular principal cover. -/
abbrev sourceLift := SpecialPeriods.Triangle.freeCoverLift

/-- The covering lift lies over the same regular point as the source free-cover point. -/
theorem sourceLift_baseQuotient
    (e : SpecialPeriods.Triangle.freeGroupCover.TotalSpace) :
    D.baseQuotient (sourceLift e) = quotientPoint (regularCoverProjection e) := by
  change
    SpecialPeriods.triangleRegularProject (sourceLift e) =
      SpecialPeriods.Threefold.regularBiholomorph.symm
        (SpecialPeriods.Threefold.regularBiholomorph
          (SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph.symm
            (SpecialPeriods.Triangle.freeGroupCover.proj e)))
  rw [SpecialPeriods.Triangle.freeCoverLift_project]
  exact SpecialPeriods.Threefold.regularBiholomorph.symm_apply_apply _ |>.symm

/-- The actual derived `R¹`, restricted to the regular open subspace. -/
abbrev restrictedR1 :
    TopCat.Sheaf AddCommGrpCat
      (TopCat.of SpecialPeriods.Threefold.regularPatch) :=
  (TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj (R1 0)

/-- Pointwise comparison using the based, deck-equivariant geometric marking. -/
def stalkMap (e : SpecialPeriods.Triangle.freeGroupCover.TotalSpace) :
    restrictedR1.presheaf.stalk (regularCoverProjection e) ⟶
      AddCommGrpCat.of (Module.Dual ℤ PeriodLattice) :=
  (TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (R1 0)
      (regularCoverProjection e)).inv ≫
    W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.r1StalkToDualLattice
      (regularCoverProjection e) (sourceLift e) (sourceLift_baseQuotient e)

/-- The coherent comparison is an isomorphism at every free-cover point. -/
theorem stalkMap_isIso (e : SpecialPeriods.Triangle.freeGroupCover.TotalSpace) :
    IsIso (stalkMap e) := by
  dsimp only [stalkMap]
  exact IsIso.comp_isIso'
    (Iso.isIso_inv
      (TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (R1 0)
        (regularCoverProjection e)))
    (W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.r1StalkToDualLattice_isIso
      (regularCoverProjection e) (sourceLift e) (sourceLift_baseQuotient e))

end W4W1.CoreAH1LocalSystem.CoverPointwiseComparison
