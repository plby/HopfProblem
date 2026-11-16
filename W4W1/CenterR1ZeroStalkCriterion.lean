/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CanonicalPositive
import Lib.Topology.Sheaves.Cohomology.AddCommGroup
import W4W1.CenterR1ResolutionModel
import W4W1.CenterTopology

/-!
# Local criterion for the literal zero-centre `R¹` stalk map

This CHARGED adapter fixes the literal centre projection, integral coefficients, the current
chosen injective resolution, and degree one.  It packages the current positive-degree
normalization and local lift/kill criterion.  It does not assert proper base change: the final
isomorphism remains conditional on the displayed local lift and local kill hypotheses.
-/

noncomputable section

open TopologicalSpace Opposite CategoryTheory CategoryTheory.Limits

namespace W4W1.CenterR1ZeroStalkCriterion


open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre

/-- Integral coefficients in Mathlib's small additive category. -/
abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

/-- The literal point fibre at a regular base point. -/
abbrev centerFibre (b : CenterR1ResolutionModel.regularOpen) : Type :=
  Fibre (CenterPageEntrance.centerProjection 0) b.1

local instance centreFibreH1AddCommGroup (b : CenterR1ResolutionModel.regularOpen) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of (centerFibre b)) A) 1) :=
  CategoryTheory.Sheaf.instAddCommGroupH _ _

/-- The normalized literal map from the actual `R¹ 0` stalk to Ext-defined `H¹` of its fibre. -/
def r1StalkToFibreExtH1 (b : CenterR1ResolutionModel.regularOpen) :
    TopCat.Presheaf.stalk (CenterR1ResolutionModel.R1 0).obj b.1 ⟶
      AddCommGrpCat.of
        (CategoryTheory.Sheaf.H.{0}
          (TopCat.ConstantSheaf.sheaf (TopCat.of (centerFibre b)) A) 1) :=
  canonicalStalkToFibrePositive (CenterPageEntrance.centerProjection 0) b.1 A
    (CenterR1ResolutionModel.integralResolution 0) 0

/-- Local lifts and local kernel killing make the literal normalized zero-centre stalk map an
isomorphism.  This is a filtered-colimit criterion, not a base-change theorem. -/
theorem r1StalkToFibreExtH1_isIso
    (b : CenterR1ResolutionModel.regularOpen)
    (hlift : ∀ c : CategoryTheory.Sheaf.H.{0}
        (TopCat.ConstantSheaf.sheaf (TopCat.of (centerFibre b)) A) 1,
      ∃ (U : Opens (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace))
        (hb : b.1 ∈ U)
        (a : CategoryTheory.Sheaf.H'.{0}
          (TopCat.ConstantSheaf.sheaf (CenterFamily.CenterSpace 0) A) 1
          ((Opens.map (CenterPageEntrance.centerProjection 0)).obj U)),
        cohomologyEvaluation
          (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
          (fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1)
          (fibreInclusion_finite_fibres (CenterPageEntrance.centerProjection 0) b.1)
          (TopCat.ConstantSheaf.pushforwardHom A
            (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1))
          ((Opens.map (CenterPageEntrance.centerProjection 0)).obj U)
          (fibre_mem_preimage
            (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
            (CenterPageEntrance.centerProjection 0) b.1
            (map_fibreInclusion (CenterPageEntrance.centerProjection 0) b.1) U hb) 1 a = c)
    (hkill : ∀
        (U : Opens (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace))
        (hb : b.1 ∈ U)
        (a : CategoryTheory.Sheaf.H'.{0}
          (TopCat.ConstantSheaf.sheaf (CenterFamily.CenterSpace 0) A) 1
          ((Opens.map (CenterPageEntrance.centerProjection 0)).obj U)),
      cohomologyEvaluation
          (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
          (fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1)
          (fibreInclusion_finite_fibres (CenterPageEntrance.centerProjection 0) b.1)
          (TopCat.ConstantSheaf.pushforwardHom A
            (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1))
          ((Opens.map (CenterPageEntrance.centerProjection 0)).obj U)
          (fibre_mem_preimage
            (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
            (CenterPageEntrance.centerProjection 0) b.1
            (map_fibreInclusion (CenterPageEntrance.centerProjection 0) b.1) U hb) 1 a = 0 →
        ∃ (V : Opens (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace))
          (hVU : V ≤ U) (_hbV : b.1 ∈ V),
          (sourceCohomologyPresheaf
            (F := TopCat.ConstantSheaf.sheaf (CenterFamily.CenterSpace 0) A)
            (CenterPageEntrance.centerProjection 0) 1).map (homOfLE hVU).op a = 0) :
    IsIso (r1StalkToFibreExtH1 b) := by
  exact canonicalDerivedStalkEvaluation_isIso_of_local_lift_killPositive
    (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
    (fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1)
    (fibreInclusion_finite_fibres (CenterPageEntrance.centerProjection 0) b.1)
    (TopCat.ConstantSheaf.pushforwardHom A
      (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1))
    (CenterPageEntrance.centerProjection 0) b.1
    (map_fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
    (CenterR1ResolutionModel.integralResolution 0) 0 hlift hkill

end W4W1.CenterR1ZeroStalkCriterion
