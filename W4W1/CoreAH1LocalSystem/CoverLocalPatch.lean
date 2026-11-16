/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CoreAH1LocalSystem.CoverPointwiseComparison
import W4W1.CoreAH1LocalSystem.LocalProductChart

/-!
# A local quotient patch coherent with the actual cover lift

Near any point of the free cover, the continuous based lift lands in the target slice of the
triangle-cover local inverse at that point.  On this open neighborhood, the lift selected by the
local product chart is therefore the actual based lift used by the stalk comparison.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory


namespace W4W1.CoreAH1LocalSystem.CoverLocalPatch

open W4W1.CenterRegularLocalProductZero
open W4W1.CenterRegularH1LocalSystem
open W4W1.CoreAH1LocalSystem.CoverPointwiseComparison
open W4W1.CoreAH1LocalSystem.LocalProductChart

attribute [local instance] SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleOrbitChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace

abbrev Source := SpecialPeriods.Triangle.freeGroupCover.TotalSpace

/-- The open source neighborhood on which the actual cover lift lies in the target slice of the
local inverse based at `e₀`. -/
def liftTargetPatch (e₀ : Source) : Opens Source :=
  ⟨sourceLift ⁻¹'
      (DiagonalQuotient.baseLocalInverse covering (sourceLift e₀)).target,
    (DiagonalQuotient.baseLocalInverse covering (sourceLift e₀)).open_target.preimage
      SpecialPeriods.Triangle.freeCoverLift.continuous⟩

theorem mem_liftTargetPatch (e₀ : Source) : e₀ ∈ liftTargetPatch e₀ := by
  exact covering.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target

theorem sourceLift_baseQuotient_mem_patch
    (e₀ e : Source) (he : e ∈ liftTargetPatch e₀) :
    D.baseQuotient (sourceLift e) ∈
      DiagonalQuotient.patch covering (sourceLift e₀) := by
  change D.baseQuotient (sourceLift e) ∈
    (DiagonalQuotient.baseLocalInverse covering (sourceLift e₀)).source
  have h := (DiagonalQuotient.baseLocalInverse covering (sourceLift e₀)).map_target he
  change DiagonalQuotient.baseQuotient SpecialPeriods.TriangleGroup
    SpecialPeriods.TriangleRegularPoint (sourceLift e) ∈
      (DiagonalQuotient.baseLocalInverse covering (sourceLift e₀)).source
  simpa [DiagonalQuotient.baseLocalInverse] using h

theorem regularCoverProjection_mem_regularPatchAtLift
    (e₀ e : Source) (he : e ∈ liftTargetPatch e₀) :
    regularCoverProjection e ∈ regularPatchAtLift (sourceLift e₀) := by
  change quotientPoint (regularCoverProjection e) ∈
    DiagonalQuotient.patch covering (sourceLift e₀)
  rw [← sourceLift_baseQuotient e]
  exact sourceLift_baseQuotient_mem_patch e₀ e he

/-- On the coherent source patch, the local lift chosen by the product chart is the actual
based lift used in the pointwise stalk comparison. -/
theorem localLiftAtRegularPoint_eq_sourceLift
    (e₀ e : Source) (he : e ∈ liftTargetPatch e₀) :
    localLiftAtRegularPoint (sourceLift e₀) (regularCoverProjection e)
        (regularCoverProjection_mem_regularPatchAtLift e₀ e he) =
      sourceLift e := by
  change DiagonalQuotient.baseLocalInverse covering (sourceLift e₀)
      (quotientPoint (regularCoverProjection e)) = sourceLift e
  rw [← sourceLift_baseQuotient e]
  change DiagonalQuotient.baseLocalInverse covering (sourceLift e₀)
      (DiagonalQuotient.baseQuotient SpecialPeriods.TriangleGroup
        SpecialPeriods.TriangleRegularPoint (sourceLift e)) = sourceLift e
  simpa [DiagonalQuotient.baseLocalInverse] using
    (DiagonalQuotient.baseLocalInverse covering (sourceLift e₀)).right_inv he

end W4W1.CoreAH1LocalSystem.CoverLocalPatch
