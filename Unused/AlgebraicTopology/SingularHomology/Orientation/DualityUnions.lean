/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityUnions

/-!
# Unused lemmas on open subsets and increasing unions

The unfoldings of the two intersection inclusions (`intersectionLeft_eq`,
`intersectionRight_eq`) and the vanishing at a later stage of a compactly supported class of a
stage of an increasing union that vanishes in the union (`exists_compactSupport_stage_eq_zero`).
Moved verbatim from `Lib.AlgebraicTopology.SingularHomology.Orientation.DualityUnions`.
-/

open Set Function CategoryTheory Topology

@[expose] public noncomputable section

namespace PoincareDuality

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open ManifoldOrientation SingularCapProduct CochainCocycle TopologicalSpace
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

section Inclusions

variable {M : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M]

omit [T2Space M] in
theorem intersectionLeft_eq (U V : TopologicalSpace.Opens M) :
    intersectionLeft U V = ContinuousMap.inclusion (inter_subset_left : (U : Set M) ∩ V ⊆ U) := rfl

omit [T2Space M] in
theorem intersectionRight_eq (U V : TopologicalSpace.Opens M) :
    intersectionRight U V = ContinuousMap.inclusion (inter_subset_right : (U : Set M) ∩ V ⊆ V) := rfl

end Inclusions

section Increasing

variable {M : Type} [TopologicalSpace M]

variable [T2Space M]

/-- A compactly supported class of a stage vanishing in the union vanishes in a later stage. -/
theorem exists_compactSupport_stage_eq_zero (U : ℕ → TopologicalSpace.Opens M) (hmono : Monotone U)
    (hcover : (⋃ i, (U i : Set M)) = Set.univ) (k i : ℕ) (α : CompactlySupportedCohomology (U i) k)
    (hα : extendCompactSupport (U i) k α = 0) :
    ∃ j, ∃ hij : i ≤ j, compactSupportMap (ContinuousMap.inclusion (hmono hij))
      (inclusion_isOpenEmbedding (hmono hij)) k α = 0 := by
  obtain ⟨C, hC, φ, rfl⟩ := exists_ofCompactIn_eq (U i) k α
  rw [extendCompactSupport_ofCompactIn, ofCompact_eq_zero_iff] at hα
  obtain ⟨C', hCC', h0⟩ := hα
  obtain ⟨j₀, hj₀⟩ := exists_index_of_isCompact U hmono hcover C'.isCompact
  refine ⟨max i j₀, le_max_left i j₀, ?_⟩
  have hC'j : (C' : Set M) ⊆ U (max i j₀) := hj₀.trans (hmono (le_max_right i j₀))
  rw [compactSupportMap_ofCompactIn _ _ (fun _ => rfl) C hC (Set.Subset.trans hCC' hC'j),
    ← ofCompactIn_restriction (U (max i j₀)) hCC' _ hC'j]
  rw [compactRestriction_eq] at h0
  rw [h0, map_zero]

end Increasing

end PoincareDuality

end

#print axioms PoincareDuality.intersectionLeft_eq
#print axioms PoincareDuality.intersectionRight_eq
#print axioms PoincareDuality.exists_compactSupport_stage_eq_zero
