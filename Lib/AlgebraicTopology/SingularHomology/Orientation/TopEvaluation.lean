/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityUnions

/-!
# Top cohomology by evaluation on the fundamental class

For a closed, path-connected, oriented `n`-manifold `M`, the evaluation on the fundamental class
`H^n(M) → ℤ`, `α ↦ ⟨α, [M]⟩`, is the composite of the duality map `α ↦ [M] ⌢ α` with the
augmentation `H_0(M) ≅ ℤ` (`topEvaluation_apply`), hence bijective by Poincaré duality
(`topEvaluation_bijective`; the accepted textbook P40).

## Main results

* `PoincareDuality.topEvaluation`, `topEvaluation_apply`, `topEvaluation_bijective`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.3, Theorem 3.30 and the cap product

## Tags

Poincaré duality, fundamental class, evaluation
-/

open Set Function CategoryTheory

@[expose] public noncomputable section

namespace PoincareDuality

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open ManifoldOrientation SingularCapProduct CochainCocycle TopologicalSpace
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

/-- The evaluation on the fundamental class, `H^n(M) → ℤ`, as the duality map followed by the
augmentation `H_0(M) ≅ ℤ`. -/
def topEvaluation {M : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [T2Space M] [CompactSpace M] [PathConnectedSpace M] (hn : 2 ≤ n) (μ : Orientation M n) :
    SingularCohomology M n →+ ℤ :=
  (SingularHomology.connectedHomologyZeroEquiv M).toAddEquiv.toAddMonoidHom.comp
    (absoluteDualityMap hn μ n 0 (Nat.add_zero n))

/-- The evaluation is bijective for a closed, path-connected, oriented manifold. -/
theorem topEvaluation_bijective {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [PathConnectedSpace M] (hn : 2 ≤ n) (μ : Orientation M n) :
    Function.Bijective (topEvaluation hn μ) :=
  (SingularHomology.connectedHomologyZeroEquiv M).bijective.comp
    ((isPoincareDuality hn μ).bijective n 0 (Nat.add_zero n))

/-- **The top duality map is the evaluation on the fundamental class**:
`ε([M] ⌢ α) = ⟨α, [M]⟩`. -/
theorem topEvaluation_apply {M : Type} [TopologicalSpace M] (r : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin (r + 1))) M] [T2Space M] [CompactSpace M]
    [PathConnectedSpace M] (hn : 2 ≤ r + 1) (μ : Orientation M (r + 1))
    (α : SingularCohomology M (r + 1)) :
    topEvaluation hn μ α = (cohomologyEvaluation intCoeff (chains M) r).hom α (fundamentalClass hn μ) := by
  obtain ⟨ψ, hψ⟩ := cocycleClass_surjective _ (r + 1) (cohomologyEquivOfEmpty M (r + 1) α)
  have hα : α = cohomologyProjection ∅ (r + 1) (cocycleClass _ (r + 1) ψ) := by
    rw [hψ, cohomologyProjection_cohomologyEquivOfEmpty]
  obtain ⟨w, hw⟩ := ModuleHomology.cycleClass_surjective _ (r + 1) (fundamentalClass hn μ)
  change (SingularHomology.connectedHomologyZeroEquiv M)
    (absoluteDualityMap hn μ (r + 1) 0 (Nat.add_zero (r + 1)) α) = _
  rw [absoluteDualityMap_apply, ← hψ, ← hw, relativeHomologyEquivOfEmpty_apply,
    relativeProjectionHomologyMap_cycleClass, augmentation_relativeCap_top, hα]
  have hproj : cohomologyProjection ∅ (r + 1) (cocycleClass _ (r + 1) ψ) =
      cocycleClass _ (r + 1) (mapCocycle (r + 1) (dualMap intCoeff (relativeProjection M ∅)) ψ) :=
    cohomologyHom_cocycleClass _ _ ψ
  rw [hproj]
  change _ = cohomologyEvaluation intCoeff _ r (positiveCocycleClass _ r (ofCocycle _ (r + 1) _))
    (HomologicalComplex.ChainCycleLift.cycleClass _ (r + 1) w)
  rw [cohomologyEvaluation_cocycle_cycle, positiveCocycleValue_eq_literal_val]
  rfl

end PoincareDuality
