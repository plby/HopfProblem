/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterCuspH1LiteralFibre

/-!
# Positive-degree pullback from the actual cusp patch to a regular fibre

This CHARGED adapter applies integral universal-coefficient evaluation to the already released
all-degree homology surjectivity of a sufficiently small literal regular fibre inside the actual
cusp patch.  It proves that native singular-cohomology pullback is injective in every positive
degree, uniformly at one cusp-radius scale.

This file makes no sheaf, stalk-unit, extension, Leray-page, spectral-sequence, convergence,
abutment, differential, filtration, or world-arrow claim.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section



namespace W4W1.CenterCuspPositiveLiteralPullback

open W4W1.CenterCuspH1LiteralFibre
open W4W1.CenterCuspH1PatchFibre
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterRegularHigherComparison

/-- Positive-degree integral singular-cohomology pullback from the literal cusp patch to the
distinguished literal regular fibre.  The cohomological degree is `q + 1`. -/
def literalCuspRadiusPullbackPositive
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    (AlgebraicTopology.SingularCochains.complex cuspPreimage
        (AddCommGrpCat.of (ULift.{0} ℤ))).homology (q + 1) ⟶
      (AlgebraicTopology.SingularCochains.complex
        (Fibre (cuspRadiusRegularBase r hr))
        (AddCommGrpCat.of (ULift.{0} ℤ))).homology (q + 1) :=
  HomologicalComplex.homologyMap
    (AlgebraicTopology.SingularCochains.pullback
      (AddCommGrpCat.of (ULift.{0} ℤ))
      (literalCuspRadiusFibreIntoPatch r hr hrsmall)) (q + 1)

/-- At a native small-fibre scale, positive-degree integral cohomology restriction from the
literal cusp patch to the distinguished literal regular fibre is injective. -/
theorem literalCuspRadiusPullbackPositive_injective
    (q : ℕ) {r δ : ℝ} (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrδ : r ≤ δ)
    (hδ : ∀ (t : ℂ), t ≠ 0 → ‖t‖ ≤ δ → ∀ n : ℕ,
      Function.Surjective
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomologyCuspFibre.actualFibreInclusion CuspData t) n)) :
    Function.Injective (literalCuspRadiusPullbackPositive q r hr hrsmall) := by
  let hfull := ThreefoldHomologyFinitenessCusp.fullHomology_free CuspData q
  let hpatch : Module.Free ℤ
      ((AlgebraicTopology.SingularCochains.chains cuspPreimage).homology q) := by
    let _ := hfull
    exact Module.Free.of_equiv
      (PeriodTorusHigherHomology.homeomorphHomologyEquiv
        cuspPatchPreimageHomeomorph q)
  let hprojective : Module.Projective ℤ
      ((AlgebraicTopology.SingularCochains.chains cuspPreimage).homology q) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hpatch
  let hchains (k : ℕ) : Module.Free ℤ
      ((AlgebraicTopology.SingularCochains.chains cuspPreimage).X k) :=
    AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.singularChains_free
      cuspPreimage k
  exact
    @AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntDualHomologyMap_injective_of_homologyMap_surjective
      _ _ hchains
        (SingularChains.singularChainMap
          (literalCuspRadiusFibreIntoPatch r hr hrsmall)) q hprojective
        (literalCuspRadiusFibreIntoPatch_homology_surjective
          hr hrsmall hrδ hδ (q + 1))

/-- One positive radius works for the literal cusp-patch pullbacks in every positive
cohomological degree. -/
theorem exists_uniform_literalCuspRadiusPullbackPositive_injective :
    ∃ (δ : ℝ)
      (hδsmall : δ ≤ SpecialPeriods.Threefold.specialBaseCover.radius none),
      0 < δ ∧
      ∀ (q : ℕ) (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ),
        Function.Injective
          (literalCuspRadiusPullbackPositive q r hr (hrδ.trans hδsmall)) := by
  obtain ⟨δ₀, hδ₀, _hδ₀radius, hsmall⟩ :=
    ThreefoldHomologyCuspFibre.exists_smallFibreInclusion_homology_surjective CuspData
  let δ := min δ₀ (SpecialPeriods.Threefold.specialBaseCover.radius none)
  have hδ : 0 < δ :=
    lt_min hδ₀ (SpecialPeriods.Threefold.specialBaseCover.radius_pos none)
  refine ⟨δ, min_le_right _ _, hδ, ?_⟩
  intro q r hr hrδ
  exact literalCuspRadiusPullbackPositive_injective q hr
    (hrδ.trans (min_le_right _ _)) (hrδ.trans (min_le_left _ _)) hsmall

end W4W1.CenterCuspPositiveLiteralPullback
