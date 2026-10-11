/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization
import W4W1.CenterCuspH1PatchFibre

/-!
# Literal regular-fibre form of the small cusp-patch input

This CHARGED geometric adapter restricts the actual center cusp-patch chart to the native regular
fibre at the distinguished radius parameter.  The result is a homeomorphism with the literal
point fibre of the global zero-center projection.  Consequently the released native
small-fibre homology surjectivity becomes surjectivity for literal regular-fibre inclusion into
the literal cusp-patch preimage.  Integral UCT then makes the induced degree-one cohomology
pullback injective.

This file makes no sheaf, open-restriction, stalk, extension, Leray-page, spectral-sequence,
abutment, differential, filtration, or world-arrow claim.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Set TopologicalSpace
open scoped ContinuousMap

namespace W4W1.CenterCuspH1LiteralFibre

open W4W1.CenterCuspH1PatchFibre
open W4W1.CenterCuspPuncturedMonodromy
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterCuspRadiusSections
open W4W1.CenterRegularHigherComparison

attribute [local instance]
  SpecialPeriods.triangleCompactifiedChartedSpace

/-- The fibre of the literal cusp-patch preimage over the distinguished regular base. -/
abbrev CuspRadiusFibreInPatch (r : ℝ) (hr : 0 < r) :=
  {x : cuspPreimage //
    W4W1.CenterFamily.projection 0 x.1 = (cuspRadiusRegularBase r hr).1}

/-- Restriction of the cusp-patch chart to the native fibre over its exact distinguished
parameter. -/
def nativeCuspRadiusFibreInPatchHomeomorph
    (r : ℝ) (hr : 0 < r) :
    NativeCuspRadiusFibre r hr ≃ₜ CuspRadiusFibreInPatch r hr :=
  cuspPatchPreimageHomeomorph.subtype
    (p := fun x =>
      CuspQuotient.projection CuspData.correction CuspData.radius x =
        cuspRadiusParameter r hr)
    (q := fun x =>
      W4W1.CenterFamily.projection 0 x.1 = (cuspRadiusRegularBase r hr).1)
    (fun x => by
      rw [cuspPatchPreimageHomeomorph_projection]
      constructor
      · intro hx
        apply (SpecialPeriods.Threefold.punctureChart none).injOn
          (SpecialPeriods.Threefold.specialBaseCover.fillingPatch_subset_chart none
            (SpecialPeriods.Threefold.specialCuspPieceProjection x).property)
          (cuspRadiusBase r hr).2.1
        calc
          SpecialPeriods.Threefold.punctureChart none
                (SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x) =
              CuspQuotient.projection CuspData.correction CuspData.radius x :=
            punctureChart_specialCuspPieceProjectionToBase x
          _ = cuspRadiusParameter r hr := hx
          _ = SpecialPeriods.Threefold.punctureChart none
              (cuspRadiusRegularBase r hr).1 := rfl
      · intro hx
        have hchart := congrArg (SpecialPeriods.Threefold.punctureChart none) hx
        calc
          CuspQuotient.projection CuspData.correction CuspData.radius x =
              SpecialPeriods.Threefold.punctureChart none
                (SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x) :=
            (punctureChart_specialCuspPieceProjectionToBase x).symm
          _ = SpecialPeriods.Threefold.punctureChart none
              (cuspRadiusRegularBase r hr).1 := hchart
          _ = cuspRadiusParameter r hr := rfl)

/-- Forgetting the displayed cusp-patch membership identifies the restricted patch fibre with
the literal global point fibre. -/
def cuspRadiusFibreInPatchHomeomorph
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    CuspRadiusFibreInPatch r hr ≃ₜ Fibre (cuspRadiusRegularBase r hr) where
  toFun x := ⟨x.1.1, Set.mem_singleton_iff.mpr x.2⟩
  invFun x := by
    have hx : W4W1.CenterFamily.projection 0 x.1 =
        (cuspRadiusRegularBase r hr).1 := Set.mem_singleton_iff.mp x.2
    exact ⟨⟨x.1, by
      change W4W1.CenterFamily.projection 0 x.1 ∈ cuspPatch
      rw [hx]
      exact cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall⟩, hx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The native actual regular fibre is homeomorphic to the literal centre fibre at the
distinguished base. -/
def nativeCuspRadiusFibreHomeomorph
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    NativeCuspRadiusFibre r hr ≃ₜ Fibre (cuspRadiusRegularBase r hr) :=
  (nativeCuspRadiusFibreInPatchHomeomorph r hr).trans
    (cuspRadiusFibreInPatchHomeomorph r hr hrsmall)

/-- Literal inclusion of the distinguished regular centre fibre into the global cusp-patch
preimage. -/
def literalCuspRadiusFibreIntoPatch
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    C(Fibre (cuspRadiusRegularBase r hr), cuspPreimage) where
  toFun x := ⟨x.1, by
    have hx : W4W1.CenterFamily.projection 0 x.1 =
        (cuspRadiusRegularBase r hr).1 := Set.mem_singleton_iff.mp x.2
    change W4W1.CenterFamily.projection 0 x.1 ∈ cuspPatch
    rw [hx]
    exact cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The transported native inclusion factors through the literal regular-fibre inclusion. -/
theorem literalCuspRadiusFibreIntoPatch_comp_nativeHomeomorph
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    (literalCuspRadiusFibreIntoPatch r hr hrsmall).comp
        (nativeCuspRadiusFibreHomeomorph r hr hrsmall : C(_, _)) =
      nativeCuspRadiusFibreIntoPatch r hr := by
  ext x
  rfl

/-- At a native small-fibre scale, inclusion of the literal regular centre fibre into the
literal cusp patch is onto on integral singular homology. -/
theorem literalCuspRadiusFibreIntoPatch_homology_surjective
    {r δ : ℝ} (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrδ : r ≤ δ)
    (hδ : ∀ (t : ℂ), t ≠ 0 → ‖t‖ ≤ δ → ∀ n : ℕ,
      Function.Surjective
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomologyCuspFibre.actualFibreInclusion CuspData t) n))
    (n : ℕ) :
    Function.Surjective
      (SingularMayerVietoris.singularHomologyMap
        (literalCuspRadiusFibreIntoPatch r hr hrsmall) n) := by
  have hcomp : Function.Surjective
      (SingularMayerVietoris.singularHomologyMap
        ((literalCuspRadiusFibreIntoPatch r hr hrsmall).comp
          (nativeCuspRadiusFibreHomeomorph r hr hrsmall :
            C(NativeCuspRadiusFibre r hr, Fibre (cuspRadiusRegularBase r hr)))) n) := by
    rw [literalCuspRadiusFibreIntoPatch_comp_nativeHomeomorph r hr hrsmall]
    exact nativeCuspRadiusFibreIntoPatch_homology_surjective
      hr hrsmall hrδ hδ n
  rw [PeriodTorusHigherHomology.singularHomologyMap_comp] at hcomp
  exact Function.Surjective.of_comp hcomp

/-- A uniform positive radius works for the literal regular-fibre inclusions in every integral
homology degree. -/
theorem exists_uniform_literalCuspRadiusFibreIntoPatch_homology_surjective :
    ∃ (δ : ℝ)
      (hδsmall : δ ≤ SpecialPeriods.Threefold.specialBaseCover.radius none),
      0 < δ ∧
      ∀ (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ) (n : ℕ),
        Function.Surjective
          (SingularMayerVietoris.singularHomologyMap
            (literalCuspRadiusFibreIntoPatch r hr
              (hrδ.trans hδsmall)) n) := by
  obtain ⟨δ₀, hδ₀, _hδ₀radius, hsmall⟩ :=
    ThreefoldHomologyCuspFibre.exists_smallFibreInclusion_homology_surjective CuspData
  let δ := min δ₀ (SpecialPeriods.Threefold.specialBaseCover.radius none)
  have hδ : 0 < δ :=
    lt_min hδ₀ (SpecialPeriods.Threefold.specialBaseCover.radius_pos none)
  refine ⟨δ, min_le_right _ _, hδ, ?_⟩
  intro r hr hrδ n
  exact literalCuspRadiusFibreIntoPatch_homology_surjective hr
    (hrδ.trans (min_le_right _ _)) (hrδ.trans (min_le_left _ _)) hsmall n

/-- Degree-one integral singular-cohomology pullback from the literal cusp patch to the
distinguished literal regular fibre. -/
def literalCuspRadiusPullbackOne
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    (AlgebraicTopology.SingularCochains.complex cuspPreimage
        (AddCommGrpCat.of (ULift.{0} ℤ))).homology 1 ⟶
      (AlgebraicTopology.SingularCochains.complex
        (Fibre (cuspRadiusRegularBase r hr))
        (AddCommGrpCat.of (ULift.{0} ℤ))).homology 1 :=
  HomologicalComplex.homologyMap
    (AlgebraicTopology.SingularCochains.pullback
      (AddCommGrpCat.of (ULift.{0} ℤ))
      (literalCuspRadiusFibreIntoPatch r hr hrsmall)) 1

/-- At a native small-fibre scale, restriction of degree-one integral cohomology from the
literal cusp patch to the distinguished literal regular fibre is injective. -/
theorem literalCuspRadiusPullbackOne_injective
    {r δ : ℝ} (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrδ : r ≤ δ)
    (hδ : ∀ (t : ℂ), t ≠ 0 → ‖t‖ ≤ δ → ∀ n : ℕ,
      Function.Surjective
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomologyCuspFibre.actualFibreInclusion CuspData t) n)) :
    Function.Injective (literalCuspRadiusPullbackOne r hr hrsmall) := by
  let hfull := ThreefoldHomologyFinitenessCusp.fullHomology_free CuspData 0
  let hpatch : Module.Free ℤ
      ((AlgebraicTopology.SingularCochains.chains cuspPreimage).homology 0) := by
    let _ := hfull
    exact Module.Free.of_equiv
      (PeriodTorusHigherHomology.homeomorphHomologyEquiv
        cuspPatchPreimageHomeomorph 0)
  let hprojective : Module.Projective ℤ
      ((AlgebraicTopology.SingularCochains.chains cuspPreimage).homology 0) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hpatch
  let hchains (k : ℕ) : Module.Free ℤ
      ((AlgebraicTopology.SingularCochains.chains cuspPreimage).X k) :=
    AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.singularChains_free
      cuspPreimage k
  exact
    @AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntDualHomologyMap_injective_of_homologyMap_surjective
      _ _ hchains
        (SingularChains.singularChainMap
          (literalCuspRadiusFibreIntoPatch r hr hrsmall)) 0 hprojective
        (literalCuspRadiusFibreIntoPatch_homology_surjective
          hr hrsmall hrδ hδ 1)

/-- A uniform positive radius makes every distinguished degree-one pullback from the literal
cusp patch injective. -/
theorem exists_uniform_literalCuspRadiusPullbackOne_injective :
    ∃ (δ : ℝ)
      (hδsmall : δ ≤ SpecialPeriods.Threefold.specialBaseCover.radius none),
      0 < δ ∧
      ∀ (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ),
        Function.Injective
          (literalCuspRadiusPullbackOne r hr (hrδ.trans hδsmall)) := by
  obtain ⟨δ₀, hδ₀, _hδ₀radius, hsmall⟩ :=
    ThreefoldHomologyCuspFibre.exists_smallFibreInclusion_homology_surjective CuspData
  let δ := min δ₀ (SpecialPeriods.Threefold.specialBaseCover.radius none)
  have hδ : 0 < δ :=
    lt_min hδ₀ (SpecialPeriods.Threefold.specialBaseCover.radius_pos none)
  refine ⟨δ, min_le_right _ _, hδ, ?_⟩
  intro r hr hrδ
  exact literalCuspRadiusPullbackOne_injective hr
    (hrδ.trans (min_le_right _ _)) (hrδ.trans (min_le_left _ _)) hsmall

end W4W1.CenterCuspH1LiteralFibre
