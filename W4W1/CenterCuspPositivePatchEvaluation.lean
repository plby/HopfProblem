/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterCuspH1PatchEvaluation
import W4W1.CenterCuspPositiveLiteralPullback

/-!
# Positive-degree Ext evaluation from the actual center cusp patch

This CHARGED adapter lifts the uniform native cusp-patch pullback theorem through the canonical
positive-degree constant-sheaf/singular-cohomology comparison.  In every positive degree,
canonical evaluation of an ambient class on a sufficiently small distinguished regular fibre is
injective.  Evaluation on the literal cusp fibre is bijective, so canonical cusp-patch classes
also give an isomorphism onto the actual higher-direct-image cusp stalk.

This file makes no open-unit, extension, Leray-page, spectral-sequence, convergence, abutment,
differential, filtration, or world-arrow claim.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace

namespace W4W1.CenterCuspPositivePatchEvaluation

open CategoryTheory.Sheaf.Leray
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization
open W4W1.CenterCuspCofinalEvaluation
open W4W1.CenterCuspH1LiteralFibre
open W4W1.CenterCuspH1PatchEvaluation
open W4W1.CenterCuspH1PatchFibre
open W4W1.CenterCuspPositiveLiteralPullback
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterRegularHigherComparison

/-- Intrinsic positive-degree constant-sheaf cohomology of the literal cusp-patch preimage.
The cohomological degree is `q + 1`. -/
abbrev CuspPatchExtPositive (q : ℕ) : AddCommGrpCat.{0} :=
  @AddCommGrpCat.of
    (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of cuspPreimage) Coeff) (q + 1))
    (CategoryTheory.Sheaf.instAddCommGroupH
      (TopCat.ConstantSheaf.sheaf (TopCat.of cuspPreimage) Coeff) (q + 1))

/-- Ambient-open positive-degree cohomology classes on the actual cusp patch. -/
abbrev CuspPatchAmbientExtPositive (q : ℕ) : AddCommGrpCat.{0} :=
  CategoryTheory.Sheaf.H'.{0}
    (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) Coeff) (q + 1)
    ((Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch)

/-- Intrinsic positive-degree constant-sheaf cohomology of the distinguished literal regular
fibre. -/
abbrev CuspRadiusFibreExtPositive
    (q : ℕ) (r : ℝ) (hr : 0 < r) : AddCommGrpCat.{0} :=
  @AddCommGrpCat.of
    (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (Fibre (cuspRadiusRegularBase r hr))) Coeff) (q + 1))
    (CategoryTheory.Sheaf.instAddCommGroupH
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (Fibre (cuspRadiusRegularBase r hr))) Coeff) (q + 1))

/-- Positive-degree constant-sheaf comparison on the literal cusp-patch preimage. -/
def cuspPatchExtToNativePositive (q : ℕ) :
    CuspPatchExtPositive q ≅
      (AlgebraicTopology.SingularCochains.complex cuspPreimage Coeff).homology (q + 1) := by
  letI : MetrizableSpace (W4W1.CenterFamily.CenterSpace 0) :=
    metrizableSpace_of_t3_secondCountable _
  letI : ChartedSpace (ℂ × ComplexPlane₂) (W4W1.CenterFamily.CenterSpace 0) :=
    W4W1.CenterFamily.chartedSpace 0
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (W4W1.CenterFamily.CenterSpace 0) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  let W := (Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch
  letI : StronglyLocallyContractibleSpace W :=
    W.isOpen.stronglyLocallyContractibleSpace
  let hpatch : LocallyContractibleSpace W :=
    StronglyLocallyContractibleSpace.locallyContractible
  exact TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
    (TopCat.of W) Coeff hpatch q

/-- Ext-defined positive-degree pullback from the literal cusp patch to the distinguished literal
regular fibre. -/
def literalCuspRadiusExtPullbackPositive
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    CuspPatchExtPositive q ⟶ CuspRadiusFibreExtPositive q r hr := by
  let b := cuspRadiusRegularBase r hr
  let i := fibreInclusion (CenterPageEntrance.centerProjection 0) b.1
  let W := (Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch
  let hW := fibre_mem_preimage i (CenterPageEntrance.centerProjection 0) b.1
    (map_fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
    cuspPatch (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
  let hi := fibreInclusion_isClosedMap
    (CenterPageEntrance.centerProjection 0) b.1
  let hfinite := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection 0) b.1
  let f := induced i W hW
  let _ : T2Space (Fibre b) :=
    (W4W1.CenterRegularCompactBallZero.zeroFibreHomeomorph b).symm.t2Space
  exact TopCat.ConstantSheafCohomology.pullback f
    (induced_isClosedMap i W hW hi)
    (induced_finite_fibres i W hW hfinite) Coeff (q + 1)

set_option backward.isDefEq.respectTransparency false in
/-- The Ext-defined and native pullbacks along the literal regular-fibre inclusion agree in every
positive degree under the canonical comparisons. -/
theorem literalCuspRadiusExtPullbackPositive_naturality
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    literalCuspRadiusExtPullbackPositive q r hr hrsmall ≫
        (fibreExtToNative q (cuspRadiusRegularBase r hr)).hom =
      (cuspPatchExtToNativePositive q).hom ≫
        literalCuspRadiusPullbackPositive q r hr hrsmall := by
  let b := cuspRadiusRegularBase r hr
  let i := fibreInclusion (CenterPageEntrance.centerProjection 0) b.1
  let W := (Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch
  let hW := fibre_mem_preimage i (CenterPageEntrance.centerProjection 0) b.1
    (map_fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
    cuspPatch (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
  let hi := fibreInclusion_isClosedMap
    (CenterPageEntrance.centerProjection 0) b.1
  let hfinite := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection 0) b.1
  let f := induced i W hW
  let hf := induced_isClosedMap i W hW hi
  let hff := induced_finite_fibres i W hW hfinite
  letI : MetrizableSpace (W4W1.CenterFamily.CenterSpace 0) :=
    metrizableSpace_of_t3_secondCountable _
  letI : ChartedSpace (ℂ × ComplexPlane₂) (W4W1.CenterFamily.CenterSpace 0) :=
    W4W1.CenterFamily.chartedSpace 0
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (W4W1.CenterFamily.CenterSpace 0) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  letI : StronglyLocallyContractibleSpace W :=
    W.isOpen.stronglyLocallyContractibleSpace
  let hPatchLC : LocallyContractibleSpace W :=
    StronglyLocallyContractibleSpace.locallyContractible
  let _ : CompactSpace (Fibre b) :=
    W4W1.CenterZeroCompactProductH1.fibreAtCompact b
  let _ : T2Space (Fibre b) :=
    (W4W1.CenterRegularCompactBallZero.zeroFibreHomeomorph b).symm.t2Space
  let _ : StronglyLocallyContractibleSpace (Fibre b) :=
    W4W1.CenterZeroCompactProductH1.fibreAtStronglyLocallyContractible b
  let hFibreLC : LocallyContractibleSpace (Fibre b) :=
    StronglyLocallyContractibleSpace.locallyContractible
  have hnat :=
    TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular_naturality
      f hf hff Coeff hFibreLC hPatchLC q
  change
    literalCuspRadiusExtPullbackPositive q r hr hrsmall ≫
        (fibreExtToNative q b).hom =
      (cuspPatchExtToNativePositive q).hom ≫
        HomologicalComplex.homologyMap
          (AlgebraicTopology.SingularCochains.pullback Coeff f.hom) (q + 1)
  exact hnat

/-- At a native small-fibre scale, Ext-defined positive-degree restriction from the literal cusp
patch to the distinguished literal regular fibre is injective. -/
theorem literalCuspRadiusExtPullbackPositive_injective
    (q : ℕ) {r δ : ℝ} (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrδ : r ≤ δ)
    (hδ : ∀ (t : ℂ), t ≠ 0 → ‖t‖ ≤ δ → ∀ n : ℕ,
      Function.Surjective
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomologyCuspFibre.actualFibreInclusion CuspData t) n)) :
    Function.Injective (literalCuspRadiusExtPullbackPositive q r hr hrsmall) := by
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (cuspPatchExtToNativePositive q).hom).1
  apply literalCuspRadiusPullbackPositive_injective q hr hrsmall hrδ hδ
  have hcomp :
      (literalCuspRadiusExtPullbackPositive q r hr hrsmall ≫
        (fibreExtToNative q (cuspRadiusRegularBase r hr)).hom) a =
      (literalCuspRadiusExtPullbackPositive q r hr hrsmall ≫
        (fibreExtToNative q (cuspRadiusRegularBase r hr)).hom) b := by
    exact congrArg
      (fun z ↦ (fibreExtToNative q (cuspRadiusRegularBase r hr)).hom z) hab
  rw [literalCuspRadiusExtPullbackPositive_naturality q r hr hrsmall] at hcomp
  exact hcomp

/-- One positive radius makes the Ext-defined cusp-patch pullbacks injective in every positive
degree. -/
theorem exists_uniform_literalCuspRadiusExtPullbackPositive_injective :
    ∃ (δ : ℝ)
      (hδsmall : δ ≤ SpecialPeriods.Threefold.specialBaseCover.radius none),
      0 < δ ∧
      ∀ (q : ℕ) (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ),
        Function.Injective
          (literalCuspRadiusExtPullbackPositive q r hr (hrδ.trans hδsmall)) := by
  obtain ⟨δ₀, hδ₀, _hδ₀radius, hsmall⟩ :=
    ThreefoldHomologyCuspFibre.exists_smallFibreInclusion_homology_surjective CuspData
  let δ := min δ₀ (SpecialPeriods.Threefold.specialBaseCover.radius none)
  have hδ : 0 < δ :=
    lt_min hδ₀ (SpecialPeriods.Threefold.specialBaseCover.radius_pos none)
  refine ⟨δ, min_le_right _ _, hδ, ?_⟩
  intro q r hr hrδ
  exact literalCuspRadiusExtPullbackPositive_injective q hr
    (hrδ.trans (min_le_right _ _)) (hrδ.trans (min_le_left _ _)) hsmall

/-- Canonical positive-degree Ext evaluation of an ambient cusp-patch class on the distinguished
literal regular fibre. -/
def cuspPatchRegularEvaluationPositive
    (q : ℕ) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    CuspPatchAmbientExtPositive q ⟶ CuspRadiusFibreExtPositive q r hr := by
  let b := cuspRadiusRegularBase r hr
  let i := fibreInclusion (CenterPageEntrance.centerProjection 0) b.1
  let W := (Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch
  let hW := fibre_mem_preimage i (CenterPageEntrance.centerProjection 0) b.1
    (map_fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
    cuspPatch (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
  let hi := fibreInclusion_isClosedMap
    (CenterPageEntrance.centerProjection 0) b.1
  let hfinite := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection 0) b.1
  let _ : T2Space (Fibre b) :=
    (W4W1.CenterRegularCompactBallZero.zeroFibreHomeomorph b).symm.t2Space
  exact @AddCommGrpCat.ofHom _ _ Ext.instAddCommGroup
    (CategoryTheory.Sheaf.instAddCommGroupH
      (TopCat.ConstantSheaf.sheaf (TopCat.of (Fibre b)) Coeff) (q + 1))
    (cohomologyEvaluation i hi hfinite
      (TopCat.ConstantSheaf.pushforwardHom Coeff i) W hW (q + 1))

/-- At a native small-fibre scale, canonical positive-degree evaluation of an ambient cusp-patch
class on the distinguished literal regular fibre is injective. -/
theorem cuspPatchRegularEvaluationPositive_injective
    (q : ℕ) {r δ : ℝ} (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrδ : r ≤ δ)
    (hδ : ∀ (t : ℂ), t ≠ 0 → ‖t‖ ≤ δ → ∀ n : ℕ,
      Function.Surjective
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomologyCuspFibre.actualFibreInclusion CuspData t) n)) :
    Function.Injective (cuspPatchRegularEvaluationPositive q r hr hrsmall) := by
  let b := cuspRadiusRegularBase r hr
  let i := fibreInclusion (CenterPageEntrance.centerProjection 0) b.1
  let W := (Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch
  let hW := fibre_mem_preimage i (CenterPageEntrance.centerProjection 0) b.1
    (map_fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
    cuspPatch (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
  let hi := fibreInclusion_isClosedMap
    (CenterPageEntrance.centerProjection 0) b.1
  let hfinite := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection 0) b.1
  letI : MetrizableSpace (W4W1.CenterFamily.CenterSpace 0) :=
    metrizableSpace_of_t3_secondCountable _
  letI : ChartedSpace (ℂ × ComplexPlane₂) (W4W1.CenterFamily.CenterSpace 0) :=
    W4W1.CenterFamily.chartedSpace 0
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (W4W1.CenterFamily.CenterSpace 0) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  letI : StronglyLocallyContractibleSpace W :=
    W.isOpen.stronglyLocallyContractibleSpace
  let _ : T2Space (Fibre b) :=
    (W4W1.CenterRegularCompactBallZero.zeroFibreHomeomorph b).symm.t2Space
  intro a b' hab
  apply (intrinsicOpenClass_bijective W Coeff (q + 1)).1
  apply literalCuspRadiusExtPullbackPositive_injective q hr hrsmall hrδ hδ
  have ha := canonicalConstantEvaluation_eq_intrinsicConstantPullback
    i W hW hi hfinite Coeff (q + 1) a
  have hb := canonicalConstantEvaluation_eq_intrinsicConstantPullback
    i W hW hi hfinite Coeff (q + 1) b'
  change canonicalConstantEvaluation i W hW hi hfinite Coeff (q + 1) a =
    canonicalConstantEvaluation i W hW hi hfinite Coeff (q + 1) b' at hab
  exact ha.symm.trans (hab.trans hb)

/-- One positive radius makes canonical regular-fibre evaluation injective for every ambient
positive-degree cusp-patch class. -/
theorem exists_uniform_cuspPatchRegularEvaluationPositive_injective :
    ∃ (δ : ℝ)
      (hδsmall : δ ≤ SpecialPeriods.Threefold.specialBaseCover.radius none),
      0 < δ ∧
      ∀ (q : ℕ) (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ),
        Function.Injective
          (cuspPatchRegularEvaluationPositive q r hr (hrδ.trans hδsmall)) := by
  obtain ⟨δ₀, hδ₀, _hδ₀radius, hsmall⟩ :=
    ThreefoldHomologyCuspFibre.exists_smallFibreInclusion_homology_surjective CuspData
  let δ := min δ₀ (SpecialPeriods.Threefold.specialBaseCover.radius none)
  have hδ : 0 < δ :=
    lt_min hδ₀ (SpecialPeriods.Threefold.specialBaseCover.radius_pos none)
  refine ⟨δ, min_le_right _ _, hδ, ?_⟩
  intro q r hr hrδ
  exact cuspPatchRegularEvaluationPositive_injective q hr
    (hrδ.trans (min_le_right _ _)) (hrδ.trans (min_le_left _ _)) hsmall

/-- Canonical positive-degree evaluation of an ambient cusp-patch class on the literal cusp
fibre. -/
def cuspPatchCuspEvaluationPositive (q : ℕ) :
    CuspPatchAmbientExtPositive q ⟶ CuspFibreExt q := by
  let i := fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint
  let W := (Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch
  let hW := fibre_mem_preimage i (CenterPageEntrance.centerProjection 0) cuspPoint
    (map_fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
    cuspPatch
    (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
  let hi := fibreInclusion_isClosedMap
    (CenterPageEntrance.centerProjection 0) cuspPoint
  let hfinite := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection 0) cuspPoint
  exact @AddCommGrpCat.ofHom _ _ Ext.instAddCommGroup
    (CategoryTheory.Sheaf.instAddCommGroupH
      (TopCat.ConstantSheaf.sheaf (TopCat.of SpecialCuspFibre) Coeff) (q + 1))
    (cohomologyEvaluation i hi hfinite
      (TopCat.ConstantSheaf.pushforwardHom Coeff i) W hW (q + 1))

/-- Cusp-patch evaluation on the literal cusp fibre is bijective in every positive degree. -/
theorem cuspPatchCuspEvaluationPositive_bijective (q : ℕ) :
    Function.Bijective (cuspPatchCuspEvaluationPositive q) := by
  let i := fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint
  let W := (Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch
  let hW := fibre_mem_preimage i (CenterPageEntrance.centerProjection 0) cuspPoint
    (map_fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
    cuspPatch
    (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
  let hi := fibreInclusion_isClosedMap
    (CenterPageEntrance.centerProjection 0) cuspPoint
  let hfinite := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection 0) cuspPoint
  let f := induced i W hW
  let hf := induced_isClosedMap i W hW hi
  let hff := induced_finite_fibres i W hW hfinite
  letI : MetrizableSpace (W4W1.CenterFamily.CenterSpace 0) :=
    metrizableSpace_of_t3_secondCountable _
  letI : ChartedSpace (ℂ × ComplexPlane₂) (W4W1.CenterFamily.CenterSpace 0) :=
    W4W1.CenterFamily.chartedSpace 0
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (W4W1.CenterFamily.CenterSpace 0) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  letI : StronglyLocallyContractibleSpace W :=
    W.isOpen.stronglyLocallyContractibleSpace
  let hPatchLC : LocallyContractibleSpace W :=
    StronglyLocallyContractibleSpace.locallyContractible
  let hFibreLC : LocallyContractibleSpace SpecialCuspFibre := by
    change LocallyContractibleSpace cuspFibre
    exact W4W1.CenterCuspLocalContractible.cuspFibre_locallyContractibleSpace
  let E := specialCuspFibrePatchOpenHomotopyEquiv
  have hE : E.toFun = f.hom := specialCuspFibrePatchOpenHomotopyEquiv_toFun
  letI : IsIso (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback Coeff f.hom) (q + 1)) := by
    rw [← hE,
      ← AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
    infer_instance
  letI : IsIso (TopCat.ConstantSheafCohomology.pullback
      f hf hff Coeff (q + 1)) :=
    TopCat.SingularCochainSheaf.constantSheafCohomology_pullback_isIso_of_singular
      f hf hff Coeff hFibreLC hPatchLC q
  exact canonicalConstantEvaluation_bijective_of_pullback_isIso
    i W hW hi hfinite Coeff (q + 1)

/-- Canonical cusp-patch neighborhood classes generate the actual positive-degree cusp stalk. -/
def cuspPatchSourceGermPositive (q : ℕ) :
    CuspPatchAmbientExtPositive q ⟶
      TopCat.Presheaf.stalk
        (higherDirectImageSheaf (CenterPageEntrance.centerProjection 0)
          (CenterPageEntrance.integralCoefficients 0) (q + 1)).obj cuspPoint :=
  canonicalNeighborhoodGermPositive
    (CenterPageEntrance.centerProjection 0) cuspPoint Coeff
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q
    cuspPatch
    (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)

/-- Evaluating a canonical positive-degree cusp-patch germ on the literal cusp fibre is exactly
canonical cusp-patch evaluation. -/
theorem cuspPatchSourceGermPositive_comp_stalkToFibreExt (q : ℕ) :
    cuspPatchSourceGermPositive q ≫ stalkToFibreExt q =
      cuspPatchCuspEvaluationPositive q := by
  exact canonicalStalkToFibre_neighborhoodGermPositive
    (CenterPageEntrance.centerProjection 0) cuspPoint Coeff
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q
    cuspPatch
    (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)

/-- Canonical positive-degree cusp-patch germs give an isomorphism onto the actual source cusp
stalk. -/
theorem cuspPatchSourceGermPositive_isIso (q : ℕ) :
    IsIso (cuspPatchSourceGermPositive q) := by
  have hcomp : Function.Bijective
      (cuspPatchSourceGermPositive q ≫ stalkToFibreExt q) := by
    rw [cuspPatchSourceGermPositive_comp_stalkToFibreExt]
    exact cuspPatchCuspEvaluationPositive_bijective q
  have hstalk : Function.Bijective (stalkToFibreExt q) :=
    (ConcreteCategory.isIso_iff_bijective (stalkToFibreExt q)).mp
      (stalkToFibreExt_isIso q)
  exact (ConcreteCategory.isIso_iff_bijective (cuspPatchSourceGermPositive q)).mpr
    ((Function.Bijective.of_comp_iff' hstalk (cuspPatchSourceGermPositive q)).mp hcomp)

end W4W1.CenterCuspPositivePatchEvaluation
