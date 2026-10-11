/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterCuspCofinalEvaluation
import W4W1.CenterCuspH1LiteralFibre

/-!
# Ext evaluation from the actual center cusp patch

This CHARGED adapter lifts the literal small-fibre singular-cohomology monicity theorem to the
Ext-defined constant-sheaf cohomology used by the actual first higher direct image.

This file makes no open-unit, stalk-monicity, extension, Leray-page, spectral-sequence,
abutment, differential, filtration, or world-arrow claim.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
open scoped ContinuousMap

namespace W4W1.CenterCuspH1PatchEvaluation

open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization
open CategoryTheory.Sheaf.Leray
open W4W1.CenterCuspCofinalEvaluation
open W4W1.CenterCuspH1LiteralFibre
open W4W1.CenterCuspH1PatchFibre
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterRegularHigherComparison

/-- The literal regular-fibre inclusion into the cusp patch is the induced generic
fibre-to-open map. -/
theorem literalCuspRadiusFibreIntoPatch_eq_induced
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    TopCat.ofHom (literalCuspRadiusFibreIntoPatch r hr hrsmall) =
      induced
        (fibreInclusion (CenterPageEntrance.centerProjection 0)
          (cuspRadiusRegularBase r hr).1)
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch)
        (fibre_mem_preimage
          (fibreInclusion (CenterPageEntrance.centerProjection 0)
            (cuspRadiusRegularBase r hr).1)
          (CenterPageEntrance.centerProjection 0)
          (cuspRadiusRegularBase r hr).1
          (map_fibreInclusion (CenterPageEntrance.centerProjection 0)
            (cuspRadiusRegularBase r hr).1)
          cuspPatch (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)) := by
  rfl

/-- Carrier normalization from the cusp filling used by stalk evaluation to the literal
cusp-patch preimage. -/
def cuspFillingPatchHomeomorph :
    W4W1.CenterCuspCofinalEvaluation.CuspFilling ≃ₜ cuspPreimage :=
  (Homeomorph.refl _ :
      W4W1.CenterCuspCofinalEvaluation.CuspFilling ≃ₜ
        ThreefoldHomologyFinitenessCusp.FullSpace CuspData).trans
    cuspPatchPreimageHomeomorph

/-- The literal cusp fibre is homotopy equivalent to the literal cusp-patch preimage. -/
def specialCuspFibrePatchHomotopyEquiv :
    SpecialCuspFibre ≃ₕ cuspPreimage :=
  specialCuspFibreFillingHomotopyEquiv.trans
    cuspFillingPatchHomeomorph.toHomotopyEquiv

/-- The forward map of the cusp-fibre/cusp-patch equivalence is the induced literal fibre
inclusion. -/
theorem specialCuspFibrePatchHomotopyEquiv_toFun :
    specialCuspFibrePatchHomotopyEquiv.toFun =
      (induced
        (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch)
        (fibre_mem_preimage
          (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          (CenterPageEntrance.centerProjection 0) cuspPoint
          (map_fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          cuspPatch
          (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none))).hom := by
  change (cuspFillingPatchHomeomorph :
      C(W4W1.CenterCuspCofinalEvaluation.CuspFilling, cuspPreimage)).comp
    specialCuspFibreFillingHomotopyEquiv.toFun = _
  rw [specialCuspFibreFillingHomotopyEquiv_toFun]
  ext x
  change
    (cuspPieceZeroFibreHomeomorph
      (cuspPieceZeroFibreHomeomorph.symm (specialCuspFibreHomeomorph x))).1 = x.1
  exact congrArg Subtype.val
    (cuspPieceZeroFibreHomeomorph.apply_symm_apply (specialCuspFibreHomeomorph x))

/-- Carrier normalization between the exact mapped open and the literal cusp preimage. -/
def cuspPatchOpenPreimageHomeomorph :
    ((Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch) ≃ₜ
      cuspPreimage :=
  Homeomorph.refl _

/-- Exact-open carrier normalization of the cusp-fibre/cusp-patch equivalence. -/
def specialCuspFibrePatchOpenHomotopyEquiv :
    SpecialCuspFibre ≃ₕ
      ((Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch) :=
  specialCuspFibrePatchHomotopyEquiv.trans
    cuspPatchOpenPreimageHomeomorph.symm.toHomotopyEquiv

/-- The exact-open normalization retains literal fibre inclusion as its forward map. -/
theorem specialCuspFibrePatchOpenHomotopyEquiv_toFun :
    specialCuspFibrePatchOpenHomotopyEquiv.toFun =
      (induced
        (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch)
        (fibre_mem_preimage
          (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          (CenterPageEntrance.centerProjection 0) cuspPoint
          (map_fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          cuspPatch
          (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none))).hom := by
  change (cuspPatchOpenPreimageHomeomorph.symm :
        C(cuspPreimage,
          ((Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch))).comp
    specialCuspFibrePatchHomotopyEquiv.toFun = _
  rw [specialCuspFibrePatchHomotopyEquiv_toFun]
  rfl

/-- Intrinsic degree-one constant-sheaf cohomology of the literal cusp-patch preimage. -/
abbrev CuspPatchExt : AddCommGrpCat.{0} :=
  @AddCommGrpCat.of
    (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of cuspPreimage) Coeff) 1)
    (CategoryTheory.Sheaf.instAddCommGroupH
      (TopCat.ConstantSheaf.sheaf (TopCat.of cuspPreimage) Coeff) 1)

/-- Ambient-open degree-one cohomology class group on the actual cusp patch. -/
abbrev CuspPatchAmbientExt : AddCommGrpCat.{0} :=
  CategoryTheory.Sheaf.H'.{0}
    (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) Coeff) 1
    ((Opens.map (CenterPageEntrance.centerProjection 0)).obj cuspPatch)

/-- Intrinsic degree-one constant-sheaf cohomology of the distinguished literal regular
fibre. -/
abbrev CuspRadiusFibreExt (r : ℝ) (hr : 0 < r) : AddCommGrpCat.{0} :=
  @AddCommGrpCat.of
    (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (Fibre (cuspRadiusRegularBase r hr))) Coeff) 1)
    (CategoryTheory.Sheaf.instAddCommGroupH
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (Fibre (cuspRadiusRegularBase r hr))) Coeff) 1)

/-- Positive-degree constant-sheaf comparison on the literal cusp-patch preimage. -/
def cuspPatchExtToNative :
    CuspPatchExt ≅
      (AlgebraicTopology.SingularCochains.complex cuspPreimage Coeff).homology 1 := by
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
    (TopCat.of W) Coeff hpatch 0

/-- Ext-defined constant-sheaf pullback from the literal cusp patch to the distinguished
literal regular fibre. -/
def literalCuspRadiusExtPullback
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    CuspPatchExt ⟶ CuspRadiusFibreExt r hr := by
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
    (induced_finite_fibres i W hW hfinite) Coeff 1

set_option backward.isDefEq.respectTransparency false in
/-- The Ext-defined and singular-cohomology pullbacks along the literal regular-fibre
inclusion agree under the canonical positive-degree comparisons. -/
theorem literalCuspRadiusExtPullback_naturality
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    literalCuspRadiusExtPullback r hr hrsmall ≫
        (fibreExtToNative 0 (cuspRadiusRegularBase r hr)).hom =
      cuspPatchExtToNative.hom ≫
        literalCuspRadiusPullbackOne r hr hrsmall := by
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
      f hf hff Coeff hFibreLC hPatchLC 0
  change
    literalCuspRadiusExtPullback r hr hrsmall ≫
        (fibreExtToNative 0 b).hom =
      cuspPatchExtToNative.hom ≫
        HomologicalComplex.homologyMap
          (AlgebraicTopology.SingularCochains.pullback Coeff f.hom) 1
  exact hnat

/-- At a native small-fibre scale, Ext-defined degree-one restriction from the literal cusp
patch to the distinguished literal regular fibre is injective. -/
theorem literalCuspRadiusExtPullback_injective
    {r δ : ℝ} (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrδ : r ≤ δ)
    (hδ : ∀ (t : ℂ), t ≠ 0 → ‖t‖ ≤ δ → ∀ n : ℕ,
      Function.Surjective
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomologyCuspFibre.actualFibreInclusion CuspData t) n)) :
    Function.Injective (literalCuspRadiusExtPullback r hr hrsmall) := by
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso cuspPatchExtToNative.hom).1
  apply literalCuspRadiusPullbackOne_injective hr hrsmall hrδ hδ
  have hcomp :
      (literalCuspRadiusExtPullback r hr hrsmall ≫
        (fibreExtToNative 0 (cuspRadiusRegularBase r hr)).hom) a =
      (literalCuspRadiusExtPullback r hr hrsmall ≫
        (fibreExtToNative 0 (cuspRadiusRegularBase r hr)).hom) b := by
    exact congrArg
      (fun z ↦ (fibreExtToNative 0 (cuspRadiusRegularBase r hr)).hom z) hab
  rw [literalCuspRadiusExtPullback_naturality r hr hrsmall] at hcomp
  exact hcomp

/-- A uniform positive radius makes all the distinguished degree-one Ext pullbacks from the
literal cusp patch injective. -/
theorem exists_uniform_literalCuspRadiusExtPullback_injective :
    ∃ (δ : ℝ)
      (hδsmall : δ ≤ SpecialPeriods.Threefold.specialBaseCover.radius none),
      0 < δ ∧
      ∀ (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ),
        Function.Injective
          (literalCuspRadiusExtPullback r hr (hrδ.trans hδsmall)) := by
  obtain ⟨δ₀, hδ₀, _hδ₀radius, hsmall⟩ :=
    ThreefoldHomologyCuspFibre.exists_smallFibreInclusion_homology_surjective CuspData
  let δ := min δ₀ (SpecialPeriods.Threefold.specialBaseCover.radius none)
  have hδ : 0 < δ :=
    lt_min hδ₀ (SpecialPeriods.Threefold.specialBaseCover.radius_pos none)
  refine ⟨δ, min_le_right _ _, hδ, ?_⟩
  intro r hr hrδ
  exact literalCuspRadiusExtPullback_injective hr
    (hrδ.trans (min_le_right _ _)) (hrδ.trans (min_le_left _ _)) hsmall

/-- Canonical Ext evaluation of an ambient cusp-patch class on the distinguished literal
regular fibre. -/
def cuspPatchRegularEvaluation
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    CuspPatchAmbientExt ⟶ CuspRadiusFibreExt r hr := by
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
      (TopCat.ConstantSheaf.sheaf (TopCat.of (Fibre b)) Coeff) 1)
    (cohomologyEvaluation i hi hfinite
      (TopCat.ConstantSheaf.pushforwardHom Coeff i) W hW 1)

/-- At a native small-fibre scale, canonical degree-one evaluation of an ambient cusp-patch
class on the distinguished literal regular fibre is injective. -/
theorem cuspPatchRegularEvaluation_injective
    {r δ : ℝ} (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrδ : r ≤ δ)
    (hδ : ∀ (t : ℂ), t ≠ 0 → ‖t‖ ≤ δ → ∀ n : ℕ,
      Function.Surjective
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomologyCuspFibre.actualFibreInclusion CuspData t) n)) :
    Function.Injective (cuspPatchRegularEvaluation r hr hrsmall) := by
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
  apply (intrinsicOpenClass_bijective W Coeff 1).1
  apply literalCuspRadiusExtPullback_injective hr hrsmall hrδ hδ
  have ha := canonicalConstantEvaluation_eq_intrinsicConstantPullback
    i W hW hi hfinite Coeff 1 a
  have hb := canonicalConstantEvaluation_eq_intrinsicConstantPullback
    i W hW hi hfinite Coeff 1 b'
  change canonicalConstantEvaluation i W hW hi hfinite Coeff 1 a =
    canonicalConstantEvaluation i W hW hi hfinite Coeff 1 b' at hab
  exact ha.symm.trans (hab.trans hb)

/-- A uniform positive radius makes canonical evaluation of ambient cusp-patch classes on all
distinguished literal regular fibres injective. -/
theorem exists_uniform_cuspPatchRegularEvaluation_injective :
    ∃ (δ : ℝ)
      (hδsmall : δ ≤ SpecialPeriods.Threefold.specialBaseCover.radius none),
      0 < δ ∧
      ∀ (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ),
        Function.Injective
          (cuspPatchRegularEvaluation r hr (hrδ.trans hδsmall)) := by
  obtain ⟨δ₀, hδ₀, _hδ₀radius, hsmall⟩ :=
    ThreefoldHomologyCuspFibre.exists_smallFibreInclusion_homology_surjective CuspData
  let δ := min δ₀ (SpecialPeriods.Threefold.specialBaseCover.radius none)
  have hδ : 0 < δ :=
    lt_min hδ₀ (SpecialPeriods.Threefold.specialBaseCover.radius_pos none)
  refine ⟨δ, min_le_right _ _, hδ, ?_⟩
  intro r hr hrδ
  exact cuspPatchRegularEvaluation_injective hr
    (hrδ.trans (min_le_right _ _)) (hrδ.trans (min_le_left _ _)) hsmall

/-- Canonical evaluation of an ambient cusp-patch class on the literal cusp fibre. -/
def cuspPatchCuspEvaluation :
    CuspPatchAmbientExt ⟶ CuspFibreExt 0 := by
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
      (TopCat.ConstantSheaf.sheaf (TopCat.of SpecialCuspFibre) Coeff) 1)
    (cohomologyEvaluation i hi hfinite
      (TopCat.ConstantSheaf.pushforwardHom Coeff i) W hW 1)

/-- The cusp-patch evaluation on the literal cusp fibre is bijective. -/
theorem cuspPatchCuspEvaluation_bijective :
    Function.Bijective cuspPatchCuspEvaluation := by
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
      (AlgebraicTopology.SingularCochains.pullback Coeff f.hom) 1) := by
    rw [← hE,
      ← AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
    infer_instance
  letI : IsIso (TopCat.ConstantSheafCohomology.pullback
      f hf hff Coeff 1) :=
    TopCat.SingularCochainSheaf.constantSheafCohomology_pullback_isIso_of_singular
      f hf hff Coeff hFibreLC hPatchLC 0
  exact canonicalConstantEvaluation_bijective_of_pullback_isIso
    i W hW hi hfinite Coeff 1

/-- Canonical cusp-patch neighborhood classes generate the actual `R¹` cusp stalk. -/
def cuspPatchSourceGerm :
    CuspPatchAmbientExt ⟶
      TopCat.Presheaf.stalk
        (higherDirectImageSheaf (CenterPageEntrance.centerProjection 0)
          (CenterPageEntrance.integralCoefficients 0) 1).obj cuspPoint :=
  canonicalNeighborhoodGermPositive
    (CenterPageEntrance.centerProjection 0) cuspPoint Coeff
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) 0
    cuspPatch
    (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)

/-- Evaluating a canonical cusp-patch germ on the literal cusp fibre is exactly canonical
cusp-patch evaluation. -/
theorem cuspPatchSourceGerm_comp_stalkToFibreExt :
    cuspPatchSourceGerm ≫ stalkToFibreExt 0 = cuspPatchCuspEvaluation := by
  exact canonicalStalkToFibre_neighborhoodGermPositive
    (CenterPageEntrance.centerProjection 0) cuspPoint Coeff
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) 0
    cuspPatch
    (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)

/-- Canonical degree-one cusp-patch germs give an isomorphism onto the actual source cusp
stalk. -/
theorem cuspPatchSourceGerm_isIso : IsIso cuspPatchSourceGerm := by
  have hcomp : Function.Bijective
      (cuspPatchSourceGerm ≫ stalkToFibreExt 0) := by
    rw [cuspPatchSourceGerm_comp_stalkToFibreExt]
    exact cuspPatchCuspEvaluation_bijective
  have hstalk : Function.Bijective (stalkToFibreExt 0) :=
    (ConcreteCategory.isIso_iff_bijective (stalkToFibreExt 0)).mp
      (stalkToFibreExt_isIso 0)
  exact (ConcreteCategory.isIso_iff_bijective cuspPatchSourceGerm).mpr
    ((Function.Bijective.of_comp_iff' hstalk cuspPatchSourceGerm).mp hcomp)

end W4W1.CenterCuspH1PatchEvaluation
