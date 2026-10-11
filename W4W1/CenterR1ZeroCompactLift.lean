/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantNormalizationConsequences
import Lib.Topology.Sheaves.Cohomology.AddCommGroup
import Lib.Topology.Sheaves.OpenFiniteClosedFactorization
import W4W1.CenterZeroOpenFibreH1

/-!
# Local lifting for the zero-centre degree-one stalk

This CHARGED module lifts an arbitrary literal fibre `H¹` class to a class on a product-chart
neighborhood.  The construction uses the compact-product `H¹` isomorphism, factors finite-closed
pullback through the open product chart, and translates the resulting intrinsic class back to
the ambient cohomology presheaf.

It makes no higher-direct-image base-change, local-system, or spectral-sequence-page claim.
-/

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite

namespace W4W1.CenterR1ZeroCompactLift

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false


open CenterRegularLocalProductZero
open CenterRegularCompactBallZero
open CenterRegularOpenBallZero
open CenterZeroOpenProductChart
open CenterZeroCompactProductH1
open CenterZeroCompactSandwichMaps
open CenterZeroOpenFibreH1
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization
open TopCat.Sheaf.OpenRestriction

abbrev centerConstant : TopCat.Sheaf AddCommGrpCat.{0} (CenterFamily.CenterSpace 0) :=
  TopCat.ConstantSheaf.sheaf (CenterFamily.CenterSpace 0) A

abbrev fibreConstant (b : Regular) :
    TopCat.Sheaf AddCommGrpCat.{0}
      (TopCat.of (Fibre (CenterPageEntrance.centerProjection 0) b.1)) :=
  TopCat.ConstantSheaf.sheaf
    (TopCat.of (Fibre (CenterPageEntrance.centerProjection 0) b.1)) A

local instance literalFibreH1AddCommGroup (b : Regular) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0} (fibreConstant b) 1) :=
  CategoryTheory.Sheaf.instAddCommGroupH _ _

local instance fibreAtH1AddCommGroup (b : Regular) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of (FibreAt b)) A) 1) :=
  literalFibreH1AddCommGroup b

local instance compactProductH1AddCommGroup
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (CompactBall b U hb × RealTorus₄)) A) 1) :=
  CategoryTheory.Sheaf.instAddCommGroupH _ _

local instance zeroOpenBallH1AddCommGroup
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (ZeroOpenBallPreimage b U hb)) A) 1) :=
  CategoryTheory.Sheaf.instAddCommGroupH _ _

local instance zeroPreimageH1AddCommGroup (U : Opens Base) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of (ZeroPreimage U)) A) 1) :=
  CategoryTheory.Sheaf.instAddCommGroupH _ _

local instance restrictedCenterH1AddCommGroup (U : Opens Base) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0}
      ((restriction (ZeroPreimageOpen U)).obj centerConstant) 1) :=
  CategoryTheory.Sheaf.instAddCommGroupH _ _

@[simp]
theorem fibreToZeroOpenBallMap_eq_induced
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    fibreToZeroOpenBallMap b U hb =
      induced
        (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
        (ZeroPreimageOpen (openBallBase b U hb))
        (fibreInclusion_mem_zeroPreimage b (openBallBase b U hb)
          (center_mem_openBallBase b U hb)) := rfl

noncomputable instance productChartPreimageStronglyLocallyContractible
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    StronglyLocallyContractibleSpace
      (ZeroPreimage (openBallBase b U hb)) := by
  change StronglyLocallyContractibleSpace (ZeroOpenBallPreimage b U hb)
  infer_instance

/-! The construction is split into two small declarations so each elaborates within Lean's
default heartbeat budget. -/

/-- The data obtained by lifting a fibre class through one compact/open product chart. -/
structure ProductChartLiftData
    (b : Regular)
    (c : CategoryTheory.Sheaf.H.{0} (fibreConstant b) 1) where
  U₀ : Opens Base
  hb₀ : b.1 ∈ U₀
  aV : CategoryTheory.Sheaf.H.{0}
    (TopCat.ConstantSheaf.sheaf
      (TopCat.of (ZeroOpenBallPreimage b U₀ hb₀)) A) 1
  pullback_eq : TopCat.ConstantSheafCohomology.pullback
      (fibreToZeroOpenBallMap b U₀ hb₀)
      (fibreToZeroOpenBallMap_isClosedMap b U₀ hb₀)
      (fibreToZeroOpenBallMap_finite_fibres b U₀ hb₀) A 1 aV = c

/-- First lift the fibre class to the open product chart through the compact product. -/
opaque productChartLiftData
    (b : Regular)
    (c : CategoryTheory.Sheaf.H.{0} (fibreConstant b) 1) :
    ProductChartLiftData b c := by
  let U₀ : Opens Base := ⊤
  let hb₀ : b.1 ∈ U₀ := trivial
  let f := fibreToCompactProductMap b U₀ hb₀
  let h := zeroOpenBallToCompactProductMap b U₀ hb₀
  let hh := zeroOpenBallToCompactProduct_isOpenEmbedding b U₀ hb₀
  let s := fibreToZeroOpenBallMap b U₀ hb₀
  let hf := fibreToCompactProductMap_isClosedMap b U₀ hb₀
  let hff := fibreToCompactProductMap_finite_fibres b U₀ hb₀
  let hs := fibreToZeroOpenBallMap_isClosedMap b U₀ hb₀
  let hsf := fibreToZeroOpenBallMap_finite_fibres b U₀ hb₀
  let pF := TopCat.ConstantSheafCohomology.pullback f hf hff A 1
  let pS := TopCat.ConstantSheafCohomology.pullback s hs hsf A 1
  letI : IsIso pF := fibreToCompactProduct_H1_isIso b U₀ hb₀
  let hex := (ConcreteCategory.bijective_of_isIso pF).surjective c
  let aK := Classical.choose hex
  have haK := Classical.choose_spec hex
  let aV := TopCat.Sheaf.OpenEmbeddingCohomology.constantPullback h hh A 1 aK
  have hfactor := ConcreteCategory.congr_hom
    (TopCat.Sheaf.OpenFiniteClosedFactorization.constantPullback_factorization
      f h hh s
      (fibreToZeroOpenBallMap_comp_zeroOpenBallToCompactProductMap b U₀ hb₀)
      hf hff hs hsf A 1) aK
  refine ⟨U₀, hb₀, aV, ?_⟩
  exact (show pS aV = pF aK by simpa [pS, pF, aV] using hfactor).trans haK

/-- Existential interface to `productChartLiftData`. -/
theorem exists_productChart_lift
    (b : Regular)
    (c : CategoryTheory.Sheaf.H.{0} (fibreConstant b) 1) :
    ∃ (U₀ : Opens Base) (hb₀ : b.1 ∈ U₀)
      (aV : CategoryTheory.Sheaf.H.{0}
        (TopCat.ConstantSheaf.sheaf
          (TopCat.of (ZeroOpenBallPreimage b U₀ hb₀)) A) 1),
      TopCat.ConstantSheafCohomology.pullback
          (fibreToZeroOpenBallMap b U₀ hb₀)
          (fibreToZeroOpenBallMap_isClosedMap b U₀ hb₀)
          (fibreToZeroOpenBallMap_finite_fibres b U₀ hb₀) A 1 aV = c := by
  let d := productChartLiftData b c
  exact ⟨d.U₀, d.hb₀, d.aV, d.pullback_eq⟩

/-- Translate an intrinsic class on the open product chart into the ambient cohomology
presheaf, without changing its normalized intrinsic value. -/
theorem exists_ambientClass_of_productChartClass
    (b : Regular) (U₀ : Opens Base) (hb₀ : b.1 ∈ U₀)
    (aV : CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (ZeroOpenBallPreimage b U₀ hb₀)) A) 1) :
    ∃ aW : CategoryTheory.Sheaf.H'.{0} centerConstant 1
        (ZeroPreimageOpen (openBallBase b U₀ hb₀)),
      intrinsicOpenClass (ZeroPreimageOpen (openBallBase b U₀ hb₀)) A 1 aW = aV := by
  let W := ZeroPreimageOpen (openBallBase b U₀ hb₀)
  letI : StronglyLocallyContractibleSpace W := by
    change StronglyLocallyContractibleSpace (ZeroOpenBallPreimage b U₀ hb₀)
    infer_instance
  let eW := openConstantRestrictionHom W A
  let ieW : IsIso eW := openConstantRestrictionHom_isIso W A
  let aV' : CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of W) A) 1 := aV
  let xW := CategoryTheory.Sheaf.H.map eW 1 aV'
  let aW := (cohomologyEquiv W centerConstant 1).symm xW
  refine ⟨aW, ?_⟩
  have hcoh := (cohomologyEquiv W centerConstant 1).apply_symm_apply xW
  change CategoryTheory.Sheaf.H.map (inv eW (I := ieW)) 1
    (cohomologyEquiv W centerConstant 1 aW) = aV'
  rw [hcoh]
  exact (CategoryTheory.Sheaf.H.map_comp_apply eW
    (inv eW (I := ieW)) aV').symm.trans
      ((congrArg (fun q ↦ CategoryTheory.Sheaf.H.map q 1 aV')
        (IsIso.hom_inv_id eW (I := ieW))).trans
          (CategoryTheory.Sheaf.H.map_id_apply aV'))

/-- On the chosen product-chart neighborhood, canonical evaluation is native pullback of the
intrinsic normalized class along the fibre-to-chart map. -/
theorem canonicalEvaluation_eq_productChartPullback
    (b : Regular) (U₀ : Opens Base) (hb₀ : b.1 ∈ U₀)
    (aW : CategoryTheory.Sheaf.H'.{0} centerConstant 1
      (ZeroPreimageOpen (openBallBase b U₀ hb₀))) :
    cohomologyEvaluation
        (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_finite_fibres (CenterPageEntrance.centerProjection 0) b.1)
        (TopCat.ConstantSheaf.pushforwardHom A
          (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1))
        (ZeroPreimageOpen (openBallBase b U₀ hb₀))
        (fibreInclusion_mem_zeroPreimage b (openBallBase b U₀ hb₀)
          (center_mem_openBallBase b U₀ hb₀)) 1 aW =
      TopCat.ConstantSheafCohomology.pullback
        (fibreToZeroOpenBallMap b U₀ hb₀)
        (fibreToZeroOpenBallMap_isClosedMap b U₀ hb₀)
        (fibreToZeroOpenBallMap_finite_fibres b U₀ hb₀) A 1
        (intrinsicOpenClass
          (ZeroPreimageOpen (openBallBase b U₀ hb₀)) A 1 aW) := by
  let U := openBallBase b U₀ hb₀
  let hb : b.1 ∈ U := center_mem_openBallBase b U₀ hb₀
  let W := ZeroPreimageOpen U
  let i := fibreInclusion (CenterPageEntrance.centerProjection 0) b.1
  let hW := fibreInclusion_mem_zeroPreimage b U hb
  let hi := fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1
  let hfin := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection 0) b.1
  have hnorm := canonicalConstantEvaluation_eq_intrinsicConstantPullback
    i W hW hi hfin A 1 aW
  change canonicalConstantEvaluation i W hW hi hfin A 1 aW = _
  rw [hnorm]
  rfl

/-- The canonical literal-fibre evaluation of an ambient class with the prescribed intrinsic
product-chart value is the corresponding finite-closed pullback. -/
theorem canonicalEvaluation_eq_of_productChartClass
    (b : Regular) (U₀ : Opens Base) (hb₀ : b.1 ∈ U₀)
    (aV : CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (ZeroOpenBallPreimage b U₀ hb₀)) A) 1)
    (c : CategoryTheory.Sheaf.H.{0} (fibreConstant b) 1)
    (haV : TopCat.ConstantSheafCohomology.pullback
        (fibreToZeroOpenBallMap b U₀ hb₀)
        (fibreToZeroOpenBallMap_isClosedMap b U₀ hb₀)
        (fibreToZeroOpenBallMap_finite_fibres b U₀ hb₀) A 1 aV = c)
    (aW : CategoryTheory.Sheaf.H'.{0} centerConstant 1
      (ZeroPreimageOpen (openBallBase b U₀ hb₀)))
    (hintrinsic : intrinsicOpenClass
      (ZeroPreimageOpen (openBallBase b U₀ hb₀)) A 1 aW = aV) :
    cohomologyEvaluation
        (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_finite_fibres (CenterPageEntrance.centerProjection 0) b.1)
        (TopCat.ConstantSheaf.pushforwardHom A
          (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1))
        (ZeroPreimageOpen (openBallBase b U₀ hb₀))
        (fibreInclusion_mem_zeroPreimage b (openBallBase b U₀ hb₀)
          (center_mem_openBallBase b U₀ hb₀)) 1 aW = c := by
  exact (canonicalEvaluation_eq_productChartPullback b U₀ hb₀ aW).trans
    ((congrArg (fun x ↦ TopCat.ConstantSheafCohomology.pullback
      (fibreToZeroOpenBallMap b U₀ hb₀)
      (fibreToZeroOpenBallMap_isClosedMap b U₀ hb₀)
      (fibreToZeroOpenBallMap_finite_fibres b U₀ hb₀) A 1 x)
      hintrinsic).trans haV)

/-- Every literal fibre class is the evaluation of a class on a sufficiently small zero-centre
neighborhood.  This is the local-surjectivity half of the stalk criterion. -/
theorem exists_local_lift
    (b : Regular)
    (c : CategoryTheory.Sheaf.H.{0} (fibreConstant b) 1) :
    ∃ (U : Opens Base) (hb : b.1 ∈ U)
      (a : CategoryTheory.Sheaf.H'.{0} centerConstant 1 (ZeroPreimageOpen U)),
      cohomologyEvaluation
        (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_finite_fibres (CenterPageEntrance.centerProjection 0) b.1)
        (TopCat.ConstantSheaf.pushforwardHom A
          (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1))
        (ZeroPreimageOpen U) (fibreInclusion_mem_zeroPreimage b U hb) 1 a = c := by
  let d := productChartLiftData b c
  let U₀ := d.U₀
  let hb₀ := d.hb₀
  let aV := d.aV
  let U := openBallBase b U₀ hb₀
  let hb : b.1 ∈ U := center_mem_openBallBase b U₀ hb₀
  let hex := exists_ambientClass_of_productChartClass b U₀ hb₀ aV
  let aW := Classical.choose hex
  have hintrinsic := Classical.choose_spec hex
  refine ⟨U, hb, aW, ?_⟩
  exact canonicalEvaluation_eq_of_productChartClass
    b U₀ hb₀ aV c d.pullback_eq aW hintrinsic

end W4W1.CenterR1ZeroCompactLift
