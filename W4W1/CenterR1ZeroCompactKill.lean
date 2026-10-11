/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Analysis.Normed.LocallyContractible
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantNormalizationConsequences
import Lib.Geometry.Manifold.ChartedSpace.LocallyContractible
import Lib.Topology.Sheaves.Cohomology.AddCommGroup
import Lib.Topology.Sheaves.FiniteClosedPushforward.Composition
import Lib.Topology.Sheaves.NestedOpenCohomology
import W4W1.CenterZeroOpenFibreH1

/-!
# Local killing for the zero-centre degree-one stalk

This CHARGED module proves that a neighborhood class whose literal fibre evaluation vanishes
already vanishes after restriction to the smaller product-chart neighborhood.  The proof uses
only finite-closed pullback composition, the compact-product `H¹` isomorphism, and exact open
restriction normalization.

It makes no higher-direct-image base-change, local-system, or spectral-sequence-page claim.
-/

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite

namespace W4W1.CenterR1ZeroCompactKill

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

local instance literalFibreH1AddCommGroup (b : Regular) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (Fibre (CenterPageEntrance.centerProjection 0) b.1)) A) 1) :=
  CategoryTheory.Sheaf.instAddCommGroupH _ _

local instance fibreAtH1AddCommGroup (b : Regular) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of (FibreAt b)) A) 1) :=
  literalFibreH1AddCommGroup b

local instance zeroPreimageH1AddCommGroup (U : Opens Base) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of (ZeroPreimage U)) A) 1) :=
  CategoryTheory.Sheaf.instAddCommGroupH _ _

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

local instance restrictedCenterH1AddCommGroup (U : Opens Base) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0}
      ((TopCat.Sheaf.OpenRestriction.restriction (ZeroPreimageOpen U)).obj
        centerConstant) 1) :=
  CategoryTheory.Sheaf.instAddCommGroupH _ _

noncomputable instance zeroPreimageStronglyLocallyContractible (U : Opens Base) :
    StronglyLocallyContractibleSpace (ZeroPreimage U) := by
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) :=
    normedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂)
  letI : ChartedSpace (ℂ × ComplexPlane₂) (CenterFamily.CenterSpace 0) :=
    CenterFamily.chartedSpace 0
  letI : StronglyLocallyContractibleSpace (CenterFamily.CenterSpace 0) :=
    chartedSpaceStronglyLocallyContractible
      (ℂ × ComplexPlane₂) (CenterFamily.CenterSpace 0)
  exact (ZeroPreimageOpen U).isOpen.stronglyLocallyContractibleSpace

abbrev SmallZeroPreimageOpen (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    Opens (CenterFamily.CenterSpace 0) :=
  ZeroPreimageOpen (openBallBase b U hb)

theorem smallZeroPreimage_le (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    SmallZeroPreimageOpen b U hb ≤ ZeroPreimageOpen U := by
  intro x hx
  exact openBallBase_le_U b U hb hx

@[simp]
theorem fibreToZeroPreimageMap_eq_induced
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    fibreToZeroPreimageMap b U hb =
      induced
        (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
        (ZeroPreimageOpen U) (fibreInclusion_mem_zeroPreimage b U hb) := rfl

@[simp]
theorem zeroOpenBallPreimageMap_eq_nestedInclusion
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    zeroOpenBallPreimageMap b U hb =
      TopCat.Sheaf.NestedOpenCohomology.inclusion
        (smallZeroPreimage_le b U hb) := rfl

/-- Vanishing of canonical evaluation is vanishing of native pullback to the literal fibre. -/
theorem evaluation_zero_implies_fibrePullback_zero
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (a : CategoryTheory.Sheaf.H'.{0} centerConstant 1 (ZeroPreimageOpen U))
    (ha : cohomologyEvaluation
        (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_finite_fibres (CenterPageEntrance.centerProjection 0) b.1)
        (TopCat.ConstantSheaf.pushforwardHom A
          (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1))
        (ZeroPreimageOpen U) (fibreInclusion_mem_zeroPreimage b U hb) 1 a = 0) :
    TopCat.ConstantSheafCohomology.pullback
        (fibreToZeroPreimageMap b U hb)
        (fibreToZeroPreimageMap_isClosedMap b U hb)
        (fibreToZeroPreimageMap_finite_fibres b U hb) A 1
      (intrinsicOpenClass (ZeroPreimageOpen U) A 1 a) = 0 := by
  let i := fibreInclusion (CenterPageEntrance.centerProjection 0) b.1
  let W := ZeroPreimageOpen U
  let hW := fibreInclusion_mem_zeroPreimage b U hb
  let hi := fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1
  let hfin := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection 0) b.1
  have hnorm := canonicalConstantEvaluation_eq_intrinsicConstantPullback
    i W hW hi hfin A 1 a
  have heval : canonicalConstantEvaluation i W hW hi hfin A 1 a = 0 := by
    exact ha
  have hz : intrinsicConstantPullback i W hW hi hfin A 1 a = 0 :=
    hnorm.symm.trans heval
  have hp : TopCat.ConstantSheafCohomology.pullback
        (fibreToZeroPreimageMap b U hb)
        (fibreToZeroPreimageMap_isClosedMap b U hb)
        (fibreToZeroPreimageMap_finite_fibres b U hb) A 1 =
      TopCat.ConstantSheafCohomology.pullback
        (induced i W hW) (induced_isClosedMap i W hW hi)
        (induced_finite_fibres i W hW hfin) A 1 := by
    rfl
  rw [hp]
  exact hz

/-- The compact-product pullback vanishes because pullback from it to the literal fibre is an
isomorphism. -/
theorem evaluation_zero_implies_compactPullback_zero
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (a : CategoryTheory.Sheaf.H'.{0} centerConstant 1 (ZeroPreimageOpen U))
    (ha : cohomologyEvaluation
        (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_finite_fibres (CenterPageEntrance.centerProjection 0) b.1)
        (TopCat.ConstantSheaf.pushforwardHom A
          (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1))
        (ZeroPreimageOpen U) (fibreInclusion_mem_zeroPreimage b U hb) 1 a = 0) :
    TopCat.ConstantSheafCohomology.pullback
        (compactProductPreimageMap b U hb)
        (compactProductPreimageMap_isClosedMap b U hb)
        (compactProductPreimageMap_finite_fibres b U hb) A 1
      (intrinsicOpenClass (ZeroPreimageOpen U) A 1 a) = 0 := by
  let f := fibreToCompactProductMap b U hb
  let g := compactProductPreimageMap b U hb
  let hf := fibreToCompactProductMap_isClosedMap b U hb
  let hff := fibreToCompactProductMap_finite_fibres b U hb
  let hg := compactProductPreimageMap_isClosedMap b U hb
  let hgf := compactProductPreimageMap_finite_fibres b U hb
  let pF := TopCat.ConstantSheafCohomology.pullback f hf hff A 1
  let pK := TopCat.ConstantSheafCohomology.pullback g hg hgf A 1
  let aW := intrinsicOpenClass (ZeroPreimageOpen U) A 1 a
  have hfg : IsClosedMap (f ≫ g) := by
    rw [fibreToCompactProductMap_comp_compactProductPreimageMap b U hb]
    exact fibreToZeroPreimageMap_isClosedMap b U hb
  have hfgf : ∀ x : ZeroPreimage U, ((f ≫ g) ⁻¹' ({x} : Set (ZeroPreimage U))).Finite := by
    rw [fibreToCompactProductMap_comp_compactProductPreimageMap b U hb]
    exact fibreToZeroPreimageMap_finite_fibres b U hb
  let pFG := TopCat.ConstantSheafCohomology.pullback (f ≫ g) hfg hfgf A 1
  have hdirect := evaluation_zero_implies_fibrePullback_zero b U hb a ha
  have hdirect' : pFG aW = 0 := by
    simpa [pFG, f, g, aW,
      fibreToCompactProductMap_comp_compactProductPreimageMap b U hb] using hdirect
  have hcomp := ConcreteCategory.congr_hom
    (TopCat.ConstantSheafCohomology.pullback_comp f g hf hff hg hgf hfg hfgf A 1) aW
  have hpFzero : pF (pK aW) = pF 0 := by
    rw [show pF (pK aW) = pFG aW by simpa [pF, pK, pFG] using hcomp]
    rw [hdirect']
    exact (map_zero (ConcreteCategory.hom pF)).symm
  letI : IsIso pF := fibreToCompactProduct_H1_isIso b U hb
  have hz : pK aW = 0 :=
    (ConcreteCategory.bijective_of_isIso pF).injective hpFzero
  change pK aW = 0
  exact hz

/-- The normalized native class vanishes on the smaller open product chart. -/
theorem evaluation_zero_implies_openBallPullback_zero
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (a : CategoryTheory.Sheaf.H'.{0} centerConstant 1 (ZeroPreimageOpen U))
    (ha : cohomologyEvaluation
        (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_finite_fibres (CenterPageEntrance.centerProjection 0) b.1)
        (TopCat.ConstantSheaf.pushforwardHom A
          (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1))
        (ZeroPreimageOpen U) (fibreInclusion_mem_zeroPreimage b U hb) 1 a = 0) :
    TopCat.Sheaf.OpenEmbeddingCohomology.constantPullback
        (zeroOpenBallPreimageMap b U hb)
        (zeroOpenBallToZeroPreimage_isOpenEmbedding b U hb) A 1
      (intrinsicOpenClass (ZeroPreimageOpen U) A 1 a) = 0 := by
  let pK := TopCat.ConstantSheafCohomology.pullback
    (compactProductPreimageMap b U hb)
    (compactProductPreimageMap_isClosedMap b U hb)
    (compactProductPreimageMap_finite_fibres b U hb) A 1
  let pV := TopCat.Sheaf.OpenEmbeddingCohomology.constantPullback
    (zeroOpenBallToCompactProductMap b U hb)
    (zeroOpenBallToCompactProduct_isOpenEmbedding b U hb) A 1
  let aW := intrinsicOpenClass (ZeroPreimageOpen U) A 1 a
  have hcompact := evaluation_zero_implies_compactPullback_zero b U hb a ha
  have hsquare := ConcreteCategory.congr_hom
    (openPullback_compactSandwich b U hb) aW
  change TopCat.Sheaf.OpenEmbeddingCohomology.constantPullback
      (zeroOpenBallPreimageMap b U hb)
      (zeroOpenBallToZeroPreimage_isOpenEmbedding b U hb) A 1 aW =
    pV (pK aW) at hsquare
  have hpK : pK aW = 0 := by
    simpa [pK, aW] using hcompact
  rw [hpK, map_zero (ConcreteCategory.hom pV)] at hsquare
  exact hsquare

/-- A class with zero literal fibre evaluation dies after restriction to the product-chart
neighborhood.  This is the local-kernel half of the stalk criterion. -/
theorem evaluation_zero_implies_sourceRestriction_zero
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (a : CategoryTheory.Sheaf.H'.{0} centerConstant 1 (ZeroPreimageOpen U))
    (ha : cohomologyEvaluation
        (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_isClosedMap (CenterPageEntrance.centerProjection 0) b.1)
        (fibreInclusion_finite_fibres (CenterPageEntrance.centerProjection 0) b.1)
        (TopCat.ConstantSheaf.pushforwardHom A
          (fibreInclusion (CenterPageEntrance.centerProjection 0) b.1))
        (ZeroPreimageOpen U) (fibreInclusion_mem_zeroPreimage b U hb) 1 a = 0) :
    (CategoryTheory.Sheaf.cohomologyPresheaf centerConstant 1).map
        (homOfLE (smallZeroPreimage_le b U hb)).op a = 0 := by
  let W := ZeroPreimageOpen U
  let V := SmallZeroPreimageOpen b U hb
  let hVW := smallZeroPreimage_le b U hb
  let z := (CategoryTheory.Sheaf.cohomologyPresheaf centerConstant 1).map
    (homOfLE hVW).op a
  let aW := intrinsicOpenClass W A 1 a
  let eV := openConstantRestrictionHom V A
  let ieV : IsIso eV := openConstantRestrictionHom_isIso V A
  let qCat := (CategoryTheory.Sheaf.functorH
    (Opens.grothendieckTopology (TopCat.of V)) 1).map (inv eV (I := ieV))
  let q := ConcreteCategory.hom qCat
  have hopen := evaluation_zero_implies_openBallPullback_zero b U hb a ha
  have hopen' : TopCat.Sheaf.OpenEmbeddingCohomology.constantPullback
      (TopCat.Sheaf.NestedOpenCohomology.inclusion hVW)
      (TopCat.Sheaf.NestedOpenCohomology.inclusion_isOpenEmbedding hVW) A 1 aW = 0 := by
    exact hopen
  have hnested := TopCat.Sheaf.NestedOpenCohomology.intrinsicOpenClass_restrict
    hVW A 1 a
  have hintrinsic : intrinsicOpenClass V A 1 z = 0 := by
    exact hnested.trans hopen'
  have hq : q (cohomologyEquiv V centerConstant 1 z) = q 0 := by
    change intrinsicOpenClass V A 1 z =
      CategoryTheory.Sheaf.H.map (inv eV (I := ieV)) 1 0
    rw [hintrinsic]
    exact (map_zero q).symm
  have hiInv : IsIso (inv eV (I := ieV)) := inferInstance
  letI : IsIso qCat := @CategoryTheory.Functor.map_isIso _ _ _ _ _ _
    (CategoryTheory.Sheaf.functorH
      (Opens.grothendieckTopology (TopCat.of V)) 1)
    (inv eV (I := ieV)) hiInv
  have hcoh : cohomologyEquiv V centerConstant 1 z = 0 :=
    (ConcreteCategory.bijective_of_isIso qCat).injective hq
  change z = 0
  apply (cohomologyEquiv V centerConstant 1).injective
  rw [hcoh]
  exact (map_zero (cohomologyEquiv V centerConstant 1).toAddMonoidHom).symm

end W4W1.CenterR1ZeroCompactKill
