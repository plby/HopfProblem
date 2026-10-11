/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterRegularHigherProductConstancy
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantNormalizationConsequences

/-!
# Positive-degree neighborhood evaluation in coherent product coordinates

This CHARGED production owner is the all-positive-degree form of the committed H¹ neighborhood
adapter. It identifies canonical evaluation of an ambient Ext class with evaluation after
pullback to the coherent compact-product chart. It does not by itself prove germwise local
constancy or discharge the conditional regular comparison.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory


namespace W4W1.CenterRegularHigherNeighborhoodEvaluation

open W4W1.CenterRegularLocalProductZero
open W4W1.CenterZeroCompactProductH1
open W4W1.CenterZeroCompactSandwichMaps
open W4W1.CoreAH1LocalSystem.CompactProduct
open W4W1.CenterRegularHigherProductConstancy
open W4W1.CoreAH1LocalSystem.ZeroFibreMarking
open W4W1.CoreAH1LocalSystem.LocalProductChart
open W4W1.CenterRegularHigherComparison
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization

abbrev Coeff : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

abbrev centerConstant : TopCat.Sheaf AddCommGrpCat.{0}
    (W4W1.CenterFamily.CenterSpace 0) :=
  TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) Coeff

local instance fibreExtAddCommGroup (n : ℕ) (b : Regular) :
    AddCommGroup
      (Sheaf.H (TopCat.ConstantSheaf.sheaf (TopCat.of (zeroFibre b)) Coeff) (n + 1)) :=
  Sheaf.instAddCommGroupH _ _

local instance compactProductExtAddCommGroup
    (n : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    AddCommGroup (Sheaf.H
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (CompactBallAtLift b z hz U hb × RealTorus₄)) Coeff) (n + 1)) :=
  Sheaf.instAddCommGroupH _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Canonical evaluation of an ambient positive-degree Ext class, followed by the coherent
pointwise Kronecker coordinate, equals evaluation after pullback to the compact product. -/
theorem canonicalEvaluation_eq_coherentFibreExtEvaluation
    (n : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (x : CompactBallAtLift b z hz U hb)
    (a : CategoryTheory.Sheaf.H'.{0} centerConstant (n + 1) (ZeroPreimageOpen U)) :
    fibreNativeToDual n
        (compactBallToRegularAtLift b z hz U hb x)
        (compactBallLocalLift b z hz U hb x)
        (compactBallLocalLift_baseQuotient b z hz U hb x)
      ((fibreExtToNative n
          (compactBallToRegularAtLift b z hz U hb x)).hom
        (cohomologyEvaluation
          (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
            (compactBallToRegularAtLift b z hz U hb x).1)
          (fibreInclusion_isClosedMap (W4W1.CenterPageEntrance.centerProjection 0)
            (compactBallToRegularAtLift b z hz U hb x).1)
          (fibreInclusion_finite_fibres (W4W1.CenterPageEntrance.centerProjection 0)
            (compactBallToRegularAtLift b z hz U hb x).1)
          (TopCat.ConstantSheaf.pushforwardHom Coeff
            (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
              (compactBallToRegularAtLift b z hz U hb x).1))
          (ZeroPreimageOpen U)
          (fibreInclusion_mem_zeroPreimage
            (compactBallToRegularAtLift b z hz U hb x) U
            (compactBallToBaseAtLift_mem b z hz U hb x).1) (n + 1) a)) =
    coherentFibreExtEvaluation n b z hz U hb x
      (TopCat.ConstantSheafCohomology.pullback
        (compactProductPreimageMapAtLift b z hz U hb)
        (compactProductPreimageMapAtLift_isClosedMap b z hz U hb)
        (compactProductPreimageMapAtLift_finite_fibres b z hz U hb) Coeff (n + 1)
        (intrinsicOpenClass (ZeroPreimageOpen U) Coeff (n + 1) a)) := by
  let bx := compactBallToRegularAtLift b z hz U hb x
  let hbx : bx.1 ∈ U := (compactBallToBaseAtLift_mem b z hz U hb x).1
  let i := fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) bx.1
  let W := ZeroPreimageOpen U
  let hW := fibreInclusion_mem_zeroPreimage bx U hbx
  let hi := fibreInclusion_isClosedMap
    (W4W1.CenterPageEntrance.centerProjection 0) bx.1
  let hfin := fibreInclusion_finite_fibres
    (W4W1.CenterPageEntrance.centerProjection 0) bx.1
  let f := fibreToCompactProductMapAtLift b z hz U hb x
  let g := compactProductPreimageMapAtLift b z hz U hb
  let hf := fibreToCompactProductMapAtLift_isClosedMap b z hz U hb x
  let hff := fibreToCompactProductMapAtLift_finite_fibres b z hz U hb x
  let hg := compactProductPreimageMapAtLift_isClosedMap b z hz U hb
  let hgf := compactProductPreimageMapAtLift_finite_fibres b z hz U hb
  let aW := intrinsicOpenClass W Coeff (n + 1) a
  let pF := TopCat.ConstantSheafCohomology.pullback f hf hff Coeff (n + 1)
  let pK := TopCat.ConstantSheafCohomology.pullback g hg hgf Coeff (n + 1)
  have hnorm := canonicalConstantEvaluation_eq_intrinsicConstantPullback
    i W hW hi hfin Coeff (n + 1) a
  have hfg : IsClosedMap (f ≫ g) := by
    rw [fibreToCompactProductMapAtLift_comp_compactProductPreimageMapAtLift
      b z hz U hb x]
    exact fibreToZeroPreimageMap_isClosedMap bx U hbx
  have hfgf : ∀ y : ZeroPreimage U,
      ((f ≫ g) ⁻¹' ({y} : Set (ZeroPreimage U))).Finite := by
    rw [fibreToCompactProductMapAtLift_comp_compactProductPreimageMapAtLift
      b z hz U hb x]
    exact fibreToZeroPreimageMap_finite_fibres bx U hbx
  let pFG := TopCat.ConstantSheafCohomology.pullback (f ≫ g) hfg hfgf Coeff (n + 1)
  have hcomp := ConcreteCategory.congr_hom
    (TopCat.ConstantSheafCohomology.pullback_comp
      f g hf hff hg hgf hfg hfgf Coeff (n + 1)) aW
  have hdirect :
      cohomologyEvaluation i hi hfin
          (TopCat.ConstantSheaf.pushforwardHom Coeff i) W hW (n + 1) a =
        TopCat.ConstantSheafCohomology.pullback
          (fibreToZeroPreimageMap bx U hbx)
          (fibreToZeroPreimageMap_isClosedMap bx U hbx)
          (fibreToZeroPreimageMap_finite_fibres bx U hbx) Coeff (n + 1) aW := by
    calc
      _ = intrinsicConstantPullback i W hW hi hfin Coeff (n + 1) a := hnorm
      _ = _ := by rfl
  dsimp [bx] at hdirect
  have heval :
      cohomologyEvaluation i hi hfin
          (TopCat.ConstantSheaf.pushforwardHom Coeff i) W hW (n + 1) a =
        pF (pK aW) := by
    calc
      _ = pFG aW := by
        simpa [pFG, f, g,
          fibreToCompactProductMapAtLift_comp_compactProductPreimageMapAtLift]
          using hdirect
      _ = pF (pK aW) := by
        simpa [pF, pK, pFG] using hcomp.symm
  let post := fun c ↦
    fibreNativeToDual n
        (compactBallToRegularAtLift b z hz U hb x)
        (compactBallLocalLift b z hz U hb x)
        (compactBallLocalLift_baseQuotient b z hz U hb x)
      ((fibreExtToNative n
        (compactBallToRegularAtLift b z hz U hb x)).hom c)
  change post (cohomologyEvaluation i hi hfin
      (TopCat.ConstantSheaf.pushforwardHom Coeff i) W hW (n + 1) a) =
    post (pF (pK aW))
  exact congrArg post heval

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Coordinate-transport form of
`canonicalEvaluation_eq_coherentFibreExtEvaluation`. -/
theorem canonicalEvaluation_eq_coherentFibreExtEvaluation_of_eq
    (n : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (x : CompactBallAtLift b z hz U hb)
    (a : CategoryTheory.Sheaf.H'.{0} centerConstant (n + 1) (ZeroPreimageOpen U))
    (b' : Regular) (z' : SpecialPeriods.TriangleRegularPoint)
    (hb'U : b'.1 ∈ U) (hz' : D.baseQuotient z' = quotientPoint b')
    (hbx : b' = compactBallToRegularAtLift b z hz U hb x)
    (hzx : z' = compactBallLocalLift b z hz U hb x) :
    fibreNativeToDual n b' z' hz'
      ((fibreExtToNative n b').hom
        (cohomologyEvaluation
          (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b'.1)
          (fibreInclusion_isClosedMap
            (W4W1.CenterPageEntrance.centerProjection 0) b'.1)
          (fibreInclusion_finite_fibres
            (W4W1.CenterPageEntrance.centerProjection 0) b'.1)
          (TopCat.ConstantSheaf.pushforwardHom Coeff
            (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b'.1))
          (ZeroPreimageOpen U) (fibreInclusion_mem_zeroPreimage b' U hb'U) (n + 1) a)) =
      coherentFibreExtEvaluation n b z hz U hb x
        (TopCat.ConstantSheafCohomology.pullback
          (compactProductPreimageMapAtLift b z hz U hb)
          (compactProductPreimageMapAtLift_isClosedMap b z hz U hb)
          (compactProductPreimageMapAtLift_finite_fibres b z hz U hb) Coeff (n + 1)
          (intrinsicOpenClass (ZeroPreimageOpen U) Coeff (n + 1) a)) := by
  subst b'
  subst z'
  simpa using canonicalEvaluation_eq_coherentFibreExtEvaluation n b z hz U hb x a

end W4W1.CenterRegularHigherNeighborhoodEvaluation
