/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantNormalizationConsequences
import W4W1.CoreAH1LocalSystem.ProductH1Constancy

/-!
# Neighborhood evaluation in coherent product coordinates

Charged production adapter adapter from the canonical Ext evaluation of an ambient neighborhood class to its
coherent compact-product fibre evaluation.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory


namespace W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation

open W4W1.CenterRegularLocalProductZero
open W4W1.CenterZeroCompactProductH1
open W4W1.CenterZeroCompactSandwichMaps
open W4W1.CoreAH1LocalSystem.CompactProduct
open W4W1.CoreAH1LocalSystem.ProductH1Constancy
open W4W1.CoreAH1LocalSystem.ZeroFibreMarking
open W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison
open W4W1.CoreAH1LocalSystem.LocalProductChart
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization

abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

abbrev centerConstant : TopCat.Sheaf AddCommGrpCat.{0}
    (W4W1.CenterFamily.CenterSpace 0) :=
  TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) A

local instance fibreExtH1AddCommGroup (b : Regular) :
    AddCommGroup
      (Sheaf.H (TopCat.ConstantSheaf.sheaf (TopCat.of (zeroFibre b)) A) 1) :=
  Sheaf.instAddCommGroupH _ 1

local instance compactProductExtH1AddCommGroup
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    AddCommGroup (Sheaf.H
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (CompactBallAtLift b z hz U hb × RealTorus₄)) A) 1) :=
  Sheaf.instAddCommGroupH _ 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Canonical evaluation of an ambient Ext class, followed by the coherent pointwise
Kronecker coordinate, equals evaluation of its pullback to the coherent compact product. -/
theorem canonicalEvaluation_eq_coherentFibreExtEvaluation
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb)
    (a : CategoryTheory.Sheaf.H'.{0} centerConstant 1 (ZeroPreimageOpen U)) :
    fibreNativeH1ToDualLattice
        (compactBallToRegularAtLift b z hz U hb q)
        (compactBallLocalLift b z hz U hb q)
        (compactBallLocalLift_baseQuotient b z hz U hb q)
      ((W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison
          (compactBallToRegularAtLift b z hz U hb q)).hom
        (cohomologyEvaluation
          (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
            (compactBallToRegularAtLift b z hz U hb q).1)
          (fibreInclusion_isClosedMap (W4W1.CenterPageEntrance.centerProjection 0)
            (compactBallToRegularAtLift b z hz U hb q).1)
          (fibreInclusion_finite_fibres (W4W1.CenterPageEntrance.centerProjection 0)
            (compactBallToRegularAtLift b z hz U hb q).1)
          (TopCat.ConstantSheaf.pushforwardHom A
            (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
              (compactBallToRegularAtLift b z hz U hb q).1))
          (ZeroPreimageOpen U)
          (fibreInclusion_mem_zeroPreimage
            (compactBallToRegularAtLift b z hz U hb q) U
            (compactBallToBaseAtLift_mem b z hz U hb q).1) 1 a)) =
    coherentFibreExtEvaluation b z hz U hb q
      (TopCat.ConstantSheafCohomology.pullback
        (compactProductPreimageMapAtLift b z hz U hb)
        (compactProductPreimageMapAtLift_isClosedMap b z hz U hb)
        (compactProductPreimageMapAtLift_finite_fibres b z hz U hb) A 1
        (intrinsicOpenClass (ZeroPreimageOpen U) A 1 a)) := by
  let bq := compactBallToRegularAtLift b z hz U hb q
  let hbq : bq.1 ∈ U := (compactBallToBaseAtLift_mem b z hz U hb q).1
  let i := fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) bq.1
  let W := ZeroPreimageOpen U
  let hW := fibreInclusion_mem_zeroPreimage bq U hbq
  let hi := fibreInclusion_isClosedMap
    (W4W1.CenterPageEntrance.centerProjection 0) bq.1
  let hfin := fibreInclusion_finite_fibres
    (W4W1.CenterPageEntrance.centerProjection 0) bq.1
  let f := fibreToCompactProductMapAtLift b z hz U hb q
  let g := compactProductPreimageMapAtLift b z hz U hb
  let hf := fibreToCompactProductMapAtLift_isClosedMap b z hz U hb q
  let hff := fibreToCompactProductMapAtLift_finite_fibres b z hz U hb q
  let hg := compactProductPreimageMapAtLift_isClosedMap b z hz U hb
  let hgf := compactProductPreimageMapAtLift_finite_fibres b z hz U hb
  let aW := intrinsicOpenClass W A 1 a
  let pF := TopCat.ConstantSheafCohomology.pullback f hf hff A 1
  let pK := TopCat.ConstantSheafCohomology.pullback g hg hgf A 1
  have hnorm := canonicalConstantEvaluation_eq_intrinsicConstantPullback
    i W hW hi hfin A 1 a
  have hfg : IsClosedMap (f ≫ g) := by
    rw [fibreToCompactProductMapAtLift_comp_compactProductPreimageMapAtLift
      b z hz U hb q]
    exact fibreToZeroPreimageMap_isClosedMap bq U hbq
  have hfgf : ∀ x : ZeroPreimage U,
      ((f ≫ g) ⁻¹' ({x} : Set (ZeroPreimage U))).Finite := by
    rw [fibreToCompactProductMapAtLift_comp_compactProductPreimageMapAtLift
      b z hz U hb q]
    exact fibreToZeroPreimageMap_finite_fibres bq U hbq
  let pFG := TopCat.ConstantSheafCohomology.pullback (f ≫ g) hfg hfgf A 1
  have hcomp := ConcreteCategory.congr_hom
    (TopCat.ConstantSheafCohomology.pullback_comp
      f g hf hff hg hgf hfg hfgf A 1) aW
  have hdirect :
      cohomologyEvaluation i hi hfin
          (TopCat.ConstantSheaf.pushforwardHom A i) W hW 1 a =
        TopCat.ConstantSheafCohomology.pullback
          (fibreToZeroPreimageMap bq U hbq)
          (fibreToZeroPreimageMap_isClosedMap bq U hbq)
          (fibreToZeroPreimageMap_finite_fibres bq U hbq) A 1 aW := by
    calc
      _ = intrinsicConstantPullback i W hW hi hfin A 1 a := hnorm
      _ = _ := by rfl
  dsimp [bq] at hdirect
  have heval :
      cohomologyEvaluation i hi hfin
          (TopCat.ConstantSheaf.pushforwardHom A i) W hW 1 a =
        pF (pK aW) := by
    calc
      _ = pFG aW := by
        simpa [pFG, f, g,
          fibreToCompactProductMapAtLift_comp_compactProductPreimageMapAtLift]
          using hdirect
      _ = pF (pK aW) := by
        simpa [pF, pK, pFG] using hcomp.symm
  let post := fun c ↦
    fibreNativeH1ToDualLattice
        (compactBallToRegularAtLift b z hz U hb q)
        (compactBallLocalLift b z hz U hb q)
        (compactBallLocalLift_baseQuotient b z hz U hb q)
      ((W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison
        (compactBallToRegularAtLift b z hz U hb q)).hom c)
  change post (cohomologyEvaluation i hi hfin
      (TopCat.ConstantSheaf.pushforwardHom A i) W hW 1 a) =
    post (pF (pK aW))
  exact congrArg post heval

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Coordinate-transport form of
`canonicalEvaluation_eq_coherentFibreExtEvaluation`.  It lets a consumer replace the
product-chart point and its displayed lift by propositionally equal external coordinates without
performing dependent rewriting through fibre cohomology. -/
theorem canonicalEvaluation_eq_coherentFibreExtEvaluation_of_eq
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb)
    (a : CategoryTheory.Sheaf.H'.{0} centerConstant 1 (ZeroPreimageOpen U))
    (b' : Regular) (z' : SpecialPeriods.TriangleRegularPoint)
    (hb'U : b'.1 ∈ U) (hz' : D.baseQuotient z' = quotientPoint b')
    (hbq : b' = compactBallToRegularAtLift b z hz U hb q)
    (hzq : z' = compactBallLocalLift b z hz U hb q) :
    fibreNativeH1ToDualLattice b' z' hz'
      ((W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison b').hom
        (cohomologyEvaluation
          (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b'.1)
          (fibreInclusion_isClosedMap
            (W4W1.CenterPageEntrance.centerProjection 0) b'.1)
          (fibreInclusion_finite_fibres
            (W4W1.CenterPageEntrance.centerProjection 0) b'.1)
          (TopCat.ConstantSheaf.pushforwardHom A
            (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b'.1))
          (ZeroPreimageOpen U) (fibreInclusion_mem_zeroPreimage b' U hb'U) 1 a)) =
      coherentFibreExtEvaluation b z hz U hb q
        (TopCat.ConstantSheafCohomology.pullback
          (compactProductPreimageMapAtLift b z hz U hb)
          (compactProductPreimageMapAtLift_isClosedMap b z hz U hb)
          (compactProductPreimageMapAtLift_finite_fibres b z hz U hb) A 1
          (intrinsicOpenClass (ZeroPreimageOpen U) A 1 a)) := by
  subst b'
  subst z'
  simpa using canonicalEvaluation_eq_coherentFibreExtEvaluation b z hz U hb q a

end W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation
