/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterBottomDifferential
import W4W1.CenterFirstMiddleVanishing
import W4W1.CenterSecondMiddleVanishing
import W4W1.CenterHigherGlobalSections
import W4W1.CenterPostnikovD2Comparison
import W4W1.CenterR0H2Coordinate
import W4W1.CenterThirdDifferential
import W4W1.CenterR1WholeBaseSections
import W4W1.CenterSecondDifferential
import W4W1.UnitVanKampenConsumer
import W4W1.CenterNativeFundamentalGroup

/-!
# The actual lower page and its final transfer receipt

This CHARGED adapter packages the six displayed outer groups and three literal `d₂` maps of
the genuine zero-center Postnikov spectral sequence as `ThreeColumnPage.Data`.  The only extra
page data are rank-one coordinates on those six actual groups and proofs that the two actual
middle groups are trivial.  In particular, the construction makes no assertion about columns
greater than two.

The bottom and second differential theorems already prove the first two lower maps bijective, and
the first middle group vanishes by local page stabilization.  The adjacent off-axis vanishings
`H³(B,R¹f_*ℤ)=0` and `H⁴(B,R¹f_*ℤ)=0` make the third lower differential an isomorphism.
The first also kills the second middle group, while the isomorphism transports the released
source coordinate to `H²(B,R²f_*ℤ)`.  Consequently the production path needs only these two
vanishings, both of which follow from one cohomological-dimension receipt for the base.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace W4W1.CenterUnitVanKampen

/--
The paper relation matrix being a unit forces zero framing through the
retained matrix-unit and charge-unit bridges. The actual native zero-framing
Center is then simply connected (reviewed SC3–SC4 of
CENTER_NATIVE_SIMPLE_CONNECTIVITY_TEXTBOOK.md).
-/
theorem w3_to_centerSpace_simplyConnected (ell : ℤ)
    (hW3 : W4W1.W3 ell) :
    SimplyConnectedSpace (W4W1.CenterFamily.CenterSpace ell) := by
  have hmatrix : IsUnit (W4W1.CenterBoundary.paperRelationMatrix ell) := hW3
  have hp : IsUnit (W4W1.CenterBoundary.p ell) :=
    (W4W1.CenterBoundary.paperRelationMatrix_isUnit_iff_p_isUnit ell).mp hmatrix
  have hell : ell = 0 :=
    (W4W1.CenterBoundary.p_isUnit_iff ell).mp hp
  subst ell
  exact W4W1.CenterNativeFundamentalGroup.zero_simplyConnectedSpace

end W4W1.CenterUnitVanKampen

namespace W4W1.CenterLowerPage

open W4W1.CenterLerayAbutment

/-- A displayed group on the literal page two of the actual zero-center spectral sequence. -/
abbrev PageTwoTerm (a : Fin 3) (b : Fin 4) : Type 1 :=
  (((spectralSequence.page 2).X (a.1, b.1) : AddCommGrpCat) : Type 1)

/-- The literal lower page-two differential, regarded as an integral linear map. -/
abbrev lowerD₂ (i : Fin 3) :
    PageTwoTerm 0 i.succ →ₗ[ℤ] PageTwoTerm 2 i.castSucc :=
  ((spectralSequence.page 2).d (0, i.1 + 1) (2, i.1)).hom.toIntLinearMap

/-- The canonical page-two comparison, regarded as an integral linear equivalence. -/
def pageTwoTermEquivLeray (a : Fin 3) (b : Fin 4) :
    PageTwoTerm a b ≃ₗ[ℤ] CenterPageEntrance.E₂ 0 a b :=
  (pageTwoEquiv a b).toIntLinearEquiv

/-- Precisely the independent packaging data not provided by the three differential receipts:
rank-one coordinates on the six literal outer groups and triviality of the two literal middle
groups.  No support beyond the displayed groups is included. -/
structure Packaging where
  source : ∀ i : Fin 3, PageTwoTerm 0 i.succ ≃ₗ[ℤ] ℤ
  target : ∀ i : Fin 3, PageTwoTerm 2 i.castSucc ≃ₗ[ℤ] ℤ
  middle : ∀ j : Fin 2, Subsingleton (PageTwoTerm 1 j.succ.castSucc)

namespace Packaging

/-- Build the literal page packaging from coordinates and middle vanishings stated on the
identified Leray `E₂` groups. -/
def ofLeray
    (source : ∀ i : Fin 3, CenterPageEntrance.E₂ 0 0 i.succ ≃ₗ[ℤ] ℤ)
    (target : ∀ i : Fin 3, CenterPageEntrance.E₂ 0 2 i.castSucc ≃ₗ[ℤ] ℤ)
    (middle : ∀ j : Fin 2,
      Subsingleton (CenterPageEntrance.E₂ 0 1 j.succ.castSucc)) : Packaging where
  source i := (pageTwoTermEquivLeray 0 i.succ).trans (source i)
  target i := (pageTwoTermEquivLeray 2 i.castSucc).trans (target i)
  middle j :=
    (pageTwoTermEquivLeray 1 j.succ.castSucc).toEquiv.subsingleton_congr.mpr (middle j)

/-- The honest lower page: its entries and differentials are the literal page-two objects and
maps of the actual spectral sequence. -/
def page (C : Packaging) : ThreeColumnPage.Data ℤ where
  E := PageTwoTerm
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  differential := lowerD₂
  source := C.source
  target := C.target
  middle := C.middle

@[simp]
theorem page_E (C : Packaging) (a : Fin 3) (b : Fin 4) :
    C.page.E a b = PageTwoTerm a b :=
  rfl

@[simp]
theorem page_differential (C : Packaging) (i : Fin 3) :
    C.page.differential i = lowerD₂ i :=
  rfl

/-- The first differential of the packaged page is bijective by the actual bottom-edge
spectral-sequence calculation. -/
theorem firstDifferential_bijective (C : Packaging) :
    Function.Bijective (C.page.differential 0) := by
  exact CenterBottomDifferential.bottomD₂_bijective

/-- The second differential of the packaged page is bijective by the actual second-edge
spectral-sequence calculation. -/
theorem secondDifferential_bijective (C : Packaging) :
    Function.Bijective (C.page.differential 1) := by
  exact CenterSecondDifferential.secondD₂_bijective

/-- Once the third literal differential is nonzero, the honest packaged page satisfies the
complete lower-transfer condition. -/
theorem lowerTransferCondition_of_thirdD₂_ne_zero (C : Packaging)
    (hthird : lowerD₂ 2 ≠ 0) :
    W4W1.LowerTransferCondition C.page := by
  exact ⟨C.firstDifferential_bijective, C.secondDifferential_bijective, hthird⟩

/-- The forward middle circuit edge assembled only from its two low-level receipts: van Kampen
simple connectivity and the actual lower-page differential calculation.  It does not invoke a
named `W1 → W2` arrow. -/
theorem w3_to_w2_of_thirdD₂_ne_zero (ell : ℤ) (C : Packaging)
    (hthird : lowerD₂ 2 ≠ 0) :
    W4W1.W3 ell → W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) C.page := by
  intro hW3
  exact ⟨W4W1.CenterUnitVanKampen.w3_to_centerSpace_simplyConnected ell hW3,
    C.lowerTransferCondition_of_thirdD₂_ne_zero hthird⟩

end Packaging

/-! ## Production packaging from the completed outer coordinates -/

/-- The three literal left-edge coordinates, transported from the now-unconditional whole-base
section calculations. -/
def sourceNormalization : ∀ i : Fin 3, PageTwoTerm 0 i.succ ≃ₗ[ℤ] ℤ :=
  Fin.cases
    ((pageTwoTermEquivLeray 0 1).trans
      CenterR1WholeBaseSections.centerE₂ZeroOneEquivInt)
    (Fin.cases
      ((pageTwoTermEquivLeray 0 2).trans
        CenterHigherGlobalSections.centerE₂ZeroTwoEquivInt)
      (Fin.cases
        ((pageTwoTermEquivLeray 0 3).trans
          CenterHigherGlobalSections.centerE₂ZeroThreeEquivInt)
        (fun i => Fin.elim0 i)))

/-- The literal bottom target coordinate, transported from the actual constant-sheaf
calculation on the base. -/
def targetZeroNormalization : PageTwoTerm 2 0 ≃ₗ[ℤ] ℤ :=
  (pageTwoTermEquivLeray 2 0).trans
    CenterR0H2Coordinate.centerE₂TwoZeroEquivInt

/-- The literal second target coordinate, transported across the already-proved bijective second
`d₂` from its unconditional source coordinate. -/
def targetOneNormalization : PageTwoTerm 2 1 ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective (lowerD₂ 1)
    CenterSecondDifferential.secondD₂_bijective).symm.trans
      (sourceNormalization 1)

/-- The literal third target coordinate, transported across the now-bijective third `d₂` from
its unconditional source coordinate. -/
def targetTwoNormalization_of_offAxisThreeOne_offAxisFourOne_subsingleton
    (hthree : Subsingleton CenterThirdDifferential.OffAxisThreeOne)
    (hfour : Subsingleton CenterThirdDifferential.OffAxisFourOne) :
    PageTwoTerm 2 2 ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective (lowerD₂ 2)
    (CenterThirdDifferential.thirdD₂_bijective_of_offAxisThreeOne_offAxisFourOne_subsingleton
      hthree hfour)).symm.trans
        (sourceNormalization 2)

/-- A fallback interface for supplying the third target coordinate and second middle vanishing
independently.  The production constructor below derives both from the two adjacent off-axis
vanishings. -/
structure RemainingPackaging where
  targetTwo : PageTwoTerm 2 2 ≃ₗ[ℤ] ℤ
  middleTwo : Subsingleton (PageTwoTerm 1 2)

namespace RemainingPackaging

/-- State the irreducible remaining inputs on the identified Leray `E₂` groups.  The first
middle vanishing `H¹(B,R¹f_*ℤ)=0` is supplied by the actual spectral sequence. -/
def ofLeray
    (targetTwo : CenterPageEntrance.E₂ 0 2 2 ≃ₗ[ℤ] ℤ)
    (middleTwo : Subsingleton (CenterPageEntrance.E₂ 0 1 2)) :
    RemainingPackaging where
  targetTwo := (pageTwoTermEquivLeray 2 2).trans targetTwo
  middleTwo :=
    (pageTwoTermEquivLeray 1 2).toEquiv.subsingleton_congr.mpr middleTwo

/-- Complete the remaining page data from the two genuinely open inputs: the target coordinate
`H²(B,R²f_*ℤ) ≃ ℤ` and the targeted vanishing `H³(B,R¹f_*ℤ)=0`.  The latter supplies the
second middle vanishing through the actual abutment. -/
def ofTargetTwoAndOffAxisThreeOne
    (targetTwo : CenterPageEntrance.E₂ 0 2 2 ≃ₗ[ℤ] ℤ)
    (h : Subsingleton CenterThirdDifferential.OffAxisThreeOne) :
    RemainingPackaging :=
  ofLeray targetTwo
    (CenterSecondMiddleVanishing.actualE₂OneTwo_subsingleton_of_offAxisThreeOne_subsingleton h)

/-- Complete the remaining page data from the two adjacent off-axis vanishings.  Isomorphy of
the third differential supplies its target coordinate, and the degree-three vanishing supplies
the second middle vanishing. -/
def ofOffAxisThreeOneAndFourOne
    (hthree : Subsingleton CenterThirdDifferential.OffAxisThreeOne)
    (hfour : Subsingleton CenterThirdDifferential.OffAxisFourOne) :
    RemainingPackaging where
  targetTwo :=
    targetTwoNormalization_of_offAxisThreeOne_offAxisFourOne_subsingleton hthree hfour
  middleTwo :=
    CenterSecondMiddleVanishing.pageTwoOneTwo_subsingleton_of_offAxisThreeOne_subsingleton hthree

/-- Complete the actual lower-page packaging from only its irreducible remaining inputs. -/
def toPackaging (R : RemainingPackaging) : Packaging where
  source := sourceNormalization
  target := Fin.cases targetZeroNormalization
    (Fin.cases targetOneNormalization
      (Fin.cases R.targetTwo (fun i => Fin.elim0 i)))
  middle := Fin.cases CenterFirstMiddleVanishing.pageTwoOneOne_subsingleton
    (Fin.cases R.middleTwo (fun i => Fin.elim0 i))

/-- The production lower page obtained from the completed coordinates and the irreducible
remaining inputs. -/
abbrev page (R : RemainingPackaging) : ThreeColumnPage.Data ℤ :=
  R.toPackaging.page

/-- For production packaging, nonvanishing of the literal third differential is the only
remaining lower-transfer assertion. -/
theorem lowerTransferCondition_of_thirdD₂_ne_zero (R : RemainingPackaging)
    (hthird : lowerD₂ 2 ≠ 0) :
    W4W1.LowerTransferCondition R.page :=
  R.toPackaging.lowerTransferCondition_of_thirdD₂_ne_zero hthird

/-- Direct `W3 → W2` from the low-level simple-connectivity receipt and the literal third
differential receipt. -/
theorem w3_to_w2_of_thirdD₂_ne_zero (ell : ℤ) (R : RemainingPackaging)
    (hthird : lowerD₂ 2 ≠ 0) :
    W4W1.W3 ell → W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) R.page :=
  R.toPackaging.w3_to_w2_of_thirdD₂_ne_zero ell hthird

end RemainingPackaging

/-! ## Third differential handoffs -/

/-- The single targeted off-axis vanishing `H³(B,R¹f_*ℤ)=0` makes the literal third
page-two differential nonzero by the actual abutment. -/
theorem lowerD₂_two_ne_zero_of_offAxisThreeOne_subsingleton
    (h : Subsingleton CenterThirdDifferential.OffAxisThreeOne) :
    lowerD₂ 2 ≠ 0 := by
  exact CenterThirdDifferential.thirdD₂_linear_ne_zero_of_offAxisThreeOne_subsingleton h

namespace RemainingPackaging

/-- The targeted off-axis vanishing supplies the last differential receipt for lower transfer. -/
theorem lowerTransferCondition_of_offAxisThreeOne_subsingleton
    (R : RemainingPackaging)
    (h : Subsingleton CenterThirdDifferential.OffAxisThreeOne) :
    W4W1.LowerTransferCondition R.page :=
  R.lowerTransferCondition_of_thirdD₂_ne_zero
    (lowerD₂_two_ne_zero_of_offAxisThreeOne_subsingleton h)

/-- Direct `W3 → W2` from the two remaining page coordinates and the targeted off-axis
vanishing, without invoking a named `W1 → W2` arrow. -/
theorem w3_to_w2_of_offAxisThreeOne_subsingleton
    (ell : ℤ) (R : RemainingPackaging)
    (h : Subsingleton CenterThirdDifferential.OffAxisThreeOne) :
    W4W1.W3 ell → W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) R.page :=
  R.w3_to_w2_of_thirdD₂_ne_zero ell
    (lowerD₂_two_ne_zero_of_offAxisThreeOne_subsingleton h)

/-- The two open mathematical inputs directly produce lower transfer on the literal page. -/
theorem lowerTransferCondition_of_targetTwo_of_offAxisThreeOne_subsingleton
    (targetTwo : CenterPageEntrance.E₂ 0 2 2 ≃ₗ[ℤ] ℤ)
    (h : Subsingleton CenterThirdDifferential.OffAxisThreeOne) :
    W4W1.LowerTransferCondition
      (ofTargetTwoAndOffAxisThreeOne targetTwo h).page :=
  lowerTransferCondition_of_offAxisThreeOne_subsingleton
    (ofTargetTwoAndOffAxisThreeOne targetTwo h) h

/-- Direct `W3 → W2` from exactly the two remaining textbook calculations, without invoking a
named `W1 → W2` arrow. -/
theorem w3_to_w2_of_targetTwo_of_offAxisThreeOne_subsingleton
    (ell : ℤ)
    (targetTwo : CenterPageEntrance.E₂ 0 2 2 ≃ₗ[ℤ] ℤ)
    (h : Subsingleton CenterThirdDifferential.OffAxisThreeOne) :
    W4W1.W3 ell → W4W1.W2 (W4W1.CenterFamily.CenterSpace ell)
      (ofTargetTwoAndOffAxisThreeOne targetTwo h).page :=
  w3_to_w2_of_offAxisThreeOne_subsingleton ell
    (ofTargetTwoAndOffAxisThreeOne targetTwo h) h

/-- The two adjacent off-axis vanishings directly produce lower transfer on the literal page;
no independently supplied target coordinate remains. -/
theorem lowerTransferCondition_of_offAxisThreeOne_offAxisFourOne_subsingleton
    (hthree : Subsingleton CenterThirdDifferential.OffAxisThreeOne)
    (hfour : Subsingleton CenterThirdDifferential.OffAxisFourOne) :
    W4W1.LowerTransferCondition
      (ofOffAxisThreeOneAndFourOne hthree hfour).page :=
  lowerTransferCondition_of_offAxisThreeOne_subsingleton
    (ofOffAxisThreeOneAndFourOne hthree hfour) hthree

/-- Direct `W3 → W2` from the two adjacent off-axis vanishings, with the third target coordinate
transported through the actual third differential.  This does not invoke a named `W1 → W2`
arrow. -/
theorem w3_to_w2_of_offAxisThreeOne_offAxisFourOne_subsingleton
    (ell : ℤ)
    (hthree : Subsingleton CenterThirdDifferential.OffAxisThreeOne)
    (hfour : Subsingleton CenterThirdDifferential.OffAxisFourOne) :
    W4W1.W3 ell → W4W1.W2 (W4W1.CenterFamily.CenterSpace ell)
      (ofOffAxisThreeOneAndFourOne hthree hfour).page :=
  w3_to_w2_of_offAxisThreeOne_subsingleton ell
    (ofOffAxisThreeOneAndFourOne hthree hfour) hthree

end RemainingPackaging

/-! ## Third transgression handoff -/

/-- Nonvanishing of the genuine third resolution transgression implies nonvanishing of the
literal third page-two differential. -/
theorem lowerD₂_two_ne_zero_of_resolutionDifferential_ne_zero
    (hthird : CenterPageEntrance.resolutionDifferential 0 2 ≠ 0) :
    lowerD₂ 2 ≠ 0 := by
  intro hliteral
  apply hthird
  ext y
  obtain ⟨x, rfl⟩ := (pageTwoTermEquivLeray 0 3).surjective y
  simp only [LinearMap.zero_apply]
  calc
    CenterPageEntrance.resolutionDifferential 0 2
        (CenterLerayAbutment.pageTwoEquiv 0 3 x) =
      CenterLerayAbutment.pageTwoEquiv 2 2 (lowerD₂ 2 x) := by
        exact
          (CenterPostnikovD2Comparison.pageTwo_d₂_eq_resolutionDifferential 2 x).symm
    _ = 0 := by rw [hliteral]; simp

namespace RemainingPackaging

/-- The transgression-side third nonvanishing receipt now suffices for lower transfer. -/
theorem lowerTransferCondition_of_thirdResolutionDifferential_ne_zero
    (R : RemainingPackaging)
    (hthird : CenterPageEntrance.resolutionDifferential 0 2 ≠ 0) :
    W4W1.LowerTransferCondition R.page :=
  R.lowerTransferCondition_of_thirdD₂_ne_zero
    (lowerD₂_two_ne_zero_of_resolutionDifferential_ne_zero hthird)

/-- Direct `W3 → W2` consuming the transgression-side third nonvanishing receipt, without any
use of a named `W1 → W2` arrow. -/
theorem w3_to_w2_of_thirdResolutionDifferential_ne_zero
    (ell : ℤ) (R : RemainingPackaging)
    (hthird : CenterPageEntrance.resolutionDifferential 0 2 ≠ 0) :
    W4W1.W3 ell → W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) R.page :=
  R.w3_to_w2_of_thirdD₂_ne_zero ell
    (lowerD₂_two_ne_zero_of_resolutionDifferential_ne_zero hthird)

end RemainingPackaging

end W4W1.CenterLowerPage
