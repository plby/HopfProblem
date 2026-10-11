/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Algebra.Homology.SpectralSequence.NatLowerEdge
import W4W1.CenterFinitePageStabilization
import W4W1.CenterHigherGlobalSections
import W4W1.CenterR0HigherVanishing

/-!
# The third lower differential from two off-axis vanishings

The genuine page-two differential

`d₂ : E₂^(0,3) ⟶ E₂^(2,2)`

is monic as soon as the single off-axis term `E₂^(3,1)=H³(B,R¹f_*ℤ)` vanishes.
Indeed, the actual abutment kills `E₅^(0,3)`, while the already-proved constant-row
calculation kills `E₂^(4,0)`; these are precisely the two later escape routes from the source.

Dually, vanishing of `E₂^(4,1)=H⁴(B,R¹f_*ℤ)` makes the differential epic: the actual
abutment kills `E₄^(2,2)`, and the constant-row calculation kills `E₂^(5,0)`.  Thus the two
adjacent high-degree vanishings of `R¹f_*ℤ` make the literal third differential an isomorphism.

Since the source is already unconditionally identified with `ℤ`, monicity makes the literal
third differential nonzero; isomorphy also transports that coordinate to the target.  This
argument needs neither an independent target calculation nor a scalar calculation, and assumes
no global three-column support theorem.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Sheaf.Leray

namespace W4W1.CenterThirdDifferential

open W4W1.CenterLerayAbutment

/-- The sole off-axis Leray term needed to force the third lower differential monic. -/
abbrev OffAxisThreeOne :=
  CategoryTheory.Sheaf.Leray.E₂
    (CenterPageEntrance.centerProjection 0)
    (CenterPageEntrance.integralCoefficients 0) 3 1

/-- The sole off-axis Leray term additionally needed to force the third lower differential epic. -/
abbrev OffAxisFourOne :=
  CategoryTheory.Sheaf.Leray.E₂
    (CenterPageEntrance.centerProjection 0)
    (CenterPageEntrance.integralCoefficients 0) 4 1

/-- The genuine third lower page-two differential. -/
abbrev thirdD₂ :=
  (spectralSequence.page 2).d (0, 3) (2, 2)

/-- A vanishing statement on the identified off-axis Leray group transports to the genuine
page-two object. -/
theorem pageTwoThreeOne_isZero_of_offAxisThreeOne_subsingleton
    (h : Subsingleton OffAxisThreeOne) :
    IsZero ((spectralSequence.page 2 (by omega)).X (3, 1)) := by
  let _ : Subsingleton OffAxisThreeOne := h
  let _ : Subsingleton
      (((spectralSequence.page 2 (by omega)).X (3, 1) : AddCommGrpCat) : Type 1) :=
    (resolutionPostnikovE₂AddEquiv
      (CenterPageEntrance.centerProjection 0) Resolution 3 1).subsingleton_congr.mpr h
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- Vanishing of `H⁴(B,R¹f_*ℤ)` transports to the genuine page-two object. -/
theorem pageTwoFourOne_isZero_of_offAxisFourOne_subsingleton
    (h : Subsingleton OffAxisFourOne) :
    IsZero ((spectralSequence.page 2 (by omega)).X (4, 1)) := by
  let _ : Subsingleton OffAxisFourOne := h
  let _ : Subsingleton
      (((spectralSequence.page 2 (by omega)).X (4, 1) : AddCommGrpCat) : Type 1) :=
    (resolutionPostnikovE₂AddEquiv
      (CenterPageEntrance.centerProjection 0) Resolution 4 1).subsingleton_congr.mpr h
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The actual zero-center `E₅^(0,3)` object vanishes by the degree-three abutment. -/
theorem pageFiveZeroThree_isZero :
    IsZero ((spectralSequence.page 5).X (0, 3)) := by
  let _ : Subsingleton
      (((spectralSequence.page 5).X (0, 3) : AddCommGrpCat) : Type 1) :=
    CenterFinitePageStabilization.pageFiveZeroThree_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The actual zero-center `E₄^(2,2)` group vanishes because total degree four vanishes. -/
theorem pageFourTwoTwo_subsingleton :
    Subsingleton (((spectralSequence.page 4).X (2, 2) : AddCommGrpCat) : Type 1) :=
  CenterFinitePageStabilization.page_subsingleton_of_total
    4 (by omega) 2 2 (by omega) totalFour_subsingleton

/-- The actual zero-center `E₄^(2,2)` object is zero. -/
theorem pageFourTwoTwo_isZero :
    IsZero ((spectralSequence.page 4).X (2, 2)) := by
  let _ : Subsingleton (((spectralSequence.page 4).X (2, 2) : AddCommGrpCat) : Type 1) :=
    pageFourTwoTwo_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- Vanishing of only `H³(B,R¹f_*ℤ)` forces the genuine third lower differential monic. -/
theorem thirdD₂_mono_of_offAxisThreeOne_subsingleton
    (h : Subsingleton OffAxisThreeOne) :
    Mono thirdD₂ :=
  CategoryTheory.SpectralSequence.NatLowerEdge.mono_d₂_zeroThree_twoTwo_of_isZero_pageFive
    spectralSequence
    (pageTwoThreeOne_isZero_of_offAxisThreeOne_subsingleton h)
    CenterR0HigherVanishing.pageTwoFourZero_isZero
    pageFiveZeroThree_isZero

/-- Vanishing of only `H⁴(B,R¹f_*ℤ)` forces the genuine third lower differential epic. -/
theorem thirdD₂_epi_of_offAxisFourOne_subsingleton
    (h : Subsingleton OffAxisFourOne) :
    Epi thirdD₂ :=
  CategoryTheory.SpectralSequence.NatLowerEdge.epi_d₂_zeroThree_twoTwo_of_isZero_pageFour
    spectralSequence
    (pageTwoFourOne_isZero_of_offAxisFourOne_subsingleton h)
    CenterR0HigherVanishing.pageTwoFiveZero_isZero
    pageFourTwoTwo_isZero

/-- The two adjacent high-degree vanishings of `R¹f_*ℤ` make the genuine third lower
differential an isomorphism. -/
theorem thirdD₂_isIso_of_offAxisThreeOne_offAxisFourOne_subsingleton
    (hthree : Subsingleton OffAxisThreeOne)
    (hfour : Subsingleton OffAxisFourOne) :
    IsIso thirdD₂ :=
  CategoryTheory.SpectralSequence.NatLowerEdge.isIso_d₂_zeroThree_twoTwo_of_isZero_pageFour_pageFive
    spectralSequence
    (pageTwoThreeOne_isZero_of_offAxisThreeOne_subsingleton hthree)
    CenterR0HigherVanishing.pageTwoFourZero_isZero
    (pageTwoFourOne_isZero_of_offAxisFourOne_subsingleton hfour)
    CenterR0HigherVanishing.pageTwoFiveZero_isZero
    pageFiveZeroThree_isZero
    pageFourTwoTwo_isZero

/-- The underlying additive map of the third differential is injective under the same single
off-axis vanishing. -/
theorem thirdD₂_injective_of_offAxisThreeOne_subsingleton
    (h : Subsingleton OffAxisThreeOne) :
    Function.Injective thirdD₂.hom := by
  let _ : Mono thirdD₂ := thirdD₂_mono_of_offAxisThreeOne_subsingleton h
  exact (AddCommGrpCat.mono_iff_injective thirdD₂).mp inferInstance

/-- The underlying additive map of the third differential is surjective under the degree-four
off-axis vanishing. -/
theorem thirdD₂_surjective_of_offAxisFourOne_subsingleton
    (h : Subsingleton OffAxisFourOne) :
    Function.Surjective thirdD₂.hom := by
  let _ : Epi thirdD₂ := thirdD₂_epi_of_offAxisFourOne_subsingleton h
  exact (AddCommGrpCat.epi_iff_surjective thirdD₂).mp inferInstance

/-- The underlying additive map of the third differential is bijective under the two adjacent
high-degree vanishings of `R¹f_*ℤ`. -/
theorem thirdD₂_bijective_of_offAxisThreeOne_offAxisFourOne_subsingleton
    (hthree : Subsingleton OffAxisThreeOne)
    (hfour : Subsingleton OffAxisFourOne) :
    Function.Bijective thirdD₂.hom :=
  ⟨thirdD₂_injective_of_offAxisThreeOne_subsingleton hthree,
    thirdD₂_surjective_of_offAxisFourOne_subsingleton hfour⟩

/-- The released integral source generator, transported to the literal page two. -/
def sourcePageGenerator :
    (((spectralSequence.page 2).X (0, 3) : AddCommGrpCat) : Type 1) :=
  (pageTwoEquiv 0 3).symm
    (CenterHigherGlobalSections.centerE₂ZeroThreeEquivInt.symm 1)

/-- The literal page-two source generator is nonzero. -/
theorem sourcePageGenerator_ne_zero : sourcePageGenerator ≠ 0 := by
  intro h
  have h' := congrArg (pageTwoEquiv 0 3) h
  apply Int.one_ne_zero
  simpa [sourcePageGenerator] using
    congrArg CenterHigherGlobalSections.centerE₂ZeroThreeEquivInt h'

/-- With the sole off-axis vanishing, the literal third page-two differential is nonzero. -/
theorem thirdD₂_linear_ne_zero_of_offAxisThreeOne_subsingleton
    (h : Subsingleton OffAxisThreeOne) :
    thirdD₂.hom.toIntLinearMap ≠ 0 := by
  intro hzero
  apply sourcePageGenerator_ne_zero
  apply thirdD₂_injective_of_offAxisThreeOne_subsingleton h
  change thirdD₂.hom.toIntLinearMap sourcePageGenerator =
    thirdD₂.hom.toIntLinearMap 0
  rw [hzero]; simp

end W4W1.CenterThirdDifferential
