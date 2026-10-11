/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Algebra.Homology.SpectralSequence.NatLowerEdge
import W4W1.CenterFinitePageStabilization
import W4W1.CenterR0HigherVanishing

/-!
# The second lower differential of the zero-center Leray page

This CHARGED adapter proves that the genuine page-two differential

`d₂ : E₂^(0,2) ⟶ E₂^(2,1)`

of the literal zero-center pushed-resolution Postnikov spectral sequence is an isomorphism.
The actual abutment kills both endpoints on page four.  The two-sphere calculation for `R⁰`
kills the only off-axis groups `E₂^(3,0)` and `E₂^(4,0)` which could obstruct the local
page-two/page-four argument.

No global three-column support, cohomological-dimension theorem, or comparison with the
resolution transgression is used.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace W4W1.CenterSecondDifferential

open W4W1.CenterLerayAbutment

/-- The actual second lower page-two differential of the zero-center Leray spectral sequence. -/
abbrev secondD₂ :=
  (spectralSequence.page 2).d (0, 2) (2, 1)

/-- The actual zero-center `E₄^(0,2)` group vanishes because total degree two vanishes. -/
theorem pageFourZeroTwo_isZero :
    IsZero ((spectralSequence.page 4).X (0, 2)) := by
  let _ : Subsingleton (((spectralSequence.page 4).X (0, 2) : AddCommGrpCat) : Type 1) :=
    CenterFinitePageStabilization.pageFourZeroTwo_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The actual zero-center `E₄^(2,1)` group vanishes because total degree three vanishes. -/
theorem pageFourTwoOne_subsingleton :
    Subsingleton (((spectralSequence.page 4).X (2, 1) : AddCommGrpCat) : Type 1) :=
  CenterFinitePageStabilization.page_subsingleton_of_total
    4 (by omega) 2 1 (by omega) totalThree_subsingleton

/-- The actual zero-center `E₄^(2,1)` object is zero. -/
theorem pageFourTwoOne_isZero :
    IsZero ((spectralSequence.page 4).X (2, 1)) := by
  let _ : Subsingleton (((spectralSequence.page 4).X (2, 1) : AddCommGrpCat) : Type 1) :=
    pageFourTwoOne_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The actual second lower page-two differential is an isomorphism. -/
theorem secondD₂_isIso : IsIso secondD₂ :=
  CategoryTheory.SpectralSequence.NatLowerEdge.isIso_d₂_zeroTwo_twoOne_of_isZero_pageFour
    spectralSequence
    CenterR0HigherVanishing.pageTwoThreeZero_isZero
    CenterR0HigherVanishing.pageTwoFourZero_isZero
    pageFourZeroTwo_isZero
    pageFourTwoOne_isZero

/-- The actual second lower page-two differential is monic. -/
theorem secondD₂_mono : Mono secondD₂ := by
  let _ : IsIso secondD₂ := secondD₂_isIso
  infer_instance

/-- The actual second lower page-two differential is epic. -/
theorem secondD₂_epi : Epi secondD₂ := by
  let _ : IsIso secondD₂ := secondD₂_isIso
  infer_instance

/-- The underlying additive homomorphism of the second lower differential is injective. -/
theorem secondD₂_injective : Function.Injective secondD₂.hom := by
  apply (AddCommGrpCat.mono_iff_injective secondD₂).mp
  exact secondD₂_mono

/-- The underlying additive homomorphism of the second lower differential is surjective. -/
theorem secondD₂_surjective : Function.Surjective secondD₂.hom := by
  apply (AddCommGrpCat.epi_iff_surjective secondD₂).mp
  exact secondD₂_epi

/-- The underlying additive homomorphism of the second lower differential is bijective. -/
theorem secondD₂_bijective : Function.Bijective secondD₂.hom :=
  ⟨secondD₂_injective, secondD₂_surjective⟩

end W4W1.CenterSecondDifferential
