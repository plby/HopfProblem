/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Algebra.Homology.SpectralSequence.NatLowerEdge
import W4W1.CenterFinitePageStabilization

/-!
# The bottom differential of the zero-center Leray page

This CHARGED adapter proves that the genuine page-two differential

`d₂ : E₂^(0,1) ⟶ E₂^(2,0)`

of the literal zero-center pushed-resolution Postnikov spectral sequence is bijective.  The
source and target have no page-three neighbours, while the actual abutment makes their page-four
groups vanish.  The generic bottom-left spectral-sequence theorem therefore supplies monicity and
epicity without a global three-column or cohomological-dimension hypothesis on the base.

This file does not identify the page differential with the chosen-resolution transgression or
choose integral coordinates on either page-two group.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace W4W1.CenterBottomDifferential

open W4W1.CenterLerayAbutment

/-- The actual bottom-left page-two differential of the zero-center Leray spectral sequence. -/
abbrev bottomD₂ :=
  (spectralSequence.page 2).d (0, 1) (2, 0)

/-- The actual zero-center `E₄^(0,1)` group vanishes because the total group in degree one
vanishes. -/
theorem pageFourZeroOne_subsingleton :
    Subsingleton (((spectralSequence.page 4).X (0, 1) : AddCommGrpCat) : Type 1) :=
  CenterFinitePageStabilization.page_subsingleton_of_total
    4 (by omega) 0 1 (by omega) totalOne_subsingleton

/-- The actual zero-center `E₄^(0,1)` object is zero. -/
theorem pageFourZeroOne_isZero :
    IsZero ((spectralSequence.page 4).X (0, 1)) := by
  let _ : Subsingleton (((spectralSequence.page 4).X (0, 1) : AddCommGrpCat) : Type 1) :=
    pageFourZeroOne_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The actual zero-center `E₄^(2,0)` object is zero. -/
theorem pageFourTwoZero_isZero :
    IsZero ((spectralSequence.page 4).X (2, 0)) := by
  let _ : Subsingleton (((spectralSequence.page 4).X (2, 0) : AddCommGrpCat) : Type 1) :=
    CenterFinitePageStabilization.pageFourTwoZero_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The actual bottom-left page-two differential is monic. -/
theorem bottomD₂_mono : Mono bottomD₂ :=
  CategoryTheory.SpectralSequence.NatLowerEdge.mono_d₂_zeroOne_twoZero_of_isZero_pageFour
    spectralSequence pageFourZeroOne_isZero

/-- The actual bottom-left page-two differential is epic. -/
theorem bottomD₂_epi : Epi bottomD₂ :=
  CategoryTheory.SpectralSequence.NatLowerEdge.epi_d₂_zeroOne_twoZero_of_isZero_pageFour
    spectralSequence pageFourTwoZero_isZero

/-- The underlying additive homomorphism of the actual bottom-left differential is injective. -/
theorem bottomD₂_injective : Function.Injective bottomD₂.hom := by
  apply (AddCommGrpCat.mono_iff_injective bottomD₂).mp
  exact bottomD₂_mono

/-- The underlying additive homomorphism of the actual bottom-left differential is surjective. -/
theorem bottomD₂_surjective : Function.Surjective bottomD₂.hom := by
  apply (AddCommGrpCat.epi_iff_surjective bottomD₂).mp
  exact bottomD₂_epi

/-- The underlying additive homomorphism of the actual bottom-left differential is bijective. -/
theorem bottomD₂_bijective : Function.Bijective bottomD₂.hom :=
  ⟨bottomD₂_injective, bottomD₂_surjective⟩

end W4W1.CenterBottomDifferential
