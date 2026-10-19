/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.SpectralSequence.NatLowerEdge

/-!
# Lower-page facts for a first-quadrant spectral sequence: the converse direction

`Lib/Algebra/Homology/SpectralSequence/NatLowerEdge.lean` derives the injectivity or
surjectivity of a page-two differential from the vanishing of its source or target on a later
page.  This file records the converses used to pass from a page to its abutment: an epic
`d₂ : E₂^{0,1} → E₂^{2,0}` kills `E₄^{2,0}`, a monic `d₂ : E₂^{0,2} → E₂^{2,1}` kills `E₄^{0,2}`,
and `E₂^{1,1} = 0` kills `E₄^{1,1}`.  Together with the first-quadrant abutment
(`Lib/Algebra/Homology/SpectralObject/FirstQuadrantTotal.lean`) these say that a page two whose
bottom differential is bijective, whose second differential is injective and whose `(1,1)`
group vanishes has vanishing total group in degree two.

## Main results

* `CategoryTheory.SpectralSequence.NatLowerEdge.isZero_page_succ_of_isZero` : a page group that
  vanishes stays zero on the next page.
* `…NatLowerEdge.isZero_pageFour_twoZero_of_epi`, `…isZero_pageFour_zeroTwo_of_mono`,
  `…isZero_pageFour_oneOne_of_isZero_pageTwo` : the three page-four vanishings.

## References

* [C. A. Weibel, *An introduction to homological algebra*][weibel94], §5.2.
-/

@[expose] public section

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence.NatLowerEdge

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (P : E₂CohomologicalSpectralSequenceNat C)

/-- A page group that vanishes stays zero on the next page (the next page is a subquotient). -/
theorem isZero_page_succ_of_isZero (r : ℤ) (hr : 2 ≤ r) (pq : ℕ × ℕ)
    (h : IsZero ((P.page r hr).X pq)) : IsZero ((P.page (r + 1) (by omega)).X pq) :=
  IsZero.of_iso (((P.page r hr).sc pq).isZero_homology_of_isZero_X₂ h)
    (P.iso r (r + 1) pq rfl hr).symm

/-- An epic bottom differential `d₂ : E₂^{0,1} → E₂^{2,0}` kills `E₄^{2,0}`. -/
theorem isZero_pageFour_twoZero_of_epi (h : Epi ((P.page 2).d (0, 1) (2, 0))) :
    IsZero ((P.page 4).X (2, 0)) := by
  have hrel : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (0, 1) (2, 0) := by
    rw [ComplexShape.spectralSequenceNat_rel_iff]
    omega
  have hTo : Epi ((P.page 2).dTo (2, 0)) := by
    have := h
    have e := (P.page 2).xPrevIso_comp_dTo hrel
    exact epi_of_epi_fac e
  have hFrom : (P.page 2).dFrom (2, 0) = 0 := by
    apply (P.page 2).dFrom_eq_zero
    intro h
    rw [ComplexShape.spectralSequenceNat_rel_iff] at h
    omega
  have hexact : (P.page 2).ExactAt (2, 0) :=
    (((P.page 2).sc (2, 0)).exact_iff_epi hFrom).mpr hTo
  have h3 : IsZero ((P.page 3).X (2, 0)) :=
    IsZero.of_iso (((P.page 2).exactAt_iff_isZero_homology (2, 0)).mp hexact)
      (P.iso 2 3 (2, 0)).symm
  exact isZero_page_succ_of_isZero P 3 (by omega) (2, 0) h3

/-- A monic second differential `d₂ : E₂^{0,2} → E₂^{2,1}` kills `E₄^{0,2}`. -/
theorem isZero_pageFour_zeroTwo_of_mono (h : Mono ((P.page 2).d (0, 2) (2, 1))) :
    IsZero ((P.page 4).X (0, 2)) := by
  have hrel : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (0, 2) (2, 1) := by
    rw [ComplexShape.spectralSequenceNat_rel_iff]
    omega
  have hFrom : Mono ((P.page 2).dFrom (0, 2)) := by
    have := h
    have e := (P.page 2).dFrom_comp_xNextIso hrel
    exact mono_of_mono_fac e
  have hTo : (P.page 2).dTo (0, 2) = 0 := by
    apply (P.page 2).dTo_eq_zero
    intro h
    rw [ComplexShape.spectralSequenceNat_rel_iff] at h
    omega
  have hexact : (P.page 2).ExactAt (0, 2) :=
    (((P.page 2).sc (0, 2)).exact_iff_mono hTo).mpr hFrom
  have h3 : IsZero ((P.page 3).X (0, 2)) :=
    IsZero.of_iso (((P.page 2).exactAt_iff_isZero_homology (0, 2)).mp hexact)
      (P.iso 2 3 (0, 2)).symm
  exact isZero_page_succ_of_isZero P 3 (by omega) (0, 2) h3

/-- A vanishing `E₂^{1,1}` kills `E₄^{1,1}`. -/
theorem isZero_pageFour_oneOne_of_isZero_pageTwo (h : IsZero ((P.page 2).X (1, 1))) :
    IsZero ((P.page 4).X (1, 1)) :=
  isZero_page_succ_of_isZero P 3 (by omega) (1, 1)
    (isZero_page_succ_of_isZero P 2 le_rfl (1, 1) h)

end CategoryTheory.SpectralSequence.NatLowerEdge
