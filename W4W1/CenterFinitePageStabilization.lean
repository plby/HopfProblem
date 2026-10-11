/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Algebra.Homology.SpectralObject.FinitePageStabilization
import W4W1.CenterLerayAbutment

/-!
# Finite stable pages of the zero-center Leray spectral object

This CHARGED adapter applies the generic first-quadrant stabilization theorem to the literal
pushed-resolution Postnikov spectral object of the zero center.  It compares every sufficiently
late finite page with both the stable endpoint and the corresponding successive quotient of the
actual abutment filtration.

The three specializations used by the center proof are
`E₄^{2,0}`, `E₄^{0,2}`, and `E₅^{0,3}`.  The page numbers are the safe generic bounds
`max(p,q)+2`; no three-column support is assumed.  Since the actual total cohomology vanishes in
degrees two and three, all three displayed finite-page groups are subsingletons.

This file neither identifies a page-two differential with the resolution transgression nor
asserts the still-open cusp sheaf/native comparison.  In particular, it makes no claim that page
three is already stable and constructs no world arrow.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Abelian

attribute [local instance] HasDerivedCategory.standard

namespace W4W1.CenterFinitePageStabilization

open W4W1.CenterLerayAbutment

/-- The actual zero-center Postnikov object in bidegree `(p,q)` on page `r`. -/
abbrev Page (r : ℤ) (hr : 2 ≤ r) (p q : ℕ) : Type 1 :=
  ((spectralSequence.page r hr).X (p, q) : Type 1)

/-- The stable endpoint of the actual zero-center spectral object in bidegree `(p,q)`. -/
abbrev StableEndpoint (p q : ℕ) : Type 1 :=
  (spectralObject.stableE (p + q : ℤ) q : Type 1)

/-- The `q`th successive quotient of the actual filtration on total degree `p+q`. -/
abbrev AssociatedGraded (p q : ℕ) : Type 1 :=
  filtration (p + q) (((q : ℤ) + 1 : ℤ) : EInt) ⧸
    (filtration (p + q) ((q : ℤ) : EInt)).addSubgroupOf
      (filtration (p + q) (((q : ℤ) + 1 : ℤ) : EInt))

/-- A sufficiently late actual zero-center page is its stable endpoint.  The first-quadrant
instance is discharged from the pushed-resolution Postnikov construction itself. -/
def pageEquivStableEndpoint (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hstable : max (p : ℤ) (q : ℤ) + 2 ≤ r) :
    Page r hr p q ≃+ StableEndpoint p q := by
  letI : spectralObject.IsFirstQuadrant := by
    unfold spectralObject CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralObject
    infer_instance
  exact
    (spectralObject.firstQuadrantPageIsoStableE r p q hstable).addCommGroupIsoToAddEquiv

/-- The actual stable endpoint is the corresponding successive quotient of the literal total
filtration. -/
def stableEndpointEquivAssociatedGraded (p q : ℕ) :
    StableEndpoint p q ≃+ AssociatedGraded p q :=
  (spectralObject.totalFiltrationGradedEquiv (p + q : ℤ) q).symm

/-- A sufficiently late actual zero-center page is the corresponding associated-graded piece of
the literal abutment filtration. -/
def pageEquivAssociatedGraded (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hstable : max (p : ℤ) (q : ℤ) + 2 ≤ r) :
    Page r hr p q ≃+ AssociatedGraded p q :=
  (pageEquivStableEndpoint r hr p q hstable).trans
    (stableEndpointEquivAssociatedGraded p q)

/-- At `(2,0)`, the safe generic stable page is page four. -/
def pageFourTwoZeroEquivAssociatedGraded :
    Page 4 (by omega) 2 0 ≃+ AssociatedGraded 2 0 :=
  pageEquivAssociatedGraded 4 (by omega) 2 0 (by omega)

/-- At `(0,2)`, the safe generic stable page is page four. -/
def pageFourZeroTwoEquivAssociatedGraded :
    Page 4 (by omega) 0 2 ≃+ AssociatedGraded 0 2 :=
  pageEquivAssociatedGraded 4 (by omega) 0 2 (by omega)

/-- At `(0,3)`, the safe generic stable page is page five. -/
def pageFiveZeroThreeEquivAssociatedGraded :
    Page 5 (by omega) 0 3 ≃+ AssociatedGraded 0 3 :=
  pageEquivAssociatedGraded 5 (by omega) 0 3 (by omega)

/-- If the literal total group in degree `p+q` vanishes, so does its `(p,q)` successive
filtration quotient. -/
theorem associatedGraded_subsingleton_of_total (p q : ℕ)
    (hTotal : Subsingleton (Total (p + q))) :
    Subsingleton (AssociatedGraded p q) := by
  let _ : Subsingleton
      (filtration (p + q) (((q : ℤ) + 1 : ℤ) : EInt)) :=
    ⟨fun x y ↦ Subtype.ext (hTotal.elim x.1 y.1)⟩
  exact Quotient.instSubsingletonQuotient _

/-- Vanishing of the literal total group transports to the stable endpoint. -/
theorem stableEndpoint_subsingleton_of_total (p q : ℕ)
    (hTotal : Subsingleton (Total (p + q))) :
    Subsingleton (StableEndpoint p q) :=
  (stableEndpointEquivAssociatedGraded p q).toEquiv.subsingleton_congr.mpr
    (associatedGraded_subsingleton_of_total p q hTotal)

/-- Vanishing of the literal total group transports to every page after the safe
first-quadrant bound. -/
theorem page_subsingleton_of_total (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hstable : max (p : ℤ) (q : ℤ) + 2 ≤ r)
    (hTotal : Subsingleton (Total (p + q))) :
    Subsingleton (Page r hr p q) :=
  (pageEquivStableEndpoint r hr p q hstable).toEquiv.subsingleton_congr.mpr
    (stableEndpoint_subsingleton_of_total p q hTotal)

/-- The actual zero-center `E₄^{2,0}` group vanishes. -/
theorem pageFourTwoZero_subsingleton : Subsingleton (Page 4 (by omega) 2 0) :=
  page_subsingleton_of_total 4 (by omega) 2 0 (by omega) totalTwo_subsingleton

/-- The actual zero-center `E₄^{0,2}` group vanishes. -/
theorem pageFourZeroTwo_subsingleton : Subsingleton (Page 4 (by omega) 0 2) :=
  page_subsingleton_of_total 4 (by omega) 0 2 (by omega) totalTwo_subsingleton

/-- The actual zero-center `E₅^{0,3}` group vanishes. -/
theorem pageFiveZeroThree_subsingleton : Subsingleton (Page 5 (by omega) 0 3) :=
  page_subsingleton_of_total 5 (by omega) 0 3 (by omega) totalThree_subsingleton

end W4W1.CenterFinitePageStabilization
