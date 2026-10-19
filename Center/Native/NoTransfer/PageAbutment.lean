/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Algebra.Homology.SpectralObject.FirstQuadrantTotal
import Lib.Algebra.Homology.SpectralSequence.NatLowerEdgeConverse
import Center.Native.LowerPage

/-!
# From the lower page back to the abutment: `H²(X_ℓ; ℤ) = 0`

`Center/Native/LowerPage.lean` runs the Leray spectral sequence of `projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}`
forward: the vanishing of the total cohomology forces the lower differentials to be bijective.
This module runs it backward in total degree two (the `⇐` direction of the paper's Lemma 4.11
for `H²`): if the page is packaged (`Packaging ℓ`: rank-one outer groups, zero middle groups) and
the lower transfer holds (`LowerDifferentialsBijectiveAndNeZero`), then

* `E₄^{2,0} = 0` since `d₂ : E₂^{0,1} → E₂^{2,0}` is onto,
* `E₄^{1,1} = 0` since `E₂^{1,1} = 0`,
* `E₄^{0,2} = 0` since `d₂ : E₂^{0,2} → E₂^{2,1}` is injective,

these three page-four groups are the stable endpoints of total degree two
(`pageEquivStableEndpoint`), and a first-quadrant spectral object whose stable endpoints in a
total degree vanish has vanishing total group there
(`Lib/Algebra/Homology/SpectralObject/FirstQuadrantTotal.lean`).  Hence `H²(X_ℓ; ℤ) = 0` for the
constant sheaf.

The packaging does not speak about `E₂^{1,0} = H¹(B, f_* ℤ)`, so `H¹(X_ℓ; ℤ) = 0` is **not**
derivable from it; the backward route to `notTransfer` therefore uses `H²` alone
(`Center/Native/NoTransfer/FirstHomologyTorsion.lean` exhibits the torsion in `H₁(X_ℓ)` directly
from the group relations, without the finite generation and `H¹ = 0` of `ITEM-23.md`'s sketch).

Everything in this module is proved.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

attribute [local instance] HasDerivedCategory.standard

namespace Center.Native

namespace CuspCapData

variable (D : CuspCapData) (ℓ : ℤ)

/-- The spectral object of `projection ℓ` is first-quadrant. -/
instance spectralObject_isFirstQuadrant : (D.spectralObject ℓ).IsFirstQuadrant := by
  unfold spectralObject CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralObject
  infer_instance

/-- A vanishing page-four group in total degree two kills the corresponding stable endpoint. -/
theorem isZero_stableE_of_isZero_pageFour (p q : ℕ) (hpq : p + q = 2)
    (h : IsZero (((D.spectralSequence ℓ).page 4).X (p, q))) :
    IsZero ((D.spectralObject ℓ).stableE ((2 : ℕ) : ℤ) q) := by
  have hsub : Subsingleton (D.Page ℓ 4 (by omega) p q) := AddCommGrpCat.subsingleton_of_isZero h
  have hstable : Subsingleton (D.StableEndpoint ℓ p q) :=
    (D.pageEquivStableEndpoint ℓ 4 (by omega) p q (by omega)).toEquiv.subsingleton_congr.mp hsub
  have hcast : ((p : ℤ) + (q : ℤ)) = ((2 : ℕ) : ℤ) := by omega
  rw [StableEndpoint, hcast] at hstable
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- **The abutment in total degree two from the lower page**: a packaged page whose lower
transfer holds has `H²(X_ℓ; ℤ) = 0`. -/
theorem total_two_subsingleton_of_lowerTransfer (C : D.Packaging ℓ)
    (h : ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero C.page) :
    Subsingleton (D.Total ℓ 2) := by
  obtain ⟨hb0, hb1, -⟩ := h
  -- the two differentials as isomorphism/monomorphism of the literal page
  have h0 : IsIso (((D.spectralSequence ℓ).page 2).d (0, 1) (2, 0)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb0
  have h1 : Mono (((D.spectralSequence ℓ).page 2).d (0, 2) (2, 1)) :=
    (AddCommGrpCat.mono_iff_injective _).mpr hb1.1
  have hepi : Epi (((D.spectralSequence ℓ).page 2).d (0, 1) (2, 0)) := inferInstance
  -- the three page-four groups of total degree two vanish
  have h20 : IsZero (((D.spectralSequence ℓ).page 4).X (2, 0)) :=
    CategoryTheory.SpectralSequence.NatLowerEdge.isZero_pageFour_twoZero_of_epi _ hepi
  have h02 : IsZero (((D.spectralSequence ℓ).page 4).X (0, 2)) :=
    CategoryTheory.SpectralSequence.NatLowerEdge.isZero_pageFour_zeroTwo_of_mono _ h1
  have h11 : IsZero (((D.spectralSequence ℓ).page 4).X (1, 1)) :=
    CategoryTheory.SpectralSequence.NatLowerEdge.isZero_pageFour_oneOne_of_isZero_pageTwo _
      (by
        have hmid : Subsingleton (((D.spectralSequence ℓ).page 2).X (1, 1)) := C.middle 0
        exact AddCommGrpCat.isZero_of_subsingleton _)
  -- hence the stable endpoints, hence the total group
  apply (D.spectralObject ℓ).subsingleton_total_of_isZero_stableE 2
  intro q hq
  interval_cases q
  · exact D.isZero_stableE_of_isZero_pageFour ℓ 2 0 rfl h20
  · exact D.isZero_stableE_of_isZero_pageFour ℓ 1 1 rfl h11
  · exact D.isZero_stableE_of_isZero_pageFour ℓ 0 2 rfl h02

/-- **`H²(X_ℓ; ℤ) = 0` for the constant sheaf** when the page is packaged and the lower transfer
holds. -/
theorem sheafCohomology_two_subsingleton_of_lowerTransfer (C : D.Packaging ℓ)
    (h : ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero C.page) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (D.Coefficients ℓ) 2) :=
  (D.totalCohomologyEquiv ℓ 2).subsingleton_congr.mp
    (D.total_two_subsingleton_of_lowerTransfer ℓ C h)

end CuspCapData

end Center.Native

end
