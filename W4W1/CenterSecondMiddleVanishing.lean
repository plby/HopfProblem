/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Algebra.Homology.SpectralSequence.NatLowerEdge
import W4W1.CenterFinitePageStabilization
import W4W1.CenterR0HigherVanishing
import W4W1.CenterThirdDifferential

/-!
# The second middle term from the same off-axis vanishing

The genuine page-two term

`E₂^(1,2) = H¹(B,R²f_*ℤ)`

vanishes from the same targeted input `E₂^(3,1)=H³(B,R¹f_*ℤ)=0` that forces the third
lower differential nonzero.  There is no incoming differential at `(1,2)`.  Its page-two
outgoing target is precisely `(3,1)`, and its page-three outgoing target `(4,0)` vanishes by
the already-proved constant-row calculation.  Hence it reaches page four unchanged.  Page four
is stable in this bidegree, while the actual total cohomology in degree three vanishes.

Thus no separate degree-one local-coefficient, defect-sheaf, or skyscraper calculation is needed,
and no global three-column support theorem is assumed.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace W4W1.CenterSecondMiddleVanishing

open W4W1.CenterLerayAbutment

/-- The actual zero-center `E₄^(1,2)` group vanishes because page four is stable in this
bidegree and total degree three vanishes. -/
theorem pageFourOneTwo_subsingleton :
    Subsingleton (((spectralSequence.page 4).X (1, 2) : AddCommGrpCat) : Type 1) :=
  CenterFinitePageStabilization.page_subsingleton_of_total
    4 (by omega) 1 2 (by omega) totalThree_subsingleton

/-- The actual zero-center `E₄^(1,2)` object is zero. -/
theorem pageFourOneTwo_isZero :
    IsZero ((spectralSequence.page 4).X (1, 2)) := by
  let _ : Subsingleton (((spectralSequence.page 4).X (1, 2) : AddCommGrpCat) : Type 1) :=
    pageFourOneTwo_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The targeted vanishing `H³(B,R¹f_*ℤ)=0` makes the genuine page-two object
`E₂^(1,2)` zero. -/
theorem pageTwoOneTwo_isZero_of_offAxisThreeOne_subsingleton
    (h : Subsingleton CenterThirdDifferential.OffAxisThreeOne) :
    IsZero ((spectralSequence.page 2 (by omega)).X (1, 2)) :=
  CategoryTheory.SpectralSequence.NatLowerEdge.isZero_pageTwo_oneTwo_of_isZero_pageFour
    spectralSequence
    (CenterThirdDifferential.pageTwoThreeOne_isZero_of_offAxisThreeOne_subsingleton h)
    CenterR0HigherVanishing.pageTwoFourZero_isZero
    pageFourOneTwo_isZero

/-- The same targeted off-axis vanishing makes the genuine page-two group `E₂^(1,2)`
trivial. -/
theorem pageTwoOneTwo_subsingleton_of_offAxisThreeOne_subsingleton
    (h : Subsingleton CenterThirdDifferential.OffAxisThreeOne) :
    Subsingleton
      (((spectralSequence.page 2 (by omega)).X (1, 2) : AddCommGrpCat) : Type 1) :=
  AddCommGrpCat.subsingleton_of_isZero
    (pageTwoOneTwo_isZero_of_offAxisThreeOne_subsingleton h)

/-- In identified Leray notation, the single off-axis vanishing also proves
`H¹(B,R²f_*ℤ)=0`. -/
theorem actualE₂OneTwo_subsingleton_of_offAxisThreeOne_subsingleton
    (h : Subsingleton CenterThirdDifferential.OffAxisThreeOne) :
    Subsingleton (CenterPageEntrance.E₂ 0 1 2) :=
  (pageTwoEquiv 1 2).toEquiv.subsingleton_congr.mp
    (pageTwoOneTwo_subsingleton_of_offAxisThreeOne_subsingleton h)

end W4W1.CenterSecondMiddleVanishing
