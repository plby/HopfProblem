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
# The first middle term of the zero-center Leray page

The genuine page-two term

`E₂^(1,1) = H¹(B,R¹f_*ℤ)`

vanishes by a local spectral-sequence argument.  Its only outgoing page-two differential lands
in the already-vanishing term `E₂^(3,0)`, and no page-two differential enters it.  Consequently
it agrees with `E₃^(1,1)`.  Page three is already stable in this bidegree by the generic
first-quadrant bound, while the actual total cohomology in degree two vanishes.

This avoids a separate local-system or cellular-cochain computation and assumes no global
three-column support or cohomological-dimension theorem.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace W4W1.CenterFirstMiddleVanishing

open W4W1.CenterLerayAbutment

/-- The actual zero-center `E₃^(1,1)` group vanishes because page three is already stable in
this bidegree and total degree two vanishes. -/
theorem pageThreeOneOne_subsingleton :
    Subsingleton (((spectralSequence.page 3).X (1, 1) : AddCommGrpCat) : Type 1) :=
  CenterFinitePageStabilization.page_subsingleton_of_total
    3 (by omega) 1 1 (by omega) totalTwo_subsingleton

/-- The actual zero-center `E₃^(1,1)` object is zero. -/
theorem pageThreeOneOne_isZero :
    IsZero ((spectralSequence.page 3).X (1, 1)) := by
  let _ : Subsingleton (((spectralSequence.page 3).X (1, 1) : AddCommGrpCat) : Type 1) :=
    pageThreeOneOne_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The genuine page-two group `E₂^(1,1)` of the zero-center spectral sequence vanishes. -/
theorem pageTwoOneOne_subsingleton :
    Subsingleton (((spectralSequence.page 2).X (1, 1) : AddCommGrpCat) : Type 1) := by
  let e := CategoryTheory.SpectralSequence.NatLowerEdge.pageTwoOneOneIsoPageThree
    spectralSequence CenterR0HigherVanishing.pageTwoThreeZero_isZero
  exact e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
    pageThreeOneOne_subsingleton

/-- The genuine page-two object `E₂^(1,1)` of the zero-center spectral sequence is zero. -/
theorem pageTwoOneOne_isZero :
    IsZero ((spectralSequence.page 2).X (1, 1)) := by
  let _ : Subsingleton (((spectralSequence.page 2).X (1, 1) : AddCommGrpCat) : Type 1) :=
    pageTwoOneOne_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- In the identified Leray notation, `H¹(B,R¹f_*ℤ)` is trivial. -/
theorem actualE₂OneOne_subsingleton :
    Subsingleton (CenterPageEntrance.E₂ 0 1 1) :=
  (pageTwoEquiv 1 1).toEquiv.subsingleton_congr.mp pageTwoOneOne_subsingleton

end W4W1.CenterFirstMiddleVanishing
