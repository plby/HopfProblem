/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.CategoryTheory.Sites.Leray.ResolutionPostnikovD2Transgression
import W4W1.CenterLerayAbutment

/-!
# The zero-center Postnikov differential is the resolution transgression

This CHARGED adapter specializes the generic pushed-resolution comparison to the literal
zero-center Leray spectral sequence.  Under the existing page-two coordinates, each of the three
lower differentials

`d₂ : E₂^(0,i+1) ⟶ E₂^(2,i)`, for `i = 0, 1, 2`,

is exactly `CenterPageEntrance.resolutionDifferential 0 i`, with the positive two-step
transgression sign.  This is a page-level coherence theorem only: it assumes no support or
convergence statement and computes no transgression value.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory
open CategoryTheory.Sheaf.Leray

namespace W4W1.CenterPostnikovD2Comparison

/-- In the literal zero-center page coordinates, all three lower Postnikov `d₂` arrows are the
chosen-resolution transgressions exposed by `CenterPageEntrance`, with positive sign. -/
theorem pageTwo_d₂_eq_resolutionDifferential
    (i : Fin 3)
    (x : ((CenterLerayAbutment.spectralSequence.page 2).X (0, i.succ))) :
    CenterLerayAbutment.pageTwoEquiv 2 i.castSucc
        (((CenterLerayAbutment.spectralSequence.page 2).d
          (0, i.succ) (2, i.castSucc)).hom x) =
      CenterPageEntrance.resolutionDifferential 0 i
        (CenterLerayAbutment.pageTwoEquiv 0 i.succ x) := by
  fin_cases i
  · exact resolutionPostnikovE₂_d₂_eq_transgression
      (CenterPageEntrance.centerProjection 0) CenterLerayAbutment.Resolution 0 x
  · exact resolutionPostnikovE₂_d₂_eq_transgression
      (CenterPageEntrance.centerProjection 0) CenterLerayAbutment.Resolution 1 x
  · exact resolutionPostnikovE₂_d₂_eq_transgression
      (CenterPageEntrance.centerProjection 0) CenterLerayAbutment.Resolution 2 x

end W4W1.CenterPostnikovD2Comparison
