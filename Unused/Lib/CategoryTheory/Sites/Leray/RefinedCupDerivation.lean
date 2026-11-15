/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.RefinedCupDerivation

/-!
# The transport `castC` along reflexivity

Transport of Čech–singular cochains along reflexivity is the identity (`castC_rfl`).  Moved
verbatim from `Lib.CategoryTheory.Sites.Leray.RefinedCupDerivation`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite TopologicalSpace
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

section Transport

variable {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y)

/-- Transport along reflexivity is the identity. -/
theorem castC_rfl {a n : ℕ}
    (x : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a) :
    castC f U (rfl : a = a) (rfl : n = n) x = x :=
  rfl

end Transport

end CategoryTheory.Sheaf.Leray.SingularComparison

end

#print axioms CategoryTheory.Sheaf.Leray.SingularComparison.castC_rfl
