/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.Cech.FullAlternation

/-!
# The degree-zero case of the cone-homotopy formula

In degree zero both sides of the homotopy formula vanish (`homotopy_spec_zero`); the positive
degrees are `TupleFunction.homotopy_spec`.  Moved verbatim from
`Lib.Topology.Sheaves.Cohomology.Cech.FullAlternation`.
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace

universe u v w w'

namespace TopologicalSpace.OpenCover.FullCech

namespace TupleFunction

variable {ι : Type v} {M : Type w} [AddCommGroup M]

variable [LinearOrder ι]

/-- The homotopy formula in degree zero: both sides vanish. -/
theorem homotopy_spec_zero (F : (Fin 1 → ι) → M) :
    homotopy 0 (coboundary 0 F) = F - alternate 0 F := by
  rw [alternate_zero, sub_self]
  rfl

end TupleFunction

end TopologicalSpace.OpenCover.FullCech

end

#print axioms TopologicalSpace.OpenCover.FullCech.TupleFunction.homotopy_spec_zero
