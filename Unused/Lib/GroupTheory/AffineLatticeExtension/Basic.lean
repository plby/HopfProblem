/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.GroupTheory.AffineLatticeExtension.Basic

/-!
# Unused values of the real extensions on pure tensors

The values of the real-linear extensions `realMap f` and `realEquiv f` on a pure tensor `r ⊗ k`;
they are `TensorProduct.AlgebraTensorModule.map_tmul` and
`TensorProduct.AlgebraTensorModule.congr_tmul`, and nothing uses them.  Moved verbatim from
`Lib.GroupTheory.AffineLatticeExtension.Basic` (receipt
`Lib/reports/algebra-K1/ALGEBRA-K1-STAGE6.md`, "Amendment packet 2026-10-26").
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

theorem realMap_tmul [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (f : K →+ L) (r : ℝ) (k : K) :
    realMap f (r ⊗ₜ[ℤ] k) = r ⊗ₜ[ℤ] f k := by
  simp [realMap]

theorem realEquiv_tmul [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (f : K ≃+ L) (r : ℝ) (k : K) :
    realEquiv f (r ⊗ₜ[ℤ] k) = r ⊗ₜ[ℤ] f k :=
  realEquiv_apply_tmul f r k

end MarkedLatticeExtension

end

#print axioms MarkedLatticeExtension.realMap_tmul
#print axioms MarkedLatticeExtension.realEquiv_tmul
