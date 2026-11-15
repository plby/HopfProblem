/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.MarkedLatticeExtensions.Basic

/-!
# Unused lattice property of the reconstructed total group

For a finite free abelian group `K`, the total group `K × ℤ` of a reconstructed marked extension
is finite free (`reconstruct_lattice`); nothing uses it, since the two product instances give the
same conjunction.  Moved verbatim from `Lib.Algebra.MarkedLatticeExtensions.Basic` (receipt
`Lib/reports/algebra-K1/ALGEBRA-K1-STAGE6.md`, "Amendment packet 2 2026-10-27").
-/

@[expose] public noncomputable section

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

theorem reconstruct_lattice
    [Module.Free ℤ K] [Module.Finite ℤ K] :
    Module.Free ℤ (K × ℤ) ∧ Module.Finite ℤ (K × ℤ) :=
  ⟨inferInstance, inferInstance⟩

end MarkedLatticeExtension

end

#print axioms MarkedLatticeExtension.reconstruct_lattice
