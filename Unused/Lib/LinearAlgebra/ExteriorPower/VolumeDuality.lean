/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.LinearAlgebra.ExteriorPower.VolumeDuality

/-!
# Unused diagonal of the matrix of an alternating form

The matrix `Q(bᵢ, bⱼ)` of an alternating form in a basis vanishes on the diagonal
(`alternatingMatrix_diag`); nothing uses it since the scaled inverse needs only
antisymmetry.  Moved verbatim from `Lib.LinearAlgebra.ExteriorPower.VolumeDuality` (receipt
`Lib/reports/algebra-K1/ALGEBRA-K1-STAGE6.md`, "Amendment packet 2026-10-26").
-/

@[expose] public noncomputable section

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

theorem alternatingMatrix_diag {d : ℕ} (b : Module.Basis (Fin d) ℤ K)
    (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) (i : Fin d) : alternatingMatrix b Q i i = 0 :=
  Q.map_eq_zero_of_eq ![b i, b i] (i := 0) (j := 1) rfl (by decide)

end MarkedLatticeExtension

end

#print axioms MarkedLatticeExtension.alternatingMatrix_diag
