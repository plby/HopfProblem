/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Shared.Proof.LatticeMatrices
import Center.Native.Lattice

/-!
# The native lattice data against the lattice matrices of the old threefold

`Center/Native/Lattice.lean` restates the paper's lattice data — the monodromy matrices
`T₁, T₂, T₀`, the homology matrices `A₁, A₂, M₀`, the vectors `ε, ε'`, the charge `γ` and
`B₀` — in the `Center` tree; `Shared/Proof/LatticeMatrices.lean` holds the same integers as the
old threefold uses them.  This module records that they are the same matrices and vectors.
-/

namespace Center.Native

theorem T₁_eq_legacy : Center.Native.T₁ = _root_.T₁ := by decide
theorem T₂_eq_legacy : Center.Native.T₂ = _root_.T₂ := by decide
theorem T₀_eq_legacy : Center.Native.T₀ = _root_.T₀ := by decide
theorem A₁_eq_legacy : Center.Native.A₁ = _root_.A₁ := by decide
theorem A₂_eq_legacy : Center.Native.A₂ = _root_.A₂ := by decide
theorem M₀_eq_legacy : Center.Native.M₀ = _root_.M₀ := by decide
theorem ε_eq_legacy : Center.Native.ε = _root_.ε := by decide
theorem ε'_eq_legacy : Center.Native.ε' = _root_.ε' := by decide
theorem B₀_eq_legacy : Center.Native.B₀ = _root_.B₀ := by decide

theorem γ_eq_legacy (v : Λ) : Center.Native.γ v = _root_.γ v := rfl

end Center.Native
