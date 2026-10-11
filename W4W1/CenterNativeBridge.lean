/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.Worlds
import W4W1.CenterMatrices
import Center.Native.Carrier
import Center.Native.TriangleGroup

/-!
# Bridge between the `W4W1` arithmetic data and `Center/Native/`

`Center/Native/Lattice.lean` and `Center/Native/EulerClass.lean` restate the paper's lattice
data, charges and residual matrix in the `Center` tree, where the native center is built.  This
module records that they are the same integers as `W4W1/CenterMatrices.lean` and
`W4W1/CenterBoundary.lean`, and that the four worlds of `W4W1/Worlds.lean` are the four
worlds of `Center/Native/Carrier.lean`, so that a circuit proved for a `Center.Carrier`
restates verbatim as a circuit in the `W4W1` worlds.
-/

universe v

namespace W4W1.CenterNativeBridge

open Center.Native

theorem T₁_eq : Center.Native.T₁ = CenterMatrices.T1 := by decide
theorem T₂_eq : Center.Native.T₂ = CenterMatrices.T2 := by decide
theorem T₀_eq : Center.Native.T₀ = CenterMatrices.T0 := by decide
theorem A₁_eq : Center.Native.A₁ = CenterMatrices.A1 := by decide
theorem A₂_eq : Center.Native.A₂ = CenterMatrices.A2 := by decide
theorem M₀_eq : Center.Native.M₀ = CenterMatrices.M0 := by decide
theorem ε_eq : Center.Native.ε = CenterMatrices.epsilon := by decide
theorem ε'_eq : Center.Native.ε' = CenterMatrices.epsilonPrime := by decide
theorem eγ_eq : Center.Native.eγ = CenterMatrices.eGamma := by decide
theorem B₀_eq : Center.Native.B₀ = CenterMatrices.B0 := by decide

theorem p_eq (ℓ : ℤ) : Center.Native.p ℓ = CenterBoundary.p ℓ := by
  rw [Center.Native.p_eq, CenterBoundary.p]

theorem R_eq (ℓ : ℤ) : Center.Native.R ℓ = CenterBoundary.paperRelationMatrix ℓ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Center.Native.R, CenterBoundary.paperRelationMatrix]

theorem w4_iff (ℓ : ℤ) : W4W1.W4 ℓ ↔ Center.Native.W4 ℓ := by
  rw [W4W1.W4, Center.Native.W4, p_eq]

theorem w3_iff (ℓ : ℤ) : W4W1.W3 ℓ ↔ Center.Native.W3 ℓ := by
  rw [W4W1.W3, Center.Native.W3, R_eq]

theorem w2_iff (X : Type) [TopologicalSpace X] (P : ThreeColumnPage.Data.{0, v} ℤ) :
    W4W1.W2 X P ↔ Center.Native.W2 X P :=
  Iff.rfl

theorem w1_iff (X : Type) [TopologicalSpace X] : W4W1.W1 X ↔ Center.Native.W1 X :=
  Iff.rfl

end W4W1.CenterNativeBridge
