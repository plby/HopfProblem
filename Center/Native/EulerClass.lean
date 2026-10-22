/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Center.Native.Lattice

/-!
# The charges, the Euler number and the residual relation matrix

The three caps of the center carry the local charges

  `ℓ₁ = γ(v₁) = 1`, `ℓ₂ = γ(v₂) = -1`, `ℓ₀ ∈ ℤ` (the cusp framing),

and the primitive circle quotient of the fibres is the Seifert fibration over `S²(3,4)` with
rational Euler number `e = ℓ₀ - ℓ₁/3 - ℓ₂/4 = ℓ₀ - 1/12` (paper eq. (2.17)).  Its integral
charge is

  `p = 12 e = 12 ℓ₀ - 4 ℓ₁ - 3 ℓ₂ = 12 ℓ₀ - 1`   (paper eq. (2.18)),

and the residual relation matrix of the fundamental group presentation (paper eq. (4.9)) is

  `R = !![3, -ℓ₁; 4, ℓ₂ - 4 ℓ₀]`,  `det R = -p`   (paper Prop. 4.2).

This module defines these from the lattice data of `Center.Native.Lattice` (the charges are
computed from `γ` and the `v_i`, not postulated) and proves `det R = -p`, `p` is a unit iff
`ℓ₀ = 0`, and `R` is unimodular iff `ℓ₀ = 0`.  The `W4W1` development has the same
quantities as `W4W1.CenterBoundary.p` and `W4W1.CenterBoundary.paperRelationMatrix`.
-/

namespace Center.Native

/-- The local charge of the order-three cap, `ℓ₁ = γ(v₁)`. -/
def ℓ₁ : ℤ := γ v₁

/-- The local charge of the order-four cap, `ℓ₂ = γ(v₂)`. -/
def ℓ₂ : ℤ := γ v₂

@[simp] theorem ℓ₁_eq : ℓ₁ = 1 := γ_v₁

@[simp] theorem ℓ₂_eq : ℓ₂ = -1 := γ_v₂

/-- The denominator-cleared Seifert Euler number `p = 12 ℓ₀ - 4 ℓ₁ - 3 ℓ₂`. -/
def p (ℓ₀ : ℤ) : ℤ := 12 * ℓ₀ - 4 * ℓ₁ - 3 * ℓ₂

theorem p_eq (ℓ₀ : ℤ) : p ℓ₀ = 12 * ℓ₀ - 1 := by
  simp [p]; ring

/-- The rational Euler number `e = ℓ₀ - ℓ₁/3 - ℓ₂/4` satisfies `12 e = p`. -/
theorem twelve_mul_euler (ℓ₀ : ℤ) :
    (12 : ℚ) * ((ℓ₀ : ℚ) - (ℓ₁ : ℚ) / 3 - (ℓ₂ : ℚ) / 4) = (p ℓ₀ : ℚ) := by
  simp [p]; ring

/-- The residual relation matrix `R = !![3, -ℓ₁; 4, ℓ₂ - 4 ℓ₀]`. -/
def R (ℓ₀ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![3, -ℓ₁; 4, ℓ₂ - 4 * ℓ₀]

/-- Boundary conservation (paper Prop. 4.2): `det R = -p`. -/
theorem det_R (ℓ₀ : ℤ) : (R ℓ₀).det = -p ℓ₀ := by
  simp [R, p, Matrix.det_fin_two_of]; ring

/-- `p` is a unit exactly for the source framing `ℓ₀ = 0`. -/
theorem p_isUnit_iff (ℓ₀ : ℤ) : IsUnit (p ℓ₀) ↔ ℓ₀ = 0 := by
  rw [p_eq, Int.isUnit_iff]
  constructor
  · rintro (h | h) <;> omega
  · rintro rfl; simp

@[simp] theorem p_zero : p 0 = -1 := by simp [p_eq]

/-- The charge `p = 12 ℓ₀ - 1` is never zero: it is odd. -/
theorem p_ne_zero (ℓ₀ : ℤ) : p ℓ₀ ≠ 0 := by
  rw [p_eq]; omega

/-- `R` is unimodular exactly for the source framing. -/
theorem R_isUnit_iff (ℓ₀ : ℤ) : IsUnit (R ℓ₀) ↔ ℓ₀ = 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_R, IsUnit.neg_iff, p_isUnit_iff]

/-- `|p| = 1` exactly for the source framing. -/
theorem p_natAbs_eq_one_iff (ℓ₀ : ℤ) : (p ℓ₀).natAbs = 1 ↔ ℓ₀ = 0 := by
  rw [← Int.isUnit_iff_natAbs_eq, p_isUnit_iff]

end Center.Native
