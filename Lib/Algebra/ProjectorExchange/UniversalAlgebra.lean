/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.ProjectorExchange.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The universal algebra of a projector–exchange pair

The four elements `P`, `P F`, `F P`, `1 - P` of a projector–exchange pair are a system of
two-by-two matrix units.  Consequently the algebra presented by the three relations of a pair is
the matrix algebra `M₂(R)`, every pair in an `R`-algebra is the image of the standard matrix
pair under a unique algebra map, and a pair of endomorphisms represents `M₂(R)` on the module, with
image `M₂(R / Ann)` for the annihilator of the range of `P`.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- The matrix units `P`, `P F`, `F P`, `1 - P` of a projector–exchange pair. -/
def matrixUnits {B : Type u} [Ring B] (s : Pair B) : Matrix (Fin 2) (Fin 2) B :=
  !![s.P, s.P * s.F; s.F * s.P, 1 - s.P]

section Words

variable {B : Type u} [Ring B] (s : Pair B)

theorem Pair.P_mul_P : s.P * s.P = s.P := by rw [← pow_two, s.P_sq]

theorem Pair.F_mul_F : s.F * s.F = 1 := by rw [← pow_two, s.F_sq]

theorem Pair.P_mul_P_mul (z : B) : s.P * (s.P * z) = s.P * z := by
  rw [← mul_assoc, s.P_mul_P]

theorem Pair.F_mul_F_mul (z : B) : s.F * (s.F * z) = z := by
  rw [← mul_assoc, s.F_mul_F, one_mul]

theorem Pair.F_mul_P_mul_F : s.F * (s.P * s.F) = 1 - s.P := by
  rw [← mul_assoc, s.exchange]

theorem Pair.F_mul_P_mul_F_mul (z : B) : s.F * (s.P * (s.F * z)) = z - s.P * z := by
  rw [← mul_assoc, ← mul_assoc, s.exchange, sub_mul, one_mul]

theorem Pair.P_mul_F_mul_P : s.P * (s.F * s.P) = 0 := by
  rw [← mul_assoc, (complement_identities s).2.2.2.2.2.1, mul_assoc,
    (complement_identities s).2.2.1, mul_zero]

theorem Pair.P_mul_F_mul_P_mul (z : B) : s.P * (s.F * (s.P * z)) = 0 := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc s.P s.F, s.P_mul_F_mul_P, zero_mul]

end Words

set_option linter.unusedSimpArgs false in
/-- The matrix units of a pair multiply as the standard matrix units. -/
theorem matrixUnits_mul {B : Type u} [Ring B] (s : Pair B) (i j k l : Fin 2) :
    matrixUnits s i j * matrixUnits s k l = if j = k then matrixUnits s i l else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [matrixUnits, mul_sub, sub_mul, mul_assoc, s.P_mul_P, s.F_mul_F, s.P_mul_P_mul,
      s.F_mul_F_mul, s.F_mul_P_mul_F, s.F_mul_P_mul_F_mul, s.P_mul_F_mul_P, s.P_mul_F_mul_P_mul]

/-- The diagonal matrix units sum to one and the off-diagonal ones to `F`. -/
theorem matrixUnits_sum {B : Type u} [Ring B] (s : Pair B) :
    matrixUnits s 0 0 + matrixUnits s 1 1 = 1 ∧
    matrixUnits s 0 1 + matrixUnits s 1 0 = s.F := by
  refine ⟨by simp [matrixUnits], ?_⟩
  simp only [matrixUnits, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [(complement_identities s).2.2.2.2.2.1, ← mul_add]
  simp [complement]

end ProjectorExchange
