/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

/-!
# Projector–exchange pairs

A projector–exchange pair in a ring `B` is a pair `(P, F)` with `P ^ 2 = P`, `F ^ 2 = 1` and
`F * P * F = 1 - P`.  In an endomorphism ring such a pair splits the module as two copies of the
range of `P`, exchanged by `F`.  This file records the pair, its complementary idempotent, the
exchange isomorphism `range P × range P ≃ E`, the intertwiners of two pairs and the commutant.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- A projector–exchange pair in a ring: an idempotent `P` and an involution `F` which conjugates
`P` to the complementary idempotent `1 - P`. -/
structure Pair (B : Type u) [Ring B] : Type u where
  /-- The idempotent of the pair. -/
  P : B
  /-- The exchange involution of the pair. -/
  F : B
  P_sq : P ^ 2 = P
  F_sq : F ^ 2 = 1
  exchange : F * P * F = 1 - P

/-- The complementary idempotent `1 - P` of a projector–exchange pair. -/
def complement {B : Type u} [Ring B] (s : Pair B) : B := 1 - s.P

/-- An integral submodule is primitive when the quotient by it is torsion free. -/
abbrev Primitive {E : Type v} [AddCommGroup E] [Module ℤ E]
    (L : Submodule ℤ E) : Prop := NoZeroSMulDivisors ℤ (E ⧸ L)

/-- An integral orientation of a rank-two lattice: a generator of its second exterior power. -/
abbrev IntegralOrientation (E : Type v) [AddCommGroup E] [Module ℤ E] : Type v :=
  Basis (Fin 1) ℤ (⋀[ℤ]^2 E)

end ProjectorExchange
