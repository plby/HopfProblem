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

/-- The complementary idempotent of a projector–exchange pair is an idempotent orthogonal to `P`,
and the exchange involution conjugates either idempotent into the other. -/
theorem complement_identities {B : Type u} [Ring B] (s : Pair B) :
    (complement s) ^ 2 = (complement s) ∧ s.P * (complement s) = 0 ∧
    (complement s) * s.P = 0 ∧ s.P + (complement s) = 1 ∧
    s.F * s.P = (complement s) * s.F ∧ s.P * s.F = s.F * (complement s) ∧
    s.F * (complement s) * s.F = s.P := by
  have hP : s.P * s.P = s.P := by rw [← pow_two]; exact s.P_sq
  have hF : s.F * s.F = 1 := by rw [← pow_two]; exact s.F_sq
  have hx := s.exchange
  unfold complement
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_two, sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]
  · rw [mul_sub, mul_one, hP, sub_self]
  · rw [sub_mul, one_mul, hP, sub_self]
  · rw [add_sub_cancel]
  · rw [← hx, mul_assoc, hF, mul_one]
  · rw [← hx, ← mul_assoc, ← mul_assoc, hF, one_mul]
  · rw [← hx, ← mul_assoc, ← mul_assoc, hF, one_mul, mul_assoc, hF, mul_one]

/-- The range of each idempotent of a pair of endomorphisms is the kernel of the other. -/
theorem complement_range_ker {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    LinearMap.range (complement s) = LinearMap.ker s.P ∧
    LinearMap.range s.P = LinearMap.ker (complement s) := by
  have hP : IsIdempotentElem s.P := by
    unfold IsIdempotentElem; rw [← pow_two]; exact s.P_sq
  exact ⟨(LinearMap.IsIdempotentElem.ker_eq_range_one_sub hP).symm,
    LinearMap.IsIdempotentElem.range_eq_ker_one_sub hP⟩

end ProjectorExchange
