/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.ProjectorExchange.Integral
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The triangle operators of a projector–exchange pair

A projector–exchange pair `(P, F)` gives the nilpotent `N = P F`, an element `F (2 P - 1)` of
square `-1`, an element `-P + P F - F P` of order three, and the unipotent `1 - N`.  In exchange
coordinates they act by explicit two-by-two integer matrices.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- The nilpotent `P F` of a projector–exchange pair. -/
def coreNilpotent {B : Type u} [Ring B] (s : Pair B) : B := s.P * s.F

/-- The element `F (2 P - 1)` of a projector–exchange pair. -/
def triangleFour {B : Type u} [Ring B] (s : Pair B) : B := s.F * (2 * s.P - 1)

/-- The element `-P + P F - F P` of a projector–exchange pair. -/
def triangleThree {B : Type u} [Ring B] (s : Pair B) : B := -s.P + s.P * s.F - s.F * s.P

/-- The unipotent `1 - P F` of a projector–exchange pair. -/
def peripheralEnd {B : Type u} [Ring B] (s : Pair B) : B := 1 - coreNilpotent s

/-- The nilpotent `P F` is also `P F (1 - P)`. -/
theorem coreNilpotent_eq {B : Type u} [Ring B] (s : Pair B) :
    s.P * s.F * (complement s) = coreNilpotent s := by
  rw [complement, mul_sub, mul_one, mul_assoc, Pair.P_mul_F_mul_P, sub_zero, coreNilpotent]

/-- The exchange involution of a pair is an involution on vectors. -/
theorem F_F_apply {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]
    (s : Pair (Module.End R E)) (x : E) : s.F (s.F x) = x := by
  rw [← Module.End.mul_apply, ← pow_two, s.F_sq, Module.End.one_apply]

/-- In exchange coordinates the nilpotent acts as `(a, b) ↦ (b, 0)`, the element of square `-1` as
`(a, b) ↦ (-b, a)`, and the element of order three as `(a, b) ↦ (-a + b, -a)`. -/
theorem triangle_coordinates {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E))
    (a b : LinearMap.range s.P) :
    coreNilpotent s (exchangeEquiv s (a,b)) = exchangeEquiv s (b,0) ∧
    triangleFour s (exchangeEquiv s (a,b)) = exchangeEquiv s (-b,a) ∧
    triangleThree s (exchangeEquiv s (a,b)) = exchangeEquiv s (-a+b,-a) := by
  have hPa : s.P (a : E) = a := P_apply_of_mem s a.2
  have hPb : s.P (b : E) = b := P_apply_of_mem s b.2
  have hPFa : s.P (s.F a) = 0 := P_F_apply_of_mem s a.2
  have hPFb : s.P (s.F b) = 0 := P_F_apply_of_mem s b.2
  simp only [exchangeEquiv_apply, coreNilpotent, triangleFour, triangleThree, Module.End.mul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, Module.End.one_apply, two_mul,
    map_add, map_neg, map_sub, map_zero, hPa, hPb, hPFa, hPFb, F_F_apply, Submodule.coe_add,
    Submodule.coe_neg, Submodule.coe_zero, add_zero, zero_add]
  refine ⟨trivial, ?_, ?_⟩ <;> abel
