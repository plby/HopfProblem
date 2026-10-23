/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.ProjectorExchange.Triangle
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Recovering a projector–exchange pair from a triangle

A triangle in a ring is an element `G` of order dividing three and an element `J` of square `-1`
whose product `G J` is unipotent of square-zero defect.  On a lattice, a framed triangle — one for
which the range of `G J - 1` is a primitive line complementary to its image under `J` — comes
from a unique projector–exchange pair.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- A triangle in a ring: `G` with `G ^ 3 = 1`, `J` with `J ^ 2 = -1`, and `(G J - 1) ^ 2 = 0`. -/
structure Triangle (B : Type u) [Ring B] : Type u where
  /-- The element of order dividing three. -/
  G : B
  /-- The element of square `-1`. -/
  J : B
  G_cube : G ^ 3 = 1
  J_sq : J ^ 2 = -1
  nilpotent_sq : (G * J - 1) ^ 2 = 0

/-- The square-zero element `G J - 1` of a triangle. -/
def triangleNilpotent {B : Type u} [Ring B] (t : Triangle B) : B := t.G * t.J - 1

/-- A triangle of lattice endomorphisms is framed when the range of `G J - 1` is a primitive line
complementary to its image under `J`. -/
def Framed {E : Type v} [AddCommGroup E] [Module ℤ E]
    (t : Triangle (Module.End ℤ E)) : Prop :=
  Module.finrank ℤ (LinearMap.range (triangleNilpotent t)) = 1 ∧
  Primitive (LinearMap.range (triangleNilpotent t)) ∧
  IsCompl (LinearMap.range (triangleNilpotent t)) ((LinearMap.range (triangleNilpotent t)).map t.J)

/-- The element `G` of a triangle as a unit, with inverse `G ^ 2`. -/
def triangleGUnit {B : Type u} [Ring B] (t : Triangle B) : Bˣ where
  val := t.G
  inv := t.G ^ 2
  val_inv := by rw [← pow_succ', t.G_cube]
  inv_val := by rw [← pow_succ, t.G_cube]

/-- The element `J` of a triangle as a unit, with inverse `-J`. -/
def triangleJUnit {B : Type u} [Ring B] (t : Triangle B) : Bˣ where
  val := t.J
  inv := -t.J
  val_inv := by rw [mul_neg, ← pow_two, t.J_sq, neg_neg]
  inv_val := by rw [neg_mul, ← pow_two, t.J_sq, neg_neg]

end ProjectorExchange
