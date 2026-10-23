/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.ProjectorExchange.Triangle
public import Lib.Algebra.ProjectorExchange.Conjugacy
public import Lib.Algebra.ProjectorExchange.GroupImage
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Complex.Basic

/-!
# Obstructions for projector–exchange pairs

Rank restrictions for the nilpotent `P F` of a pair, and the square obstruction: the nilpotent
of a pair is `F` squared up to the pair relations, so it cannot be realised where `2` acts
injectively by an operator with a different square; the local orders alone do not force the
pair relations.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- The range and the kernel of `P F` are the range of `P`; `P F` inverts `F` on the range of `P`
and `F` inverts `P F` on its image. -/
theorem nilpotent_range_ker {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    LinearMap.range (coreNilpotent s) = LinearMap.range s.P ∧
    LinearMap.ker (coreNilpotent s) = LinearMap.range s.P ∧
    (∀ w : LinearMap.range s.P, coreNilpotent s (s.F w) = (w : E)) ∧
    (∀ z ∈ (LinearMap.range s.P).map s.F, s.F (coreNilpotent s z) = z) := by
  obtain ⟨hr, hk⟩ := coreNilpotent_range_ker s
  have h3 : ∀ w : LinearMap.range s.P, coreNilpotent s (s.F w) = (w : E) := fun w => by
    change s.P (s.F (s.F w)) = w
    rw [F_F_apply, P_apply_of_mem s w.2]
  refine ⟨hr, hk, h3, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [h3 ⟨y, hy⟩]

/-- The nilpotent `P F` restricts to an isomorphism from `F (range P)` onto the range of `P`, with
inverse `F`. -/
def nilpotentRestrictionEquiv {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    ((LinearMap.range s.P).map s.F) ≃ₗ[R] LinearMap.range s.P where
  toFun z := ⟨coreNilpotent s z, s.F z, rfl⟩
  invFun w := ⟨s.F w, Submodule.mem_map_of_mem w.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv z := Subtype.ext ((nilpotent_range_ker s).2.2.2 z z.2)
  right_inv w := Subtype.ext ((nilpotent_range_ker s).2.2.1 w)

/-- The restricted nilpotent and its inverse. -/
theorem nilpotentRestrictionEquiv_apply {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E))
    (z : (LinearMap.range s.P).map s.F) (w : LinearMap.range s.P) :
    (nilpotentRestrictionEquiv s z : E) = coreNilpotent s z ∧
    ((nilpotentRestrictionEquiv s).symm w : E) = s.F w := ⟨rfl, rfl⟩

/-- On a lattice the rank is even, the nilpotent has primitive range of the rank of `P`, and the
rank of `P` is half the rank of the lattice. -/
theorem rank_obstruction {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (s : Pair (Module.End ℤ E)) :
    Even (Module.finrank ℤ E) ∧
    Module.finrank ℤ (LinearMap.range (coreNilpotent s)) = Module.finrank ℤ (LinearMap.range s.P) ∧
    Primitive (LinearMap.range (coreNilpotent s)) ∧
    (Module.finrank ℤ (LinearMap.range s.P) = 1 → Module.finrank ℤ E = 2) ∧
    (∀ r : ℕ, Module.finrank ℤ E = 2 * r → Module.finrank ℤ (LinearMap.range s.P) = r) := by
  obtain ⟨-, -, -, -, hprim, -, hrk⟩ := integral_summands s
  have hr := (nilpotent_range_ker s).1
  refine ⟨⟨_, hrk.trans (two_mul _)⟩, by rw [hr], by rw [hr]; exact hprim,
    fun h1 => by rw [hrk, h1], fun r hr' => by omega⟩

/-- Conjugate submodules under a linear automorphism have the same rank. -/
theorem finrank_map_equiv {E : Type v} [AddCommGroup E] [Module ℤ E] (h : E ≃ₗ[ℤ] E)
    (p : Submodule ℤ E) :
    Module.finrank ℤ (p.map h.toLinearMap) = Module.finrank ℤ p := by
  let e : p ≃+ p.map h.toLinearMap :=
    { toFun := fun x => ⟨h x, Submodule.mem_map_of_mem x.2⟩
      invFun := fun y => ⟨h.symm y, by
        obtain ⟨x, hx, hxy⟩ := y.2
        rw [← hxy]; simpa using hx⟩
      left_inv := fun x => Subtype.ext (h.symm_apply_apply (x : E))
      right_inv := fun y => Subtype.ext (h.apply_symm_apply (y : E))
      map_add' := fun x y => Subtype.ext (map_add h (x : E) y) }
  exact e.toIntLinearEquiv.finrank_eq.symm

/-- An endomorphism with range of rank two is not conjugate, up to sign, to the nilpotent of a
pair whose idempotent has rank one. -/
theorem rank_two_nilpotent_not_rank_one {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (A : Module.End ℤ E)
    (hA : Module.finrank ℤ (LinearMap.range A) = 2)
    (s : Pair (Module.End ℤ E)) (hs : Module.finrank ℤ (LinearMap.range s.P) = 1)
    (h : E ≃ₗ[ℤ] E) :
    A ≠ h.toLinearMap * coreNilpotent s * h.symm.toLinearMap ∧
    A ≠ -(h.toLinearMap * coreNilpotent s * h.symm.toLinearMap) := by
  have hrange : LinearMap.range (h.toLinearMap * coreNilpotent s * h.symm.toLinearMap) =
      (LinearMap.range s.P).map h.toLinearMap := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearEquiv.range h.symm), LinearMap.range_comp, (nilpotent_range_ker s).1]
  have hrk : Module.finrank ℤ
      (LinearMap.range (h.toLinearMap * coreNilpotent s * h.symm.toLinearMap)) = 1 := by
    rw [hrange, finrank_map_equiv, hs]
  constructor
  · rintro rfl; omega
  · rintro rfl; rw [LinearMap.range_neg] at hA; omega

end ProjectorExchange
