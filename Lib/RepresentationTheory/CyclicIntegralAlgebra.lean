/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.GroupTheory.Coprod.Basic

/-!
# Integral linear algebra of a cyclic action

The integral splitting of a lattice along a primitive character: for a character `γ : M → ℤ` and
a vector `v` with `γ v = σ = ±1`, `M = ℤ v ⊕ ker γ`, by `x = σ γ(x) v + (x - σ γ(x) v)` uniquely
(`primitiveCharacterEquiv`).
-/

@[expose] public section

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix

namespace CyclicIntegralAlgebra

/-- `σ² = 1` for `σ = ±1`. -/
theorem sign_mul_self {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- The splitting `M ≃ ℤ × ker γ`, `x ↦ (σ γ(x), x - σ γ(x) v)`, for a character `γ` and a vector
`v` with `γ v = σ = ±1`. -/
def primitiveCharacterEquiv {M : Type u} [AddCommGroup M] [Module ℤ M]
    (γ : M →ₗ[ℤ] ℤ) (v : M) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hv : γ v = σ) : M ≃ₗ[ℤ] (ℤ × LinearMap.ker γ) where
  toFun x := (σ * γ x, ⟨x - (σ * γ x) • v, by
    rw [LinearMap.mem_ker, map_sub, map_zsmul, zsmul_eq_mul, Int.cast_id, hv]
    linear_combination (-(γ x)) * sign_mul_self hσ⟩)
  invFun p := p.1 • v + p.2
  map_add' x y := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show σ * γ (x + y) = σ * γ x + σ * γ y
      rw [map_add, mul_add]
    · show x + y - (σ * γ (x + y)) • v = x - (σ * γ x) • v + (y - (σ * γ y) • v)
      rw [map_add, mul_add, add_zsmul]
      abel
  map_smul' c x := by
    obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show σ * γ (c • x) = c • (σ * γ x)
      rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id]
      ring
    · show c • x - (σ * γ (c • x)) • v = c • (x - (σ * γ x) • v)
      rw [map_zsmul, zsmul_eq_mul, Int.cast_id, zsmul_sub, ← mul_zsmul]
      congr 2
      ring
  left_inv x := by
    show (σ * γ x) • v + (x - (σ * γ x) • v) = x
    abel
  right_inv p := by
    obtain ⟨n, k, hk⟩ := p
    have hk' : γ k = 0 := LinearMap.mem_ker.mp hk
    have hγ : γ (n • v + k) = n * σ := by
      rw [map_add, map_zsmul, hk', add_zero, zsmul_eq_mul, Int.cast_id, hv]
    have hσn : σ * (n * σ) = n := by linear_combination n * sign_mul_self hσ
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show σ * γ (n • v + k) = n
      rw [hγ, hσn]
    · show n • v + k - (σ * γ (n • v + k)) • v = k
      rw [hγ, hσn]
      abel

/-- The inverse of the splitting: `(n, k) ↦ n v + k`. -/
theorem primitiveCharacterEquiv_symm {M : Type u} [AddCommGroup M] [Module ℤ M]
    (γ : M →ₗ[ℤ] ℤ) (v : M) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hv : γ v = σ) (n : ℤ) (k : LinearMap.ker γ) :
    (primitiveCharacterEquiv γ v σ hσ hv).symm (n, k) = n • v + k :=
  rfl

/-- The first component of the splitting is `σ γ(x)`. -/
theorem primitiveCharacterEquiv_fst {M : Type u} [AddCommGroup M] [Module ℤ M]
    (γ : M →ₗ[ℤ] ℤ) (v : M) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hv : γ v = σ) (x : M) : (primitiveCharacterEquiv γ v σ hσ hv x).1 = σ * γ x :=
  rfl

/-- The second component of the splitting is `x - σ γ(x) v`. -/
theorem primitiveCharacterEquiv_snd {M : Type u} [AddCommGroup M] [Module ℤ M]
    (γ : M →ₗ[ℤ] ℤ) (v : M) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hv : γ v = σ) (x : M) :
    ((primitiveCharacterEquiv γ v σ hσ hv x).2 : M) = x - (σ * γ x) • v :=
  rfl

end CyclicIntegralAlgebra

end

end
