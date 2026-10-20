/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.FinitePointLattices

/-!
# The parity lattice of the order-three cone point

The sublattice `{x ∈ ℤ³ | x₀ + x₁ + x₂ even}` and its coordinates `(x₀, x₁, x₂) ↦ (x₀, x₁, x₀ + x₁ + 2 x₂)`.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Center.Native.FinitePoint.Lattice
open scoped BigOperators

namespace Center.Native.FinitePoint.Polyhedron

/-- The lattice of integer vectors with even coordinate sum. -/
def parityLattice : Submodule ℤ (Fin 3 → ℤ) where
  carrier := {x | (2 : ℤ) ∣ x 0 + x 1 + x 2}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    have h : (x + y) 0 + (x + y) 1 + (x + y) 2 = (x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) := by
      simp only [Pi.add_apply]; ring
    show (2 : ℤ) ∣ _
    rw [h]
    exact dvd_add hx hy
  smul_mem' := by
    intro c x hx
    have h : (c • x) 0 + (c • x) 1 + (c • x) 2 = c * (x 0 + x 1 + x 2) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    show (2 : ℤ) ∣ _
    rw [h]
    exact Dvd.dvd.mul_left hx c

theorem mem_parityLattice_iff (x : Fin 3 → ℤ) : x ∈ parityLattice ↔ (2 : ℤ) ∣ x 0 + x 1 + x 2 :=
  Iff.rfl

/-- The coordinates `(x₀, x₁, x₂) ↦ (x₀, x₁, x₀ + x₁ + 2 x₂)` of the parity lattice. -/
def latticeEquiv : (Fin 3 → ℤ) ≃ₗ[ℤ] parityLattice where
  toFun x := ⟨![x 0, x 1, x 0 + x 1 + 2 * x 2], by
    rw [mem_parityLattice_iff]
    exact ⟨x 0 + x 1 + x 2, by simp; ring⟩⟩
  invFun y := ![y.val 0, y.val 1, (y.val 2 - y.val 0 - y.val 1) / 2]
  map_add' x y := by
    apply Subtype.ext
    ext j; fin_cases j <;> simp <;> ring
  map_smul' c x := by
    apply Subtype.ext
    ext j; fin_cases j <;> simp <;> ring
  left_inv x := by
    ext j
    fin_cases j <;> simp
    omega
  right_inv y := by
    apply Subtype.ext
    obtain ⟨k, hk⟩ := (mem_parityLattice_iff y.val).mp y.property
    ext j
    fin_cases j <;> simp
    omega

theorem latticeEquiv_apply (x : Fin 3 → ℤ) : (latticeEquiv x).val = ![x 0,x 1,x 0+x 1+2*x 2] :=
  rfl

theorem latticeEquiv_symm (x : parityLattice) : latticeEquiv.symm x = ![x.val 0,x.val 1,(x.val 2-x.val 0-x.val 1)/2] :=
  rfl

end Center.Native.FinitePoint.Polyhedron

end
