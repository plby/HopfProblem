/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Lattice

/-!
# The lattice datum of a center, in any rank

The center is determined by a representation of `Γ = ℤ/3 * ℤ/4` on a lattice `Λ = ℤⁿ` together
with the affine parts of the two finite caps: `LatticeData n` records

* the monodromies `A₁`, `A₂` with `A₁³ = A₂⁴ = I`,
* the affine parts `v₁`, `v₂` with `A_i v_i = v_i` (so that `g_i^{m_i}` is the translation
  by `v_i`),
* an invariant character `charge : Λ → ℤ` with `charge v₁ = 1`, `charge v₂ = -1` — the local
  charges `(ℓ₁, ℓ₂) = (1, -1)` of the paper's (2.16), and the datum that makes the finite caps
  free (Lemma 2.4).

The paper's center is the rank-four instance `paperData` (`Center/Native/Lattice.lean`); the
three-dimensional shadow (`Center/Native/RankOne.lean`) is the rank-one instance `rankOneData`
with trivial monodromy.  `Torus.lean` and `OpenCenter.lean` are written for an arbitrary
`LatticeData n`.
-/

namespace Center.Native

/-- The lattice datum of a center of rank `n`. -/
structure LatticeData (n : ℕ) where
  /-- The order-three monodromy on `Λ`. -/
  A₁ : Matrix (Fin n) (Fin n) ℤ
  /-- The order-four monodromy on `Λ`. -/
  A₂ : Matrix (Fin n) (Fin n) ℤ
  A₁_pow_three : A₁ ^ 3 = 1
  A₂_pow_four : A₂ ^ 4 = 1
  /-- The affine part of the order-three cap. -/
  v₁ : Fin n → ℤ
  /-- The affine part of the order-four cap. -/
  v₂ : Fin n → ℤ
  A₁_mulVec_v₁ : A₁.mulVec v₁ = v₁
  A₂_mulVec_v₂ : A₂.mulVec v₂ = v₂
  /-- The invariant character `γ`. -/
  charge : (Fin n → ℤ) →ₗ[ℤ] ℤ
  charge_A₁ : ∀ x, charge (A₁.mulVec x) = charge x
  charge_A₂ : ∀ x, charge (A₂.mulVec x) = charge x
  charge_v₁ : charge v₁ = 1
  charge_v₂ : charge v₂ = -1

namespace LatticeData

variable {n : ℕ} (D : LatticeData n)

theorem charge_A₁_pow (k : ℕ) (x : Fin n → ℤ) : D.charge ((D.A₁ ^ k).mulVec x) = D.charge x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, D.charge_A₁, ih]

theorem charge_A₂_pow (k : ℕ) (x : Fin n → ℤ) : D.charge ((D.A₂ ^ k).mulVec x) = D.charge x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, D.charge_A₂, ih]

theorem A₁_mul_A₁_sq : D.A₁ * D.A₁ ^ 2 = 1 := by rw [← pow_succ', D.A₁_pow_three]
theorem A₁_sq_mul_A₁ : D.A₁ ^ 2 * D.A₁ = 1 := by rw [← pow_succ, D.A₁_pow_three]
theorem A₂_mul_A₂_cube : D.A₂ * D.A₂ ^ 3 = 1 := by rw [← pow_succ', D.A₂_pow_four]
theorem A₂_cube_mul_A₂ : D.A₂ ^ 3 * D.A₂ = 1 := by rw [← pow_succ, D.A₂_pow_four]

end LatticeData

/-- The paper's center: the rank-four datum of `Center/Native/Lattice.lean`. -/
def paperData : LatticeData 4 where
  A₁ := A₁
  A₂ := A₂
  A₁_pow_three := A₁_pow_three
  A₂_pow_four := A₂_pow_four
  v₁ := v₁
  v₂ := v₂
  A₁_mulVec_v₁ := A₁_mulVec_v₁
  A₂_mulVec_v₂ := A₂_mulVec_v₂
  charge := γ
  charge_A₁ := γ_A₁
  charge_A₂ := γ_A₂
  charge_v₁ := γ_v₁
  charge_v₂ := γ_v₂

@[simp] theorem paperData_A₁ : paperData.A₁ = A₁ := rfl
@[simp] theorem paperData_A₂ : paperData.A₂ = A₂ := rfl
@[simp] theorem paperData_v₁ : paperData.v₁ = v₁ := rfl
@[simp] theorem paperData_v₂ : paperData.v₂ = v₂ := rfl
@[simp] theorem paperData_charge : paperData.charge = γ := rfl

/-- The three-dimensional shadow: rank one, trivial monodromy, charges `(1, -1)`. -/
def rankOneData : LatticeData 1 where
  A₁ := 1
  A₂ := 1
  A₁_pow_three := one_pow 3
  A₂_pow_four := one_pow 4
  v₁ := ![1]
  v₂ := ![-1]
  A₁_mulVec_v₁ := Matrix.one_mulVec _
  A₂_mulVec_v₂ := Matrix.one_mulVec _
  charge := LinearMap.proj 0
  charge_A₁ := fun x => by simp
  charge_A₂ := fun x => by simp
  charge_v₁ := by simp
  charge_v₂ := by simp

end Center.Native
