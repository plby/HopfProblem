/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.DeriveFintype

/-!
# The lattice data of the center

The fibre of the center is the four-torus `T⁴ = Λ ⊗ ℝ / Λ` with

* `V = H¹(T⁴; ℤ)`, basis `(γ, u, w, δ)`, on which the cohomology monodromies `T₁`, `T₂`,
  `T₀ = (T₁ T₂)⁻¹` act;
* `Λ = H₁(T⁴; ℤ) ≅ V^*`, basis `(γ̃, ũ, w̃, δ̃)`, on which the homology monodromies
  `A_i = (T_i⁻¹)ᵗ` and `M₀ = (A₁ A₂)⁻¹` act.

This module holds the integer matrices, the primitive character `γ : Λ → ℤ`, the two fixed
twist vectors `ε = (1 + A₁ + A₁²) γ̃ / 3` and `ε' = (1 + A₂ + A₂² + A₂³) γ̃ / 4`, the affine
parts `v₁ = ε`, `v₂ = -ε'` of the two finite caps, the unimodular cusp exchange `B₀`, and the
identities among them.  Every statement is finite integer arithmetic and is proved by
computation (`decide`, `norm_num`, `simp`).

The same matrices appear in `W4W1/CenterMatrices.lean` of the `W4W1` development under the
names `T1`, `A1`, …; this module is the `Center`-tree copy on which the native center is built,
and `W4W1/CenterNativeBridge.lean` records that the two copies agree.
-/

namespace Center.Native

/-- The fibre cohomology lattice `V = H¹(T⁴; ℤ)` in the basis `(γ, u, w, δ)`. -/
abbrev V := Fin 4 → ℤ

/-- The fibre homology lattice `Λ = H₁(T⁴; ℤ)` in the basis `(γ̃, ũ, w̃, δ̃)`. -/
abbrev Λ := Fin 4 → ℤ

/-- Integer `4 × 4` matrices in the two bases above. -/
abbrev M4 := Matrix (Fin 4) (Fin 4) ℤ

/-! ## Cohomology monodromies (paper eq. (2.3), (2.4)) -/

/-- The order-three cohomology monodromy `T₁`. -/
def T₁ : M4 :=
  !![1,  0, -6,  2;
     0, -1,  1,  1;
     0, -1,  0,  1;
     0,  0,  0,  1]

/-- The order-four cohomology monodromy `T₂`. -/
def T₂ : M4 :=
  !![1, 6,  0, -3;
     0, 0, -1,  1;
     0, 1,  0,  0;
     0, 0,  0,  1]

/-- The cusp cohomology monodromy `T₀ = (T₁ T₂)⁻¹ = I + N`. -/
def T₀ : M4 :=
  !![1, 0,  0, 1;
     0, 1, -1, 0;
     0, 0,  1, 0;
     0, 0,  0, 1]

/-! ## Homology monodromies (paper eq. (2.5), (2.6)) -/

/-- The order-three homology monodromy `A₁ = (T₁⁻¹)ᵗ`. -/
def A₁ : M4 :=
  !![ 1,  0,  0, 0;
      6,  0,  1, 0;
     -6, -1, -1, 0;
     -2,  1,  0, 1]

/-- The order-four homology monodromy `A₂ = (T₂⁻¹)ᵗ`. -/
def A₂ : M4 :=
  !![ 1, 0,  0, 0;
      0, 0, -1, 0;
     -6, 1,  0, 0;
      3, 0,  1, 1]

/-- The cusp homology monodromy `M₀ = (A₁ A₂)⁻¹`. -/
def M₀ : M4 :=
  !![ 1, 0, 0, 0;
      0, 1, 0, 0;
      0, 1, 1, 0;
     -1, 0, 0, 1]

/-! ## Vectors and the character -/

/-- The homology generator `γ̃`. -/
def eγ : Λ := ![1, 0, 0, 0]

/-- The homology generator `ũ`. -/
def eu : Λ := ![0, 1, 0, 0]

/-- The homology generator `w̃`. -/
def ew : Λ := ![0, 0, 1, 0]

/-- The homology generator `δ̃`. -/
def eδ : Λ := ![0, 0, 0, 1]

/-- The order-three twist `ε = γ̃ + 2ũ - 4w̃` (paper eq. (2.9)). -/
def ε : Λ := ![1, 2, -4, 0]

/-- The order-four twist `ε' = γ̃ + 3ũ - 3w̃` (paper eq. (2.9)). -/
def ε' : Λ := ![1, 3, -3, 0]

/-- The affine part of the order-three cap, `v₁ = ε`. -/
def v₁ : Λ := ε

/-- The affine part of the order-four cap, `v₂ = -ε'`. -/
def v₂ : Λ := -ε'

/-- The orders of the two finite caps. -/
def m₁ : ℕ := 3

/-- The orders of the two finite caps. -/
def m₂ : ℕ := 4

/-- The primitive character `γ : Λ → ℤ`, `γ(a γ̃ + b ũ + c w̃ + d δ̃) = a` (paper eq. (2.7)). -/
def γ : Λ →ₗ[ℤ] ℤ := LinearMap.proj 0

/-- The unimodular cusp exchange `B₀ : Λ̄ → Λ_tor` in the bases `(γ̄, ū)`, `(w̃, δ̃)`
(paper eq. (2.10)). -/
def B₀ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-! ## Orders and inverses -/

theorem T₁_pow_three : T₁ ^ 3 = 1 := by decide

theorem T₂_pow_four : T₂ ^ 4 = 1 := by decide

theorem T₁_ne_one : T₁ ≠ 1 := by decide

theorem T₂_pow_two_ne_one : T₂ ^ 2 ≠ 1 := by decide

theorem T₀_mul_T₁_mul_T₂ : T₀ * (T₁ * T₂) = 1 := by decide

theorem T₁_mul_T₂_mul_T₀ : T₁ * T₂ * T₀ = 1 := by decide

theorem A₁_pow_three : A₁ ^ 3 = 1 := by decide

theorem A₂_pow_four : A₂ ^ 4 = 1 := by decide

theorem A₁_ne_one : A₁ ≠ 1 := by decide

theorem A₁_pow_two_ne_one : A₁ ^ 2 ≠ 1 := by decide

theorem A₂_ne_one : A₂ ≠ 1 := by decide

theorem A₂_pow_two_ne_one : A₂ ^ 2 ≠ 1 := by decide

theorem A₂_pow_three_ne_one : A₂ ^ 3 ≠ 1 := by decide

theorem M₀_mul_A₁_mul_A₂ : M₀ * (A₁ * A₂) = 1 := by decide

theorem A₁_mul_A₂_mul_M₀ : A₁ * A₂ * M₀ = 1 := by decide

/-- `A₁` is the contragredient of `T₁`: `A₁ᵗ T₁ = I`. -/
theorem A₁_transpose_mul_T₁ : A₁.transpose * T₁ = 1 := by decide

/-- `A₂` is the contragredient of `T₂`: `A₂ᵗ T₂ = I`. -/
theorem A₂_transpose_mul_T₂ : A₂.transpose * T₂ = 1 := by decide

/-- `M₀` is the contragredient of `T₀`: `M₀ᵗ T₀ = I`. -/
theorem M₀_transpose_mul_T₀ : M₀.transpose * T₀ = 1 := by decide

/-- `T₀ - I` squares to zero (`N² = 0`). -/
theorem T₀_sub_one_sq : (T₀ - 1) * (T₀ - 1) = 0 := by decide

/-- `M₀ - I` squares to zero. -/
theorem M₀_sub_one_sq : (M₀ - 1) * (M₀ - 1) = 0 := by decide

/-- The inverse of the cusp monodromy, `M₀⁻¹ = 2 - M₀ = A₁ A₂`. -/
def M₀inv : M4 :=
  !![ 1,  0, 0, 0;
      0,  1, 0, 0;
      0, -1, 1, 0;
      1,  0, 0, 1]

theorem M₀_mul_M₀inv : M₀ * M₀inv = 1 := by decide

theorem M₀inv_mul_M₀ : M₀inv * M₀ = 1 := by decide

theorem M₀inv_eq_A₁_mul_A₂ : M₀inv = A₁ * A₂ := by decide

/-- `B₀` is unimodular (`det B₀ = 1`). -/
theorem B₀_det : B₀.det = 1 := by decide

/-! ## The fixed twists and the cyclic averages (paper eq. (2.9)) -/

theorem A₁_mulVec_ε : A₁.mulVec ε = ε := by decide

theorem A₂_mulVec_ε' : A₂.mulVec ε' = ε' := by decide

theorem A₁_mulVec_v₁ : A₁.mulVec v₁ = v₁ := A₁_mulVec_ε

theorem A₂_mulVec_v₂ : A₂.mulVec v₂ = v₂ := by
  simp only [v₂, Matrix.mulVec_neg, A₂_mulVec_ε']

/-- `(I + A₁ + A₁²) γ̃ = 3 ε`. -/
theorem A₁_norm_eγ : (1 + A₁ + A₁ ^ 2).mulVec eγ = (3 : ℤ) • ε := by decide

/-- `(I + A₂ + A₂² + A₂³) γ̃ = 4 ε'`. -/
theorem A₂_norm_eγ : (1 + A₂ + A₂ ^ 2 + A₂ ^ 3).mulVec eγ = (4 : ℤ) • ε' := by decide

/-! ## Invariance of the character -/

theorem γ_A₁ (x : Λ) : γ (A₁.mulVec x) = γ x := by
  simp [γ, A₁, dotProduct, Fin.sum_univ_succ]

theorem γ_A₂ (x : Λ) : γ (A₂.mulVec x) = γ x := by
  simp [γ, A₂, dotProduct, Fin.sum_univ_succ]

theorem γ_M₀ (x : Λ) : γ (M₀.mulVec x) = γ x := by
  simp [γ, M₀, dotProduct, Fin.sum_univ_succ]

theorem γ_A₁_pow (k : ℕ) (x : Λ) : γ ((A₁ ^ k).mulVec x) = γ x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, γ_A₁, ih]

theorem γ_A₂_pow (k : ℕ) (x : Λ) : γ ((A₂ ^ k).mulVec x) = γ x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, γ_A₂, ih]

/-- The local charges `ℓ₁ = γ(v₁) = 1`, `ℓ₂ = γ(v₂) = -1` (paper eq. (2.16)). -/
@[simp] theorem γ_v₁ : γ v₁ = 1 := by decide

@[simp] theorem γ_v₂ : γ v₂ = -1 := by decide

@[simp] theorem γ_eγ : γ eγ = 1 := by decide

/-! ## The cusp exchange as `M₀ - I` -/

/-- `M₀ - I` kills `w̃` and `δ̃` and sends `γ̃ ↦ -δ̃`, `ũ ↦ w̃`: it factors as
`Λ ↠ Λ̄ → Λ_tor ↪ Λ` through `B₀`. -/
theorem M₀_sub_one_mulVec (x : Λ) :
    (M₀ - 1).mulVec x = ![0, 0, x 1, -(x 0)] := by
  ext i
  fin_cases i <;>
    simp [M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

end Center.Native
