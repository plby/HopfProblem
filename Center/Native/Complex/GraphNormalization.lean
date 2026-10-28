/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.GraphNormalization
import Center.Native.Lattice

/-!
# Native tensor coordinates and the weighted forms

Coordinates of the complex and real scalar extensions of the fibre lattices `Λ` and `V` in the
native order `(γ, u, w, δ)`, scalar extension from `ℝ` to `ℂ`, the evaluation pairing as the
dot product of coordinates, and the two weighted forms with their inverse relation.
-/

noncomputable section
set_option autoImplicit false
namespace Center.Native.Complex.GraphNormalization
open HolomorphicGraph

section N47
open scoped TensorProduct

/-- Coordinates of `ℂ ⊗ Λ`. -/
def nativeHomologyCoordinates : ℂ ⊗[ℤ] Center.Native.Λ ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  TensorProduct.piScalarRight ℤ ℂ ℂ (Fin 4)

/-- Coordinates of `ℂ ⊗ V`. -/
def nativeCohomologyCoordinates : ℂ ⊗[ℤ] Center.Native.V ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  TensorProduct.piScalarRight ℤ ℂ ℂ (Fin 4)

theorem nativeHomologyCoordinates_tmul (c : ℂ) (v : Center.Native.Λ) :
    nativeHomologyCoordinates (c ⊗ₜ[ℤ] v) = fun j => c*(v j : ℂ) := by
  funext j
  simp [nativeHomologyCoordinates, zsmul_eq_mul, mul_comm]

theorem nativeCohomologyCoordinates_tmul (c : ℂ) (v : Center.Native.V) :
    nativeCohomologyCoordinates (c ⊗ₜ[ℤ] v) = fun j => c*(v j : ℂ) := by
  funext j
  simp [nativeCohomologyCoordinates, zsmul_eq_mul, mul_comm]

/-- The homology form `Q(γ, δ) = 6`, `Q(u, w) = 1`. -/
def nativeHomologyForm : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,0,6;0,0,1,0;0,-1,0,0;-6,0,0,0]

/-- The cohomology form `Q(γ, δ) = 1`, `Q(u, w) = 6`. -/
def nativeCohomologyForm : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,0,1;0,0,6,0;0,-6,0,0;-1,0,0,0]

private theorem cohomology_inv :
    nativeCohomologyForm⁻¹ = (-(1/6 : ℝ)) • nativeHomologyForm := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeHomologyForm, nativeCohomologyForm, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem homology_inv :
    nativeHomologyForm⁻¹ = (-(1/6 : ℝ)) • nativeCohomologyForm := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeHomologyForm, nativeCohomologyForm, Matrix.mul_apply, Fin.sum_univ_succ]

theorem native_form_dictionary :
    nativeHomologyForm = -6 • nativeCohomologyForm⁻¹ ∧
    nativeCohomologyForm 0 3 = 1 ∧
    nativeHomologyForm = Matrix.reindex finSumFinEquiv finSumFinEquiv (weightedForm 6) ∧
    nativeCohomologyForm = -6 • nativeHomologyForm⁻¹ := by
  refine ⟨?_, by simp [nativeCohomologyForm], ?_, ?_⟩
  · rw [cohomology_inv]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  · have h0 : (finSumFinEquiv (m := 2) (n := 2)).symm (0 : Fin 4) = Sum.inl (0 : Fin 2) := by decide
    have h1 : (finSumFinEquiv (m := 2) (n := 2)).symm (1 : Fin 4) = Sum.inl (1 : Fin 2) := by decide
    have h2 : (finSumFinEquiv (m := 2) (n := 2)).symm (2 : Fin 4) = Sum.inr (0 : Fin 2) := by decide
    have h3 : (finSumFinEquiv (m := 2) (n := 2)).symm (3 : Fin 4) = Sum.inr (1 : Fin 2) := by decide
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl |
      simp [nativeHomologyForm, weightedForm, weightedCross, h0, h1, h2, h3]
  · rw [homology_inv]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast
    ring

/-- Coordinates of `ℝ ⊗ Λ`. -/
def nativeRealCoordinates : ℝ ⊗[ℤ] Center.Native.Λ ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  TensorProduct.piScalarRight ℤ ℝ ℝ (Fin 4)

theorem nativeRealCoordinates_tmul (r : ℝ) (v : Center.Native.Λ) :
    nativeRealCoordinates (r ⊗ₜ[ℤ] v) = fun j => r*(v j : ℝ) := by
  funext j
  simp [nativeRealCoordinates, zsmul_eq_mul, mul_comm]

/-- Complexification of the real scalar extension. -/
def nativeComplexification : ℂ ⊗[ℝ] (ℝ ⊗[ℤ] Center.Native.Λ) ≃ₗ[ℂ]
    ℂ ⊗[ℤ] Center.Native.Λ :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℝ ℂ ℂ Center.Native.Λ

theorem nativeComplexification_tmul (c : ℂ) (r : ℝ) (v : Center.Native.Λ) :
    nativeComplexification (c ⊗ₜ[ℝ] (r ⊗ₜ[ℤ] v)) = (c*r) ⊗ₜ[ℤ] v := by
  rw [nativeComplexification, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    Complex.real_smul, mul_comm]

/-- The evaluation pairing `ℂ ⊗ V ≅ (ℂ ⊗ Λ)^*`. -/
def nativeEvaluation : ℂ ⊗[ℤ] Center.Native.V ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℤ] Center.Native.Λ) :=
  nativeCohomologyCoordinates ≪≫ₗ dotProductEquiv ℂ (Fin 4) ≪≫ₗ
    nativeHomologyCoordinates.dualMap

theorem nativeEvaluation_coordinates (v : ℂ ⊗[ℤ] Center.Native.V) (x : ℂ ⊗[ℤ] Center.Native.Λ) :
    nativeEvaluation v x = dotProduct (nativeCohomologyCoordinates v) (nativeHomologyCoordinates x) := by
  rfl

end N47

end Center.Native.Complex.GraphNormalization
