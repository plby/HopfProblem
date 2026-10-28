/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.ProjectorExchangeCore
import Center.Native.Algebra.NoetherComplement.CoreFlag

/-!
# The intermediate dual matrices

By duality the action on `U_Λ` is the inverse transpose of the action on `U_V`, so in the basis
`(ū, w̄)` the generators act on `U_Λ` by `!![0,1;-1,-1]`, `!![0,-1;1,0]` and `!![1,0;1,1]`
(`intermediate_dual_matrices`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native Module
open scoped BigOperators

open _root_.Center.Native.ProjectorExchangeCore

/-- The matrix of the `U_Λ` action is the transpose of a right inverse of the `U_V` matrix. -/
private theorem lambda_matrix (g : Γ) (X : Matrix (Fin 2) (Fin 2) ℤ)
    (hX : LinearMap.toMatrix basisV basisV (actionV g : Module.End ℤ U_V) * X = 1) :
    LinearMap.toMatrix basisLambda basisLambda (actionLambda g : Module.End ℤ U_Lambda) =
      X.transpose := by
  have hdual := native_dual_transport g⁻¹
  rw [inv_inv] at hdual
  have hNM : LinearMap.toMatrix basisV basisV (actionV g⁻¹ : Module.End ℤ U_V) *
      LinearMap.toMatrix basisV basisV (actionV g : Module.End ℤ U_V) = 1 := by
    rw [← LinearMap.toMatrix_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, LinearMap.toMatrix_one]
  have hN : LinearMap.toMatrix basisV basisV (actionV g⁻¹ : Module.End ℤ U_V) = X := by
    rw [← Matrix.mul_one (LinearMap.toMatrix basisV basisV (actionV g⁻¹ : Module.End ℤ U_V)),
      ← hX, ← Matrix.mul_assoc, hNM, Matrix.one_mul]
  rw [← hN, hdual, Matrix.transpose_transpose]

/-- The generators acting on `U_Λ`. -/
theorem intermediate_dual_matrices :
    LinearMap.toMatrix basisLambda basisLambda (actionLambda a₁ : Module.End ℤ U_Lambda) = !![0,1;-1,-1] ∧
    LinearMap.toMatrix basisLambda basisLambda (actionLambda a₂ : Module.End ℤ U_Lambda) = !![0,-1;1,0] ∧
    LinearMap.toMatrix basisLambda basisLambda (actionLambda a₀ : Module.End ℤ U_Lambda) = !![1,0;1,1] := by
  obtain ⟨h3, h4, hInf⟩ := native_matrices
  refine ⟨?_, ?_, ?_⟩
  · rw [lambda_matrix a₁ !![0,-1;1,-1] (by rw [← g3, h3]; decide)]; decide
  · rw [lambda_matrix a₂ !![0,1;-1,0] (by rw [← g4, h4]; decide)]; decide
  · rw [lambda_matrix a₀ !![1,1;0,1] (by rw [← gInf, hInf]; decide)]; decide

end
end Center.Native.Algebra.NoetherComplement
