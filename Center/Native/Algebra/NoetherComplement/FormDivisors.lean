/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.Forms

/-!
# Elementary divisors of the native forms

The forms `Q_Λ` and `Q₀` satisfy `Q_Λ Q₀ = -6`; both have determinant `36`, so neither is
unimodular, and both have elementary divisors `(1, 1, 6, 6)`, realized by explicit signed
permutation matrices (`form_arithmetic`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- An integer matrix with an integer two-sided inverse, as a unit. -/
private def unitOf (A B : M4) (h₁ : A * B = 1) (h₂ : B * A = 1) :
    Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  ⟨A, B, h₁, h₂⟩

/-- The products, determinants and elementary divisors of the native forms. -/
theorem form_arithmetic : nativeQLambda * nativeQ0 = -(6 : ℤ) • (1 : M4) ∧
    nativeQ0.det = 36 ∧ nativeQLambda.det = 36 ∧
    ¬ IsUnit nativeQ0.det ∧ ¬ IsUnit nativeQLambda.det ∧
    (∀ Q ∈ ({nativeQ0,nativeQLambda} : Set M4),
      ∃ U V : Matrix.GeneralLinearGroup (Fin 4) ℤ,
        (U : M4) * Q * (V : M4) = Matrix.diagonal ![1,1,6,6]) := by
  have hprod : nativeQLambda * nativeQ0 = -(6 : ℤ) • (1 : M4) := by
    rw [nativeQ0_eq, nativeQLambda]
    decide
  have h0 : nativeQ0.det = 36 := by
    rw [nativeQ0, (exteriorForm_coordinates_four (Pi.basisFun ℤ (Fin 4)) q).2.2, native_pfaffian]
    norm_num
  have hL : nativeQLambda.det = 36 := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, h0, Matrix.det_smul, Matrix.det_one] at h
    norm_num at h
    omega
  have h36 : ¬ IsUnit (36 : ℤ) := by
    rw [Int.isUnit_iff]
    omega
  refine ⟨hprod, h0, hL, h0 ▸ h36, hL ▸ h36, ?_⟩
  rintro Q (rfl | rfl)
  · refine ⟨unitOf !![1,0,0,0; 0,0,0,1; 0,1,0,0; 0,0,1,0] !![1,0,0,0; 0,0,1,0; 0,0,0,1; 0,1,0,0]
      (by decide) (by decide),
      unitOf !![0,-1,0,0; 0,0,0,-1; 0,0,1,0; 1,0,0,0] !![0,0,0,1; -1,0,0,0; 0,0,1,0; 0,-1,0,0]
      (by decide) (by decide), ?_⟩
    change _ * _ * _ = _
    rw [nativeQ0_eq]
    decide
  · refine ⟨unitOf !![0,1,0,0; 0,0,1,0; 1,0,0,0; 0,0,0,1] !![0,0,1,0; 1,0,0,0; 0,1,0,0; 0,0,0,1]
      (by decide) (by decide),
      unitOf !![0,0,0,-1; 0,-1,0,0; 1,0,0,0; 0,0,1,0] !![0,0,1,0; 0,-1,0,0; 0,0,0,1; -1,0,0,0]
      (by decide) (by decide), ?_⟩
    change _ * _ * _ = _
    rw [nativeQLambda]
    decide

end
end Center.Native.Algebra.NoetherComplement
