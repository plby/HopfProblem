/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MappingTorusTranslations
import Center.Native.Algebra.NoetherComplement.Deck
import Center.Native.Algebra.SquareZeroQuotient

/-!
# The cusp polynomial

The cusp shift is `c₀ = (1/12)(-1, 1, -1, 4)` and `(M₀ - I) c₀ = (1/12)(0, 0, 1, 1)`
(`cusp_shift_values`). Since `(M₀ - I)² = 0`, the quadratic polynomial
`P(s) = s c₀ + (s(s-1)/2)(M₀ - I) c₀` satisfies `P(s + 1) = M₀ P(s) + c₀`
(`cusp_polynomial_covariance`); the toric collar isotopy is `-P` (`negative_native_isotopy`).
No constant vector untwists the cusp map: the first coordinate of `c₀` is `-1/12`, whereas
`(I - M₀) x` has first coordinate `0` (`no_constant_untwisting`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open scoped BigOperators ContDiff Manifold

/-- The cusp polynomial `P(s) = s c₀ + (s(s-1)/2)(M₀ - I) c₀`. -/
def cuspPolynomial (s : ℝ) : E 4 :=
    s • paperData.cuspShift + (s * (s - 1) / 2) • ((M₀ℝ - 1).mulVec paperData.cuspShift)

private theorem sub_one_mulVec (x : E 4) : (M₀ℝ - 1).mulVec x = ToricCap.nilpotent x := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ToricCap.M₀ℝ_mulVec_eq, add_sub_cancel_left]

/-- The cusp shift and its image under `M₀ - I`. -/
theorem cusp_shift_values :
    paperData.cuspShift = (1 / 12 : ℝ) • ![-1,1,-1,4] ∧
    (M₀ℝ - 1).mulVec paperData.cuspShift = (1 / 12 : ℝ) • ![0,0,1,1] := by
  have hs₁ : paperData.shift₁ = ![1/3,2/3,-4/3,0] := by
    ext i
    fin_cases i <;> norm_num [LatticeData.shift₁, paperData, v₁, ε, realVec]
  have hs₂ : paperData.shift₂ = ![-1/4,-3/4,3/4,0] := by
    ext i
    fin_cases i <;> norm_num [LatticeData.shift₂, paperData, v₂, ε', realVec]
  have hc : paperData.cuspShift = -(realMat M₀).mulVec
      ((realMat A₁).mulVec paperData.shift₂ + paperData.shift₁) := by
    rw [LatticeData.cuspShift, LatticeData.productShift, paperData_linRepReal_a₀, paperData_A₁]
    rfl
  have hc' : paperData.cuspShift = (1 / 12 : ℝ) • ![-1,1,-1,4] := by
    rw [hc, hs₁, hs₂]
    ext i
    fin_cases i <;> norm_num [realMat, M₀, A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Matrix.cons_val_three]
  refine ⟨hc', ?_⟩
  rw [sub_one_mulVec, hc']
  ext i
  fin_cases i <;> norm_num [ToricCap.nilpotent]

/-- The cusp polynomial is covariant: `P(s + 1) = M₀ P(s) + c₀`. -/
theorem cusp_polynomial_covariance (s : ℝ) :
    cuspPolynomial (s+1) = M₀ℝ.mulVec (cuspPolynomial s) + paperData.cuspShift := by
  simp only [cuspPolynomial, sub_one_mulVec, ToricCap.M₀ℝ_mulVec_eq, ToricCap.nilpotent_add,
    ToricCap.nilpotent_smul, ToricCap.nilpotent_nilpotent, smul_zero, add_zero]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The toric collar isotopy is the negative of the cusp polynomial. -/
theorem negative_native_isotopy (s : ℝ) : ToricCap.isotopy s = -cuspPolynomial s := by
  rw [ToricCap.isotopy, cuspPolynomial, sub_one_mulVec, neg_add, sub_eq_add_neg]

/-- The cusp shift is not of the form `(I - M₀) x + l` with `l` integral. -/
theorem no_constant_untwisting :
    ¬ ∃ x : E 4, ∃ l : Λ, paperData.cuspShift = (1-M₀ℝ).mulVec x + realVec l := by
  rintro ⟨x, l, h⟩
  have h0 := congrFun h 0
  rw [cusp_shift_values.1, Matrix.sub_mulVec, Matrix.one_mulVec, ToricCap.M₀ℝ_mulVec_eq] at h0
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, realVec, ToricCap.nilpotent,
    smul_eq_mul] at h0
  norm_num at h0
  have h12 : ((12 * l 0 : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective h12
  omega

end
end Center.Native.Algebra.NoetherComplement
