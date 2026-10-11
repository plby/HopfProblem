/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import S6.TwoExceptionalGluing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The W4--W3 residual boundary calculation

This module formalizes the integral algebra at the first seam of the three-step argument.  The
finite multiplicities and twists are `(3, 1)` and `(4, -1)`; the remaining integer `ell0` is the
cusp framing.  The conserved integer is `p ell0 = 12 * ell0 - 1`.

The paper writes relation vectors as the **rows** of `paperRelationMatrix`.  Mathlib's linear-map
matrix convention uses those vectors as columns, so the reusable matrix in
`S6.TwoExceptionalGluing` is its transpose.  The residual cokernel below is therefore precisely
the algebraic boundary group presented by those two rows.

Crucially, this file does **not** identify that algebraic group with the fundamental group of the
completed threefold.  Such an identification needs the geometric van Kampen argument and will be
a separate bridge.  Nothing here manufactures or assumes it.
-/

@[expose] public section

namespace W4W1.CenterBoundary

/-- The denominator-cleared charge for the fixed source twists `(ell1, ell2) = (1, -1)`. -/
def p (ell0 : ℤ) : ℤ :=
  12 * ell0 - 1

/-- The paper's row-relation convention after eliminating the second meridian:
`3x - c = 0` and `4x + (-1 - 4 ell0)c = 0`. -/
def paperRelationMatrix (ell0 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(3 : ℤ), -1; 4, -1 - 4 * ell0]

/-- The paper's row matrix is the transpose of the reusable column-relation matrix. -/
theorem paperRelationMatrix_eq_transpose_gluingRelationMatrix (ell0 : ℤ) :
    paperRelationMatrix ell0 =
      (S6.TwoExceptionalGluing.relationMatrix 3 4 ell0 1 (-1)).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paperRelationMatrix, S6.TwoExceptionalGluing.relationMatrix]

/-- The reusable two-exceptional gluing defect specializes to the paper's charge. -/
theorem gluingDefect_eq_p (ell0 : ℤ) :
    S6.TwoExceptionalGluing.gluingDefect 3 4 ell0 1 (-1) = p ell0 := by
  simp [S6.TwoExceptionalGluing.gluingDefect, p]
  ring

/-- The determinant of the residual paper relation matrix is the negative charge. -/
theorem det_paperRelationMatrix (ell0 : ℤ) :
    (paperRelationMatrix ell0).det = -p ell0 := by
  simp [paperRelationMatrix, Matrix.det_fin_two, p]
  ring

/--
The residual algebraic boundary group.  This is deliberately an abbreviation of the reusable
two-exceptional relation cokernel, not an abbreviation for the completed threefold's `pi₁`.
-/
abbrev ResidualBoundaryCokernel (ell0 : ℤ) :=
  S6.TwoExceptionalGluing.GluingCokernel 3 4 ell0 1 (-1)

/-- The reusable rank-two Smith calculation classifies the residual boundary group by `p`. -/
noncomputable def residualBoundaryCokernelEquivZMod (ell0 : ℤ) :
    ResidualBoundaryCokernel ell0 ≃+ ZMod (p ell0).natAbs := by
  rw [← gluingDefect_eq_p]
  exact S6.TwoExceptionalGluing.gluingCokernelEquivZMod
    (m := 3) (n := 4) (by norm_num) ell0 1 (-1)

/-- The residual boundary group is trivial exactly when the charge is an integer unit. -/
theorem residualBoundaryCokernel_subsingleton_iff_isUnit (ell0 : ℤ) :
    Subsingleton (ResidualBoundaryCokernel ell0) ↔ IsUnit (p ell0) := by
  calc
    Subsingleton (ResidualBoundaryCokernel ell0) ↔
        Subsingleton (ZMod (p ell0).natAbs) :=
      (residualBoundaryCokernelEquivZMod ell0).toEquiv.subsingleton_congr
    _ ↔ (p ell0).natAbs = 1 := ZMod.subsingleton_iff
    _ ↔ IsUnit (p ell0) := Int.isUnit_iff_natAbs_eq.symm

/-- In the integer framing family, the charge is a unit exactly at the source framing. -/
theorem p_isUnit_iff (ell0 : ℤ) : IsUnit (p ell0) ↔ ell0 = 0 := by
  constructor
  · intro hp
    rcases Int.isUnit_iff.mp hp with hp | hp
    · by_cases hell0 : ell0 ≤ 0
      · simp only [p] at hp
        linarith
      · have hell0' : (1 : ℤ) ≤ ell0 := Int.add_one_le_iff.mpr (lt_of_not_ge hell0)
        simp only [p] at hp
        linarith
    · simp only [p] at hp
      linarith
  · rintro rfl
    simp [p]

/-- The complete algebraic boundary criterion in the integer framing family. -/
theorem residualBoundaryCokernel_subsingleton_iff (ell0 : ℤ) :
    Subsingleton (ResidualBoundaryCokernel ell0) ↔ ell0 = 0 :=
  (residualBoundaryCokernel_subsingleton_iff_isUnit ell0).trans (p_isUnit_iff ell0)

/-- Unimodularity of the paper matrix is controlled by the same charge. -/
theorem paperRelationMatrix_isUnit_iff_p_isUnit (ell0 : ℤ) :
    IsUnit (paperRelationMatrix ell0) ↔ IsUnit (p ell0) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_paperRelationMatrix]
  exact IsUnit.neg_iff (p ell0)

/-- The W3 matrix is unimodular exactly at the source framing. -/
theorem paperRelationMatrix_isUnit_iff (ell0 : ℤ) :
    IsUnit (paperRelationMatrix ell0) ↔ ell0 = 0 :=
  (paperRelationMatrix_isUnit_iff_p_isUnit ell0).trans (p_isUnit_iff ell0)

/-- At the source framing the charge is `-1`. -/
@[simp] theorem p_zero : p 0 = -1 := by
  norm_num [p]

/-- At the source framing the row-relation matrix is the matrix displayed in the paper. -/
@[simp] theorem paperRelationMatrix_zero :
    paperRelationMatrix 0 = !![(3 : ℤ), -1; 4, -1] := by
  simp [paperRelationMatrix]

/-- The source relation determinant is `1`. -/
@[simp] theorem det_paperRelationMatrix_zero :
    (paperRelationMatrix 0).det = 1 := by
  rw [det_paperRelationMatrix, p_zero]
  norm_num

/-- The explicit inverse displayed for the source relation matrix. -/
def sourceRelationMatrixInverse : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(-1 : ℤ), 1; -4, 3]

/-- The source matrix multiplied by its displayed inverse is the identity. -/
theorem sourceRelationMatrix_mul_inverse :
    paperRelationMatrix 0 * sourceRelationMatrixInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [paperRelationMatrix, sourceRelationMatrixInverse, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The displayed inverse multiplied by the source matrix is the identity. -/
theorem sourceRelationMatrix_inverse_mul :
    sourceRelationMatrixInverse * paperRelationMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [paperRelationMatrix, sourceRelationMatrixInverse, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The source relation matrix is unimodular. -/
theorem sourceRelationMatrix_isUnit : IsUnit (paperRelationMatrix 0) :=
  (paperRelationMatrix_isUnit_iff 0).2 rfl

/-- The source residual algebraic boundary group is trivial. -/
theorem sourceResidualBoundaryCokernel_subsingleton :
    Subsingleton (ResidualBoundaryCokernel 0) :=
  (residualBoundaryCokernel_subsingleton_iff 0).2 rfl

end W4W1.CenterBoundary
