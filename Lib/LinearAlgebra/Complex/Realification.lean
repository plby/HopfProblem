/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# The determinant of a realified complex matrix

A complex `r × r` matrix `R`, viewed as a real-linear map of `ℂ^r ≅ ℝ^{2r}`, has real determinant
`|det R|² = det R · det (conj R)`.
-/

@[expose] public noncomputable section
open Set Function
set_option autoImplicit false
universe u v w a b
namespace PeriodLinearAlgebra

/-- The real determinant of the realification of a complex matrix `R` is `|det R|²`, which equals
`det R · det (conj R)`. -/
theorem det_restrictScalars_complex {r : ℕ} (R : Matrix (Fin r) (Fin r) ℂ) :
    LinearMap.det ((R.toLin').restrictScalars ℝ) = Complex.normSq R.det ∧
    ((LinearMap.det ((R.toLin').restrictScalars ℝ) : ℝ) : ℂ) =
      R.det * (R.map star).det := by
  have h1 : LinearMap.det ((R.toLin').restrictScalars ℝ) = Complex.normSq R.det := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply]
  refine ⟨h1, ?_⟩
  rw [h1, ← Complex.mul_conj]
  congr 1
  exact (starRingEnd ℂ).map_det R
end PeriodLinearAlgebra
end
