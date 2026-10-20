/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.FinitePointQuotients
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Lib.RepresentationTheory.CyclicIntegralAlgebra

/-!
# The lattice coordinates at the two finite cone points

The integral splitting `Λ = ℤ vᵢ ⊕ K`, `K = ker γ = ⟨eu, ew, eδ⟩`, of P004 for the specified data:
the coordinates `(σᵢ γ, αᵢ, βᵢ, zᵢ)` with `α₁ = u - 2γ`, `β₁ = w + 4γ`, `α₂ = u - 3γ`, `β₂ = w + 3γ`,
`zᵢ = δ`, given by unimodular matrices (`coordinateMatrix`, `coordinateEquiv`), and the
restrictions `Bᵢ = Aᵢ|_K` (`kernelMatrix`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Center.Native.FinitePoint

namespace Center.Native.FinitePoint.Lattice

/-- The unimodular coordinate change `(σᵢ γ, αᵢ, βᵢ, zᵢ)` of P004. -/
def coordinateMatrix (i : Fin 2) : Center.Native.M4 :=
  if i = 0 then !![1,0,0,0; -2,1,0,0; 4,0,1,0; 0,0,0,1]
  else !![-1,0,0,0; -3,1,0,0; 3,0,1,0; 0,0,0,1]

/-- The kernel `K = ker γ` in the coordinates `(u, w, δ)`. -/
def kernelCoordinates : LinearMap.ker Center.Native.γ ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun k := ![(k : Center.Native.Λ) 1, (k : Center.Native.Λ) 2, (k : Center.Native.Λ) 3]
  invFun y := ⟨![0, y 0, y 1, y 2], by simp [LinearMap.mem_ker, Center.Native.γ]⟩
  map_add' k l := by
    ext j; fin_cases j <;> simp
  map_smul' c k := by
    ext j; fin_cases j <;> simp
  left_inv k := by
    have h0 : (k : Center.Native.Λ) 0 = 0 := by
      have := k.property
      simpa [LinearMap.mem_ker, Center.Native.γ] using this
    apply Subtype.ext
    ext j; fin_cases j <;> simp [h0]
  right_inv y := by
    ext j; fin_cases j <;> simp

@[simp] theorem kernelCoordinates_apply (k : LinearMap.ker Center.Native.γ) :
    kernelCoordinates k = ![(k : Center.Native.Λ) 1, (k : Center.Native.Λ) 2, (k : Center.Native.Λ) 3] :=
  rfl

/-- The coordinates `Λ ≃ ℤ × ℤ³`, `x ↦ (σᵢ γ(x), x - σᵢ γ(x) vᵢ)`, of the primitive splitting. -/
def coordinateEquiv (i : Fin 2) : Center.Native.Λ ≃ₗ[ℤ] (ℤ × (Fin 3 → ℤ)) :=
  (CyclicIntegralAlgebra.primitiveCharacterEquiv Center.Native.γ (translation i) (sign i)
    (sign_eq i) (translation_character i)).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℤ ℤ) kernelCoordinates)

/-- The coordinates are given by the unimodular matrix `coordinateMatrix i`. -/
theorem coordinateEquiv_apply (i : Fin 2) (x : Center.Native.Λ) :
    coordinateEquiv i x = ((coordinateMatrix i).mulVec x 0,
      ![(coordinateMatrix i).mulVec x 1, (coordinateMatrix i).mulVec x 2, (coordinateMatrix i).mulVec x 3]) := by
  refine Prod.ext ?_ ?_
  · show sign i * Center.Native.γ x = _
    fin_cases i <;>
      simp [coordinateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sign, Center.Native.γ]
  · show kernelCoordinates ⟨x - (sign i * Center.Native.γ x) • translation i, _⟩ = _
    rw [kernelCoordinates_apply]
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [coordinateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        sign, translation, Center.Native.γ, Center.Native.v₁, Center.Native.v₂, Center.Native.ε,
        Center.Native.ε'] <;> ring

/-- The restrictions `Bᵢ = Aᵢ|_K` in the coordinates `(u, w, δ)`. -/
def kernelMatrix (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℤ :=
  if i = 0 then !![0,1,0; -1,-1,0; 1,0,1] else !![0,-1,0; 1,0,0; 0,1,1]

/-- `Aᵢ` restricted to `K` is `Bᵢ`. -/
theorem kernelMatrix_restriction (i : Fin 2) (x : Fin 3 → ℤ) :
    (matrix i).mulVec ![0, x 0, x 1, x 2] =
      ![0, (kernelMatrix i).mulVec x 0, (kernelMatrix i).mulVec x 1, (kernelMatrix i).mulVec x 2] := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, kernelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Center.Native.A₁,
      Center.Native.A₂]

/-- Every integral solution of `2x + y + 3z = 0` is in the image of `B₁ - I`. -/
theorem kernel_witness_three (x y z : ℤ) (h : 2*x + y + 3*z = 0) :
    (kernelMatrix 0 - 1).mulVec ![z,x+z,0] = ![x,y,z] := by
  ext j
  fin_cases j <;> simp [kernelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Matrix.one_apply]
  linarith

/-- Every integral solution of `x + y + 2z = 0` is in the image of `B₂ - I`. -/
theorem kernel_witness_four (x y z : ℤ) (h : x + y + 2*z = 0) :
    (kernelMatrix 1 - 1).mulVec ![-x-z,z,0] = ![x,y,z] := by
  ext j
  fin_cases j <;> simp [kernelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Matrix.one_apply]
  linarith

/-- The cube basis `(e_u - e_w + e_δ, ...)`: the columns are a basis in which `B₁` is the cyclic
permutation of the coordinates. -/
def cubeBasisMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0,-1,1; 1,0,-1; 0,1,0]

theorem cubeBasisMatrix_det : cubeBasisMatrix.det = 1 := by
  simp [cubeBasisMatrix, Matrix.det_fin_three]

/-- `B₁` acts on the cube basis as the cyclic permutation `(0 1 2)`. -/
theorem cubeBasisMatrix_conjugacy : kernelMatrix 0 * cubeBasisMatrix = cubeBasisMatrix * !![0,1,0; 0,0,1; 1,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kernelMatrix, cubeBasisMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

end Center.Native.FinitePoint.Lattice

end
