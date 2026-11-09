/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Conifold.LocalModel
import Lib.LinearAlgebra.TensorProduct.RightComplexification

/-!
# Transport of the conifold data

Over a field of characteristic not two every `2 × 2` matrix is uniquely
`a I + b D + c F + d FD` with `D = diag(1,-1)` and `F` the exchange, namely
`[[a+b, c-d], [c+d, a-b]]`, and its determinant is `a² - b² - c² + d²`.
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Matrix TensorProduct Matrix.Norms.Frobenius
universe u v w t

namespace ComplexGeometry.Conifold

/-- The matrix with coordinates `(a, b, c, d)` in the basis `I, D, F, FD`. -/
def idDiagonalExchange (k : Type u) [Field k] (a b c d : k) : Matrix (Fin 2) (Fin 2) k :=
  !![a+b,c-d;c+d,a-b]

theorem idDiagonalExchange_expansion (k : Type u) [Field k] (a b c d : k) :
    idDiagonalExchange k a b c d =
      a • (1 : Matrix (Fin 2) (Fin 2) k) + b • !![1,0;0,-1] +
      c • !![0,1;1,0] + d • (!![0,1;1,0] * !![1,0;0,-1]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [idDiagonalExchange] <;> ring

theorem idDiagonalExchange_coordinates (k : Type u) [Field k] (h2 : (2:k) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) k) :
    idDiagonalExchange k ((A 0 0+A 1 1)/2) ((A 0 0-A 1 1)/2)
      ((A 0 1+A 1 0)/2) ((A 1 0-A 0 1)/2)=A ∧
    ∀ a b c d : k, idDiagonalExchange k a b c d=A →
      a=(A 0 0+A 1 1)/2 ∧ b=(A 0 0-A 1 1)/2 ∧
      c=(A 0 1+A 1 0)/2 ∧ d=(A 1 0-A 0 1)/2 := by
  refine ⟨?_, fun a b c d h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [idDiagonalExchange] <;> field_simp <;> ring
  · subst h
    simp only [idDiagonalExchange, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem det_idDiagonalExchange (k : Type u) [Field k] (a b c d : k) :
    (idDiagonalExchange k a b c d).det = a^2-b^2-c^2+d^2 := by
  rw [idDiagonalExchange, Matrix.det_fin_two_of]; ring

theorem endomorphism_idDiagonalExchange
    (k : Type u) [Field k] (h2 : (2:k) ≠ 0)
    (S : Type v) [AddCommGroup S] [Module k S] (e : Module.Basis (Fin 2) k S)
    (A : Module.End k S) :
    ∃! q : Fin 4 → k, LinearMap.toMatrix e e A = idDiagonalExchange k (q 0) (q 1) (q 2) (q 3) := by
  set M := LinearMap.toMatrix e e A
  have hc := idDiagonalExchange_coordinates k h2 M
  refine ⟨![(M 0 0+M 1 1)/2, (M 0 0-M 1 1)/2, (M 0 1+M 1 0)/2, (M 1 0-M 0 1)/2], hc.1.symm, fun q hq => ?_⟩
  obtain ⟨h0, h1, h2', h3⟩ := hc.2 _ _ _ _ hq.symm
  funext i
  fin_cases i <;> simp [h0, h1, h2', h3]

end ComplexGeometry.Conifold
