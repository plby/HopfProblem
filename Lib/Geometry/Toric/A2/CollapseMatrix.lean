/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.Geometry.Toric.A2.CentralHomology
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.MixedCycles
import Lib.Geometry.Toric.A2.Model

/-!
# The integral collapse matrix

The matrix `(x₀, …, x₅) ↦ (x₀, -x₂, -x₁ - x₂ + x₃ + x₄, x₃)` has the explicit section
`(y₀, …, y₃) ↦ (y₀, 0, -y₁, y₃, y₂ - y₁ - y₃, 0)`, and the selected mixed minor is unimodular.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

def collapseMatrix : (Fin 6 → ℤ) →ₗ[ℤ] (Fin 4 → ℤ) :=
 { toFun := fun x => ![x 0,-x 2,-x 1-x 2+x 3+x 4,x 3], map_add' := by
    intro x y; funext i; fin_cases i <;> simp
    all_goals ring, map_smul' := by
    intro c x; funext i; fin_cases i <;> simp
    all_goals ring }
def collapseSection : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 6 → ℤ) :=
 { toFun := fun y => ![y 0,0,-y 1,y 3,y 2-y 1-y 3,0], map_add' := by
    intro x y; funext i; fin_cases i <;> simp
    all_goals ring, map_smul' := by
    intro c x; funext i; fin_cases i <;> simp
    all_goals ring }
theorem collapseMatrix_section : collapseMatrix.comp collapseSection = LinearMap.id := by
  ext y i
  fin_cases i <;> simp [collapseMatrix, collapseSection]
theorem mixed_minor : ( !![0,1,0;1,1,1;1,0,0] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 := by
  simp [Matrix.det_fin_three]

end Geometry.Toric.A2
