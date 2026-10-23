/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.DoubleHomology
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Normalization
import Lib.Geometry.Toric.A2.RelativePairs
import Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder

/-!
# Oriented edges of the theta graph and their periods

The three oriented edges of the theta graph have displacements `E₁ = (1/3, -2/3)`,
`E₂ = (1/3, 1/3)`, `E₃ = (-2/3, 1/3)`; a graph cycle with coefficients `a` has displacement
`(-a₃, -a₁)`, and the coefficients `θₖ(B₀β)` give the displacement `-B₀β`. The character
`θ_k` is the torus character with exponent row `collapseCharacterRow k` (`collapseCharacter_row`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

def edgeDisplacement : Fin 3 → Fin 2 → ℚ := ![![1/3,-2/3],![1/3,1/3],![-2/3,1/3]]
def thetaCharacter (k : Fin 3) (v : L) : ℤ := (![v 1,-v 0-v 1,v 0] : Fin 3 → ℤ) k
/-- The three characters `θ_k` sum to zero. -/
theorem sum_thetaCharacter (w : L) : ∑ k : Fin 3, thetaCharacter k w = 0 := by
  rw [Fin.sum_univ_three]
  simp [thetaCharacter]
theorem graph_period (a : Fin 3 → ℤ) (ha : a 0+a 1+a 2=0) :
  (∑ k, (a k : ℚ) • edgeDisplacement k) = ![-(a 2:ℚ),-(a 0:ℚ)] := by
  have ha' : (a 0 : ℚ) + a 1 + a 2 = 0 := by exact_mod_cast ha
  funext i
  fin_cases i <;> simp [Fin.sum_univ_three, edgeDisplacement] <;> linarith
theorem graph_marking_coefficients (β : L) :
  (∑ k, (thetaCharacter k (B0 *ᵥ β) : ℚ) • edgeDisplacement k) =
    fun i => (-(B0 *ᵥ β) i : ℚ) := by
  funext i
  fin_cases i <;> simp [Fin.sum_univ_three, edgeDisplacement, thetaCharacter, B0, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two] <;> ring

section CollapseCharacters
open SingularHomology.ProjectiveLineCylinder

/-- The exponent rows of the three surviving characters `θ_k`. -/
def collapseCharacterRow (k : Fin 3) : Fin 2 → ℤ := (![![0,1],![-1,-1],![1,0]] : Fin 3 → Fin 2 → ℤ) k

/-- The angular character `θ_k : T_f → S¹`. -/
def collapseCharacter (k : Fin 3) : C(Tf, AddCircle (1:ℝ)) := torusCharacter 2 (collapseCharacterRow k)

theorem collapseCharacter_row (k : Fin 3) (v : L) :
  ∑ i, collapseCharacterRow k i * v i = thetaCharacter k v := by
  fin_cases k <;> simp [collapseCharacterRow, thetaCharacter, Fin.sum_univ_two]; ring

end CollapseCharacters

end Geometry.Toric.A2
