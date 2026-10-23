/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.CentralHomology
import Lib.Geometry.Toric.A2.CollapseMatrix
import Lib.Geometry.Toric.A2.MixedCycles
import Lib.Geometry.Toric.A2.GraphWinding
import Center.Native.CuspFibre.LowDegrees
import Center.Native.CuspFibre.MixedCollapse
import Center.Native.CuspFibre.PolygonClass

/-!
# The collapse formula in degree two

The collapse formula `CF2` is the statement that the collapse acts in degree-two homology by the
integral matrix `A(x₀,…,x₅) = (x₀, -x₂, -x₁-x₂+x₃+x₄, x₃)` in the coordinates
`(g∧u, g∧w, g∧d, u∧w, u∧d, w∧d)` of `H₂(F)` and `(z_P, D₁, D₂, D₃)` of `H₂(W)`. The first section
states it as a proposition. The second section proves the matrix formula from the six coordinate
classes: the base and angular tori and the four mixed cycles.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

/-! ## The collapse formula hypothesis -/

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2
open _root_.SingularIntegralCohomology

/-- The collapse formula `CF2`: in degree two the collapse is the integral matrix
`(x₀, …, x₅) ↦ (x₀, -x₂, -x₁-x₂+x₃+x₄, x₃)` in the fixed coordinates. -/
def CollapseFormula [ModelHypotheses] : Prop := ∀ x : H F 2,
  fibreHomologyCoordinates 2 (Hmap collapse 2 x)=
    collapseMatrix (PeriodTorusHigherHomology.coordinateTorusH2Coordinates x)

end Geometry.Toric.A2

/-! ## CF2 N14 — the collapse matrix formula -/

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2

/-- The six coordinate classes of `H₂(F)`: the base and angular tori and the four mixed cycles. -/
private theorem torusH2_decomposition (a : H F 2) :
    a = (_root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates a 0) •
          Hmap baseIncl 2 (_root_.PeriodTorusHigherHomology.productTorusTopClass 2) +
        (_root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates a 5) •
          Hmap angularIncl 2 (_root_.PeriodTorusHigherHomology.productTorusTopClass 2) +
        (_root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates a 1) •
          mixedCycle ![1, 0] ![1, 0] +
        (_root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates a 2) •
          mixedCycle ![1, 0] ![0, 1] +
        (_root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates a 3) •
          mixedCycle ![0, 1] ![1, 0] +
        (_root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates a 4) •
          mixedCycle ![0, 1] ![0, 1] := by
  apply _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates.injective
  simp only [map_add, map_zsmul, baseIncl_topClass_coordinates, angularIncl_topClass_coordinates,
    mixedCycle, LinearEquiv.apply_symm_apply]
  funext i
  fin_cases i <;> simp

theorem collapseMatrix_formula [ModelHypotheses] (a : H F 2) :
  fibreHomologyCoordinates 2 (Hmap collapse 2 a) =
    collapseMatrix (_root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates a) := by
  have hb : Hmap collapse 2 (Hmap baseIncl 2 (_root_.PeriodTorusHigherHomology.productTorusTopClass 2)) =
      Hmap baseSection 2 (_root_.PeriodTorusHigherHomology.productTorusTopClass 2) :=
    (_root_.SingularHomology.singularHomologyMap_comp_apply _ _ 2 _).symm
  have hang : Hmap collapse 2
      (Hmap angularIncl 2 (_root_.PeriodTorusHigherHomology.productTorusTopClass 2)) = 0 :=
    LinearMap.congr_fun angular_two_killed _
  have hd : ∀ k : Fin 3, fibreHomologyCoordinates 2 (doubleClass k) = Pi.single k.succ 1 :=
    fun k => LinearEquiv.apply_symm_apply _ _
  set x := _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates a with hx
  conv_lhs => rw [torusH2_decomposition a, ← hx]
  simp only [map_add, map_zsmul, hb, hang, mixedCycle_collapse, baseClass_coordinates,
    Fin.sum_univ_three, hd, map_zero, smul_zero, add_zero]
  simp only [thetaCharacter, B0]
  funext i
  have hs : ∀ {ι : Type} (n : ℤ) (v : ι → ℤ) (j : ι), (n • v) j = n * v j :=
    fun _ _ _ => rfl
  repeat (first | erw [hs] | simp only [Pi.add_apply])
  fin_cases i <;> simp [collapseMatrix, Fin.ext_iff, fibreRank, sub_eq_add_neg]

end Geometry.Toric.A2
