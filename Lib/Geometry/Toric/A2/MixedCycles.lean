/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Lib.Geometry.Toric.A2.CentralHomology
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.DoubleHomology
import Lib.Geometry.Toric.A2.GraphWinding
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.RelativePairs

/-!
# Mixed cycles

The mixed cycle `β ⊗ v` of the fibre torus and the double-sphere classes of the central fibre.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-- The mixed cycle `β ⊗ v`: the cross product of the base loop `β` with the fibre loop `v`
in the coordinates `(g∧u, g∧w, g∧d, u∧w, u∧d, w∧d)` of `H₂(F)`. -/
def mixedCycle (β v : L) : H F 2 := PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm ![0,β 0*v 0,β 0*v 1,β 1*v 0,β 1*v 1,0]
/-- The class of the `k`-th double sphere `D_k` in `H₂(W)`. -/
def doubleClass [ModelHypotheses] (k : Fin 3) : H W 2 := (fibreHomologyCoordinates 2).symm (Pi.single k.succ 1)

/-- The vertex of a cone is a positive point. -/
theorem vertexPt_mem_positiveSurface (c : Fin 6) : vertexPt c ∈ positiveSurface :=
  facePoint_mem_hexagon c 0 fun _ => by simp

/-- The vertex of a cone is fixed by the fibre torus. -/
theorem torusAct_vertexPt (y : Tf) (c : Fin 6) : torusAct y (vertexPt c).1 = (vertexPt c).1 := by
  rw [vertexPt_val, torusAct_chart]
  congr 1
  funext k
  simp

/-- The angular torus over the base point `0` is homotopic to a constant map into `W`: the base
point moves along a segment to the base point of a vertex, where the torus orbit is a point. -/
theorem collapse_angularIncl_homotopic [ModelHypotheses] :
    (collapse.comp angularIncl).Homotopic (ContinuousMap.const Tf (normalization (vertexPt 5))) := by
  set hv : Hexagon := ⟨vertexPt 5, vertexPt_mem_positiveSurface 5⟩
  refine ⟨{ toFun := fun p => collapse (productF
              (PeriodTorusHigherHomology.coordinateProjection 2 ((p.1 : ℝ) • baseCoord hv), p.2))
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · exact collapse.continuous.comp (productF.continuous.comp
      (((PeriodTorusHigherHomology.coordinateProjection_continuous 2).comp
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).prodMk
        continuous_snd))
  · intro y
    simp only [Set.Icc.coe_zero, zero_smul, map_zero]
    show collapse (productF (0, y)) = collapse (angularIncl y)
    congr 1
  · intro y
    simp only [Set.Icc.coe_one, one_smul]
    show collapse (productF _) = normalization (vertexPt 5)
    rw [collapse_productF, collapseProd_baseCoord]
    show normalization (polarSurface (hv, y)) = _
    congr 1
    apply Subtype.ext
    rw [polarSurface_apply]
    exact torusAct_vertexPt y 5

theorem angular_two_killed [ModelHypotheses] : (Hmap collapse 2).comp (Hmap angularIncl 2) = 0 := by
  rw [← SingularHomology.singularHomologyMap_comp,
    SingularHomology.homotopic_homologyMap collapse_angularIncl_homotopic 2,
    Suspension.singularHomologyMap_const_eq_zero _ _ 2 (by norm_num)]

end Geometry.Toric.A2
