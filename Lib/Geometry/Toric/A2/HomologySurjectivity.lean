/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.TorusCoordinates
import Lib.AlgebraicTopology.SingularHomology.DiscProduct
import Lib.Geometry.Toric.A2.CentralHomology
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.DoubleHomology
import Lib.Geometry.Toric.A2.GraphWinding
import Lib.Geometry.Toric.A2.MixedCycles
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Normalization
import Lib.Geometry.Toric.A2.RelativeBoundary
import Lib.Geometry.Toric.A2.RelativePairs
import Mathlib.Analysis.Convex.PathConnected

/-!
# Surjectivity of the collapse in homology

The collapse `c : F → W` of the nearby torus onto the central fibre is an isomorphism in degree
zero (both spaces are path connected), and in degree one it is the projection onto the base
lattice followed by the base section, the two angular loops dying by the vertex contraction. In
degrees three and four the sections are the cross products of the base torus with classes of the
fibre torus.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-! ### Degree zero -/

instance pathConnectedSpace_hexagon [ModelHypotheses] : PathConnectedSpace Hexagon := by
  obtain ⟨e⟩ := hexagon_disc
  have : PathConnectedSpace (Metric.closedBall (0 : ℝ × ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : ℝ × ℝ) 1).isPathConnected
        (Metric.nonempty_closedBall.mpr zero_le_one))
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

instance pathConnectedSpace_W [ModelHypotheses] : PathConnectedSpace W :=
  polarQ_surjective.pathConnectedSpace polarQ.continuous

/-- The collapse preserves the augmentation in degree zero. -/
theorem connectedHomologyZeroEquiv_collapse [ModelHypotheses] (a : H F 0) :
    SingularHomology.connectedHomologyZeroEquiv W (Hmap collapse 0 a) =
      SingularHomology.connectedHomologyZeroEquiv F a := by
  have h := MorseCancellation.homologyZero_linearMap_ext
    (L := (SingularHomology.connectedHomologyZeroEquiv W).toLinearMap.comp (Hmap collapse 0))
    (K := (SingularHomology.connectedHomologyZeroEquiv F).toLinearMap)
    (fun x => by simp)
  exact LinearMap.congr_fun h a

theorem collapse_degree_zero [ModelHypotheses] : Function.Bijective (Hmap collapse 0) := by
  constructor
  · intro a b e
    have := congrArg (SingularHomology.connectedHomologyZeroEquiv W) e
    rw [connectedHomologyZeroEquiv_collapse, connectedHomologyZeroEquiv_collapse] at this
    exact (SingularHomology.connectedHomologyZeroEquiv F).injective this
  · intro w
    refine ⟨(SingularHomology.connectedHomologyZeroEquiv F).symm
      (SingularHomology.connectedHomologyZeroEquiv W w), ?_⟩
    apply (SingularHomology.connectedHomologyZeroEquiv W).injective
    rw [connectedHomologyZeroEquiv_collapse, LinearEquiv.apply_symm_apply]

/-! ### Degree one -/

/-- The inclusion of the base torus as an integer matrix. -/
def baseMatrix : Matrix (Fin 4) (Fin 2) ℤ := !![1,0;0,1;0,0;0,0]

/-- The inclusion of the fibre torus as an integer matrix. -/
def angularMatrix : Matrix (Fin 4) (Fin 2) ℤ := !![0,0;0,0;1,0;0,1]

theorem torusMatrixMap_baseMatrix :
    PeriodTorusHigherHomology.torusMatrixMap baseMatrix = baseIncl := by
  ext x i
  fin_cases i <;> simp [baseMatrix, baseIncl, Fin.sum_univ_two]

theorem torusMatrixMap_angularMatrix :
    PeriodTorusHigherHomology.torusMatrixMap angularMatrix = angularIncl := by
  ext x i
  fin_cases i <;> simp [angularMatrix, angularIncl, Fin.sum_univ_two]

theorem collapse_degree_one [ModelHypotheses] (v : Fin 4 → ℤ) :
  Hmap collapse 1 (PeriodTorusHigherHomology.coordinateH1 4 v) =
    Hmap baseSection 1 (PeriodTorusHigherHomology.coordinateH1 2 ![v 0,v 1]) := by
  have hv : PeriodTorusHigherHomology.coordinateH1 4 v =
      PeriodTorusHigherHomology.coordinateH1 4 (baseMatrix *ᵥ ![v 0, v 1]) +
        PeriodTorusHigherHomology.coordinateH1 4 (angularMatrix *ᵥ ![v 2, v 3]) := by
    rw [← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [baseMatrix, angularMatrix]
  rw [hv, map_add, ← PeriodTorusHigherHomology.coordinateH1_matrix_natural,
    ← PeriodTorusHigherHomology.coordinateH1_matrix_natural, torusMatrixMap_baseMatrix,
    torusMatrixMap_angularMatrix, ← SingularMayerVietoris.singularHomologyMap_one,
    ← SingularMayerVietoris.singularHomologyMap_one, ← LinearMap.comp_apply,
    ← SingularHomology.singularHomologyMap_comp, ← LinearMap.comp_apply (Hmap collapse 1),
    ← SingularHomology.singularHomologyMap_comp,
    SingularHomology.homotopic_homologyMap collapse_angularIncl_homotopic 1,
    Suspension.singularHomologyMap_const_eq_zero _ _ 1 one_ne_zero, LinearMap.zero_apply, add_zero]
  rfl

/-! ### Degrees three and four -/

def baseCrossAssembly : C(Torus 1 × (Torus 1 × Tf),F) :=
  ⟨fun x => ![x.1 0,x.2.1 0,x.2.2 0,x.2.2 1],by fun_prop⟩
def baseCrossProduct (n : ℕ) : H Tf n →ₗ[ℤ] H F (n+2) :=
  (Hmap baseCrossAssembly (n+2)).comp
    ((SingularHomology.crossProductHomology (Torus 1) (Torus 1 × Tf) (n+1)
      (PeriodTorusHigherHomology.productTorusTopClass 1)).comp
      (SingularHomology.crossProductHomology (Torus 1) Tf n
        (PeriodTorusHigherHomology.productTorusTopClass 1)))

/-- The degree-two section in the coordinates `(g∧u, g∧w, g∧d, u∧w, u∧d, w∧d)` of `H₂(F)` and
`(z_B, D₁, D₂, D₃)` of `H₂(W)`: `(y₀, y₁, y₂, y₃) ↦ (y₀, 0, -y₁, y₃, y₂ - y₁ - y₃, 0)`. -/
def degreeTwoSectionMatrix : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 6 → ℤ) :=
 { toFun := fun y => ![y 0,0,-y 1,y 3,y 2-y 1-y 3,0], map_add' := by
    intro x y; funext i; fin_cases i <;> simp
    all_goals ring, map_smul' := by
    intro c x; funext i; fin_cases i <;> simp
    all_goals ring }

/-- The relative projection `H_n(W) → H_n(W, D)`. -/
def relativeProjection [ModelHypotheses] (n : ℕ) : H W n →ₗ[ℤ] HR doubleLocus n :=
  (HomologicalComplex.homologyMap (cokernel.π (SingularChains.singularChainMap (inclusion doubleLocus))) n).hom

/-- The section of the collapse in homology: the inverse in degree zero, the base section on the
base lattice in degree one, the explicit integral section of the six-column matrix in degree two,
and the cross products of the base torus with the relative fibre coordinates in degrees three
and four. -/
def collapseHomologySection [ModelHypotheses] (b : Fin 5) : H W b.1 →ₗ[ℤ] H F b.1 :=
  match b with
  | ⟨0, _⟩ => (LinearEquiv.ofBijective (Hmap collapse 0) collapse_degree_zero).symm.toLinearMap
  | ⟨1, _⟩ => (Hmap baseIncl 1).comp ((PeriodTorusHigherHomology.coordinateH1Equiv 2).toLinearMap.comp
      (fibreHomologyCoordinates 1).toLinearMap)
  | ⟨2, _⟩ => PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm.toLinearMap.comp
      (degreeTwoSectionMatrix.comp (fibreHomologyCoordinates 2).toLinearMap)
  | ⟨3, _⟩ => (baseCrossProduct 1).comp ((fibreRelativeCoordinates 1).toLinearMap.comp (relativeProjection 3))
  | ⟨4, _⟩ => (baseCrossProduct 2).comp ((fibreRelativeCoordinates 2).toLinearMap.comp (relativeProjection 4))
  | ⟨n+5, h⟩ => absurd h (by omega)

theorem collapseHomologySection_three [ModelHypotheses] (a : H W 3) :
  collapseHomologySection 3 a = baseCrossProduct 1 (fibreRelativeCoordinates 1
    ((HomologicalComplex.homologyMap (cokernel.π (SingularChains.singularChainMap (inclusion doubleLocus))) 3).hom a)) := rfl

theorem collapseHomologySection_four [ModelHypotheses] (a : H W 4) :
  collapseHomologySection 4 a = baseCrossProduct 2 (fibreRelativeCoordinates 2
    ((HomologicalComplex.homologyMap (cokernel.π (SingularChains.singularChainMap (inclusion doubleLocus))) 4).hom a)) := rfl

end Geometry.Toric.A2
