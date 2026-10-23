/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.CentralHomology
import Lib.Geometry.Toric.A2.CollapseMatrix
import Lib.Geometry.Toric.A2.MixedCycles
import Lib.Geometry.Toric.A2.GraphWinding
import Center.Native.CuspFibre.BoundaryLift
import Center.Native.CuspFibre.LowDegrees
import Center.Native.CuspFibre.MixedCollapse
import Center.Native.CuspFibre.PolygonClass

/-!
# The collapse formula in degree two

The collapse formula `CF2` is the statement that the collapse acts in degree-two homology by the
integral matrix `A(x₀,…,x₅) = (x₀, -x₂, -x₁-x₂+x₃+x₄, x₃)` in the coordinates
`(g∧u, g∧w, g∧d, u∧w, u∧d, w∧d)` of `H₂(F)` and `(z_P, D₁, D₂, D₃)` of `H₂(W)`. The first section
states it as a proposition: by linearity it is equivalent to its six columns, and, since the
angular torus dies in `W`, to the base comparison `c_*(g∧u) = z_P` together with the mixed identity
`c_*(β × v) = Σ θ_k(B₀β) θ_k(v) [D_k]`. The second section proves the matrix formula from the six
coordinate classes: the base and angular tori and the four mixed cycles.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

/-! ## The collapse formula hypothesis and its reductions -/

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2
open _root_.SingularIntegralCohomology

/-- The absolute polygon class `z_P ∈ H₂(W)`: the class of the signed polygon chain crossed with
the angular point `0`. -/
def inwardPolygonClass [ModelHypotheses] : H W 2 :=
  SingularMayerVietoris.ModuleHomology.cycleClass (SingularChains.singularComplex W) 2
    (SingularMayerVietoris.ModuleHomology.mkCycle _ 2
      (polygonProductChain 0 (SingularHomology.pointCycle (0 : Tf)).val)
      (paired_boundary_cancellation 0 (SingularHomology.pointCycle (0 : Tf))))

/-- The collapse formula `CF2`: in degree two the collapse is the integral matrix
`(x₀, …, x₅) ↦ (x₀, -x₂, -x₁-x₂+x₃+x₄, x₃)` in the fixed coordinates. -/
def CollapseFormula [ModelHypotheses] : Prop := ∀ x : H F 2,
  fibreHomologyCoordinates 2 (Hmap collapse 2 x)=
    collapseMatrix (PeriodTorusHigherHomology.coordinateTorusH2Coordinates x)

/-- The collapse formula holds exactly when it holds on the six coordinate classes. -/
theorem collapseFormula_iff_columns [ModelHypotheses] : CollapseFormula ↔
    ∀ j : Fin 6, fibreHomologyCoordinates 2
      (Hmap collapse 2 (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single j 1)))=
        collapseMatrix (Pi.single j 1) := by
  constructor
  · intro h j
    rw [h, LinearEquiv.apply_symm_apply]
  · intro h x
    have hL : ((fibreHomologyCoordinates 2).toLinearMap.comp (Hmap collapse 2)).comp
        PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm.toLinearMap =
        collapseMatrix := by
      refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
      exact h j
    have := LinearMap.congr_fun hL (PeriodTorusHigherHomology.coordinateTorusH2Coordinates x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this
    exact this

/-- The polygon class is the first coordinate class of `H₂(W)`. -/
private theorem fibreHomologyCoordinates_polygon [ModelHypotheses] :
    fibreHomologyCoordinates 2 inwardPolygonClass = ![1,0,0,0] := by
  have h : (AddEquiv.ofBijective degreeTwoMap degreeTwoMap_bijective).symm inwardPolygonClass =
      (0, 1) := by
    rw [AddEquiv.symm_apply_eq]
    show inwardPolygonClass = Hmap (inclusion doubleLocus) 2 0 + (1 : ℤ) • polygonClass
    rw [map_zero, zero_add, one_smul]
    rfl
  simp only [fibreHomologyCoordinates, intLinearEquiv_apply, AddEquiv.trans_apply, h]
  show consAddEquiv ((doubleHomologyCoordinates 2).toAddEquiv 0, (1:ℤ)) = ![1,0,0,0]
  rw [map_zero]
  funext i
  fin_cases i <;> rfl

/-- The double classes are the last three coordinate classes of `H₂(W)`. -/
private theorem fibreHomologyCoordinates_sum_double [ModelHypotheses] (a : Fin 3 → ℤ) :
    fibreHomologyCoordinates 2 (∑ k : Fin 3, a k • doubleClass k) = ![0, a 0, a 1, a 2] := by
  rw [map_sum]
  simp only [map_zsmul, doubleClass, LinearEquiv.apply_symm_apply]
  show (∑ k : Fin 3, a k • (Pi.single k.succ 1 : Fin 4 → ℤ)) = ![0, a 0, a 1, a 2]
  funext i
  fin_cases i <;> simp [Fin.sum_univ_three, Pi.single_apply]

/-- The coordinate projection of the nearby torus onto its angular coordinates. -/
private def angularProjection : C(F, Tf) := ⟨fun x => ![x 2, x 3], by fun_prop⟩

private def angularDiagonal : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,0,0;0,0,0,0;0,0,1,0;0,0,0,1]

private theorem torusMatrixMap_angularDiagonal :
    PeriodTorusHigherHomology.torusMatrixMap angularDiagonal = angularIncl.comp angularProjection := by
  ext x i
  fin_cases i <;> simp [angularDiagonal, angularIncl, angularProjection, Fin.sum_univ_four]

/-- The collapse kills the class `w∧d` of the angular torus. -/
private theorem collapse_angular_column [ModelHypotheses] :
    Hmap collapse 2 (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single 5 1)) = 0 := by
  set x := PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single 5 1)
  have hE : ∀ i j, LocalSystemMatrices.exteriorSquare angularDiagonal i j =
      if i = 5 ∧ j = 5 then 1 else 0 := by
    intro i j
    simp only [LocalSystemMatrices.exteriorSquare]
    rw [Matrix.det_fin_two]
    fin_cases i <;> fin_cases j <;> simp [LocalSystemMatrices.pairIndices, angularDiagonal]
  have hx : Hmap (PeriodTorusHigherHomology.torusMatrixMap angularDiagonal) 2 x = x := by
    apply PeriodTorusHigherHomology.coordinateTorusH2Coordinates.injective
    rw [PeriodTorusHigherHomology.coordinateTorusH2Coordinates_matrix, LinearEquiv.apply_symm_apply]
    funext i
    simp only [Matrix.mulVec, dotProduct, hE, Pi.single_apply]
    fin_cases i <;> simp
  rw [← hx, torusMatrixMap_angularDiagonal,
    show Hmap (angularIncl.comp angularProjection) 2 =
      (Hmap angularIncl 2).comp (Hmap angularProjection 2) from
        SingularHomology.singularHomologyMap_comp _ _ _,
    LinearMap.comp_apply, ← LinearMap.comp_apply (Hmap collapse 2), angular_two_killed,
    LinearMap.zero_apply]

/-- The mixed cycle of two coordinate vectors is a coordinate class. -/
private theorem mixedCycle_single (j : Fin 4) :
    PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single j.castSucc.succ 1) =
      mixedCycle (![![1,0],![1,0],![0,1],![0,1]] j) (![![1,0],![0,1],![1,0],![0,1]] j) := by
  rw [mixedCycle]
  congr 1
  funext i
  fin_cases j <;> fin_cases i <;> simp

/-- The collapse formula holds exactly when the collapse sends `g∧u` to the polygon class and the
mixed cycles to the prescribed combinations of the double classes. -/
theorem collapseFormula_iff_mixed_base [ModelHypotheses] : CollapseFormula ↔
    (Hmap collapse 2 (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm ![1,0,0,0,0,0])=inwardPolygonClass) ∧
    (∀ β v : L, Hmap collapse 2 (mixedCycle β v)=
      ∑ k : Fin 3, (thetaCharacter k (B0 *ᵥ β)*thetaCharacter k v) • doubleClass k) := by
  constructor
  · intro h
    refine ⟨(fibreHomologyCoordinates 2).injective ?_, fun β v => (fibreHomologyCoordinates 2).injective ?_⟩
    · rw [h, LinearEquiv.apply_symm_apply, fibreHomologyCoordinates_polygon]
      funext i
      fin_cases i <;> simp [collapseMatrix]
    · rw [h, fibreHomologyCoordinates_sum_double, mixedCycle, LinearEquiv.apply_symm_apply]
      funext i
      fin_cases i <;> simp [collapseMatrix, thetaCharacter, B0, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
  · rintro ⟨hbase, hmixed⟩
    rw [collapseFormula_iff_columns]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · have : (Pi.single 0 1 : Fin 6 → ℤ) = ![1,0,0,0,0,0] := by
        funext i; fin_cases i <;> rfl
      rw [this, hbase, fibreHomologyCoordinates_polygon]
      funext i
      fin_cases i <;> simp [collapseMatrix]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · show fibreHomologyCoordinates 2 (Hmap collapse 2
          (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single 5 1))) = _
        rw [collapse_angular_column, map_zero]
        funext i
        fin_cases i <;> rfl
      · show fibreHomologyCoordinates 2 (Hmap collapse 2
          (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm
            (Pi.single j.castSucc.succ 1))) = collapseMatrix (Pi.single j.castSucc.succ 1)
        rw [mixedCycle_single, hmixed, fibreHomologyCoordinates_sum_double]
        funext i
        fin_cases j <;> fin_cases i <;> simp [collapseMatrix, thetaCharacter, B0, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]

end Geometry.Toric.A2

/-! ## CF2 N14 — the collapse matrix formula -/

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2

/-- The six coordinate classes of `H₂(F)`: the base and angular tori and the four mixed cycles. -/
theorem torusH2_decomposition (a : H F 2) :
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
    _root_.SingularHomology.ProjectiveLineCylinder.singularHomologyMap_comp_apply' _ _ 2 _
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
