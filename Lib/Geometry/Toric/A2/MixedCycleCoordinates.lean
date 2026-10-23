/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.HomologySurjectivity
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.AlgebraicTopology.SingularHomology.CrossProduct.Naturality
import Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder

/-!
# Exterior coordinates of cross products of period classes

In the coordinates of `H₂(F) ≅ ⋀²ℤ⁴` of the nearby torus `F = T_B × T_f`, the Pontryagin product
of the coordinate period classes `e_i, e_j` is the basis vector of the pair `(i, j)`
(`coordinates_product11_basis`), the product of two period classes is given by the `2 × 2` minors
(`coordinates_product11`), and the cross product `β × v` of base and angular period classes is
their Pontryagin product (`productF_crossProduct`). Hence the image of `β × v` in `H₂(F)` is the
mixed cycle `(0, β₀v₀, β₀v₁, β₁v₀, β₁v₁, 0)` (`productF_crossProduct_mixedCycle`), and the base and
angular subtori have coordinates `(1, 0, 0, 0, 0, 0)` and `(0, 0, 0, 0, 0, 1)`
(`baseIncl_topClass_coordinates`, `angularIncl_topClass_coordinates`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2 _root_.SingularChains _root_.SingularMayerVietoris _root_.RelativeSingularHomology

/-- The exterior coordinates of the Pontryagin product of two coordinate period classes. -/
theorem coordinates_product11_basis (k : Fin 6) :
    _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
      (_root_.PeriodTorusHigherHomologyPontryagin.product11 F
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 (Pi.single (LocalSystemMatrices.pairIndices k 0) 1))
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 (Pi.single (LocalSystemMatrices.pairIndices k 1) 1))) =
      Pi.single k 1 := by
  have h := _root_.PeriodTorusHigherHomology.coordinateTorusWedgeTwo_apply_ιMulti
    (PeriodTorusHigherHomologyExterior.latticeBasis ∘ LocalSystemMatrices.pairIndices k)
  rw [← PeriodTorusHigherHomologyExterior.squareBasis_apply] at h
  simp only [Function.comp_apply, PeriodTorusHigherHomologyExterior.latticeBasis,
    Pi.basisFun_apply] at h
  rw [← h]
  change PeriodTorusHigherHomologyExterior.squareCoordinates
    (_root_.PeriodTorusHigherHomology.coordinateTorusH2ExteriorEquiv
      (_root_.PeriodTorusHigherHomology.coordinateTorusWedgeTwo _)) = _
  rw [_root_.PeriodTorusHigherHomology.coordinateTorusH2ExteriorEquiv_wedge]
  funext j
  rw [PeriodTorusHigherHomologyExterior.squareCoordinates_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Pi.single_apply]
  by_cases h : j = k
  · simp [h]
  · simp [h, Ne.symm h]

theorem productF_eq_addition :
    (productF : C(TB × Tf, F)) =
      (_root_.PeriodTorusHigherHomologyPontryagin.additionMap F).comp (baseIncl.prodMap angularIncl) := by
  ext ⟨z, y⟩ i
  fin_cases i <;> simp [productF_apply, baseIncl, angularIncl,
    _root_.PeriodTorusHigherHomologyPontryagin.additionMap]

/-- The cross product `β × v` is the Pontryagin product of the base and angular period classes. -/
theorem productF_crossProduct (β v : L) :
    Hmap (productF : C(TB × Tf,F)) 2
      (_root_.SingularHomology.crossProductHomology TB Tf 1
        (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 β)
        (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 v)) =
      _root_.PeriodTorusHigherHomologyPontryagin.product11 F
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 (baseMatrix *ᵥ β))
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 (angularMatrix *ᵥ v)) := by
  rw [productF_eq_addition]
  change singularHomologyMap _ 2 _ = singularHomologyMap _ 2 _
  rw [_root_.SingularHomology.singularHomologyMap_comp_apply]
  congr 1
  have hn := _root_.SingularHomology.crossProductHomology_natural baseIncl angularIncl 1
    (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 β)
    (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 v)
  refine hn.trans ?_
  change _root_.SingularHomology.crossProductHomology F F 1
    (singularHomologyMap baseIncl 1 (_root_.PeriodTorusHigherHomology.coordinateH1 2 β))
    (singularHomologyMap angularIncl 1 (_root_.PeriodTorusHigherHomology.coordinateH1 2 v)) = _
  rw [← torusMatrixMap_baseMatrix, ← torusMatrixMap_angularMatrix, singularHomologyMap_one,
    _root_.PeriodTorusHigherHomology.coordinateH1_matrix_natural, _root_.PeriodTorusHigherHomology.coordinateH1_matrix_natural]

/-- The Pontryagin product of two period classes, in exterior coordinates: the minors of the pair
for the pair of coordinate indices `(0, 2)`. -/
theorem coordinates_product11 (a b : Fin 4 → ℤ) :
    _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
      (_root_.PeriodTorusHigherHomologyPontryagin.product11 F
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 a)
        (_root_.PeriodTorusHigherHomology.coordinateH1 4 b)) =
      LocalSystemMatrices.exteriorSquare (Matrix.of fun i j => (![a i, 0, b i, 0] : Fin 4 → ℤ) j) *ᵥ
        Pi.single 1 1 := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (![a i, 0, b i, 0] : Fin 4 → ℤ) j
  have ha : M *ᵥ Pi.single 0 1 = a := by
    funext i; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hb : M *ᵥ Pi.single 2 1 = b := by
    funext i; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hbasis := coordinates_product11_basis 1
  change _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
    (_root_.PeriodTorusHigherHomologyPontryagin.product11 F
      (_root_.PeriodTorusHigherHomology.coordinateH1 4 (Pi.single 0 1))
      (_root_.PeriodTorusHigherHomology.coordinateH1 4 (Pi.single 2 1))) = _ at hbasis
  conv_lhs => rw [← ha, ← hb]
  rw [← _root_.PeriodTorusHigherHomology.coordinateH1_matrix_natural, ← _root_.PeriodTorusHigherHomology.coordinateH1_matrix_natural, ← singularHomologyMap_one,
    ← _root_.PeriodTorusHigherHomologyPontryagin.product_natural _
      (_root_.PeriodTorusHigherHomology.torusMatrixMap_add M),
    _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates_matrix]
  rw [hbasis]


section MixedCycleClasses
open SingularHomology.ProjectiveLineCylinder

theorem projectiveLineClass_eq_positiveClass : projectiveLineClass = positiveClass := rfl

theorem productF_crossProduct_mixedCycle (β v : L) :
  Hmap (productF : C(TB × Tf,F)) 2
    (_root_.SingularHomology.crossProductHomology TB Tf 1
      (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 β)
      (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 v)) = mixedCycle β v := by
  apply _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates.injective
  rw [productF_crossProduct, mixedCycle, LinearEquiv.apply_symm_apply, coordinates_product11]
  rw [Matrix.mulVec_single_one]
  funext i
  simp only [Matrix.col_apply, LocalSystemMatrices.exteriorSquare, Matrix.det_fin_two,
    Matrix.submatrix_apply, Matrix.of_apply]
  fin_cases i <;>
    simp [LocalSystemMatrices.pairIndices, Matrix.mulVec, dotProduct, baseMatrix, angularMatrix,
      Fin.sum_univ_two]

theorem baseIncl_topClass_coordinates :
  _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
    (Hmap baseIncl 2 (_root_.PeriodTorusHigherHomology.productTorusTopClass 2)) = ![1,0,0,0,0,0] := by
  rw [_root_.PeriodTorusHigherHomology.productTorusTopClass_two,
    ← _root_.PeriodTorusHigherHomology.coordinateH1_single,
    ← _root_.PeriodTorusHigherHomology.coordinateH1_single]
  change _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
    (singularHomologyMap baseIncl 2 (_root_.PeriodTorusHigherHomologyPontryagin.product11 _
      (_root_.PeriodTorusHigherHomology.coordinateH1 2 (Pi.single 0 1))
      (_root_.PeriodTorusHigherHomology.coordinateH1 2 (Pi.single 1 1)))) = _
  rw [_root_.PeriodTorusHigherHomologyPontryagin.product_natural baseIncl
    (by rw [← torusMatrixMap_baseMatrix]; exact _root_.PeriodTorusHigherHomology.torusMatrixMap_add _),
    ← torusMatrixMap_baseMatrix, singularHomologyMap_one, _root_.PeriodTorusHigherHomology.coordinateH1_matrix_natural, _root_.PeriodTorusHigherHomology.coordinateH1_matrix_natural]
  have h := coordinates_product11_basis 0
  have e0 : baseMatrix *ᵥ Pi.single 0 1 = (Pi.single 0 1 : Fin 4 → ℤ) := by
    funext i; fin_cases i <;> simp [baseMatrix]
  have e1 : baseMatrix *ᵥ Pi.single 1 1 = (Pi.single 1 1 : Fin 4 → ℤ) := by
    funext i; fin_cases i <;> simp [baseMatrix]
  rw [e0, e1]
  exact h.trans (by funext i; fin_cases i <;> rfl)

theorem angularIncl_topClass_coordinates :
  _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
    (Hmap angularIncl 2 (_root_.PeriodTorusHigherHomology.productTorusTopClass 2)) = ![0,0,0,0,0,1] := by
  rw [_root_.PeriodTorusHigherHomology.productTorusTopClass_two,
    ← _root_.PeriodTorusHigherHomology.coordinateH1_single,
    ← _root_.PeriodTorusHigherHomology.coordinateH1_single]
  change _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates
    (singularHomologyMap angularIncl 2 (_root_.PeriodTorusHigherHomologyPontryagin.product11 _
      (_root_.PeriodTorusHigherHomology.coordinateH1 2 (Pi.single 0 1))
      (_root_.PeriodTorusHigherHomology.coordinateH1 2 (Pi.single 1 1)))) = _
  rw [_root_.PeriodTorusHigherHomologyPontryagin.product_natural angularIncl
    (by rw [← torusMatrixMap_angularMatrix]; exact _root_.PeriodTorusHigherHomology.torusMatrixMap_add _),
    ← torusMatrixMap_angularMatrix, singularHomologyMap_one, _root_.PeriodTorusHigherHomology.coordinateH1_matrix_natural, _root_.PeriodTorusHigherHomology.coordinateH1_matrix_natural]
  have h := coordinates_product11_basis 5
  have e0 : angularMatrix *ᵥ Pi.single 0 1 = (Pi.single 2 1 : Fin 4 → ℤ) := by
    funext i; fin_cases i <;> simp [angularMatrix]
  have e1 : angularMatrix *ᵥ Pi.single 1 1 = (Pi.single 3 1 : Fin 4 → ℤ) := by
    funext i; fin_cases i <;> simp [angularMatrix]
  rw [e0, e1]
  exact h.trans (by funext i; fin_cases i <;> rfl)

end MixedCycleClasses

end Geometry.Toric.A2
