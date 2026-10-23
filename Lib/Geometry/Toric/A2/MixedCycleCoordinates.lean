/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.HomologySurjectivity
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.AlgebraicTopology.SingularHomology.CrossProduct.Naturality

/-!
# Exterior coordinates of cross products of period classes

In the coordinates of `H₂(F) ≅ ⋀²ℤ⁴` of the nearby torus `F = T_B × T_f`, the Pontryagin product
of the coordinate period classes `e_i, e_j` is the basis vector of the pair `(i, j)`
(`coordinates_product11_basis`), the product of two period classes is given by the `2 × 2` minors
(`coordinates_product11`), and the cross product `β × v` of base and angular period classes is
their Pontryagin product (`productF_crossProduct`).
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

end Geometry.Toric.A2
