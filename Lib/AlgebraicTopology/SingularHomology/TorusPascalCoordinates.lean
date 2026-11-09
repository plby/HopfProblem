/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.AlgebraicTopology.SingularCochains.TorusExterior

/-!
# Pascal coordinate subtori of the four-torus in lexicographic coordinates

For the four-torus the coordinate subtorus classes `coordinateTorusClass 4 b i` (`b = 1, 2, 3`),
indexed by the Pascal enumeration of the `b`-element subsets of the four coordinates, are the
basis vectors of the lexicographic coordinates of `H_b`, indexed by the reversed index
`Fin.rev i` and without signs: in degree one the period loop of the corresponding coordinate,
and in degrees two and three the Pontryagin products of the period loops of the reversed
lexicographic pair or triple (textbook P009b).
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace
open scoped Matrix
namespace PeriodTorusHigherHomology
open PeriodTorusHigherHomology PeriodTorusHigherHomologyExterior PeriodTorusHigherHomologyPontryagin

/-- The Pascal matrix sends the `a`-th basis vector to the `a`-th coordinate of the tuple. -/
private theorem coordinateTorusMatrix_mulVec_single (r b : ℕ) (i : Fin (r.choose b)) (a : Fin b) :
    coordinateTorusMatrix r b i *ᵥ (Pi.single a 1 : Fin b → ℤ) =
      Pi.single (SingularIntegralCohomology.coordinateEmbedding r b i a) 1 := by
  rw [SingularIntegralCohomology.coordinateTorusMatrix_eq]
  funext j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem pascal_one (i : Fin ((4 : ℕ).choose 1)) :
    SingularIntegralCohomology.coordinateEmbedding 4 1 i 0 = Fin.rev i := by
  have h : ∀ j : Fin 4, SingularIntegralCohomology.coordinateEmbedding 4 1 j 0 = Fin.rev j := by
    decide
  exact h i

private theorem pascal_two (i : Fin ((4 : ℕ).choose 2)) (a : Fin 2) :
    SingularIntegralCohomology.coordinateEmbedding 4 2 i a =
      LocalSystemMatrices.pairIndices (Fin.rev i) a := by
  revert i a; decide

private theorem pascal_three (i : Fin ((4 : ℕ).choose 3)) (a : Fin 3) :
    SingularIntegralCohomology.coordinateEmbedding 4 3 i a =
      LocalSystemMatrices.tripleIndices (Fin.rev i) a := by
  revert i a; decide

/-- Degree 1: the Pascal class is the period loop of the reversed coordinate. -/
theorem coordinateTorusClass_one_eq (i : Fin ((4 : ℕ).choose 1)) :
    coordinateTorusClass 4 1 i = ((coordinateH1Equiv 4).symm).symm (Pi.single (Fin.rev i) 1) := by
  rw [coordinateTorusClass, coordinateTorusMap_eq_torusMatrixMap, productTorusTopClass_one,
    SingularMayerVietoris.singularHomologyMap_one, torusMatrixMap_coordinatePeriodHomology,
    coordinateTorusMatrix_mulVec_single, pascal_one]
  exact (coordinateH1_apply 4 _).symm

/-- Degree 2: the Pascal class is the Pontryagin product of the two period loops of the
reversed lexicographic pair, i.e. the reversed lexicographic basis vector. -/
theorem coordinateTorusClass_two_eq (i : Fin ((4 : ℕ).choose 2)) :
    coordinateTorusClass 4 2 i = coordinateTorusH2Coordinates.symm (Pi.single (Fin.rev i) 1) := by
  rw [LinearEquiv.eq_symm_apply, coordinateTorusClass, coordinateTorusMap_eq_torusMatrixMap,
    productTorusTopClass_two, product_natural _ (torusMatrixMap_add _) 1,
    SingularMayerVietoris.singularHomologyMap_one, torusMatrixMap_coordinatePeriodHomology,
    torusMatrixMap_coordinatePeriodHomology, coordinateTorusMatrix_mulVec_single,
    coordinateTorusMatrix_mulVec_single, pascal_two, pascal_two]
  have h := coordinateTorusWedgeTwo_apply_ιMulti_periodLoops
    (latticeBasis ∘ LocalSystemMatrices.pairIndices (Fin.rev i))
  rw [← squareBasis_apply] at h
  simp only [Function.comp_apply, latticeBasis, Pi.basisFun_apply] at h
  rw [← h, coordinateTorusH2Coordinates, LinearEquiv.trans_apply, coordinateTorusH2ExteriorEquiv_wedge,
    squareCoordinates, Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_eq_pi_single]

/-- Degree 3: the same with the triple Pontryagin product. -/
theorem coordinateTorusClass_three_eq (i : Fin ((4 : ℕ).choose 3)) :
    coordinateTorusClass 4 3 i = coordinateTorusH3Coordinates.symm (Pi.single (Fin.rev i) 1) := by
  rw [LinearEquiv.eq_symm_apply, coordinateTorusClass, coordinateTorusMap_eq_torusMatrixMap,
    productTorusTopClass_three, tripleProduct_natural _ (torusMatrixMap_add _),
    SingularMayerVietoris.singularHomologyMap_one, torusMatrixMap_coordinatePeriodHomology,
    torusMatrixMap_coordinatePeriodHomology, torusMatrixMap_coordinatePeriodHomology,
    coordinateTorusMatrix_mulVec_single, coordinateTorusMatrix_mulVec_single,
    coordinateTorusMatrix_mulVec_single, pascal_three, pascal_three, pascal_three]
  have h := coordinateTorusWedgeThree_apply_ιMulti_periodLoops
    (latticeBasis ∘ LocalSystemMatrices.tripleIndices (Fin.rev i))
  rw [← cubeBasis_apply] at h
  simp only [Function.comp_apply, latticeBasis, Pi.basisFun_apply] at h
  rw [← h, coordinateTorusH3Coordinates, LinearEquiv.trans_apply, coordinateTorusH3ExteriorEquiv_wedge,
    cubeCoordinates, Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_eq_pi_single]


end PeriodTorusHigherHomology
