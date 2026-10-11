/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Hopf.Proof.LCP.IntegralHomology

/-!
# Finite-cap coordinates in degrees two and three

This CHARGED module derives the cap-adapted coordinate formulas used by the finite
specialization maps.  In particular, it records both correction terms that cannot be dropped:
the degree-two shear and the degree-three orientation unit.  It computes no sheaf stalk or Leray
page.
-/

noncomputable section



namespace W4W1.CenterHigherFiniteCoordinates

private abbrev T3 := PeriodTorusHigherHomology.ProductTorus 3
private abbrev CT := PeriodTorusHigherHomology.CircleTopology.Circle

private theorem unsplit_h2_section_basis (i : Fin 3) :
    PeriodTorusHigherHomology.coordinateTorusH2Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 2
          (PeriodTorusHigherHomology.circleSectionHomology T3 2
            (Elliptic.HigherHomology.torusH2Coordinates.symm (Pi.single i 1)))) =
      Pi.single (Fin.natAdd 3 i) 1 := by
  rw [Elliptic.HigherHomology.torusH2Coordinates_symm_basis,
    PeriodTorusHigherHomology.circleSectionHomology, ← LinearMap.comp_apply,
    ← PeriodTorusHigherHomology.singularHomologyMap_comp]
  change PeriodTorusHigherHomology.coordinateTorusH2Coordinates
      (SingularMayerVietoris.singularHomologyMap
        (PeriodTorusHigherHomology.torusTailMap 3) 2
        (PeriodTorusHigherHomologyPontryagin.product11 T3
          (SingularChains.loopHomologyClass
            (PeriodTorusHigherHomology.coordinatePeriodLoop 3
              (Pi.single (Elliptic.HigherHomology.fibrePair i 0) 1)))
          (SingularChains.loopHomologyClass
            (PeriodTorusHigherHomology.coordinatePeriodLoop 3
              (Pi.single (Elliptic.HigherHomology.fibrePair i 1) 1))))) = _
  rw [PeriodTorusHigherHomologyPontryagin.product_natural
      (PeriodTorusHigherHomology.torusTailMap 3)
      (PeriodTorusHigherHomology.torusTailMap_add 3) 1,
    PeriodTorusHigherHomology.torusTailMap_coordinatePeriodHomology,
    PeriodTorusHigherHomology.torusTailMap_coordinatePeriodHomology]
  have hshift (k : Fin 3) :
      (Fin.cons 0 (Pi.single k 1) : Fin 4 → ℤ) = Pi.single k.succ 1 := by
    ext l
    fin_cases k <;> fin_cases l <;> rfl
  rw [hshift, hshift]
  fin_cases i
  · simpa [Elliptic.HigherHomology.fibrePair,
      PeriodTorusTypeOneOne.coefficientPair] using
      PeriodTorusCohomologyCup.coordinateTorusH2Coordinates_basis_pair 3
  · simpa [Elliptic.HigherHomology.fibrePair,
      PeriodTorusTypeOneOne.coefficientPair] using
      PeriodTorusCohomologyCup.coordinateTorusH2Coordinates_basis_pair 4
  · simpa [Elliptic.HigherHomology.fibrePair,
      PeriodTorusTypeOneOne.coefficientPair] using
      PeriodTorusCohomologyCup.coordinateTorusH2Coordinates_basis_pair 5

private theorem torusH2_sum_basis
    (u : SingularMayerVietoris.SingularHomology T3 2) :
    ∑ i : Fin 3, (Elliptic.HigherHomology.torusH2Coordinates u i) •
        Elliptic.HigherHomology.torusH2Coordinates.symm (Pi.single i 1) = u := by
  apply Elliptic.HigherHomology.torusH2Coordinates.injective
  ext k
  simp [Pi.single_apply]

private theorem unsplit_h2_section
    (u : SingularMayerVietoris.SingularHomology T3 2) :
    PeriodTorusHigherHomology.coordinateTorusH2Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 2
          (PeriodTorusHigherHomology.circleSectionHomology T3 2 u)) =
      ![0, 0, 0,
        Elliptic.HigherHomology.torusH2Coordinates u 0,
        Elliptic.HigherHomology.torusH2Coordinates u 1,
        Elliptic.HigherHomology.torusH2Coordinates u 2] := by
  conv_lhs => rw [← torusH2_sum_basis u]
  simp only [map_sum, map_zsmul, unsplit_h2_section_basis]
  ext k
  fin_cases k <;> simp [Pi.single_apply, Fin.sum_univ_succ]

private theorem unsplit_h2_cross_basis (i : Fin 3) :
    PeriodTorusHigherHomology.coordinateTorusH2Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 2
          (PeriodTorusHigherHomology.positiveCircleCross T3 1
            (Elliptic.HigherHomology.torusH1Equiv.symm (Pi.single i 1)))) =
      Pi.single (Fin.castAdd 3 i) 1 := by
  rw [PeriodTorusHigherHomology.torusSplit_positiveCircleCross,
    PeriodTorusHigherHomology.torusHeadCircleMap_positiveHomology,
    Elliptic.HigherHomology.torusH1Equiv_symm_apply_loop,
    PeriodTorusHigherHomology.torusTailMap_coordinatePeriodHomology]
  have hshift (k : Fin 3) :
      (Fin.cons 0 (Pi.single k 1) : Fin 4 → ℤ) = Pi.single k.succ 1 := by
    ext l
    fin_cases k <;> fin_cases l <;> rfl
  rw [hshift]
  fin_cases i
  · simpa [PeriodTorusTypeOneOne.coefficientPair] using
      PeriodTorusCohomologyCup.coordinateTorusH2Coordinates_basis_pair 0
  · simpa [PeriodTorusTypeOneOne.coefficientPair] using
      PeriodTorusCohomologyCup.coordinateTorusH2Coordinates_basis_pair 1
  · simpa [PeriodTorusTypeOneOne.coefficientPair] using
      PeriodTorusCohomologyCup.coordinateTorusH2Coordinates_basis_pair 2

private theorem torusH1_sum_basis
    (v : SingularMayerVietoris.SingularHomology T3 1) :
    ∑ i : Fin 3, (Elliptic.HigherHomology.torusH1Equiv v i) •
        Elliptic.HigherHomology.torusH1Equiv.symm (Pi.single i 1) = v := by
  apply Elliptic.HigherHomology.torusH1Equiv.injective
  ext k
  simp [Pi.single_apply]

private theorem unsplit_h2_cross
    (v : SingularMayerVietoris.SingularHomology T3 1) :
    PeriodTorusHigherHomology.coordinateTorusH2Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 2
          (PeriodTorusHigherHomology.positiveCircleCross T3 1 v)) =
      ![Elliptic.HigherHomology.torusH1Equiv v 0,
        Elliptic.HigherHomology.torusH1Equiv v 1,
        Elliptic.HigherHomology.torusH1Equiv v 2, 0, 0, 0] := by
  conv_lhs => rw [← torusH1_sum_basis v]
  simp only [map_sum, map_zsmul, unsplit_h2_cross_basis]
  ext k
  fin_cases k <;> simp [Pi.single_apply, Fin.sum_univ_succ]

private theorem test_h2
    (u : SingularMayerVietoris.SingularHomology T3 2)
    (v : SingularMayerVietoris.SingularHomology T3 1) :
    PeriodTorusHigherHomology.coordinateTorusH2Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 2
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1).symm (u, v))) =
      ![Elliptic.HigherHomology.torusH1Equiv v 0,
        Elliptic.HigherHomology.torusH1Equiv v 1,
        Elliptic.HigherHomology.torusH1Equiv v 2,
        Elliptic.HigherHomology.torusH2Coordinates u 0,
        Elliptic.HigherHomology.torusH2Coordinates u 1,
        Elliptic.HigherHomology.torusH2Coordinates u 2] := by
  rw [PeriodTorusHigherHomology.circleProductHomologyEquiv_symm_eq_section_add_cross,
    map_add]
  rw [map_add, unsplit_h2_section, unsplit_h2_cross]
  ext k
  fin_cases k <;> simp

private theorem unsplit_h2_coordinates
    (b : SingularMayerVietoris.SingularHomology (CT × T3) 2) :
    PeriodTorusHigherHomology.coordinateTorusH2Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 2 b) =
      ![Elliptic.HigherHomology.torusH1Equiv
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).2) 0,
        Elliptic.HigherHomology.torusH1Equiv
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).2) 1,
        Elliptic.HigherHomology.torusH1Equiv
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).2) 2,
        Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).1) 0,
        Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).1) 1,
        Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).1) 2] := by
  simpa only [Prod.eta, LinearEquiv.symm_apply_apply] using
    test_h2
      (PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).1
      (PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).2

private theorem unsplit_h3_section_one :
    PeriodTorusHigherHomology.coordinateTorusH3Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 3
          (PeriodTorusHigherHomology.circleSectionHomology T3 3
            (Elliptic.HigherHomology.torusH3Coordinates.symm 1))) =
      Pi.single 3 1 := by
  simpa [PeriodFamily.Boundary.EllipticCapKernelWang.splitFibreInputThree] using
    PeriodFamily.Boundary.EllipticCapKernelWang.splitThree_fibre_unsplit_coordinates

private theorem torusH3_smul_basis
    (u : SingularMayerVietoris.SingularHomology T3 3) :
    (Elliptic.HigherHomology.torusH3Coordinates u) •
        Elliptic.HigherHomology.torusH3Coordinates.symm 1 = u := by
  apply Elliptic.HigherHomology.torusH3Coordinates.injective
  simp

private theorem unsplit_h3_section
    (u : SingularMayerVietoris.SingularHomology T3 3) :
    PeriodTorusHigherHomology.coordinateTorusH3Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 3
          (PeriodTorusHigherHomology.circleSectionHomology T3 3 u)) =
      ![0, 0, 0, Elliptic.HigherHomology.torusH3Coordinates u] := by
  conv_lhs => rw [← torusH3_smul_basis u]
  simp only [map_zsmul, unsplit_h3_section_one]
  ext k
  fin_cases k <;> simp

private theorem unsplit_h3_cross_basis (i : Fin 3) :
    PeriodTorusHigherHomology.coordinateTorusH3Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 3
          (PeriodTorusHigherHomology.positiveCircleCross T3 2
            (Elliptic.HigherHomology.torusH2Coordinates.symm (Pi.single i 1)))) =
      Pi.single (Fin.castAdd 1 i) 1 := by
  rw [PeriodTorusHigherHomology.torusSplit_positiveCircleCross,
    PeriodTorusHigherHomology.torusHeadCircleMap_positiveHomology,
    Elliptic.HigherHomology.torusH2Coordinates_symm_basis]
  change
    PeriodTorusHigherHomology.coordinateTorusH3Coordinates
      (PeriodTorusHigherHomologyPontryagin.product
        (PeriodTorusHigherHomology.ProductTorus 4) 2 _
        (SingularMayerVietoris.singularHomologyMap
          (PeriodTorusHigherHomology.torusTailMap 3) 2
          (PeriodTorusHigherHomologyPontryagin.product
            (PeriodTorusHigherHomology.ProductTorus 3) 1 _ _))) = _
  rw [PeriodTorusHigherHomologyPontryagin.product_natural
      (PeriodTorusHigherHomology.torusTailMap 3)
      (PeriodTorusHigherHomology.torusTailMap_add 3) 1,
    PeriodTorusHigherHomology.torusTailMap_coordinatePeriodHomology,
    PeriodTorusHigherHomology.torusTailMap_coordinatePeriodHomology]
  have hshift (k : Fin 3) :
      (Fin.cons 0 (Pi.single k 1) : Fin 4 → ℤ) = Pi.single k.succ 1 := by
    ext l
    fin_cases k <;> fin_cases l <;> rfl
  rw [hshift, hshift]
  fin_cases i
  · simpa [LocalSystemMatrices.tripleIndices,
      Elliptic.HigherHomology.fibrePair] using
      PeriodFamily.Boundary.EllipticCapKernelWang.splitThree_basis_coordinates 0
  · simpa [LocalSystemMatrices.tripleIndices,
      Elliptic.HigherHomology.fibrePair] using
      PeriodFamily.Boundary.EllipticCapKernelWang.splitThree_basis_coordinates 1
  · simpa [LocalSystemMatrices.tripleIndices,
      Elliptic.HigherHomology.fibrePair] using
      PeriodFamily.Boundary.EllipticCapKernelWang.splitThree_basis_coordinates 2

private theorem unsplit_h3_cross
    (v : SingularMayerVietoris.SingularHomology T3 2) :
    PeriodTorusHigherHomology.coordinateTorusH3Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 3
          (PeriodTorusHigherHomology.positiveCircleCross T3 2 v)) =
      ![Elliptic.HigherHomology.torusH2Coordinates v 0,
        Elliptic.HigherHomology.torusH2Coordinates v 1,
        Elliptic.HigherHomology.torusH2Coordinates v 2, 0] := by
  conv_lhs => rw [← torusH2_sum_basis v]
  simp only [map_sum, map_zsmul, unsplit_h3_cross_basis]
  ext k
  fin_cases k <;> simp [Pi.single_apply, Fin.sum_univ_succ]

private theorem test_h3
    (u : SingularMayerVietoris.SingularHomology T3 3)
    (v : SingularMayerVietoris.SingularHomology T3 2) :
    PeriodTorusHigherHomology.coordinateTorusH3Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 3
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2).symm (u, v))) =
      ![Elliptic.HigherHomology.torusH2Coordinates v 0,
        Elliptic.HigherHomology.torusH2Coordinates v 1,
        Elliptic.HigherHomology.torusH2Coordinates v 2,
        Elliptic.HigherHomology.torusH3Coordinates u] := by
  rw [PeriodTorusHigherHomology.circleProductHomologyEquiv_symm_eq_section_add_cross,
    map_add]
  rw [map_add, unsplit_h3_section, unsplit_h3_cross]
  ext k
  fin_cases k <;> simp

private theorem unsplit_h3_coordinates
    (b : SingularMayerVietoris.SingularHomology (CT × T3) 3) :
    PeriodTorusHigherHomology.coordinateTorusH3Coordinates
        (SingularMayerVietoris.singularHomologyMap
          ((PeriodTorusHigherHomology.productTorusSuccHomeomorph 3).symm :
            C(CT × T3, PeriodTorusHigherHomology.ProductTorus 4)) 3 b) =
      ![Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2 b).2) 0,
        Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2 b).2) 1,
        Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2 b).2) 2,
        Elliptic.HigherHomology.torusH3Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2 b).1)] := by
  simpa only [Prod.eta, LinearEquiv.symm_apply_apply] using
    test_h3
      (PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2 b).1
      (PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2 b).2

private theorem h2_matrix_common (j : Elliptic.Kind) (y : Fin 6 → ℤ) :
    6 *
          Matrix.mulVec (LocalSystemMatrices.exteriorSquare
              (Elliptic.HigherHomology.twistBasisMatrix j)) y 2 +
        Matrix.mulVec (LocalSystemMatrices.exteriorSquare
              (Elliptic.HigherHomology.twistBasisMatrix j)) y 3 =
      y 3 + j.twist 1 *
        Elliptic.HigherHomology.fibreCoinvariantCoordinate j ![y 0, y 1, y 2] := by
  cases j
  · have h : LocalSystemMatrices.exteriorSquare
        (Elliptic.HigherHomology.twistBasisMatrix .three) =
        !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0;
          4, 2, 0, 1, 0, 0; 0, 0, 2, 0, 1, 0; 0, 0, -4, 0, 0, 1] := by
      decide
    rw [h]
    simp [Elliptic.HigherHomology.fibreCoinvariantCoordinate,
      Elliptic.Kind.twist, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ε]
    ring
  · have h : LocalSystemMatrices.exteriorSquare
        (Elliptic.HigherHomology.twistBasisMatrix .four) =
        !![-1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0;
          -3, -3, 0, 1, 0, 0; 0, 0, -3, 0, 1, 0; 0, 0, 3, 0, 0, 1] := by
      decide
    rw [h]
    simp [Elliptic.HigherHomology.fibreCoinvariantCoordinate,
      Elliptic.Kind.twist, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ε']
    ring

private theorem h2_matrix_second_common (j : Elliptic.Kind) (y : Fin 6 → ℤ) :
    Elliptic.HigherHomology.fibreCoinvariantCoordinate j ![y 0, y 1, y 2] =
      γ j.twist * Elliptic.HigherHomology.fibreCoinvariantCoordinate j
        ![Matrix.mulVec (LocalSystemMatrices.exteriorSquare
              (Elliptic.HigherHomology.twistBasisMatrix j)) y 0,
          Matrix.mulVec (LocalSystemMatrices.exteriorSquare
              (Elliptic.HigherHomology.twistBasisMatrix j)) y 1,
          Matrix.mulVec (LocalSystemMatrices.exteriorSquare
              (Elliptic.HigherHomology.twistBasisMatrix j)) y 2] := by
  cases j
  · have h : LocalSystemMatrices.exteriorSquare
        (Elliptic.HigherHomology.twistBasisMatrix .three) =
        !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0;
          4, 2, 0, 1, 0, 0; 0, 0, 2, 0, 1, 0; 0, 0, -4, 0, 0, 1] := by
      decide
    rw [h]
    simp [Elliptic.HigherHomology.fibreCoinvariantCoordinate, Elliptic.Kind.twist,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, γ, ε]
  · have h : LocalSystemMatrices.exteriorSquare
        (Elliptic.HigherHomology.twistBasisMatrix .four) =
        !![-1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0;
          -3, -3, 0, 1, 0, 0; 0, 0, -3, 0, 1, 0; 0, 0, 3, 0, 0, 1] := by
      decide
    rw [h]
    simp [Elliptic.HigherHomology.fibreCoinvariantCoordinate, Elliptic.Kind.twist,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, γ, ε']
    ring

private theorem h3_matrix_common (j : Elliptic.Kind) (y : Fin 4 → ℤ) :
    y 0 = γ j.twist *
      Matrix.mulVec (LocalSystemMatrices.exteriorCube
        (Elliptic.HigherHomology.twistBasisMatrix j)) y 0 := by
  cases j
  · have h : LocalSystemMatrices.exteriorCube
        (Elliptic.HigherHomology.twistBasisMatrix .three) =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 4, 2, 1] := by
      decide
    rw [h]
    simp [Elliptic.Kind.twist, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, γ, ε]
  · have h : LocalSystemMatrices.exteriorCube
        (Elliptic.HigherHomology.twistBasisMatrix .four) =
        !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, -3, -3, 1] := by
      decide
    rw [h]
    simp [Elliptic.Kind.twist, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, γ, ε']

abbrev NearbyH2X := SingularMayerVietoris.SingularHomology RealTorus₄ 2
abbrev NearbyH3X := SingularMayerVietoris.SingularHomology RealTorus₄ 3

def finiteSourceCoordinatesTwoX (j : Elliptic.Kind) : NearbyH2X →ₗ[ℤ] (Fin 2 → ℤ) :=
  let p := (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  PeriodTorusHigherHomology.intLinearMapOfAddHom
    { toFun := fun a ↦ Elliptic.HigherHomology.periodDeckCoinvariantsH2Equiv j p
        (Submodule.Quotient.mk
          (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 2 a))
      map_zero' := by simp
      map_add' := by simp }

def finiteSourceCoordinatesThreeX (j : Elliptic.Kind) : NearbyH3X →ₗ[ℤ] (Fin 2 → ℤ) :=
  let p := (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  PeriodTorusHigherHomology.intLinearMapOfAddHom
    { toFun := fun a ↦ Elliptic.HigherHomology.periodDeckCoinvariantsH3Equiv j p
        (Submodule.Quotient.mk
          (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 3 a))
      map_zero' := by simp
      map_add' := by simp }

private theorem periodCircle_central_two (j : Elliptic.Kind) (a : NearbyH2X) :
    Elliptic.HigherHomology.periodCircleHomologyEquiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 1
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 2 a) =
      PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1
        (PeriodTorusHigherHomology.homeomorphHomologyEquiv
          (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 2 a) := by
  change
    PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1
        (PeriodTorusHigherHomology.homeomorphHomologyEquiv
          (Elliptic.HigherHomology.splitPeriodTorusHomeomorph j
            (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val) 2
          (PeriodTorusHigherHomology.homeomorphHomologyEquiv
            (Elliptic.flatTorusPeriodHomeomorph
              (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val) 2 a)) = _
  congr 1
  have h := LinearMap.congr_fun
    (PeriodTorusHigherHomology.singularHomologyMap_comp
      (↑(Elliptic.flatTorusPeriodHomeomorph
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val) :
          C(RealTorus₄,
            (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val.Torus))
      (↑(Elliptic.HigherHomology.splitPeriodTorusHomeomorph j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val) :
          C((SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val.Torus,
            CT × T3)) 2) a
  rw [PeriodFamily.Boundary.EllipticTopFibre.splitPeriod_comp_flatPeriod] at h
  exact h.symm

private theorem periodCircle_central_three (j : Elliptic.Kind) (a : NearbyH3X) :
    Elliptic.HigherHomology.periodCircleHomologyEquiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 2
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 3 a) =
      PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2
        (PeriodTorusHigherHomology.homeomorphHomologyEquiv
          (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 3 a) := by
  change
    PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2
        (PeriodTorusHigherHomology.homeomorphHomologyEquiv
          (Elliptic.HigherHomology.splitPeriodTorusHomeomorph j
            (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val) 3
          (PeriodTorusHigherHomology.homeomorphHomologyEquiv
            (Elliptic.flatTorusPeriodHomeomorph
              (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val) 3 a)) = _
  congr 1
  have h := LinearMap.congr_fun
    (PeriodTorusHigherHomology.singularHomologyMap_comp
      (↑(Elliptic.flatTorusPeriodHomeomorph
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val) :
          C(RealTorus₄,
            (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val.Torus))
      (↑(Elliptic.HigherHomology.splitPeriodTorusHomeomorph j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val) :
          C((SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val.Torus,
            CT × T3)) 3) a
  rw [PeriodFamily.Boundary.EllipticTopFibre.splitPeriod_comp_flatPeriod] at h
  exact h.symm

theorem finiteSourceTwo_zero_formula (j : Elliptic.Kind) (a : NearbyH2X) :
    finiteSourceCoordinatesTwoX j a 0 =
      Elliptic.HigherHomology.torusH2Coordinates
        ((PeriodTorusHigherHomology.circleProductHomologyEquiv
          (PeriodTorusHigherHomology.ProductTorus 3) 1
          (PeriodTorusHigherHomology.homeomorphHomologyEquiv
            (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 2 a)).1) 0 := by
  simp [finiteSourceCoordinatesTwoX, periodCircle_central_two]
  rfl

theorem finiteSourceTwo_one_formula (j : Elliptic.Kind) (a : NearbyH2X) :
    finiteSourceCoordinatesTwoX j a 1 =
      Elliptic.HigherHomology.fibreCoinvariantCoordinate j
        (Elliptic.HigherHomology.torusH1Equiv
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv
            (PeriodTorusHigherHomology.ProductTorus 3) 1
            (PeriodTorusHigherHomology.homeomorphHomologyEquiv
              (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 2 a)).2)) := by
  simp [finiteSourceCoordinatesTwoX, periodCircle_central_two,
    PeriodTorusHigherHomology.circleProductHomologyEquiv_apply,
    PeriodTorusHigherHomology.circleBoundary_apply]
  rfl

private theorem finiteSourceThree_one_formula (j : Elliptic.Kind) (a : NearbyH3X) :
    finiteSourceCoordinatesThreeX j a 1 =
      Elliptic.HigherHomology.torusH2Coordinates
        ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2
          (PeriodTorusHigherHomology.homeomorphHomologyEquiv
            (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 3 a)).2) 0 := by
  simp [finiteSourceCoordinatesThreeX, periodCircle_central_three,
    PeriodTorusHigherHomology.circleProductHomologyEquiv_apply,
    PeriodTorusHigherHomology.circleBoundary_apply]
  rfl

theorem finiteSourceTwo_common_formula (j : Elliptic.Kind) (a : NearbyH2X) :
    finiteSourceCoordinatesTwoX j a 0 +
        j.twist 1 * finiteSourceCoordinatesTwoX j a 1 =
      6 * PeriodFamily.FlatTorus.singularH2Coordinates a 2 +
        PeriodFamily.FlatTorus.singularH2Coordinates a 3 := by
  let b := PeriodTorusHigherHomology.homeomorphHomologyEquiv
    (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 2 a
  have hback :
      SingularMayerVietoris.singularHomologyMap
          ((Elliptic.HigherHomology.splitFlatTorusHomeomorph j).symm : C(CT × T3, RealTorus₄))
          2 b = a := by
    exact (PeriodTorusHigherHomology.homeomorphHomologyEquiv
      (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 2).symm_apply_apply a
  have hinv :=
    PeriodFamily.Boundary.EllipticCapKernelWang.splitFlat_inverse_h2_coordinates j b
  rw [hback, unsplit_h2_coordinates] at hinv
  let y : Fin 6 → ℤ :=
    ![Elliptic.HigherHomology.torusH1Equiv
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).2) 0,
      Elliptic.HigherHomology.torusH1Equiv
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).2) 1,
      Elliptic.HigherHomology.torusH1Equiv
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).2) 2,
      Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).1) 0,
      Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).1) 1,
      Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).1) 2]
  have h := h2_matrix_common j y
  change PeriodFamily.FlatTorus.singularH2Coordinates a =
      Matrix.mulVec (LocalSystemMatrices.exteriorSquare
        (Elliptic.HigherHomology.twistBasisMatrix j)) y at hinv
  rw [← hinv] at h
  rw [finiteSourceTwo_zero_formula, finiteSourceTwo_one_formula]
  exact h.symm

theorem finiteSourceTwo_second_exact (j : Elliptic.Kind) (a : NearbyH2X) :
    finiteSourceCoordinatesTwoX j a 1 =
      γ j.twist * Elliptic.HigherHomology.fibreCoinvariantCoordinate j
        ![PeriodFamily.FlatTorus.singularH2Coordinates a 0,
          PeriodFamily.FlatTorus.singularH2Coordinates a 1,
          PeriodFamily.FlatTorus.singularH2Coordinates a 2] := by
  let b := PeriodTorusHigherHomology.homeomorphHomologyEquiv
    (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 2 a
  have hback :
      SingularMayerVietoris.singularHomologyMap
          ((Elliptic.HigherHomology.splitFlatTorusHomeomorph j).symm : C(CT × T3, RealTorus₄))
          2 b = a := by
    exact (PeriodTorusHigherHomology.homeomorphHomologyEquiv
      (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 2).symm_apply_apply a
  have hinv :=
    PeriodFamily.Boundary.EllipticCapKernelWang.splitFlat_inverse_h2_coordinates j b
  rw [hback, unsplit_h2_coordinates] at hinv
  let y : Fin 6 → ℤ :=
    ![Elliptic.HigherHomology.torusH1Equiv
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).2) 0,
      Elliptic.HigherHomology.torusH1Equiv
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).2) 1,
      Elliptic.HigherHomology.torusH1Equiv
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).2) 2,
      Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).1) 0,
      Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).1) 1,
      Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 1 b).1) 2]
  have h := h2_matrix_second_common j y
  change PeriodFamily.FlatTorus.singularH2Coordinates a =
      Matrix.mulVec (LocalSystemMatrices.exteriorSquare
        (Elliptic.HigherHomology.twistBasisMatrix j)) y at hinv
  rw [← hinv] at h
  rw [finiteSourceTwo_one_formula]
  exact h

theorem finiteSourceThree_common_formula (j : Elliptic.Kind) (a : NearbyH3X) :
    finiteSourceCoordinatesThreeX j a 1 =
      γ j.twist * PeriodFamily.FlatTorus.singularH3Coordinates a 0 := by
  let b := PeriodTorusHigherHomology.homeomorphHomologyEquiv
    (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 3 a
  have hback :
      SingularMayerVietoris.singularHomologyMap
          ((Elliptic.HigherHomology.splitFlatTorusHomeomorph j).symm : C(CT × T3, RealTorus₄))
          3 b = a := by
    exact (PeriodTorusHigherHomology.homeomorphHomologyEquiv
      (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 3).symm_apply_apply a
  have hinv :=
    PeriodFamily.Boundary.EllipticCapKernelWang.splitFlat_inverse_h3_coordinates j b
  rw [hback, unsplit_h3_coordinates] at hinv
  let y : Fin 4 → ℤ :=
    ![Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2 b).2) 0,
      Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2 b).2) 1,
      Elliptic.HigherHomology.torusH2Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2 b).2) 2,
      Elliptic.HigherHomology.torusH3Coordinates
          ((PeriodTorusHigherHomology.circleProductHomologyEquiv T3 2 b).1)]
  have h := h3_matrix_common j y
  change PeriodFamily.FlatTorus.singularH3Coordinates a =
      Matrix.mulVec (LocalSystemMatrices.exteriorCube
        (Elliptic.HigherHomology.twistBasisMatrix j)) y at hinv
  rw [← hinv] at h
  rw [finiteSourceThree_one_formula]
  exact h

theorem requested_h2_bare_second_formula_is_false :
    let a : NearbyH2X :=
      PeriodFamily.FlatTorus.singularH2Coordinates.symm (Pi.single 0 1)
    finiteSourceCoordinatesTwoX .three a 1 ≠
      6 * PeriodFamily.FlatTorus.singularH2Coordinates a 2 +
        PeriodFamily.FlatTorus.singularH2Coordinates a 3 := by
  dsimp only
  rw [finiteSourceTwo_second_exact]
  simp [Elliptic.Kind.twist, γ, ε,
    Elliptic.HigherHomology.fibreCoinvariantCoordinate]

theorem requested_h3_unsigned_formula_is_false :
    let a : NearbyH3X :=
      PeriodFamily.FlatTorus.singularH3Coordinates.symm (Pi.single 0 1)
    finiteSourceCoordinatesThreeX .four a 1 ≠
      PeriodFamily.FlatTorus.singularH3Coordinates a 0 := by
  dsimp only
  rw [finiteSourceThree_common_formula]
  simp [Elliptic.Kind.twist, γ, ε']

end W4W1.CenterHigherFiniteCoordinates
