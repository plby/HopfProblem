/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.LinearAlgebra.Dual.TriangularRankTwo
import W4W1.CenterHigherFiniteCoordinates

/-!
# Actual finite specialization in degrees two and three

This CHARGED module computes the integral homology maps from the nearby four-torus to the two
finite elliptic fillings.  It factors those maps through the cap coinvariants, keeps the essential
degree-two shear and degree-three orientation unit explicit, and determines the resulting extension
lattices of the paper's common characters.

The results concern the actual finite-filling homology maps and their algebraic duals.  They do not
identify a higher-direct-image stalk, prove proper base change, or construct a sheaf-level
generization map.
-/

noncomputable section



namespace W4W1.CenterHigherFiniteSpecialization

abbrev Vec2 := Fin 2 → ℤ
abbrev NearbyH2 := SingularMayerVietoris.SingularHomology RealTorus₄ 2
abbrev NearbyH3 := SingularMayerVietoris.SingularHomology RealTorus₄ 3

abbrev FiniteFillingH2 (j : Elliptic.Kind) :=
  SingularMayerVietoris.SingularHomology
    (SpecialPeriods.Threefold.localPiece (Option.some (Option.some j))) 2

abbrev FiniteFillingH3 (j : Elliptic.Kind) :=
  SingularMayerVietoris.SingularHomology
    (SpecialPeriods.Threefold.localPiece (Option.some (Option.some j))) 3

/-- The actual degree-two map from the nearby torus to a finite filling. -/
def finiteSpecializationTwo (j : Elliptic.Kind) : NearbyH2 →ₗ[ℤ] FiniteFillingH2 j :=
  SingularMayerVietoris.singularHomologyMap
    (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j)) 2

/-- The actual degree-three map from the nearby torus to a finite filling. -/
def finiteSpecializationThree (j : Elliptic.Kind) : NearbyH3 →ₗ[ℤ] FiniteFillingH3 j :=
  SingularMayerVietoris.singularHomologyMap
    (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j)) 3

/-- Actual finite-filling H₂ in the established central-surface coordinates. -/
def finiteTargetCoordinatesTwo (j : Elliptic.Kind) : FiniteFillingH2 j ≃ₗ[ℤ] Vec2 :=
  (ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 2).trans
    (Elliptic.HigherHomology.surfaceH2Equiv j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)

/-- Actual finite-filling H₃ in the established central-surface coordinates. -/
def finiteTargetCoordinatesThree (j : Elliptic.Kind) : FiniteFillingH3 j ≃ₗ[ℤ] Vec2 :=
  (ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 3).trans
    (Elliptic.HigherHomology.surfaceH3Equiv j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)

def finiteActualSpecializationCoordinatesTwo (j : Elliptic.Kind) : NearbyH2 →ₗ[ℤ] Vec2 :=
  (finiteTargetCoordinatesTwo j).toLinearMap.comp (finiteSpecializationTwo j)

def finiteActualSpecializationCoordinatesThree (j : Elliptic.Kind) : NearbyH3 →ₗ[ℤ] Vec2 :=
  (finiteTargetCoordinatesThree j).toLinearMap.comp (finiteSpecializationThree j)

/-- Nearby H₂ mapped to the actual deck-coinvariant coordinates for the finite cap. -/
def finiteSourceCoordinatesTwo (j : Elliptic.Kind) : NearbyH2 →ₗ[ℤ] Vec2 :=
  let p := (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  PeriodTorusHigherHomology.intLinearMapOfAddHom
    { toFun := fun a ↦ Elliptic.HigherHomology.periodDeckCoinvariantsH2Equiv j p
        (Submodule.Quotient.mk
          (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 2 a))
      map_zero' := by simp
      map_add' := by simp }

/-- Nearby H₃ mapped to the actual deck-coinvariant coordinates for the finite cap. -/
def finiteSourceCoordinatesThree (j : Elliptic.Kind) : NearbyH3 →ₗ[ℤ] Vec2 :=
  let p := (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  PeriodTorusHigherHomology.intLinearMapOfAddHom
    { toFun := fun a ↦ Elliptic.HigherHomology.periodDeckCoinvariantsH3Equiv j p
        (Submodule.Quotient.mk
          (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 3 a))
      map_zero' := by simp
      map_add' := by simp }

theorem finiteSourceCoordinatesTwo_surjective (j : Elliptic.Kind) :
    Function.Surjective (finiteSourceCoordinatesTwo j) := by
  intro v
  let p := (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  let q : Elliptic.HigherHomology.PeriodDeckCoinvariants j p 2 :=
    (Elliptic.HigherHomology.periodDeckCoinvariantsH2Equiv j p).symm v
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective
    (LinearMap.range (Elliptic.HigherHomology.periodDeckDifference j p 2)) q
  refine ⟨(ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 2).symm b, ?_⟩
  change Elliptic.HigherHomology.periodDeckCoinvariantsH2Equiv j p
      (Submodule.Quotient.mk
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 2
          ((ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 2).symm b))) = v
  rw [LinearEquiv.apply_symm_apply, hb]
  exact (Elliptic.HigherHomology.periodDeckCoinvariantsH2Equiv j p).apply_symm_apply v

theorem finiteSourceCoordinatesThree_surjective (j : Elliptic.Kind) :
    Function.Surjective (finiteSourceCoordinatesThree j) := by
  intro v
  let p := (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  let q : Elliptic.HigherHomology.PeriodDeckCoinvariants j p 3 :=
    (Elliptic.HigherHomology.periodDeckCoinvariantsH3Equiv j p).symm v
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective
    (LinearMap.range (Elliptic.HigherHomology.periodDeckDifference j p 3)) q
  refine ⟨(ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 3).symm b, ?_⟩
  change Elliptic.HigherHomology.periodDeckCoinvariantsH3Equiv j p
      (Submodule.Quotient.mk
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 3
          ((ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 3).symm b))) = v
  rw [LinearEquiv.apply_symm_apply, hb]
  exact (Elliptic.HigherHomology.periodDeckCoinvariantsH3Equiv j p).apply_symm_apply v

theorem periodCircleHomologyEquiv_centralPeriodTwo (j : Elliptic.Kind) (a : NearbyH2) :
    Elliptic.HigherHomology.periodCircleHomologyEquiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 1
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 2 a) =
      PeriodTorusHigherHomology.circleProductHomologyEquiv
        (PeriodTorusHigherHomology.ProductTorus 3) 1
        (PeriodTorusHigherHomology.homeomorphHomologyEquiv
          (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 2 a) := by
  change
    PeriodTorusHigherHomology.circleProductHomologyEquiv
        (PeriodTorusHigherHomology.ProductTorus 3) 1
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
            PeriodTorusHigherHomology.CircleTopology.Circle ×
              PeriodTorusHigherHomology.ProductTorus 3)) 2) a
  rw [PeriodFamily.Boundary.EllipticTopFibre.splitPeriod_comp_flatPeriod] at h
  exact h.symm

theorem periodCircleHomologyEquiv_centralPeriodThree (j : Elliptic.Kind) (a : NearbyH3) :
    Elliptic.HigherHomology.periodCircleHomologyEquiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 2
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 3 a) =
      PeriodTorusHigherHomology.circleProductHomologyEquiv
        (PeriodTorusHigherHomology.ProductTorus 3) 2
        (PeriodTorusHigherHomology.homeomorphHomologyEquiv
          (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 3 a) := by
  change
    PeriodTorusHigherHomology.circleProductHomologyEquiv
        (PeriodTorusHigherHomology.ProductTorus 3) 2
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
            PeriodTorusHigherHomology.CircleTopology.Circle ×
              PeriodTorusHigherHomology.ProductTorus 3)) 3) a
  rw [PeriodFamily.Boundary.EllipticTopFibre.splitPeriod_comp_flatPeriod] at h
  exact h.symm

/--
The paper's common degree-two functional `q = u∧w + 6 γ∧δ` is not the bare
second deck-coinvariant coordinate.  In the cap-adapted splitting it is the first
coordinate plus `j.twist 1` times the second.  Thus the coefficients are `2` at
the order-three cap and `-3` at the order-four cap.  This shear term is essential:
dropping the first coordinate gives a false statement on the full nearby `H₂`.
-/
theorem finiteSourceCoordinatesTwo_common_formula (j : Elliptic.Kind) (a : NearbyH2) :
    finiteSourceCoordinatesTwo j a 0 + j.twist 1 * finiteSourceCoordinatesTwo j a 1 =
      6 * PeriodFamily.FlatTorus.singularH2Coordinates a 2 +
        PeriodFamily.FlatTorus.singularH2Coordinates a 3 := by
  simpa [finiteSourceCoordinatesTwo,
    W4W1.CenterHigherFiniteCoordinates.finiteSourceCoordinatesTwoX] using
    W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_common_formula j a

/-- The exact bare second degree-two coordinate in the original nearby-torus basis. -/
theorem finiteSourceCoordinatesTwo_second_exact (j : Elliptic.Kind) (a : NearbyH2) :
    finiteSourceCoordinatesTwo j a 1 =
      γ j.twist * Elliptic.HigherHomology.fibreCoinvariantCoordinate j
        ![PeriodFamily.FlatTorus.singularH2Coordinates a 0,
          PeriodFamily.FlatTorus.singularH2Coordinates a 1,
          PeriodFamily.FlatTorus.singularH2Coordinates a 2] := by
  simpa [finiteSourceCoordinatesTwo,
    W4W1.CenterHigherFiniteCoordinates.finiteSourceCoordinatesTwoX] using
    W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_second_exact j a

/--
The second degree-three cap coordinate is the paper's `γ∧u∧w` functional up to
the orientation unit `γ j.twist`.  This unit is `1` for the order-three cap and
`-1` for the order-four cap, so the generated integral line is literally the same.
-/
theorem finiteSourceCoordinatesThree_second_formula (j : Elliptic.Kind) (a : NearbyH3) :
    finiteSourceCoordinatesThree j a 1 =
      γ j.twist * PeriodFamily.FlatTorus.singularH3Coordinates a 0 := by
  simpa [finiteSourceCoordinatesThree,
    W4W1.CenterHigherFiniteCoordinates.finiteSourceCoordinatesThreeX] using
    W4W1.CenterHigherFiniteCoordinates.finiteSourceThree_common_formula j a

/--
Formal counterexample to omitting the first cap coordinate in degree two: on the
first standard `H₂` basis class, the order-three bare second coordinate is `2`
whereas the paper's common `q`-functional is `0`.
-/
theorem bareSecondTwo_ne_commonQ :
    let a : NearbyH2 :=
      PeriodFamily.FlatTorus.singularH2Coordinates.symm (Pi.single 0 1)
    finiteSourceCoordinatesTwo .three a 1 ≠
      6 * PeriodFamily.FlatTorus.singularH2Coordinates a 2 +
        PeriodFamily.FlatTorus.singularH2Coordinates a 3 := by
  simpa [finiteSourceCoordinatesTwo,
    W4W1.CenterHigherFiniteCoordinates.finiteSourceCoordinatesTwoX] using
    W4W1.CenterHigherFiniteCoordinates.requested_h2_bare_second_formula_is_false

/--
Formal counterexample to suppressing the orientation unit in degree three: on the
first standard `H₃` basis class, the order-four second coordinate is `-1` while
the unsigned common functional is `1`.
-/
theorem bareSecondThree_ne_unsignedCommon :
    let a : NearbyH3 :=
      PeriodFamily.FlatTorus.singularH3Coordinates.symm (Pi.single 0 1)
    finiteSourceCoordinatesThree .four a 1 ≠
      PeriodFamily.FlatTorus.singularH3Coordinates a 0 := by
  simpa [finiteSourceCoordinatesThree,
    W4W1.CenterHigherFiniteCoordinates.finiteSourceCoordinatesThreeX] using
    W4W1.CenterHigherFiniteCoordinates.requested_h3_unsigned_formula_is_false

theorem finiteActualSpecializationCoordinatesTwo_dualRange (j : Elliptic.Kind) :
    LinearMap.range (finiteActualSpecializationCoordinatesTwo j).dualMap =
      LinearMap.range (finiteSpecializationTwo j).dualMap := by
  rw [finiteActualSpecializationCoordinatesTwo, ← LinearMap.dualMap_comp_dualMap]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr (finiteTargetCoordinatesTwo j).dualMap.surjective

theorem finiteActualSpecializationCoordinatesThree_dualRange (j : Elliptic.Kind) :
    LinearMap.range (finiteActualSpecializationCoordinatesThree j).dualMap =
      LinearMap.range (finiteSpecializationThree j).dualMap := by
  rw [finiteActualSpecializationCoordinatesThree, ← LinearMap.dualMap_comp_dualMap]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr (finiteTargetCoordinatesThree j).dualMap.surjective

theorem finiteActualSpecializationCoordinatesTwo_eq_surfaceCover (j : Elliptic.Kind) :
    finiteActualSpecializationCoordinatesTwo j =
      (Elliptic.HigherHomology.surfaceH2Equiv j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).toLinearMap.comp
        (SingularMayerVietoris.singularHomologyMap
          (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover j) 2) := by
  apply LinearMap.ext
  intro a
  change
    Elliptic.HigherHomology.surfaceH2Equiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
        (ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 2
          (SingularMayerVietoris.singularHomologyMap
            (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j)) 2 a)) =
      Elliptic.HigherHomology.surfaceH2Equiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
        (SingularMayerVietoris.singularHomologyMap
          (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover j) 2 a)
  have hret := LinearMap.congr_fun
    (ThreefoldHomology.EllipticFibre.fibreToFilling_homology_retraction j 2) a
  change
    ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 2
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j)) 2 a) =
      SingularMayerVietoris.singularHomologyMap
        (Elliptic.HigherHomology.periodCover j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod j.twist
          (Elliptic.mainTwist_admissible j)) 2
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 2 a) at hret
  rw [hret]
  have hcover := congrArg
    (fun f ↦ SingularMayerVietoris.singularHomologyMap f 2)
    (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover_eq_periodCover j)
  rw [PeriodTorusHigherHomology.singularHomologyMap_comp] at hcover
  exact congrArg
    (Elliptic.HigherHomology.surfaceH2Equiv j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)
    (LinearMap.congr_fun hcover a).symm

theorem finiteActualSpecializationCoordinatesThree_eq_surfaceCover (j : Elliptic.Kind) :
    finiteActualSpecializationCoordinatesThree j =
      (Elliptic.HigherHomology.surfaceH3Equiv j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).toLinearMap.comp
        (SingularMayerVietoris.singularHomologyMap
          (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover j) 3) := by
  apply LinearMap.ext
  intro a
  change
    Elliptic.HigherHomology.surfaceH3Equiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
        (ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 3
          (SingularMayerVietoris.singularHomologyMap
            (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j)) 3 a)) =
      Elliptic.HigherHomology.surfaceH3Equiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
        (SingularMayerVietoris.singularHomologyMap
          (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover j) 3 a)
  have hret := LinearMap.congr_fun
    (ThreefoldHomology.EllipticFibre.fibreToFilling_homology_retraction j 3) a
  change
    ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 3
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j)) 3 a) =
      SingularMayerVietoris.singularHomologyMap
        (Elliptic.HigherHomology.periodCover j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod j.twist
          (Elliptic.mainTwist_admissible j)) 3
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 3 a) at hret
  rw [hret]
  have hcover := congrArg
    (fun f ↦ SingularMayerVietoris.singularHomologyMap f 3)
    (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover_eq_periodCover j)
  rw [PeriodTorusHigherHomology.singularHomologyMap_comp] at hcover
  exact congrArg
    (Elliptic.HigherHomology.surfaceH3Equiv j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)
    (LinearMap.congr_fun hcover a).symm

theorem finiteActualSpecializationCoordinatesTwo_factor (j : Elliptic.Kind) :
    finiteActualSpecializationCoordinatesTwo j =
      (Elliptic.HigherHomology.periodCoverCoinvariantH2Map j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).comp
        (finiteSourceCoordinatesTwo j) := by
  rw [finiteActualSpecializationCoordinatesTwo_eq_surfaceCover]
  apply LinearMap.ext
  intro a
  let q : Elliptic.HigherHomology.PeriodDeckCoinvariants j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 2 :=
    Submodule.Quotient.mk
      (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 2 a)
  have hcover := congrArg
    (fun f ↦ SingularMayerVietoris.singularHomologyMap f 2)
    (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover_eq_periodCover j)
  rw [PeriodTorusHigherHomology.singularHomologyMap_comp] at hcover
  have hleft :
      SingularMayerVietoris.singularHomologyMap
          (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover j) 2 a =
        Elliptic.HigherHomology.periodCoverFromDeckCoinvariants j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 2 q := by
    calc
      _ = SingularMayerVietoris.singularHomologyMap
          (Elliptic.HigherHomology.periodCover j
            (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod j.twist
            (Elliptic.mainTwist_admissible j)) 2
          (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 2 a) :=
        LinearMap.congr_fun hcover a
      _ = _ := (Elliptic.HigherHomology.periodCoverFromDeckCoinvariants_mk j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 2 _).symm
  have hright :
      ((Elliptic.HigherHomology.periodCoverCoinvariantH2Map j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).comp
        (finiteSourceCoordinatesTwo j)) a =
        Elliptic.HigherHomology.surfaceH2Equiv j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
          (Elliptic.HigherHomology.periodCoverFromDeckCoinvariants j
            (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 2 q) := by
    simp only [LinearMap.comp_apply]
    rw [show finiteSourceCoordinatesTwo j a =
      Elliptic.HigherHomology.periodDeckCoinvariantsH2Equiv j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod q from rfl]
    simp only [Elliptic.HigherHomology.periodCoverCoinvariantH2Map,
      LinearMap.comp_apply]
    exact congrArg
      (fun x ↦ Elliptic.HigherHomology.surfaceH2Equiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
        (Elliptic.HigherHomology.periodCoverFromDeckCoinvariants j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 2 x))
      ((Elliptic.HigherHomology.periodDeckCoinvariantsH2Equiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).symm_apply_apply q)
  exact (congrArg
    (Elliptic.HigherHomology.surfaceH2Equiv j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod) hleft).trans hright.symm

theorem finiteActualSpecializationCoordinatesThree_factor (j : Elliptic.Kind) :
    finiteActualSpecializationCoordinatesThree j =
      (Elliptic.HigherHomology.periodCoverCoinvariantH3Map j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).comp
        (finiteSourceCoordinatesThree j) := by
  rw [finiteActualSpecializationCoordinatesThree_eq_surfaceCover]
  apply LinearMap.ext
  intro a
  let q : Elliptic.HigherHomology.PeriodDeckCoinvariants j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 3 :=
    Submodule.Quotient.mk
      (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 3 a)
  have hcover := congrArg
    (fun f ↦ SingularMayerVietoris.singularHomologyMap f 3)
    (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover_eq_periodCover j)
  rw [PeriodTorusHigherHomology.singularHomologyMap_comp] at hcover
  have hleft :
      SingularMayerVietoris.singularHomologyMap
          (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover j) 3 a =
        Elliptic.HigherHomology.periodCoverFromDeckCoinvariants j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 3 q := by
    calc
      _ = SingularMayerVietoris.singularHomologyMap
          (Elliptic.HigherHomology.periodCover j
            (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod j.twist
            (Elliptic.mainTwist_admissible j)) 3
          (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 3 a) :=
        LinearMap.congr_fun hcover a
      _ = _ := (Elliptic.HigherHomology.periodCoverFromDeckCoinvariants_mk j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 3 _).symm
  have hright :
      ((Elliptic.HigherHomology.periodCoverCoinvariantH3Map j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).comp
        (finiteSourceCoordinatesThree j)) a =
        Elliptic.HigherHomology.surfaceH3Equiv j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
          (Elliptic.HigherHomology.periodCoverFromDeckCoinvariants j
            (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 3 q) := by
    simp only [LinearMap.comp_apply]
    rw [show finiteSourceCoordinatesThree j a =
      Elliptic.HigherHomology.periodDeckCoinvariantsH3Equiv j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod q from rfl]
    simp only [Elliptic.HigherHomology.periodCoverCoinvariantH3Map,
      LinearMap.comp_apply]
    exact congrArg
      (fun x ↦ Elliptic.HigherHomology.surfaceH3Equiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
        (Elliptic.HigherHomology.periodCoverFromDeckCoinvariants j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 3 x))
      ((Elliptic.HigherHomology.periodDeckCoinvariantsH3Equiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).symm_apply_apply q)
  exact (congrArg
    (Elliptic.HigherHomology.surfaceH3Equiv j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod) hleft).trans hright.symm

/-- The degree-two character selected by the second deck-coinvariant coordinate. -/
def finiteInvariantCharacterTwo (j : Elliptic.Kind) : Module.Dual ℤ NearbyH2 :=
  (finiteSourceCoordinatesTwo j).dualMap (LinearMap.finTwoSecondCoordinate)

/-- The degree-three character selected by the second deck-coinvariant coordinate. -/
def finiteInvariantCharacterThree (j : Elliptic.Kind) : Module.Dual ℤ NearbyH3 :=
  (finiteSourceCoordinatesThree j).dualMap (LinearMap.finTwoSecondCoordinate)

theorem smul_finiteInvariantCharacterTwo_mem_actual_dualRange_iff
    (j : Elliptic.Kind) (z : ℤ) :
    z • finiteInvariantCharacterTwo j ∈
        LinearMap.range (finiteSpecializationTwo j).dualMap ↔
      (Elliptic.HigherHomology.fibreNormIndex j : ℤ) ∣ z := by
  rw [← finiteActualSpecializationCoordinatesTwo_dualRange,
    finiteActualSpecializationCoordinatesTwo_factor]
  change z • (finiteSourceCoordinatesTwo j).dualMap
      LinearMap.finTwoSecondCoordinate ∈
        LinearMap.range
          ((Elliptic.HigherHomology.periodCoverCoinvariantH2Map j
              (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).comp
            (finiteSourceCoordinatesTwo j)).dualMap ↔ _
  rw [← map_smul]
  rw [LinearMap.dualMap_mem_range_comp_iff_of_surjective
    (finiteSourceCoordinatesTwo j)
    (Elliptic.HigherHomology.periodCoverCoinvariantH2Map j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)
    (finiteSourceCoordinatesTwo_surjective j)]
  apply LinearMap.smul_finTwoSecondCoordinate_mem_range_dualMap_iff
  · exact Elliptic.HigherHomology.periodCoverCoinvariantH2Map_firstAxis j _ 1
  · exact Elliptic.HigherHomology.periodCoverCoinvariantH2Map_second j _

theorem smul_finiteInvariantCharacterThree_mem_actual_dualRange_iff
    (j : Elliptic.Kind) (z : ℤ) :
    z • finiteInvariantCharacterThree j ∈
        LinearMap.range (finiteSpecializationThree j).dualMap ↔
      (Elliptic.HigherHomology.fibreNormIndex j : ℤ) ∣ z := by
  rw [← finiteActualSpecializationCoordinatesThree_dualRange,
    finiteActualSpecializationCoordinatesThree_factor]
  change z • (finiteSourceCoordinatesThree j).dualMap
      LinearMap.finTwoSecondCoordinate ∈
        LinearMap.range
          ((Elliptic.HigherHomology.periodCoverCoinvariantH3Map j
              (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).comp
            (finiteSourceCoordinatesThree j)).dualMap ↔ _
  rw [← map_smul]
  rw [LinearMap.dualMap_mem_range_comp_iff_of_surjective
    (finiteSourceCoordinatesThree j)
    (Elliptic.HigherHomology.periodCoverCoinvariantH3Map j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)
    (finiteSourceCoordinatesThree_surjective j)]
  apply LinearMap.smul_finTwoSecondCoordinate_mem_range_dualMap_iff
  · exact Elliptic.HigherHomology.periodCoverCoinvariantH3Map_firstAxis j _ 1
  · exact Elliptic.HigherHomology.periodCoverCoinvariantH3Map_second j _

theorem orderThree_two_all_extend (z : ℤ) :
    z • finiteInvariantCharacterTwo .three ∈
      LinearMap.range (finiteSpecializationTwo .three).dualMap := by
  rw [smul_finiteInvariantCharacterTwo_mem_actual_dualRange_iff,
    Elliptic.HigherHomology.fibreNormIndex_three]
  exact one_dvd z

theorem orderFour_two_extend_iff_even (z : ℤ) :
    z • finiteInvariantCharacterTwo .four ∈
        LinearMap.range (finiteSpecializationTwo .four).dualMap ↔
      (2 : ℤ) ∣ z := by
  simpa [Elliptic.HigherHomology.fibreNormIndex_four] using
    smul_finiteInvariantCharacterTwo_mem_actual_dualRange_iff .four z

theorem orderThree_three_all_extend (z : ℤ) :
    z • finiteInvariantCharacterThree .three ∈
      LinearMap.range (finiteSpecializationThree .three).dualMap := by
  rw [smul_finiteInvariantCharacterThree_mem_actual_dualRange_iff,
    Elliptic.HigherHomology.fibreNormIndex_three]
  exact one_dvd z

theorem orderFour_three_extend_iff_even (z : ℤ) :
    z • finiteInvariantCharacterThree .four ∈
        LinearMap.range (finiteSpecializationThree .four).dualMap ↔
      (2 : ℤ) ∣ z := by
  simpa [Elliptic.HigherHomology.fibreNormIndex_four] using
    smul_finiteInvariantCharacterThree_mem_actual_dualRange_iff .four z

/-!
## Coordinate adapter to the paper's common lines

The preceding `finiteInvariantCharacter*` characters are the bare second coordinates in the
cap-adapted deck-coinvariant splitting.  The paper uses a different, but unimodularly equivalent,
coordinate convention.  In degree two its common functional is the sheared coordinate
`c₀ + j.twist 1 * c₁`; in degree three its common functional is the second coordinate after
the explicit orientation unit below is applied.  The following equivalences record that adapter
without changing either the cap coordinates or the paper's named functionals.
-/

/-- The unimodular shear carrying cap coordinates to the paper's degree-two coordinates. -/
def paperCoordinateAdapterTwo (j : Elliptic.Kind) : Vec2 ≃ₗ[ℤ] Vec2 where
  toFun v := ![v 0 + j.twist 1 * v 1, v 1]
  invFun v := ![v 0 - j.twist 1 * v 1, v 1]
  left_inv v := by
    ext i
    fin_cases i
    · dsimp
      ring
    · rfl
  right_inv v := by
    ext i
    fin_cases i
    · dsimp
      ring
    · rfl
  map_add' v w := by
    ext i
    fin_cases i
    · dsimp
      ring
    · rfl
  map_smul' r v := by
    ext i
    fin_cases i
    · dsimp
      ring
    · rfl

/-- The orientation unit relating cap and paper degree-three coordinates. -/
def paperOrientationUnit : Elliptic.Kind → ℤˣ
  | .three => 1
  | .four => -1

@[simp] theorem paperOrientationUnit_val (j : Elliptic.Kind) :
    (paperOrientationUnit j : ℤ) = γ j.twist := by
  cases j <;> rfl

/-- The explicit orientation-normalizing equivalence for degree three. -/
def paperCoordinateAdapterThree (j : Elliptic.Kind) : Vec2 ≃ₗ[ℤ] Vec2 where
  toFun v := ![v 0, (paperOrientationUnit j : ℤ) * v 1]
  invFun v := ![v 0, (paperOrientationUnit j : ℤ) * v 1]
  left_inv v := by
    cases j
    all_goals
      ext i
      fin_cases i <;> simp [paperOrientationUnit]
  right_inv v := by
    cases j
    all_goals
      ext i
      fin_cases i <;> simp [paperOrientationUnit]
  map_add' v w := by
    ext i
    fin_cases i
    · rfl
    · dsimp
      ring
  map_smul' r v := by
    ext i
    fin_cases i
    · rfl
    · dsimp
      ring

/-- The paper functional `q = 6 γ∧δ + u∧w`. -/
def paperCommonCharacterTwo : Module.Dual ℤ NearbyH2 :=
  PeriodFamily.FlatTorus.singularH2Coordinates.toLinearMap.dualMap
    (6 • LinearMap.proj (2 : Fin 6) + LinearMap.proj (3 : Fin 6))

/-- The paper functional `γ∧u∧w`. -/
def paperCommonCharacterThree : Module.Dual ℤ NearbyH3 :=
  PeriodFamily.FlatTorus.singularH3Coordinates.toLinearMap.dualMap
    (LinearMap.proj (0 : Fin 4))

/-- The common degree-two functional expressed in the cap coordinates. -/
def capCommonCharacterTwo (j : Elliptic.Kind) : Module.Dual ℤ NearbyH2 :=
  (finiteSourceCoordinatesTwo j).dualMap
    (LinearMap.proj (0 : Fin 2) + j.twist 1 • LinearMap.finTwoSecondCoordinate)

theorem capCommonCharacterTwo_eq_paper (j : Elliptic.Kind) :
    capCommonCharacterTwo j = paperCommonCharacterTwo := by
  apply LinearMap.ext
  intro a
  change finiteSourceCoordinatesTwo j a 0 + j.twist 1 * finiteSourceCoordinatesTwo j a 1 =
    6 * PeriodFamily.FlatTorus.singularH2Coordinates a 2 +
      PeriodFamily.FlatTorus.singularH2Coordinates a 3
  exact finiteSourceCoordinatesTwo_common_formula j a

/-- The first adapted H₂ coordinate is exactly the paper's `q`. -/
theorem paperCoordinateAdapterTwo_carries_q (j : Elliptic.Kind) (a : NearbyH2) :
    paperCoordinateAdapterTwo j (finiteSourceCoordinatesTwo j a) 0 =
      paperCommonCharacterTwo a := by
  rw [← capCommonCharacterTwo_eq_paper j]
  rfl

/-- The second orientation-normalized H₃ coordinate is exactly the paper's `γ∧u∧w`. -/
theorem paperCoordinateAdapterThree_carries_gamma (j : Elliptic.Kind) (a : NearbyH3) :
    paperCoordinateAdapterThree j (finiteSourceCoordinatesThree j a) 1 =
      paperCommonCharacterThree a := by
  change (paperOrientationUnit j : ℤ) * finiteSourceCoordinatesThree j a 1 =
    PeriodFamily.FlatTorus.singularH3Coordinates a 0
  rw [paperOrientationUnit_val, finiteSourceCoordinatesThree_second_formula]
  cases j <;> simp [Elliptic.Kind.twist, γ, ε, ε']

/-!
## The actual dual image on the paper's common lines

The cap map has a nonzero upper-right shear in H₂.  Its value is the established
`sourceShearTwo`, which is divisible by the fibre norm index.  Correcting the target first
coordinate by that quotient shows that the first cap-source character already extends.  The
remaining obstruction for the paper's `q` is therefore exactly the twisted second coordinate.
-/

theorem finiteSourceCoordinatesTwo_splitCircleClass (j : Elliptic.Kind) :
    finiteSourceCoordinatesTwo j
        (PeriodFamily.Boundary.EllipticCapKernelWang.splitCircleClassTwo j) = ![0, 1] := by
  ext i
  fin_cases i
  · rw [PeriodFamily.Boundary.EllipticCapKernelWang.splitCircleClassTwo]
    have h := W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_zero_formula j
      (PeriodFamily.Boundary.EllipticCapKernelWang.splitCircleClassTwo j)
    rw [PeriodFamily.Boundary.EllipticCapKernelWang.splitCircleClassTwo,
      ← PeriodTorusHigherHomology.homeomorphHomologyEquiv_symm_apply,
      LinearEquiv.apply_symm_apply,
      PeriodTorusHigherHomology.circleProductHomologyEquiv_positiveCircleCross] at h
    simpa [finiteSourceCoordinatesTwo,
      W4W1.CenterHigherFiniteCoordinates.finiteSourceCoordinatesTwoX] using h
  · rw [PeriodFamily.Boundary.EllipticCapKernelWang.splitCircleClassTwo]
    have h := W4W1.CenterHigherFiniteCoordinates.finiteSourceTwo_one_formula j
      (PeriodFamily.Boundary.EllipticCapKernelWang.splitCircleClassTwo j)
    rw [PeriodFamily.Boundary.EllipticCapKernelWang.splitCircleClassTwo,
      ← PeriodTorusHigherHomology.homeomorphHomologyEquiv_symm_apply,
      LinearEquiv.apply_symm_apply,
      PeriodTorusHigherHomology.circleProductHomologyEquiv_positiveCircleCross] at h
    simpa [finiteSourceCoordinatesTwo,
      W4W1.CenterHigherFiniteCoordinates.finiteSourceCoordinatesTwoX,
      PeriodFamily.Boundary.EllipticCapKernelWang.splitFibreInputOne] using h

/-- The second column of the actual central-period H₂ cap map. -/
theorem periodCoverCoinvariantH2Map_secondAxis (j : Elliptic.Kind) :
    Elliptic.HigherHomology.periodCoverCoinvariantH2Map j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod ![0, 1] =
      ![PeriodFamily.Boundary.EllipticCapKernelWang.sourceShearTwo j,
        (Elliptic.HigherHomology.fibreNormIndex j : ℤ)] := by
  let a := PeriodFamily.Boundary.EllipticCapKernelWang.splitCircleClassTwo j
  calc
    _ = Elliptic.HigherHomology.periodCoverCoinvariantH2Map j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
          (finiteSourceCoordinatesTwo j a) := by
        rw [finiteSourceCoordinatesTwo_splitCircleClass]
    _ = finiteActualSpecializationCoordinatesTwo j a := by
        exact (LinearMap.congr_fun (finiteActualSpecializationCoordinatesTwo_factor j) a).symm
    _ = Elliptic.HigherHomology.surfaceH2Equiv j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
          (SingularMayerVietoris.singularHomologyMap
            (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover j) 2 a) := by
        exact LinearMap.congr_fun (finiteActualSpecializationCoordinatesTwo_eq_surfaceCover j) a
    _ = _ := PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover_splitCircleClassTwo j

/-- The target character whose pullback is the first cap-source coordinate. -/
def correctedTargetFirstCharacterTwo (j : Elliptic.Kind) : Module.Dual ℤ Vec2 :=
  LinearMap.proj (0 : Fin 2) -
    ThreefoldHomology.DeltaSweep.centralSweepShearCorrection j •
      LinearMap.finTwoSecondCoordinate

theorem correctedTargetFirstCharacterTwo_pullback (j : Elliptic.Kind) :
    (Elliptic.HigherHomology.periodCoverCoinvariantH2Map j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).dualMap
        (correctedTargetFirstCharacterTwo j) =
      LinearMap.proj (0 : Fin 2) := by
  apply LinearMap.ext
  intro v
  let F := Elliptic.HigherHomology.periodCoverCoinvariantH2Map j
    (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  have hzero : F v 0 = v 0 + v 1 *
      PeriodFamily.Boundary.EllipticCapKernelWang.sourceShearTwo j := by
    rw [hv, map_add, map_zsmul, map_zsmul]
    change
      (v 0 • Elliptic.HigherHomology.periodCoverCoinvariantH2Map j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod ![1, 0] +
        v 1 • Elliptic.HigherHomology.periodCoverCoinvariantH2Map j
          (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod ![0, 1]) 0 = _
    rw [Elliptic.HigherHomology.periodCoverCoinvariantH2Map_firstAxis,
      periodCoverCoinvariantH2Map_secondAxis]
    simp
  change F v 0 - ThreefoldHomology.DeltaSweep.centralSweepShearCorrection j * F v 1 = v 0
  rw [hzero, Elliptic.HigherHomology.periodCoverCoinvariantH2Map_second]
  rw [← ThreefoldHomology.DeltaSweep.fibreNormIndex_mul_centralSweepShearCorrection]
  ring

/-- The first cap-source coordinate as a character on the nearby torus. -/
def finiteFirstCharacterTwo (j : Elliptic.Kind) : Module.Dual ℤ NearbyH2 :=
  (finiteSourceCoordinatesTwo j).dualMap (LinearMap.proj (0 : Fin 2))

theorem finiteFirstCharacterTwo_mem_actual_dualRange (j : Elliptic.Kind) :
    finiteFirstCharacterTwo j ∈ LinearMap.range (finiteSpecializationTwo j).dualMap := by
  rw [← finiteActualSpecializationCoordinatesTwo_dualRange,
    finiteActualSpecializationCoordinatesTwo_factor]
  refine ⟨correctedTargetFirstCharacterTwo j, ?_⟩
  rw [← LinearMap.dualMap_comp_dualMap,
    LinearMap.comp_apply, correctedTargetFirstCharacterTwo_pullback]
  exact rfl

theorem capCommonCharacterTwo_eq_first_add_twist_second (j : Elliptic.Kind) :
    capCommonCharacterTwo j =
      finiteFirstCharacterTwo j + j.twist 1 • finiteInvariantCharacterTwo j := by
  rw [capCommonCharacterTwo, finiteFirstCharacterTwo, finiteInvariantCharacterTwo,
    map_add, map_smul]

theorem smul_capCommonCharacterTwo_mem_actual_dualRange_iff
    (j : Elliptic.Kind) (z : ℤ) :
    z • capCommonCharacterTwo j ∈
        LinearMap.range (finiteSpecializationTwo j).dualMap ↔
      (Elliptic.HigherHomology.fibreNormIndex j : ℤ) ∣ z * j.twist 1 := by
  let R := LinearMap.range (finiteSpecializationTwo j).dualMap
  have hfirst : z • finiteFirstCharacterTwo j ∈ R :=
    R.smul_mem z (finiteFirstCharacterTwo_mem_actual_dualRange j)
  rw [capCommonCharacterTwo_eq_first_add_twist_second]
  constructor
  · intro h
    have hsecond : (z * j.twist 1) • finiteInvariantCharacterTwo j ∈ R := by
      have hsub := R.sub_mem h hfirst
      have heq :
          z • (finiteFirstCharacterTwo j +
              j.twist 1 • finiteInvariantCharacterTwo j) -
              z • finiteFirstCharacterTwo j =
            (z * j.twist 1) • finiteInvariantCharacterTwo j := by
        module
      rw [heq] at hsub
      exact hsub
    exact (smul_finiteInvariantCharacterTwo_mem_actual_dualRange_iff
      j (z * j.twist 1)).mp hsecond
  · intro hdiv
    have hsecond : (z * j.twist 1) • finiteInvariantCharacterTwo j ∈ R :=
      (smul_finiteInvariantCharacterTwo_mem_actual_dualRange_iff
        j (z * j.twist 1)).mpr hdiv
    have hadd := R.add_mem hfirst hsecond
    simpa only [smul_add, smul_smul, mul_comm] using hadd

/-- Exact actual dual-image criterion for the paper's degree-two common line. -/
theorem smul_paperCommonCharacterTwo_mem_actual_dualRange_iff
    (j : Elliptic.Kind) (z : ℤ) :
    z • paperCommonCharacterTwo ∈
        LinearMap.range (finiteSpecializationTwo j).dualMap ↔
      (Elliptic.HigherHomology.fibreNormIndex j : ℤ) ∣ z * j.twist 1 := by
  rw [← capCommonCharacterTwo_eq_paper j]
  exact smul_capCommonCharacterTwo_mem_actual_dualRange_iff j z

/-- The order-three finite H₂ common-line extension lattice has index one. -/
theorem orderThree_paperTwo_all_extend (z : ℤ) :
    z • paperCommonCharacterTwo ∈
      LinearMap.range (finiteSpecializationTwo .three).dualMap := by
  rw [smul_paperCommonCharacterTwo_mem_actual_dualRange_iff,
    Elliptic.HigherHomology.fibreNormIndex_three]
  exact one_dvd _

/-- The order-four finite H₂ common-line extension lattice is `2ℤ`, hence has index two. -/
theorem orderFour_paperTwo_extend_iff_even (z : ℤ) :
    z • paperCommonCharacterTwo ∈
        LinearMap.range (finiteSpecializationTwo .four).dualMap ↔
      (2 : ℤ) ∣ z := by
  rw [smul_paperCommonCharacterTwo_mem_actual_dualRange_iff,
    Elliptic.HigherHomology.fibreNormIndex_four]
  simp only [Elliptic.Kind.twist, ε', Nat.cast_ofNat]
  constructor
  · intro h
    rcases (Int.prime_two.dvd_mul.mp h) with hz | hthree
    · exact hz
    · norm_num at hthree
  · exact fun h ↦ dvd_mul_of_dvd_left h _

theorem finiteInvariantCharacterThree_eq_orientation_smul_paper (j : Elliptic.Kind) :
    finiteInvariantCharacterThree j =
      (paperOrientationUnit j : ℤ) • paperCommonCharacterThree := by
  apply LinearMap.ext
  intro a
  change finiteSourceCoordinatesThree j a 1 =
    (paperOrientationUnit j : ℤ) *
      PeriodFamily.FlatTorus.singularH3Coordinates a 0
  rw [paperOrientationUnit_val]
  exact finiteSourceCoordinatesThree_second_formula j a

/-- Applying the explicit orientation unit a second time recovers the unsigned paper line. -/
theorem paperCommonCharacterThree_eq_orientation_smul_finite (j : Elliptic.Kind) :
    paperCommonCharacterThree =
      (paperOrientationUnit j : ℤ) • finiteInvariantCharacterThree j := by
  rw [finiteInvariantCharacterThree_eq_orientation_smul_paper]
  cases j <;> simp [paperOrientationUnit]

/-- Exact actual dual-image criterion for the paper's degree-three common line. -/
theorem smul_paperCommonCharacterThree_mem_actual_dualRange_iff
    (j : Elliptic.Kind) (z : ℤ) :
    z • paperCommonCharacterThree ∈
        LinearMap.range (finiteSpecializationThree j).dualMap ↔
      (Elliptic.HigherHomology.fibreNormIndex j : ℤ) ∣ z := by
  cases j
  · rw [paperCommonCharacterThree_eq_orientation_smul_finite .three]
    simpa [paperOrientationUnit, smul_smul] using
      smul_finiteInvariantCharacterThree_mem_actual_dualRange_iff .three z
  · rw [paperCommonCharacterThree_eq_orientation_smul_finite .four]
    simpa [paperOrientationUnit, smul_smul] using
      smul_finiteInvariantCharacterThree_mem_actual_dualRange_iff .four (-z)

/-- The order-three finite H₃ common-line extension lattice has index one. -/
theorem orderThree_paperThree_all_extend (z : ℤ) :
    z • paperCommonCharacterThree ∈
      LinearMap.range (finiteSpecializationThree .three).dualMap := by
  rw [smul_paperCommonCharacterThree_mem_actual_dualRange_iff,
    Elliptic.HigherHomology.fibreNormIndex_three]
  exact one_dvd _

/-- The order-four finite H₃ common-line extension lattice is `2ℤ`, hence has index two. -/
theorem orderFour_paperThree_extend_iff_even (z : ℤ) :
    z • paperCommonCharacterThree ∈
        LinearMap.range (finiteSpecializationThree .four).dualMap ↔
      (2 : ℤ) ∣ z := by
  simpa [Elliptic.HigherHomology.fibreNormIndex_four] using
    smul_paperCommonCharacterThree_mem_actual_dualRange_iff .four z

/-!
## Literal finite indices on the common coefficient lattices

The divisibility criteria above determine additive subgroups of coefficients in the two paper
lines.  Recording those subgroups makes the finite indices `1` and `2` literal Lean equalities,
not merely prose attached to the extension tests.
-/

def paperCommonExtensionCoefficientsTwo (j : Elliptic.Kind) : AddSubgroup ℤ where
  carrier := {z | z • paperCommonCharacterTwo ∈
    LinearMap.range (finiteSpecializationTwo j).dualMap}
  zero_mem' := by
    change 0 • paperCommonCharacterTwo ∈
      LinearMap.range (finiteSpecializationTwo j).dualMap
    rw [zero_smul]
    exact Submodule.zero_mem _
  add_mem' {x y} hx hy := by
    change (x + y) • paperCommonCharacterTwo ∈
      LinearMap.range (finiteSpecializationTwo j).dualMap
    change x • paperCommonCharacterTwo ∈
      LinearMap.range (finiteSpecializationTwo j).dualMap at hx
    change y • paperCommonCharacterTwo ∈
      LinearMap.range (finiteSpecializationTwo j).dualMap at hy
    rw [add_smul]
    exact Submodule.add_mem _ hx hy
  neg_mem' {x} hx := by
    change (-x) • paperCommonCharacterTwo ∈
      LinearMap.range (finiteSpecializationTwo j).dualMap
    change x • paperCommonCharacterTwo ∈
      LinearMap.range (finiteSpecializationTwo j).dualMap at hx
    rw [neg_smul]
    exact Submodule.neg_mem _ hx

theorem paperCommonExtensionCoefficientsTwo_three :
    paperCommonExtensionCoefficientsTwo .three = ⊤ := by
  ext z
  constructor
  · exact fun _ ↦ AddSubgroup.mem_top z
  · exact fun _ ↦ orderThree_paperTwo_all_extend z

theorem paperCommonExtensionCoefficientsTwo_four :
    paperCommonExtensionCoefficientsTwo .four = AddSubgroup.zmultiples 2 := by
  ext z
  change (z • paperCommonCharacterTwo ∈
    LinearMap.range (finiteSpecializationTwo .four).dualMap) ↔
      z ∈ AddSubgroup.zmultiples 2
  rw [orderFour_paperTwo_extend_iff_even, Int.mem_zmultiples_iff]

theorem paperCommonExtensionCoefficientsTwo_three_index :
    (paperCommonExtensionCoefficientsTwo .three).index = 1 := by
  rw [paperCommonExtensionCoefficientsTwo_three, AddSubgroup.index_top]

theorem paperCommonExtensionCoefficientsTwo_four_index :
    (paperCommonExtensionCoefficientsTwo .four).index = 2 := by
  rw [paperCommonExtensionCoefficientsTwo_four, Int.index_zmultiples]
  norm_num

def paperCommonExtensionCoefficientsThree (j : Elliptic.Kind) : AddSubgroup ℤ where
  carrier := {z | z • paperCommonCharacterThree ∈
    LinearMap.range (finiteSpecializationThree j).dualMap}
  zero_mem' := by
    change 0 • paperCommonCharacterThree ∈
      LinearMap.range (finiteSpecializationThree j).dualMap
    rw [zero_smul]
    exact Submodule.zero_mem _
  add_mem' {x y} hx hy := by
    change (x + y) • paperCommonCharacterThree ∈
      LinearMap.range (finiteSpecializationThree j).dualMap
    change x • paperCommonCharacterThree ∈
      LinearMap.range (finiteSpecializationThree j).dualMap at hx
    change y • paperCommonCharacterThree ∈
      LinearMap.range (finiteSpecializationThree j).dualMap at hy
    rw [add_smul]
    exact Submodule.add_mem _ hx hy
  neg_mem' {x} hx := by
    change (-x) • paperCommonCharacterThree ∈
      LinearMap.range (finiteSpecializationThree j).dualMap
    change x • paperCommonCharacterThree ∈
      LinearMap.range (finiteSpecializationThree j).dualMap at hx
    rw [neg_smul]
    exact Submodule.neg_mem _ hx

theorem paperCommonExtensionCoefficientsThree_three :
    paperCommonExtensionCoefficientsThree .three = ⊤ := by
  ext z
  constructor
  · exact fun _ ↦ AddSubgroup.mem_top z
  · exact fun _ ↦ orderThree_paperThree_all_extend z

theorem paperCommonExtensionCoefficientsThree_four :
    paperCommonExtensionCoefficientsThree .four = AddSubgroup.zmultiples 2 := by
  ext z
  change (z • paperCommonCharacterThree ∈
    LinearMap.range (finiteSpecializationThree .four).dualMap) ↔
      z ∈ AddSubgroup.zmultiples 2
  rw [orderFour_paperThree_extend_iff_even, Int.mem_zmultiples_iff]

theorem paperCommonExtensionCoefficientsThree_three_index :
    (paperCommonExtensionCoefficientsThree .three).index = 1 := by
  rw [paperCommonExtensionCoefficientsThree_three, AddSubgroup.index_top]

theorem paperCommonExtensionCoefficientsThree_four_index :
    (paperCommonExtensionCoefficientsThree .four).index = 2 := by
  rw [paperCommonExtensionCoefficientsThree_four, Int.index_zmultiples]
  norm_num

end W4W1.CenterHigherFiniteSpecialization
