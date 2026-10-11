/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterFiniteH1NearbyComparison
import W4W1.CenterRegularH1GlobalSectionsActual

/-!
# Exact finite extension range in degree one

This CHARGED application owner computes how the primitive degree-one character from the actual
regular-locus `R¹` comparison meets the two literal finite-filling pullback ranges.  The order-three
cap permits exactly the multiples of three, the order-four cap exactly the multiples of four, and
their simultaneous finite extension lattice is therefore `12ℤ`.  The same exact statement is
packaged both for algebraic duals of literal homology specialization and for evaluated native
singular-cohomology pullback.

This file does not identify those finite pullbacks with whole-base sections, extend across the
cusp, or compute `H⁰(B, R¹ f_* ℤ)`.  It constructs no Leray page, spectral sequence, convergence
datum, abutment, differential, filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT
open W4W1.CenterFiniteH1NearbyComparison
open W4W1.CenterRegularH1GlobalSectionsActual

namespace W4W1.CenterFiniteH1ExtensionRange

/-- Under the head-circle splitting, the first marked torus generator is the positive circle
class crossed with the fibre point class. -/
theorem productSuccHomology_head :
    PeriodTorusHigherHomology.homeomorphHomologyEquiv
        (PeriodTorusHigherHomology.productTorusSuccHomeomorph 3) 1
        (PeriodTorusHigherHomology.coordinateH1 4 (Pi.single 0 1)) =
      PeriodTorusHigherHomology.positiveCircleCross
        (PeriodTorusHigherHomology.ProductTorus 3) 0
        (PeriodTorusHigherHomology.pointClass
          (0 : PeriodTorusHigherHomology.ProductTorus 3)) := by
  have h := PeriodFamily.Boundary.EllipticCapKernelWang.splitOne_unsplit_circle
  rw [← PeriodTorusHigherHomology.homeomorphHomologyEquiv_symm_apply,
    ← PeriodTorusHigherHomology.coordinateH1_single] at h
  exact (LinearEquiv.symm_apply_eq _).mp h |>.symm

/-- Marked classes with zero head coordinate enter the product splitting through the fibre
section. -/
theorem productSuccHomology_tail (v : Fin 3 → ℤ) :
    PeriodTorusHigherHomology.homeomorphHomologyEquiv
        (PeriodTorusHigherHomology.productTorusSuccHomeomorph 3) 1
        (PeriodTorusHigherHomology.coordinateH1 4 (Fin.cons 0 v)) =
      PeriodTorusHigherHomology.circleSectionHomology
        (PeriodTorusHigherHomology.ProductTorus 3) 1
        (PeriodTorusHigherHomology.coordinateH1 3 v) := by
  have h := PeriodFamily.Boundary.EllipticCapKernelWang.splitOne_unsplit_fibre v
  have hv : Elliptic.HigherHomology.torusH1Equiv.symm v =
      PeriodTorusHigherHomology.coordinateH1 3 v :=
    (Elliptic.HigherHomology.torusH1Equiv_symm_apply_loop v).trans
      (Elliptic.HigherHomology.coordinateH1_three_apply v).symm
  rw [← PeriodTorusHigherHomology.homeomorphHomologyEquiv_symm_apply,
    hv,
    ← PeriodTorusHigherHomology.coordinateH1_four_apply
      (Elliptic.examplePeriod .four)] at h
  exact (LinearEquiv.symm_apply_eq _).mp h |>.symm

/-- The circle-boundary coordinate of a marked degree-one class is its first marked coordinate. -/
theorem productSuccH1_secondCoordinate (w : Fin 4 → ℤ) :
    Elliptic.HigherHomology.torusH0Coordinates
        ((PeriodTorusHigherHomology.circleProductHomologyEquiv
          (PeriodTorusHigherHomology.ProductTorus 3) 0)
          (SingularChains.inducedHomology
            (PeriodTorusHigherHomology.productTorusSuccHomeomorph 3)
            (PeriodTorusHigherHomology.coordinateH1 4 w))).2 =
      w 0 := by
  let tail : Fin 3 → ℤ := fun i => w i.succ
  have hw : w = w 0 • Pi.single 0 1 + Fin.cons 0 tail := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [tail]
    · simp [tail]
  have hsplit :
      SingularChains.inducedHomology
          (PeriodTorusHigherHomology.productTorusSuccHomeomorph 3)
          (PeriodTorusHigherHomology.coordinateH1 4 w) =
        w 0 • PeriodTorusHigherHomology.positiveCircleCross
            (PeriodTorusHigherHomology.ProductTorus 3) 0
            (PeriodTorusHigherHomology.pointClass
              (0 : PeriodTorusHigherHomology.ProductTorus 3)) +
          PeriodTorusHigherHomology.circleSectionHomology
            (PeriodTorusHigherHomology.ProductTorus 3) 1
            (PeriodTorusHigherHomology.coordinateH1 3 tail) := by
    have hhead :
        SingularChains.inducedHomology
            (PeriodTorusHigherHomology.productTorusSuccHomeomorph 3)
            (PeriodTorusHigherHomology.coordinateH1 4 (Pi.single 0 1)) =
          PeriodTorusHigherHomology.positiveCircleCross
            (PeriodTorusHigherHomology.ProductTorus 3) 0
            (PeriodTorusHigherHomology.pointClass
              (0 : PeriodTorusHigherHomology.ProductTorus 3)) := by
      change PeriodTorusHigherHomology.homeomorphHomologyEquiv
          (PeriodTorusHigherHomology.productTorusSuccHomeomorph 3) 1
          (PeriodTorusHigherHomology.coordinateH1 4 (Pi.single 0 1)) = _
      exact productSuccHomology_head
    have htail :
        SingularChains.inducedHomology
            (PeriodTorusHigherHomology.productTorusSuccHomeomorph 3)
            (PeriodTorusHigherHomology.coordinateH1 4 (Fin.cons 0 tail)) =
          PeriodTorusHigherHomology.circleSectionHomology
            (PeriodTorusHigherHomology.ProductTorus 3) 1
            (PeriodTorusHigherHomology.coordinateH1 3 tail) := by
      change PeriodTorusHigherHomology.homeomorphHomologyEquiv
          (PeriodTorusHigherHomology.productTorusSuccHomeomorph 3) 1
          (PeriodTorusHigherHomology.coordinateH1 4 (Fin.cons 0 tail)) = _
      exact productSuccHomology_tail tail
    conv_lhs => rw [hw]
    simp only [map_add, map_zsmul]
    rw [hhead, htail]
  rw [hsplit, map_add, map_zsmul,
    PeriodTorusHigherHomology.circleProductHomologyEquiv_positiveCircleCross,
    PeriodTorusHigherHomology.circleProductHomologyEquiv_section]
  simp

/-- In the cap-adapted flat-torus splitting, the degree-one circle coordinate is the first marked
coordinate multiplied by the orientation unit `j.twist 0`. -/
theorem splitFlatTorusHomeomorph_h1_secondCoordinate (j : Elliptic.Kind)
    (a : NearbyH1) :
    Elliptic.HigherHomology.torusH0Coordinates
        ((PeriodTorusHigherHomology.circleProductHomologyEquiv
          (PeriodTorusHigherHomology.ProductTorus 3) 0)
          (PeriodTorusHigherHomology.homeomorphHomologyEquiv
            (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 1 a)).2 =
      (j.twist 0 : ℤ) * PeriodFamily.FlatTorus.singularH1Equiv a 0 := by
  obtain ⟨v, rfl⟩ := PeriodFamily.FlatTorus.singularH1Equiv.symm.surjective a
  rw [Elliptic.HigherHomology.splitFlatTorusHomeomorph,
    PeriodTorusHigherHomology.homeomorphHomologyEquiv_trans,
    PeriodTorusHigherHomology.homeomorphHomologyEquiv_trans]
  simp only [LinearEquiv.trans_apply]
  rw [PeriodTorusHigherHomology.homeomorphHomologyEquiv_apply,
    PeriodTorusHigherHomology.homeomorphHomologyEquiv_apply,
    PeriodTorusHigherHomology.homeomorphHomologyEquiv_apply]
  rw [PeriodFamily.FlatTorus.coordinateH1_flatMarking]
  simp only [Elliptic.HigherHomology.matrixTorusHomeomorph]
  rw [SingularMayerVietoris.singularHomologyMap_one]
  rw [PeriodTorusHigherHomology.coordinateH1_matrix_natural
    (Elliptic.examplePeriod .four)]
  rw [productSuccH1_secondCoordinate, LinearEquiv.apply_symm_apply]
  cases j <;>
    simp [Elliptic.HigherHomology.twistBasisInvMatrix,
      Elliptic.Kind.twist, ε, ε', Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

/-- The central-period splitting agrees on degree-one homology with the cap-adapted flat-torus
splitting. -/
theorem periodCircleHomologyEquiv_centralPeriodOne (j : Elliptic.Kind)
    (a : NearbyH1) :
    Elliptic.HigherHomology.periodCircleHomologyEquiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 0
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 1 a) =
      PeriodTorusHigherHomology.circleProductHomologyEquiv
        (PeriodTorusHigherHomology.ProductTorus 3) 0
        (PeriodTorusHigherHomology.homeomorphHomologyEquiv
          (Elliptic.HigherHomology.splitFlatTorusHomeomorph j) 1 a) := by
  change
    PeriodTorusHigherHomology.circleProductHomologyEquiv
        (PeriodTorusHigherHomology.ProductTorus 3) 0
        (PeriodTorusHigherHomology.homeomorphHomologyEquiv
          (Elliptic.HigherHomology.splitPeriodTorusHomeomorph j
            (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val) 1
          (PeriodTorusHigherHomology.homeomorphHomologyEquiv
            (Elliptic.flatTorusPeriodHomeomorph
              (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod.val) 1 a)) = _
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
              PeriodTorusHigherHomology.ProductTorus 3)) 1) a
  rw [PeriodFamily.Boundary.EllipticTopFibre.splitPeriod_comp_flatPeriod] at h
  exact h.symm

/-- The second finite source coordinate is the oriented primitive first character on nearby
degree-one homology. -/
theorem finiteSourceCoordinatesOne_second_formula (j : Elliptic.Kind)
    (a : NearbyH1) :
    finiteSourceCoordinatesOne j a 1 =
      (j.twist 0 : ℤ) * PeriodFamily.FlatTorus.singularH1Equiv a 0 := by
  change Elliptic.HigherHomology.torusH0Coordinates
      ((Elliptic.HigherHomology.periodCircleHomologyEquiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod 0
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 1 a)).2) = _
  rw [periodCircleHomologyEquiv_centralPeriodOne]
  exact splitFlatTorusHomeomorph_h1_secondCoordinate j a

/-- Passing through the finite-filling coordinate equivalence does not change the dual range of
the literal homology specialization. -/
theorem finiteActualSpecializationCoordinatesOne_dualRange
    (j : Elliptic.Kind) :
    LinearMap.range (finiteActualSpecializationCoordinatesOne j).dualMap =
      LinearMap.range (finiteSpecializationOne j).dualMap := by
  rw [finiteActualSpecializationCoordinatesOne,
    ← LinearMap.dualMap_comp_dualMap]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr
    (finiteTargetCoordinatesOne j).dualMap.surjective

/-- The character selected by the second cap-adapted source coordinate. -/
def finiteInvariantCharacterOne (j : Elliptic.Kind) :
    Module.Dual ℤ NearbyH1 :=
  (finiteSourceCoordinatesOne j).dualMap
    LinearMap.finTwoSecondCoordinate

/-- The second cap-adapted character is the regular primitive character up to the explicit
orientation unit. -/
theorem finiteInvariantCharacterOne_eq (j : Elliptic.Kind) :
    finiteInvariantCharacterOne j =
      (j.twist 0 : ℤ) • commonCharacterOne := by
  apply LinearMap.ext
  intro a
  change finiteSourceCoordinatesOne j a 1 =
    (j.twist 0 : ℤ) * commonCharacterOne a
  rw [finiteSourceCoordinatesOne_second_formula]
  rfl

/-- Multiples of the second cap-adapted character lie in the finite dual range exactly when their
coefficient is divisible by the cap order. -/
theorem smul_finiteInvariantCharacterOne_mem_actual_dualRange_iff
    (j : Elliptic.Kind) (z : ℤ) :
    z • finiteInvariantCharacterOne j ∈
        LinearMap.range (finiteSpecializationOne j).dualMap ↔
      (j.order : ℤ) ∣ z := by
  rw [← finiteActualSpecializationCoordinatesOne_dualRange,
    finiteActualSpecializationCoordinatesOne_factor]
  change z • (finiteSourceCoordinatesOne j).dualMap
      LinearMap.finTwoSecondCoordinate ∈
        LinearMap.range
          ((Elliptic.HigherHomology.periodCoverCoinvariantH1Map j
              (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).comp
            (finiteSourceCoordinatesOne j)).dualMap ↔ _
  rw [← map_smul]
  rw [LinearMap.dualMap_mem_range_comp_iff_of_surjective
    (finiteSourceCoordinatesOne j)
    (Elliptic.HigherHomology.periodCoverCoinvariantH1Map j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)
    (finiteSourceCoordinatesOne_surjective j)]
  apply LinearMap.smul_finTwoSecondCoordinate_mem_range_dualMap_iff
  · exact Elliptic.HigherHomology.periodCoverCoinvariantH1Map_firstAxis j _ 1
  · exact Elliptic.HigherHomology.periodCoverCoinvariantH1Map_second j _

/-- Multiples of the regular primitive character lie in a literal finite specialization's dual
range exactly when their coefficient is divisible by that finite point's order. -/
theorem smul_commonCharacterOne_mem_actual_dualRange_iff
    (j : Elliptic.Kind) (z : ℤ) :
    z • commonCharacterOne ∈
        LinearMap.range (finiteSpecializationOne j).dualMap ↔
      (j.order : ℤ) ∣ z := by
  cases j with
  | three =>
      simpa [finiteInvariantCharacterOne_eq, Elliptic.Kind.twist, ε, ε'] using
        smul_finiteInvariantCharacterOne_mem_actual_dualRange_iff
          Elliptic.Kind.three z
  | four =>
      simpa [finiteInvariantCharacterOne_eq, Elliptic.Kind.twist, ε, ε',
        smul_smul] using
          smul_finiteInvariantCharacterOne_mem_actual_dualRange_iff
            Elliptic.Kind.four (-z)

/-- At the order-three point, the regular primitive line extends precisely on `3ℤ`. -/
theorem orderThree_commonCharacterOne_extend_iff (z : ℤ) :
    z • commonCharacterOne ∈
        LinearMap.range (finiteSpecializationOne .three).dualMap ↔
      (3 : ℤ) ∣ z := by
  simpa [Elliptic.Kind.order] using
    smul_commonCharacterOne_mem_actual_dualRange_iff .three z

/-- At the order-four point, the regular primitive line extends precisely on `4ℤ`. -/
theorem orderFour_commonCharacterOne_extend_iff (z : ℤ) :
    z • commonCharacterOne ∈
        LinearMap.range (finiteSpecializationOne .four).dualMap ↔
      (4 : ℤ) ∣ z := by
  simpa [Elliptic.Kind.order] using
    smul_commonCharacterOne_mem_actual_dualRange_iff .four z

/-- Simultaneous extension through both finite fillings cuts out exactly `12ℤ` in the primitive
regular character line. -/
theorem commonCharacterOne_joint_finite_extend_iff (z : ℤ) :
    (z • commonCharacterOne ∈
          LinearMap.range (finiteSpecializationOne .three).dualMap ∧
        z • commonCharacterOne ∈
          LinearMap.range (finiteSpecializationOne .four).dualMap) ↔
      (12 : ℤ) ∣ z := by
  rw [orderThree_commonCharacterOne_extend_iff,
    orderFour_commonCharacterOne_extend_iff]
  omega

/-- The literal finite singular-cohomology pullback followed by normalized Kronecker evaluation,
viewed as an integral-linear map. -/
def evaluatedFinitePullbackOne (j : Elliptic.Kind) :
    FiniteCohomologyOne j →ₗ[ℤ] Module.Dual ℤ NearbyH1 :=
  addHomToIntLinear (finitePullbackOne j ≫ nearbyUCTEvaluationOne).hom

/-- Normalized finite-filling Kronecker evaluation viewed as an integral-linear map. -/
def finiteEvaluationOneLinear (j : Elliptic.Kind) :
    FiniteCohomologyOne j →ₗ[ℤ] Module.Dual ℤ (FiniteFillingH1 j) :=
  addHomToIntLinear (finiteEvaluationOne j).hom

/-- Kronecker naturality factors the evaluated pullback through the literal homology
specialization's dual. -/
theorem evaluatedFinitePullbackOne_eq (j : Elliptic.Kind) :
    evaluatedFinitePullbackOne j =
      (finiteSpecializationOne j).dualMap.comp
        (finiteEvaluationOneLinear j) := by
  apply LinearMap.ext
  intro a
  exact ConcreteCategory.congr_hom (finitePullbackOne_evaluation j) a

/-- The evaluated native singular-cohomology pullback has exactly the literal homology-dual
specialization range. -/
theorem evaluatedFinitePullbackOne_range (j : Elliptic.Kind) :
    LinearMap.range (evaluatedFinitePullbackOne j) =
      LinearMap.range (finiteSpecializationOne j).dualMap := by
  rw [evaluatedFinitePullbackOne_eq]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr
    ((ConcreteCategory.isIso_iff_bijective (finiteEvaluationOne j)).mp
      (finiteEvaluationOne_isIso j)).2

/-- The exact order-divisibility criterion, stated directly in the evaluated native
singular-cohomology pullback range. -/
theorem smul_commonCharacterOne_mem_evaluatedFinitePullback_range_iff
    (j : Elliptic.Kind) (z : ℤ) :
    z • commonCharacterOne ∈
        LinearMap.range (evaluatedFinitePullbackOne j) ↔
      (j.order : ℤ) ∣ z := by
  rw [evaluatedFinitePullbackOne_range,
    smul_commonCharacterOne_mem_actual_dualRange_iff]

/-- The two evaluated native finite pullbacks meet the primitive regular character line in
exactly `12ℤ`. -/
theorem commonCharacterOne_joint_evaluatedFinitePullback_iff (z : ℤ) :
    (z • commonCharacterOne ∈
          LinearMap.range (evaluatedFinitePullbackOne .three) ∧
        z • commonCharacterOne ∈
          LinearMap.range (evaluatedFinitePullbackOne .four)) ↔
      (12 : ℤ) ∣ z := by
  rw [evaluatedFinitePullbackOne_range, evaluatedFinitePullbackOne_range,
    commonCharacterOne_joint_finite_extend_iff]

end W4W1.CenterFiniteH1ExtensionRange
