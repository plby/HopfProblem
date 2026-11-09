/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.TorusInvariants
import Lib.AlgebraicTopology.SingularCochains.CapProduct.Cup
import Lib.AlgebraicTopology.SingularCochains.CoefficientIso
import Lib.AlgebraicTopology.SingularCochains.TorusCupProduct
import Lib.AlgebraicTopology.SingularCochains.TorusEvaluation
import Lib.AlgebraicTopology.SingularCochains.IntegralRing.CoefficientComparison
import Lib.AlgebraicTopology.SingularHomology.TorusPascalCoordinates

/-!
# The cup marking of the fibre torus and its evaluation coordinate

The fibre cohomology `TorusCohomology b = Hᵇ(T⁴; ULift ℤ)` is identified with integral
cohomology by the coefficient isomorphism `ULift ℤ ≅ ℤ`.  Through it the exterior cohomology
isomorphism `Φ : ⋀ᵇ Hom(ℤ⁴, ℤ) ≅ Hᵇ(T⁴; ℤ)` gives the marked exterior cohomology of the fibre,
and the evaluation coordinate `τ_b = d_b⁻¹ β_b` gives the marked evaluation
`TorusCohomology b → ⋀ᵇ Hom(ℤ⁴, ℤ)`, with `τ_b Φ = id` in every degree, including `b = 4`
(textbook P009b, P016a).  In positive degree the determinant coordinates of the marked evaluation
are the universal-coefficient values on the coordinate subtori; in degrees one to three these are
the lexicographic dual coordinates at the reversed index `Fin.rev i`.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace Center.Native
universe u v w

namespace Center.Native.ForwardPage

/-- The coefficient isomorphism `Hᵇ(T⁴; ULift ℤ) ≅ Hᵇ(T⁴; ℤ)`. -/
def torusCoefficientEquiv (b : ℕ) : TorusCohomology b ≃ₗ[ℤ]
    AlgebraicTopology.SingularCochains.integralCohomology (Torus 4) b :=
  (((HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) b).mapIso
    (AlgebraicTopology.SingularCochains.coefficientIso (Torus 4)
      (A := IntCoeff) (B := AddCommGrpCat.of ℤ) AddEquiv.ulift)).addCommGroupIsoToAddEquiv).toIntLinearEquiv

/-- The coefficient isomorphism is the coefficient normalization of the integral ring. -/
private theorem torusCoefficientEquiv_eq (b : ℕ) (x : TorusCohomology b) :
    torusCoefficientEquiv b x =
      SingularIntegralCohomology.coefficientNormalization (SingularIntegralCohomology.torus 4) b x := by
  have h : (AlgebraicTopology.SingularCochains.coefficientIso (Torus 4)
      (A := IntCoeff) (B := AddCommGrpCat.of ℤ) AddEquiv.ulift).hom =
      (SingularIntegralCohomology.coefficientComplexIso ULift.ringEquiv
        (SingularIntegralCohomology.torus 4)).hom := by
    ext n c
    rfl
  change HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.coefficientIso (Torus 4)
      (A := IntCoeff) (B := AddCommGrpCat.of ℤ) AddEquiv.ulift).hom b x =
    HomologicalComplex.homologyMap (SingularIntegralCohomology.coefficientComplexIso ULift.ringEquiv
        (SingularIntegralCohomology.torus 4)).hom b x
  rw [h]

/-- The marked exterior cohomology `⋀ᵇ Hom(ℤ⁴, ℤ) ≅ Hᵇ(T⁴; ULift ℤ)`. -/
def markedExteriorCohomology (b : ℕ) : (⋀[ℤ]^b (Module.Dual ℤ (Fin 4 → ℤ))) ≃ₗ[ℤ] TorusCohomology b :=
  (PeriodTorusHigherHomology.exteriorCohomology 4 b).trans (torusCoefficientEquiv b).symm

/-- The marked evaluation `τ_b : Hᵇ(T⁴; ULift ℤ) → ⋀ᵇ Hom(ℤ⁴, ℤ)`. -/
def markedTorusEvaluation (b : ℕ) : TorusCohomology b →ₗ[ℤ] (⋀[ℤ]^b (Module.Dual ℤ (Fin 4 → ℤ))) :=
  (PeriodTorusHigherHomology.evaluationMarking 4 b).comp (torusCoefficientEquiv b).toLinearMap

/-- `τ_b Φ = id` on the marked fibre torus, in every degree. -/
theorem markedTorusEvaluation_cup (b : ℕ) (x : (⋀[ℤ]^b (Module.Dual ℤ (Fin 4 → ℤ)))) :
    markedTorusEvaluation b (markedExteriorCohomology b x) = x := by
  rw [markedTorusEvaluation, LinearMap.comp_apply, markedExteriorCohomology, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    PeriodTorusHigherHomology.evaluationMarking_exteriorCohomology]

/-- In positive degree the determinant coordinates of `τ_b` are the universal-coefficient values
on the coordinate subtori. -/
theorem markedTorusEvaluation_subtorus (q : ℕ) (x : TorusCohomology (q + 1)) (i : Fin ((4 : ℕ).choose (q + 1))) :
    PeriodTorusHigherHomology.determinantCoordinate 4 (q + 1) (markedTorusEvaluation (q + 1) x) i =
    torusCohomologyDual q x (_root_.PeriodTorusHigherHomology.coordinateTorusClass 4 (q + 1) i) := by
  have h1 : PeriodTorusHigherHomology.determinantCoordinate 4 (q + 1) (markedTorusEvaluation (q + 1) x) =
      PeriodTorusHigherHomology.subtorusEvaluation 4 (q + 1) (torusCoefficientEquiv (q + 1) x) :=
    LinearEquiv.apply_symm_apply (PeriodTorusHigherHomology.determinantCoordinate 4 (q + 1)) _
  have h2 : torusCohomologyDual q x (_root_.PeriodTorusHigherHomology.coordinateTorusClass 4 (q + 1) i) =
      AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
        (AlgebraicTopology.SingularCochains.chains (Torus 4)) q x
        (_root_.PeriodTorusHigherHomology.coordinateTorusClass 4 (q + 1) i) :=
    rfl
  rw [h1, PeriodTorusHigherHomology.subtorusEvaluation_succ, torusCoefficientEquiv_eq, h2]
  refine (SingularIntegralCohomology.evaluation_eq_localUCT (SingularIntegralCohomology.torus 4) q _ _).symm.trans ?_
  exact SingularIntegralCohomology.coefficientNormalization_evaluation (SingularIntegralCohomology.torus 4) q x
    (_root_.PeriodTorusHigherHomology.coordinateTorusClass 4 (q + 1) i)

/-- The determinant coordinate vector `d_b τ_b : Hᵇ(T⁴; ULift ℤ) → ℤ^(4 choose b)`. -/
def markedTorusVector (b : ℕ) : TorusCohomology b →ₗ[ℤ] (Fin ((4 : ℕ).choose b) → ℤ) :=
  (PeriodTorusHigherHomology.determinantCoordinate 4 b).toLinearMap.comp (markedTorusEvaluation b)

private theorem markedTorusEvaluation_coordinates_1_value (x : TorusCohomology 1)
    (i : Fin ((4 : ℕ).choose 1)) :
    PeriodTorusHigherHomology.determinantCoordinate 4 1 (markedTorusEvaluation 1 x) i =
      dualCoords (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 4).symm (torusCohomologyDual 0 x)
        (Fin.rev i) := by
  rw [markedTorusEvaluation_subtorus, dualCoords_apply, LinearEquiv.symm_symm]
  exact congrArg _ (PeriodTorusHigherHomology.coordinateTorusClass_one_eq i)

private theorem markedTorusEvaluation_coordinates_2_value (x : TorusCohomology 2)
    (i : Fin ((4 : ℕ).choose 2)) :
    PeriodTorusHigherHomology.determinantCoordinate 4 2 (markedTorusEvaluation 2 x) i =
      dualCoords _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates (torusCohomologyDual 1 x)
        (Fin.rev i) := by
  rw [markedTorusEvaluation_subtorus, dualCoords_apply]
  exact congrArg _ (PeriodTorusHigherHomology.coordinateTorusClass_two_eq i)

private theorem markedTorusEvaluation_coordinates_3_value (x : TorusCohomology 3)
    (i : Fin ((4 : ℕ).choose 3)) :
    PeriodTorusHigherHomology.determinantCoordinate 4 3 (markedTorusEvaluation 3 x) i =
      dualCoords _root_.PeriodTorusHigherHomology.coordinateTorusH3Coordinates (torusCohomologyDual 2 x)
        (Fin.rev i) := by
  rw [markedTorusEvaluation_subtorus, dualCoords_apply]
  exact congrArg _ (PeriodTorusHigherHomology.coordinateTorusClass_three_eq i)

/-- In degree one the marked evaluation coordinates are the dual coordinates of the period
loops, at the reversed index. -/
theorem markedTorusEvaluation_coordinates_1 (x : TorusCohomology 1) :
    PeriodTorusHigherHomology.determinantCoordinate 4 1 (markedTorusEvaluation 1 x) =
      dualCoords (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 4).symm (torusCohomologyDual 0 x) ∘ Fin.rev :=
  funext fun i => markedTorusEvaluation_coordinates_1_value x i

/-- In degree two the marked evaluation coordinates are the lexicographic dual coordinates, at
the reversed index. -/
theorem markedTorusEvaluation_coordinates_2 (x : TorusCohomology 2) :
    PeriodTorusHigherHomology.determinantCoordinate 4 2 (markedTorusEvaluation 2 x) =
      dualCoords _root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates (torusCohomologyDual 1 x) ∘ Fin.rev :=
  funext fun i => markedTorusEvaluation_coordinates_2_value x i

/-- In degree three the marked evaluation coordinates are the lexicographic dual coordinates, at
the reversed index. -/
theorem markedTorusEvaluation_coordinates_3 (x : TorusCohomology 3) :
    PeriodTorusHigherHomology.determinantCoordinate 4 3 (markedTorusEvaluation 3 x) =
      dualCoords _root_.PeriodTorusHigherHomology.coordinateTorusH3Coordinates (torusCohomologyDual 2 x) ∘ Fin.rev :=
  funext fun i => markedTorusEvaluation_coordinates_3_value x i

end Center.Native.ForwardPage
