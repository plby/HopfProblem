/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.Geometry.Toric.A2.CentralHomology
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.CollapseMatrix
import Lib.Geometry.Toric.A2.HomologySurjectivity
import Lib.Geometry.Toric.A2.LocalSystem
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Specialization
import Lib.LinearAlgebra.ExteriorPower.RankFourShear

/-!
# Integral coordinates of the nearby torus and the specialization

The homology of the nearby torus `F = (S¹)⁴` has the exterior coordinates: the augmentation in
degree zero, the period loops in degree one, the exterior square and cube coordinates in degrees
two and three, and the top class in degree four. Its integral cohomology has the dual coordinates
through the universal coefficient evaluation.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-! ### Homology coordinates -/

/-- The exterior coordinates of the homology of the nearby torus in degrees `0` to `4`. -/
def torusHomologyExteriorCoordinates (b : Fin 5) : H F b.1 ≃ₗ[ℤ] (Fin (exteriorRank b) → ℤ) :=
  match b with
  | ⟨0, _⟩ => (SingularHomology.connectedHomologyZeroEquiv F).trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  | ⟨1, _⟩ => (PeriodTorusHigherHomology.coordinateH1Equiv 4).symm
  | ⟨2, _⟩ => PeriodTorusHigherHomology.coordinateTorusH2Coordinates
  | ⟨3, _⟩ => PeriodTorusHigherHomology.coordinateTorusH3Coordinates
  | ⟨4, _⟩ => PeriodTorusHigherHomology.productTorusHomologyEquiv 4 4
  | ⟨n+5, h⟩ => absurd h (by omega)

theorem torusHomologyExteriorCoordinates_one :
  torusHomologyExteriorCoordinates 1 = (PeriodTorusHigherHomology.coordinateH1Equiv 4).symm := rfl
theorem torusHomologyExteriorCoordinates_two :
  torusHomologyExteriorCoordinates 2 = PeriodTorusHigherHomology.coordinateTorusH2Coordinates := rfl
theorem torusHomologyExteriorCoordinates_three :
  torusHomologyExteriorCoordinates 3 = PeriodTorusHigherHomology.coordinateTorusH3Coordinates := rfl
theorem torusHomologyExteriorCoordinates_four :
  torusHomologyExteriorCoordinates 4 (PeriodTorusHigherHomology.productTorusTopClass 4) = ![1] := by
  show PeriodTorusHigherHomology.productTorusHomologyEquiv 4 4 (PeriodTorusHigherHomology.productTorusTopClass 4) = ![1]
  rw [PeriodTorusHigherHomology.productTorusHomologyEquiv_topClass]
  funext i
  fin_cases i
  rfl

/-! ### Cohomology coordinates -/

section Cohomology

open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

theorem torusHomology_projective (m : ℕ) : Module.Projective ℤ ((chains F).homology m) :=
  Module.Projective.of_equiv (PeriodTorusHigherHomology.productTorusHomologyEquiv 4 m).symm

/-- The Kronecker evaluation of the nearby torus in positive degrees, an isomorphism. -/
def torusEvaluationEquiv (m : ℕ) : Hco F (m + 1) ≃+ (H F (m + 1) →ₗ[ℤ] ℤ) :=
  haveI := torusHomology_projective m
  haveI := singularUliftIntCohomologyEvaluation_isIso_of_projective F m
  (asIso (uliftIntCohomologyEvaluation (chains F) m)).addCommGroupIsoToAddEquiv

/-- Degree zero. -/
def torusEvaluationZero : Hco F 0 ≃+ (H F 0 →ₗ[ℤ] ℤ) :=
  (uliftCohomologyEquiv F 0).trans
    (LinearEquiv.ofBijective _ (SingularCohomologyCoverTransfer.uct_zero (TopCat.of F))).toAddEquiv

end Cohomology

/-- The exterior coordinates of the integral cohomology of the nearby torus: the dual coordinates
of the homology coordinates through the universal coefficient evaluation. -/
def torusExteriorCoordinates (b : Fin 5) : Hco F b.1 ≃+ (Fin (exteriorRank b) → ℤ) :=
  match b with
  | ⟨0, _⟩ => torusEvaluationZero.trans (dualCoords (torusHomologyExteriorCoordinates 0))
  | ⟨m+1, h⟩ => (torusEvaluationEquiv m).trans (dualCoords (torusHomologyExteriorCoordinates ⟨m+1, h⟩))

theorem torusExteriorCoordinates_evaluation (n : Fin 4) (a : Hco F (n.1+1)) (z : H F (n.1+1)) :
  (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
    (SingularChains.singularComplex F) n.1).hom a z =
    torusExteriorCoordinates n.succ a ⬝ᵥ torusHomologyExteriorCoordinates n.succ z := by
  fin_cases n <;> exact dualCoords_spec _ _ z

end Geometry.Toric.A2
