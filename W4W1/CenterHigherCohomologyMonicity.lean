/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.LinearAlgebra.Dual.TriangularRankTwoInjective
import W4W1.CenterHigherFiniteSpecialization
import W4W1.CenterHigherCohomologySpecialization

/-!
# Monicity of the finite higher-cohomology pullbacks

The actual finite H2 and H3 homology specialization maps have full-rank image in their
rank-two targets.  Their dual maps are therefore injective.  Kronecker naturality transports
this fact to monicity of the literal singular-cohomology pullbacks used by the center nearby
comparison.

This CHARGED application owner proves only these finite pullback injectivity and monicity
statements. It makes no sheaf-stalk, nearby-cycle, constructibility, global-assembly, spectral
sequence, differential, or world-arrow claim.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace W4W1.CenterHigherCohomologyMonicity

open W4W1.CenterHigherFiniteSpecialization
open W4W1.CenterHigherCohomologySpecialization

theorem finiteActualSpecializationCoordinatesTwo_dualMap_injective
    (j : Elliptic.Kind) :
    Function.Injective (finiteActualSpecializationCoordinatesTwo j).dualMap := by
  rw [finiteActualSpecializationCoordinatesTwo_factor,
    ← LinearMap.dualMap_comp_dualMap]
  apply (LinearMap.dualMap_injective_of_surjective
    (finiteSourceCoordinatesTwo_surjective j)).comp
  apply LinearMap.dualMap_injective_of_finTwo_triangular
    (Elliptic.HigherHomology.periodCoverCoinvariantH2Map j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)
    (Elliptic.HigherHomology.fibreNormIndex j : ℤ)
  · exact Elliptic.HigherHomology.periodCoverCoinvariantH2Map_firstAxis j _ 1
  · exact Elliptic.HigherHomology.periodCoverCoinvariantH2Map_second j _
  · exact_mod_cast (Elliptic.HigherHomology.fibreNormIndex_pos j).ne'

theorem finiteActualSpecializationCoordinatesThree_dualMap_injective
    (j : Elliptic.Kind) :
    Function.Injective (finiteActualSpecializationCoordinatesThree j).dualMap := by
  rw [finiteActualSpecializationCoordinatesThree_factor,
    ← LinearMap.dualMap_comp_dualMap]
  apply (LinearMap.dualMap_injective_of_surjective
    (finiteSourceCoordinatesThree_surjective j)).comp
  apply LinearMap.dualMap_injective_of_finTwo_triangular
    (Elliptic.HigherHomology.periodCoverCoinvariantH3Map j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)
    (Elliptic.HigherHomology.fibreNormIndex j : ℤ)
  · exact Elliptic.HigherHomology.periodCoverCoinvariantH3Map_firstAxis j _ 1
  · exact Elliptic.HigherHomology.periodCoverCoinvariantH3Map_second j _
  · exact_mod_cast (Elliptic.HigherHomology.fibreNormIndex_pos j).ne'

theorem finiteSpecializationTwo_dualMap_injective (j : Elliptic.Kind) :
    Function.Injective (finiteSpecializationTwo j).dualMap := by
  let E := (finiteTargetCoordinatesTwo j).toLinearMap
  have hcomp : Function.Injective
      ((finiteSpecializationTwo j).dualMap.comp E.dualMap) := by
    rw [LinearMap.dualMap_comp_dualMap]
    exact finiteActualSpecializationCoordinatesTwo_dualMap_injective j
  exact Function.Injective.of_comp_right hcomp
    (finiteTargetCoordinatesTwo j).dualMap.surjective

theorem finiteSpecializationThree_dualMap_injective (j : Elliptic.Kind) :
    Function.Injective (finiteSpecializationThree j).dualMap := by
  let E := (finiteTargetCoordinatesThree j).toLinearMap
  have hcomp : Function.Injective
      ((finiteSpecializationThree j).dualMap.comp E.dualMap) := by
    rw [LinearMap.dualMap_comp_dualMap]
    exact finiteActualSpecializationCoordinatesThree_dualMap_injective j
  exact Function.Injective.of_comp_right hcomp
    (finiteTargetCoordinatesThree j).dualMap.surjective

theorem finitePullbackTwo_injective (j : Elliptic.Kind) :
    Function.Injective (finitePullbackTwo j) := by
  intro a b hab
  have hcomp :
      (finitePullbackTwo j ≫ nearbyEvaluationTwo) a =
        (finitePullbackTwo j ≫ nearbyEvaluationTwo) b :=
    congrArg (fun x ↦ nearbyEvaluationTwo x) hab
  rw [finitePullbackTwo_evaluation] at hcomp
  have heval : finiteEvaluationTwo j a = finiteEvaluationTwo j b :=
    finiteSpecializationTwo_dualMap_injective j hcomp
  exact ((ConcreteCategory.isIso_iff_bijective (finiteEvaluationTwo j)).mp
    (finiteEvaluationTwo_isIso j)).1 heval

theorem finitePullbackThree_injective (j : Elliptic.Kind) :
    Function.Injective (finitePullbackThree j) := by
  intro a b hab
  have hcomp :
      (finitePullbackThree j ≫ nearbyEvaluationThree) a =
        (finitePullbackThree j ≫ nearbyEvaluationThree) b :=
    congrArg (fun x ↦ nearbyEvaluationThree x) hab
  rw [finitePullbackThree_evaluation] at hcomp
  have heval : finiteEvaluationThree j a = finiteEvaluationThree j b :=
    finiteSpecializationThree_dualMap_injective j hcomp
  exact ((ConcreteCategory.isIso_iff_bijective (finiteEvaluationThree j)).mp
    (finiteEvaluationThree_isIso j)).1 heval

theorem finitePullbackTwo_mono (j : Elliptic.Kind) : Mono (finitePullbackTwo j) :=
  (AddCommGrpCat.mono_iff_injective _).mpr (finitePullbackTwo_injective j)

theorem finitePullbackThree_mono (j : Elliptic.Kind) : Mono (finitePullbackThree j) :=
  (AddCommGrpCat.mono_iff_injective _).mpr (finitePullbackThree_injective j)

end W4W1.CenterHigherCohomologyMonicity
