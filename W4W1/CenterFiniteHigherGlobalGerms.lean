/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterCuspPositiveGlobalGerms
import W4W1.CenterHigherNearbyNormalizedFinal

/-!
# Finite-puncture range of higher regular global germs

The completed normalized finite-puncture comparisons evaluate the germ of an actual regular
degree-two or degree-three global section as its primitive integer coordinate times the paper's
common character.  The exact native range criteria then show that every even coordinate lifts
through both genuine finite-stalk open-restriction units.

This file concerns only germs at the two finite punctures.  It makes no cusp claim, constructs no
whole-base section or Leray-page coordinate, and uses no defect sheaf, spectral sequence,
convergence datum, abutment, differential, filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterFiniteHigherGlobalGerms

open TopCat.Sheaf.OpenRestriction
open W4W1.CenterCuspPositiveGlobalGerms
open W4W1.CenterCuspPositiveTargetStalk
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherNearbyComparison
open W4W1.CenterHigherNearbyNormalizedFinal
open W4W1.CenterHigherNearbyRemainder
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterPuncturedRadiusSections
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherComparisonActual
open W4W1.CenterRegularHigherLocalSystem
open W4W1.CenterRegularHigherMonodromy
open W4W1.CenterRegularHigherNearbyModels

attribute [local instance]
  SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
  W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction

abbrev Base := SpecialPeriods.TriangleCompactifiedOrbitSpace

abbrev R2 : TopCat.Sheaf AddCommGrpCat (TopCat.of Base) := RPositive 1

abbrev NearbyR2 : TopCat.Sheaf AddCommGrpCat (TopCat.of Base) :=
  (nearbyExtension regularOpen).obj R2

/-- Global sections of the actual degree-two nearby extension. -/
abbrev NearbyGlobalSectionsTwo :=
  ((NearbyR2.obj.obj (op (⊤ : Opens (TopCat.of Base)))) : Type)

/-- The primitive integral coordinate on actual degree-two nearby global sections. -/
def nearbyGlobalSectionsTwoEquivInt : NearbyGlobalSectionsTwo ≃ₗ[ℤ] ℤ :=
  (AddEquiv.refl ActualRegularSectionsTwo).toIntLinearEquiv.trans
    actualRegularSectionsTwoEquivInt

abbrev R3 : TopCat.Sheaf AddCommGrpCat (TopCat.of Base) := RPositive 2

abbrev NearbyR3 : TopCat.Sheaf AddCommGrpCat (TopCat.of Base) :=
  (nearbyExtension regularOpen).obj R3

/-- Global sections of the actual degree-three nearby extension. -/
abbrev NearbyGlobalSectionsThree :=
  ((NearbyR3.obj.obj (op (⊤ : Opens (TopCat.of Base)))) : Type)

/-- The primitive integral coordinate on actual degree-three nearby global sections. -/
def nearbyGlobalSectionsThreeEquivInt : NearbyGlobalSectionsThree ≃ₗ[ℤ] ℤ :=
  (AddEquiv.refl ActualRegularSectionsThree).toIntLinearEquiv.trans
    actualRegularSectionsThreeEquivInt

/-- Evaluation of a geometric degree-two global section at the normalized finite neighborhood
is its integer coordinate times the primitive common character. -/
theorem normalizedNeighborhoodEvaluation_global_two
    (j : Elliptic.Kind)
    (s : ((regularGeometricH2LocalSystem.obj.obj
      (op (⊤ : Opens (TopCat.of regularOpen)))) : Type)) :
    ((normalizedNeighborhoodEvaluation 2 j).app
      ⟨(⊤ : Opens (TopCat.of Base)), by simp⟩ s :
        LocalInvariantCoefficients 2 j).1 =
      (regularGeometricH2GlobalSectionsEquivInt s) • commonCharacterTwo := by
  let _ : PathConnectedSpace SpecialPeriods.Triangle.freeGroupCover.TotalSpace :=
    SpecialPeriods.Triangle.freeGroupCover_totalSpace_pathConnectedSpace
  let U : OpenNhds (X := TopCat.of Base) (finitePoint j) := ⟨⊤, by simp⟩
  let r := chosenNeighborhoodRadius j U
  let base := normalizedRadiusBase j r
    (chosenNeighborhoodRadius_pos j U) (chosenNeighborhoodRadius_small j U)
  let D := radiusCyclicComponentData j
    (chosenNeighborhoodRadius_pos j U) (chosenNeighborhoodRadius_small j U) base
    (normalizedRadiusComponentStabilizer j r
      (chosenNeighborhoodRadius_pos j U) (chosenNeighborhoodRadius_small j U))
  let hreg : regularCoordinateDisc j r ≤ preimageOpen regularOpen U.1 :=
    fun _ hx ↦ chosenNeighborhoodDisc_subset j U hx
  let z := PrincipalCoverLocalSystem.liftedInclusion
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection hreg D.base
  change s.1 z = _
  have hz : s.1 z =
      (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap s :
          Module.Dual ℤ (FibreHomology 2)) := by
    calc
      s.1 z = s.1 ⟨z.1, trivial⟩ := congrArg s.1 (Subtype.ext rfl)
      _ = _ := (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients_apply
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap s z.1).symm
  rw [hz]
  let phi := PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap s
  have hphi := regularGeometricH2InvariantCoefficientsEquivInt.symm_apply_apply phi
  apply_fun Subtype.val at hphi
  exact hphi.symm

/-- The completed comparison/evaluation coordinate on the actual degree-two nearby stalk at a
finite puncture. -/
def finiteNearbyEvaluationTwo (j : Elliptic.Kind) :
    finiteNearbySections 0 2 j ⟶
      AddCommGrpCat.of (Module.Dual ℤ
        W4W1.CenterHigherFiniteSpecialization.NearbyH2) :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
      (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
        comparisonHomTwo).hom) ≫
    TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
      (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
        regularGeometricH2LocalSystem).obj)
      (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j))
      (normalizedNeighborhoodEvaluation 2 j) ≫
    localInvariantTwoCoordinate j

/-- The actual degree-two finite nearby evaluation is injective. -/
theorem finiteNearbyEvaluationTwo_injective (j : Elliptic.Kind) :
    Function.Injective (finiteNearbyEvaluationTwo j) := by
  letI : IsIso comparisonHomTwo := comparisonHomTwo_isIso
  let pushed := (TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
    comparisonHomTwo
  letI : IsIso pushed := CategoryTheory.Functor.map_isIso _ comparisonHomTwo
  letI : IsIso pushed.hom := by
    change IsIso ((CategoryTheory.sheafToPresheaf _ _).map pushed)
    exact CategoryTheory.Functor.map_isIso _ pushed
  letI : IsIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map pushed.hom) :=
    CategoryTheory.Functor.map_isIso _ pushed.hom
  letI : IsIso
      (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
        (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
          regularGeometricH2LocalSystem).obj)
        (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j))
        (normalizedNeighborhoodEvaluation 2 j)) :=
    normalizedNeighborhoodEvaluation_stalkMap_isIso 2 j
  letI : Mono (localInvariantTwoCoordinate j) := localInvariantTwoCoordinate_mono j
  intro a b hab
  apply (ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstance : IsIso
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map pushed.hom)) |>.1
  apply (ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstance : IsIso
        (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
          (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
            regularGeometricH2LocalSystem).obj)
          (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j))
          (normalizedNeighborhoodEvaluation 2 j))) |>.1
  apply (AddCommGrpCat.mono_iff_injective (localInvariantTwoCoordinate j)).mp inferInstance
  exact hab

/-- The geometric and paper degree-two primitive characters are literally equal. -/
theorem commonCharacterTwo_eq_paperCommonCharacterTwo :
    commonCharacterTwo =
      W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterTwo := by
  apply LinearMap.ext
  intro a
  simp [commonCharacterTwo,
    W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterTwo,
    TrianglePeriodFamilyHomologyLattice.functionalTwo_apply]

/-- Evaluation of the finite germ of an actual regular degree-two global section is its integer
coordinate times the paper's primitive common character. -/
theorem finiteNearbyEvaluationTwo_globalGerm (j : Elliptic.Kind)
    (s : NearbyGlobalSectionsTwo) :
    finiteNearbyEvaluationTwo j
        (NearbyR2.presheaf.germ (⊤ : Opens (TopCat.of Base)) (finitePoint j)
          (by simp) s) =
      (nearbyGlobalSectionsTwoEquivInt s) •
        W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterTwo := by
  let G := regularNearbyDegreePresheaf 2
  let f : NearbyR2.obj ⟶ G :=
    (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
      comparisonHomTwo).hom)
  let D := normalizedNeighborhoodEvaluation 2 j
  change localInvariantTwoCoordinate j
      (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
        G (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j)) D
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map f
          (NearbyR2.presheaf.germ (⊤ : Opens (TopCat.of Base)) (finitePoint j)
            (by simp) s))) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap_germ]
  let t := f.app (op (⊤ : Opens (TopCat.of Base))) s
  have hcoord : regularGeometricH2GlobalSectionsEquivInt t =
      nearbyGlobalSectionsTwoEquivInt s := rfl
  have heval := normalizedNeighborhoodEvaluation_global_two j t
  change ((D.app ⟨(⊤ : Opens (TopCat.of Base)), by simp⟩ t :
    LocalInvariantCoefficients 2 j).1) = _
  rw [show D = normalizedNeighborhoodEvaluation 2 j from rfl, heval,
    hcoord, commonCharacterTwo_eq_paperCommonCharacterTwo]

/-- Every even actual regular degree-two coordinate has a germ lifting through the genuine
finite-stalk unit. -/
theorem exists_finiteStalkPreimage_globalGerm_two_of_even
    (j : Elliptic.Kind) (s : NearbyGlobalSectionsTwo)
    (heven : (2 : ℤ) ∣ nearbyGlobalSectionsTwoEquivInt s) :
    NearbyR2.presheaf.germ (⊤ : Opens (TopCat.of Base)) (finitePoint j)
        (by simp) s ∈ Set.range (finiteNearbyUnit 0 2 j) := by
  let c := degreeTwoComparison (normalizedDegreeTwoFinalLinks j)
  have hmem : (nearbyGlobalSectionsTwoEquivInt s) •
      W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterTwo ∈
        LinearMap.range (evaluatedFiniteNearbyTwo c) := by
    apply (smul_paperCommonCharacterTwo_mem_evaluatedFiniteNearby_range_iff c _).mpr
    cases j with
    | three => simp [Elliptic.HigherHomology.fibreNormIndex_three]
    | four =>
        simpa [Elliptic.HigherHomology.fibreNormIndex_four, Elliptic.Kind.twist, ε, ε']
          using dvd_mul_of_dvd_left heven (3 : ℤ)
  obtain ⟨a, ha⟩ := hmem
  refine ⟨a, ?_⟩
  apply finiteNearbyEvaluationTwo_injective j
  rw [finiteNearbyEvaluationTwo_globalGerm]
  change
    ((finiteNearbyUnit 0 2 j ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
            (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
              comparisonHomTwo).hom) ≫
          TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
            (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
              regularGeometricH2LocalSystem).obj)
            (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j))
            (normalizedNeighborhoodEvaluation 2 j) ≫
          localInvariantTwoToNearby j ≫ nearbyEvaluationTwo).hom a) = _ at ha
  rw [localInvariantTwoToNearby_evaluation] at ha
  exact ha

/-- Every even actual regular degree-two coordinate lifts at both finite punctures. -/
theorem exists_both_finiteStalkPreimages_globalGerm_two_of_even
    (s : NearbyGlobalSectionsTwo)
    (heven : (2 : ℤ) ∣ nearbyGlobalSectionsTwoEquivInt s) :
    ∀ j : Elliptic.Kind,
      NearbyR2.presheaf.germ (⊤ : Opens (TopCat.of Base)) (finitePoint j)
          (by simp) s ∈ Set.range (finiteNearbyUnit 0 2 j) :=
  fun j ↦ exists_finiteStalkPreimage_globalGerm_two_of_even j s heven

/-! ## Degree three -/

/-- Evaluation of a geometric degree-three global section at the normalized finite neighborhood
is its integer coordinate times the primitive common character. -/
theorem normalizedNeighborhoodEvaluation_global_three
    (j : Elliptic.Kind)
    (s : ((regularGeometricH3LocalSystem.obj.obj
      (op (⊤ : Opens (TopCat.of regularOpen)))) : Type)) :
    ((normalizedNeighborhoodEvaluation 3 j).app
      ⟨(⊤ : Opens (TopCat.of Base)), by simp⟩ s :
        LocalInvariantCoefficients 3 j).1 =
      (regularGeometricH3GlobalSectionsEquivInt s) • commonCharacterThree := by
  let _ : PathConnectedSpace SpecialPeriods.Triangle.freeGroupCover.TotalSpace :=
    SpecialPeriods.Triangle.freeGroupCover_totalSpace_pathConnectedSpace
  let U : OpenNhds (X := TopCat.of Base) (finitePoint j) := ⟨⊤, by simp⟩
  let r := chosenNeighborhoodRadius j U
  let base := normalizedRadiusBase j r
    (chosenNeighborhoodRadius_pos j U) (chosenNeighborhoodRadius_small j U)
  let D := radiusCyclicComponentData j
    (chosenNeighborhoodRadius_pos j U) (chosenNeighborhoodRadius_small j U) base
    (normalizedRadiusComponentStabilizer j r
      (chosenNeighborhoodRadius_pos j U) (chosenNeighborhoodRadius_small j U))
  let hreg : regularCoordinateDisc j r ≤ preimageOpen regularOpen U.1 :=
    fun _ hx ↦ chosenNeighborhoodDisc_subset j U hx
  let z := PrincipalCoverLocalSystem.liftedInclusion
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection hreg D.base
  change s.1 z = _
  have hz : s.1 z =
      (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap s :
          Module.Dual ℤ (FibreHomology 3)) := by
    calc
      s.1 z = s.1 ⟨z.1, trivial⟩ := congrArg s.1 (Subtype.ext rfl)
      _ = _ := (PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients_apply
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection
        W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap s z.1).symm
  rw [hz]
  let phi := PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection
    W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap s
  have hphi := regularGeometricH3InvariantCoefficientsEquivInt.symm_apply_apply phi
  apply_fun Subtype.val at hphi
  exact hphi.symm

/-- The completed comparison/evaluation coordinate on the actual degree-three nearby stalk at a
finite puncture. -/
def finiteNearbyEvaluationThree (j : Elliptic.Kind) :
    finiteNearbySections 0 3 j ⟶
      AddCommGrpCat.of (Module.Dual ℤ
        W4W1.CenterHigherFiniteSpecialization.NearbyH3) :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
      (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
        comparisonHomThree).hom) ≫
    TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
      (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
        regularGeometricH3LocalSystem).obj)
      (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j))
      (normalizedNeighborhoodEvaluation 3 j) ≫
    localInvariantThreeCoordinate j

/-- The actual degree-three finite nearby evaluation is injective. -/
theorem finiteNearbyEvaluationThree_injective (j : Elliptic.Kind) :
    Function.Injective (finiteNearbyEvaluationThree j) := by
  letI : IsIso comparisonHomThree := comparisonHomThree_isIso
  let pushed := (TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
    comparisonHomThree
  letI : IsIso pushed := CategoryTheory.Functor.map_isIso _ comparisonHomThree
  letI : IsIso pushed.hom := by
    change IsIso ((CategoryTheory.sheafToPresheaf _ _).map pushed)
    exact CategoryTheory.Functor.map_isIso _ pushed
  letI : IsIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map pushed.hom) :=
    CategoryTheory.Functor.map_isIso _ pushed.hom
  letI : IsIso
      (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
        (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
          regularGeometricH3LocalSystem).obj)
        (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j))
        (normalizedNeighborhoodEvaluation 3 j)) :=
    normalizedNeighborhoodEvaluation_stalkMap_isIso 3 j
  letI : Mono (localInvariantThreeCoordinate j) := localInvariantThreeCoordinate_mono j
  intro a b hab
  apply (ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstance : IsIso
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map pushed.hom)) |>.1
  apply (ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstance : IsIso
        (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
          (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
            regularGeometricH3LocalSystem).obj)
          (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j))
          (normalizedNeighborhoodEvaluation 3 j))) |>.1
  apply (AddCommGrpCat.mono_iff_injective (localInvariantThreeCoordinate j)).mp inferInstance
  exact hab

/-- The geometric and paper degree-three primitive characters are literally equal. -/
theorem commonCharacterThree_eq_paperCommonCharacterThree :
    commonCharacterThree =
      W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterThree := by
  rfl

/-- Evaluation of the finite germ of an actual regular degree-three global section is its integer
coordinate times the paper's primitive common character. -/
theorem finiteNearbyEvaluationThree_globalGerm (j : Elliptic.Kind)
    (s : NearbyGlobalSectionsThree) :
    finiteNearbyEvaluationThree j
        (NearbyR3.presheaf.germ (⊤ : Opens (TopCat.of Base)) (finitePoint j)
          (by simp) s) =
      (nearbyGlobalSectionsThreeEquivInt s) •
        W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterThree := by
  let G := regularNearbyDegreePresheaf 3
  let f : NearbyR3.obj ⟶ G :=
    (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
      comparisonHomThree).hom)
  let D := normalizedNeighborhoodEvaluation 3 j
  change localInvariantThreeCoordinate j
      (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
        G (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j)) D
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map f
          (NearbyR3.presheaf.germ (⊤ : Opens (TopCat.of Base)) (finitePoint j)
            (by simp) s))) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap_germ]
  let t := f.app (op (⊤ : Opens (TopCat.of Base))) s
  have hcoord : regularGeometricH3GlobalSectionsEquivInt t =
      nearbyGlobalSectionsThreeEquivInt s := rfl
  have heval := normalizedNeighborhoodEvaluation_global_three j t
  change ((D.app ⟨(⊤ : Opens (TopCat.of Base)), by simp⟩ t :
    LocalInvariantCoefficients 3 j).1) = _
  rw [show D = normalizedNeighborhoodEvaluation 3 j from rfl, heval,
    hcoord, commonCharacterThree_eq_paperCommonCharacterThree]

/-- Every even actual regular degree-three coordinate has a germ lifting through the genuine
finite-stalk unit. -/
theorem exists_finiteStalkPreimage_globalGerm_three_of_even
    (j : Elliptic.Kind) (s : NearbyGlobalSectionsThree)
    (heven : (2 : ℤ) ∣ nearbyGlobalSectionsThreeEquivInt s) :
    NearbyR3.presheaf.germ (⊤ : Opens (TopCat.of Base)) (finitePoint j)
        (by simp) s ∈ Set.range (finiteNearbyUnit 0 3 j) := by
  let c := degreeThreeComparison (normalizedDegreeThreeFinalLinks j)
  have hmem : (nearbyGlobalSectionsThreeEquivInt s) •
      W4W1.CenterHigherFiniteSpecialization.paperCommonCharacterThree ∈
        LinearMap.range (evaluatedFiniteNearbyThree c) := by
    apply (smul_paperCommonCharacterThree_mem_evaluatedFiniteNearby_range_iff c _).mpr
    cases j with
    | three => simp [Elliptic.HigherHomology.fibreNormIndex_three]
    | four =>
        simpa [Elliptic.HigherHomology.fibreNormIndex_four] using heven
  obtain ⟨a, ha⟩ := hmem
  refine ⟨a, ?_⟩
  apply finiteNearbyEvaluationThree_injective j
  rw [finiteNearbyEvaluationThree_globalGerm]
  change
    ((finiteNearbyUnit 0 3 j ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
            (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
              comparisonHomThree).hom) ≫
          TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
            (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
              regularGeometricH3LocalSystem).obj)
            (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j))
            (normalizedNeighborhoodEvaluation 3 j) ≫
          localInvariantThreeToNearby j ≫ nearbyEvaluationThree).hom a) = _ at ha
  rw [localInvariantThreeToNearby_evaluation] at ha
  exact ha

/-- Every even actual regular degree-three coordinate lifts at both finite punctures. -/
theorem exists_both_finiteStalkPreimages_globalGerm_three_of_even
    (s : NearbyGlobalSectionsThree)
    (heven : (2 : ℤ) ∣ nearbyGlobalSectionsThreeEquivInt s) :
    ∀ j : Elliptic.Kind,
      NearbyR3.presheaf.germ (⊤ : Opens (TopCat.of Base)) (finitePoint j)
          (by simp) s ∈ Set.range (finiteNearbyUnit 0 3 j) :=
  fun j ↦ exists_finiteStalkPreimage_globalGerm_three_of_even j s heven

end W4W1.CenterFiniteHigherGlobalGerms
