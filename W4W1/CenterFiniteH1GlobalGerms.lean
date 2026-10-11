/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterFiniteH1ExtensionRange

/-!
# Actual finite degree-one global germs

This CHARGED application owner transports the exact native finite-filling range calculation to
the literal finite stalks of the actual zero-center open-restriction unit in degree one.  In the
fixed nearby dual coordinate, a germ of an actual regular global section lifts at a finite
puncture exactly when that puncture's order divides its canonical integer coordinate.  Thus
simultaneous liftability at both finite punctures cuts out exactly `12ℤ`.

This file proves no cusp-stalk comparison and no extension across the cusp.  Consequently it does
not identify the finite conditions with whole-base sections or compute `H⁰(B, R¹ f_* ℤ)`.  It
constructs no Leray page, spectral sequence, convergence datum, abutment, differential,
filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace
open W4W1.CenterFiniteH1NearbyComparison
open W4W1.CenterFiniteH1ExtensionRange
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherNearbyCompatibility
open W4W1.CenterHigherNearbyComparison
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterPuncturedRadiusSections
open W4W1.CenterRegularH1GlobalSectionsActual
open W4W1.CenterRegularHigherComparison

noncomputable section

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

attribute [local instance]
  SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
  W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction

namespace W4W1.CenterFiniteH1GlobalGerms

theorem nearbyEvaluationOne_eq_uct :
    nearbyEvaluationOne = nearbyUCTEvaluationOne := by rfl

local instance coverSourcePathConnectedSpace : PathConnectedSpace
    SpecialPeriods.Triangle.freeGroupCover.TotalSpace :=
  SpecialPeriods.Triangle.freeGroupCover_totalSpace_pathConnectedSpace

local instance comparisonHomActualIsIso (q : ℕ) :
    IsIso (W4W1.CenterRegularHigherComparisonActual.comparisonHomActual q) :=
  W4W1.CenterRegularHigherComparisonActual.comparisonHomActual_isIso q

abbrev GeometricGlobalSections :=
  (((W4W1.CenterRegularHigherComparison.regularGeometricLocalSystem 0).obj.obj
    (op (⊤ : Opens SpecialPeriods.Threefold.regularPatch))) : Type)

theorem geometricGlobalCoefficient_eq_smul (s : GeometricGlobalSections) :
    ((PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
      W4W1.CenterRegularHigherComparison.coverProjection
      W4W1.CenterRegularHigherComparison.coverProjection_isQuotientCoveringMap s :
        PrincipalCoverLocalSystem.invariantCoefficients
          (G := FreeGroup Bool)
          (M := Module.Dual ℤ
            (W4W1.CenterRegularHigherMonodromy.FibreHomology 1))) :
      Module.Dual ℤ (W4W1.CenterRegularHigherMonodromy.FibreHomology 1)) =
      (regularGeometricH1GlobalSectionsEquivInt s) • commonCharacterOne := by
  let phi : PrincipalCoverLocalSystem.invariantCoefficients
      (G := FreeGroup Bool)
      (M := Module.Dual ℤ
        (W4W1.CenterRegularHigherMonodromy.FibreHomology 1)) :=
    PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients
      W4W1.CenterRegularHigherComparison.coverProjection
      W4W1.CenterRegularHigherComparison.coverProjection_isQuotientCoveringMap s
  have h := congrArg Subtype.val
    (regularGeometricH1InvariantCoefficientsEquivInt.symm_apply_apply phi)
  exact h.symm

theorem normalizedStalkEvaluation_globalGerm
    (j : Elliptic.Kind) (s : GeometricGlobalSections) :
    (((TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
        (regularNearbyDegreePresheaf 1) (finitePoint j)
        (AddCommGrpCat.of
          (W4W1.CenterRegularHigherNearbyModels.LocalInvariantCoefficients 1 j))
        (normalizedNeighborhoodEvaluation 1 j))
      ((regularNearbyDegreePresheaf 1).germ (⊤ : Opens _)
        (finitePoint j) (by trivial) s) :
      W4W1.CenterRegularHigherNearbyModels.LocalInvariantCoefficients 1 j) :
        Module.Dual ℤ (W4W1.CenterRegularHigherMonodromy.FibreHomology 1)) =
      (regularGeometricH1GlobalSectionsEquivInt s) • commonCharacterOne := by
  have h := TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap_germ
    (regularNearbyDegreePresheaf 1) (finitePoint j)
    (AddCommGrpCat.of
      (W4W1.CenterRegularHigherNearbyModels.LocalInvariantCoefficients 1 j))
    (normalizedNeighborhoodEvaluation 1 j) (⊤ : Opens _) (by trivial) s
  rw [h]
  change s.1 _ = _
  change s.1 ⟨_, trivial⟩ = _
  rw [← PrincipalCoverLocalSystem.globalSectionsEquivInvariantCoefficients_apply
    W4W1.CenterRegularHigherComparison.coverProjection
    W4W1.CenterRegularHigherComparison.coverProjection_isQuotientCoveringMap s]
  exact geometricGlobalCoefficient_eq_smul s

set_option backward.isDefEq.respectTransparency false in
def pushedComparisonOne :
    ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
        (W4W1.CenterHigherNearbyUnit.R 0 1)).obj ⟶
      regularNearbyDegreePresheaf 1 := by
  change
    ((TopCat.Sheaf.pushforward AddCommGrpCat
      (TopCat.Sheaf.OpenRestriction.inclusion regularOpen)).obj
        (restrictedRPositive 0)).obj ⟶
      ((TopCat.Sheaf.pushforward AddCommGrpCat
        (TopCat.Sheaf.OpenRestriction.inclusion regularOpen)).obj
          (regularGeometricLocalSystem 0)).obj
  exact (((TopCat.Sheaf.pushforward AddCommGrpCat
    (TopCat.Sheaf.OpenRestriction.inclusion regularOpen)).map
      (W4W1.CenterRegularHigherComparisonActual.comparisonHomActual 0)).hom)

def finiteTargetCoordinateOne (j : Elliptic.Kind) :
    TopCat.Presheaf.stalk
        ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
          (W4W1.CenterHigherNearbyUnit.R 0 1)).obj (finitePoint j) ⟶
      AddCommGrpCat.of (Module.Dual ℤ
        (W4W1.CenterRegularHigherMonodromy.FibreHomology 1)) :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
      pushedComparisonOne ≫
    TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
      (regularNearbyDegreePresheaf 1) (finitePoint j)
      (AddCommGrpCat.of
        (W4W1.CenterRegularHigherNearbyModels.LocalInvariantCoefficients 1 j))
      (normalizedNeighborhoodEvaluation 1 j) ≫
    localInvariantOneCoordinate j

theorem finiteTargetCoordinateOne_mono (j : Elliptic.Kind) :
    Mono (finiteTargetCoordinateOne j) := by
  haveI : IsIso
      ((TopCat.Sheaf.pushforward AddCommGrpCat
        (TopCat.Sheaf.OpenRestriction.inclusion regularOpen)).map
          (W4W1.CenterRegularHigherComparisonActual.comparisonHomActual 0)) :=
    CategoryTheory.Functor.map_isIso
      (TopCat.Sheaf.pushforward AddCommGrpCat
        (TopCat.Sheaf.OpenRestriction.inclusion regularOpen))
      (W4W1.CenterRegularHigherComparisonActual.comparisonHomActual 0)
  haveI : IsIso pushedComparisonOne := by
    change IsIso ((CategoryTheory.sheafToPresheaf _ _).map
      ((TopCat.Sheaf.pushforward AddCommGrpCat
        (TopCat.Sheaf.OpenRestriction.inclusion regularOpen)).map
          (W4W1.CenterRegularHigherComparisonActual.comparisonHomActual 0)))
    exact CategoryTheory.Functor.map_isIso _
      ((TopCat.Sheaf.pushforward AddCommGrpCat
        (TopCat.Sheaf.OpenRestriction.inclusion regularOpen)).map
          (W4W1.CenterRegularHigherComparisonActual.comparisonHomActual 0))
  haveI : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat
      (finitePoint j)).map pushedComparisonOne) := inferInstance
  let f₁ := (TopCat.Presheaf.stalkFunctor AddCommGrpCat
    (finitePoint j)).map pushedComparisonOne
  let f₂ := TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
    (regularNearbyDegreePresheaf 1) (finitePoint j)
    (AddCommGrpCat.of
      (W4W1.CenterRegularHigherNearbyModels.LocalInvariantCoefficients 1 j))
    (normalizedNeighborhoodEvaluation 1 j)
  apply ConcreteCategory.mono_of_injective
  intro a b hab
  apply ((ConcreteCategory.isIso_iff_bijective f₁).mp (by infer_instance)).1
  apply ((ConcreteCategory.isIso_iff_bijective f₂).mp
    (normalizedNeighborhoodEvaluation_stalkMap_isIso 1 j)).1
  apply Subtype.val_injective
  exact hab

set_option backward.isDefEq.respectTransparency false in
theorem finiteNearbyUnit_comp_finiteTargetCoordinateOne (j : Elliptic.Kind) :
    finiteNearbyUnit 0 1 j ≫ finiteTargetCoordinateOne j =
      (finiteH1NearbyComparison j).special.specialStalkToFilling.hom ≫
        finitePullbackOne j ≫ nearbyUCTEvaluationOne := by
  have h := (finiteH1NearbyComparison j).compatibility
  rw [← finitePullbackOne_eq_actual_pullback] at h
  have hpost := congrArg (fun k ↦ k ≫ nearbyEvaluationOne) h
  dsimp only [finiteH1NearbyComparison, regularNearbyControlOne] at hpost ⊢
  simp only [Category.assoc, localInvariantOneToNearby_evaluation] at hpost
  rw [nearbyEvaluationOne_eq_uct] at hpost
  simpa only [finiteTargetCoordinateOne, pushedComparisonOne,
    regularNearbyIsoOne,
    W4W1.CenterHigherNearbyRegularRadiusBridge.normalizedDegreeOneNeighborhoodEvaluation,
    CategoryTheory.asIso_hom,
    Category.assoc, id_eq, Nat.zero_add] using hpost

/-- The actual finite nearby unit, expressed in the fixed nearby `H¹` dual coordinate. -/
def evaluatedFiniteNearbyUnitOne (j : Elliptic.Kind) :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
      (W4W1.CenterHigherNearbyUnit.R 0 1).obj (finitePoint j)) : Type) →ₗ[ℤ]
        Module.Dual ℤ (W4W1.CenterRegularHigherMonodromy.FibreHomology 1) :=
  AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.addHomToIntLinear
    (finiteNearbyUnit 0 1 j ≫ finiteTargetCoordinateOne j).hom

theorem evaluatedFiniteNearbyUnitOne_eq (j : Elliptic.Kind) :
    evaluatedFiniteNearbyUnitOne j =
      (evaluatedFinitePullbackOne j).comp
        (specialStalkToFillingLinear (finiteH1NearbyComparison j)) := by
  apply LinearMap.ext
  intro a
  exact ConcreteCategory.congr_hom
    (finiteNearbyUnit_comp_finiteTargetCoordinateOne j) a

/-- The actual finite nearby unit has exactly the native finite-filling pullback range in the
fixed nearby `H¹` dual coordinate. -/
theorem evaluatedFiniteNearbyUnitOne_range (j : Elliptic.Kind) :
    LinearMap.range (evaluatedFiniteNearbyUnitOne j) =
      LinearMap.range (evaluatedFinitePullbackOne j) := by
  rw [evaluatedFiniteNearbyUnitOne_eq]
  apply LinearMap.range_comp_of_range_eq_top
  apply LinearMap.range_eq_top.mpr
  intro y
  obtain ⟨x, hx⟩ :=
    ((ConcreteCategory.isIso_iff_bijective
      (finiteH1NearbyComparison j).special.specialStalkToFilling.hom).mp
        (by infer_instance)).2 y
  exact ⟨x, hx⟩

/-- A target nearby stalk element lifts through the actual finite stalk unit exactly when its
fixed dual coordinate lies in the evaluated actual-unit range. -/
theorem exists_finiteStalkPreimage_iff_coordinate_mem_range
    (j : Elliptic.Kind)
    (s : ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
      ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
        (W4W1.CenterHigherNearbyUnit.R 0 1)).obj (finitePoint j)) : Type)) :
    (∃ a : ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
        (W4W1.CenterHigherNearbyUnit.R 0 1).obj (finitePoint j)) : Type),
      finiteNearbyUnit 0 1 j a = s) ↔
        finiteTargetCoordinateOne j s ∈
          LinearMap.range (evaluatedFiniteNearbyUnitOne j) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply (AddCommGrpCat.mono_iff_injective
      (finiteTargetCoordinateOne j)).mp (finiteTargetCoordinateOne_mono j)
    exact ha

set_option backward.isDefEq.respectTransparency false in
theorem finiteTargetCoordinateOne_globalGerm
    (j : Elliptic.Kind) (s : ActualRegularH1Sections) :
    finiteTargetCoordinateOne j
        (((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
          (W4W1.CenterHigherNearbyUnit.R 0 1)).presheaf.germ
          (⊤ : Opens W4W1.CenterHigherNearbyUnit.Base)
          (finitePoint j) (by trivial) s) =
      (actualRegularH1GlobalSectionsEquivInt s) • commonCharacterOne := by
  let hpoint : finitePoint j ∈
      (⊤ : Opens W4W1.CenterHigherNearbyUnit.Base) := by trivial
  let F := ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
    (W4W1.CenterHigherNearbyUnit.R 0 1)).presheaf
  let f := pushedComparisonOne
  let D := normalizedNeighborhoodEvaluation 1 j
  have hgerm :
      F.germ (⊤ : Opens W4W1.CenterHigherNearbyUnit.Base)
            (finitePoint j) hpoint ≫ finiteTargetCoordinateOne j =
        f.app (op (⊤ : Opens W4W1.CenterHigherNearbyUnit.Base)) ≫
          D.app ⟨⊤, hpoint⟩ ≫ localInvariantOneCoordinate j := by
    have hmap := TopCat.Presheaf.stalkFunctor_map_germ
      (⊤ : Opens W4W1.CenterHigherNearbyUnit.Base) (finitePoint j) hpoint f
    have heval :=
      TopCat.Presheaf.CompatibleNeighborhoodEvaluation.germ_comp_stalkMap
        D (⊤ : Opens W4W1.CenterHigherNearbyUnit.Base) hpoint
    calc
      F.germ ⊤ (finitePoint j) hpoint ≫ finiteTargetCoordinateOne j =
          (F.germ ⊤ (finitePoint j) hpoint ≫
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map f) ≫
            TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
              (regularNearbyDegreePresheaf 1) (finitePoint j)
              (AddCommGrpCat.of
                (W4W1.CenterRegularHigherNearbyModels.LocalInvariantCoefficients 1 j))
              D ≫ localInvariantOneCoordinate j := by
                simp only [finiteTargetCoordinateOne, f, D, Category.assoc]
      _ = (f.app (op ⊤) ≫
              (regularNearbyDegreePresheaf 1).germ ⊤ (finitePoint j) hpoint) ≫
            TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
              (regularNearbyDegreePresheaf 1) (finitePoint j)
              (AddCommGrpCat.of
                (W4W1.CenterRegularHigherNearbyModels.LocalInvariantCoefficients 1 j))
              D ≫ localInvariantOneCoordinate j := by rw [hmap]
      _ = f.app (op ⊤) ≫
            ((regularNearbyDegreePresheaf 1).germ ⊤ (finitePoint j) hpoint ≫
              TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
                (regularNearbyDegreePresheaf 1) (finitePoint j)
                (AddCommGrpCat.of
                  (W4W1.CenterRegularHigherNearbyModels.LocalInvariantCoefficients 1 j))
                D) ≫ localInvariantOneCoordinate j := by simp only [Category.assoc]
      _ = f.app (op ⊤) ≫ D.app ⟨⊤, hpoint⟩ ≫
            localInvariantOneCoordinate j := by rw [heval]
  have hs := ConcreteCategory.congr_hom hgerm s
  have h := normalizedStalkEvaluation_globalGerm j (comparisonOnGlobalSections s)
  rw [TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap_germ] at h
  have h' :
      localInvariantOneCoordinate j
          (D.app ⟨⊤, hpoint⟩
            (f.app (op (⊤ : Opens W4W1.CenterHigherNearbyUnit.Base)) s)) =
        (regularGeometricH1GlobalSectionsEquivInt (comparisonOnGlobalSections s)) •
          commonCharacterOne := by
    change (((D.app ⟨⊤, hpoint⟩ (comparisonOnGlobalSections s) :
      W4W1.CenterRegularHigherNearbyModels.LocalInvariantCoefficients 1 j)) :
        Module.Dual ℤ (W4W1.CenterRegularHigherMonodromy.FibreHomology 1)) = _
    exact h
  change finiteTargetCoordinateOne j
        (((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
          (W4W1.CenterHigherNearbyUnit.R 0 1)).presheaf.germ
          (⊤ : Opens W4W1.CenterHigherNearbyUnit.Base)
          (finitePoint j) (by trivial) s) =
      (regularGeometricH1GlobalSectionsEquivInt (comparisonOnGlobalSections s)) •
        commonCharacterOne
  exact hs.trans h'

/-- For an actual regular global section, liftability at a finite puncture is exactly the
corresponding order-divisibility condition on its canonical integer coordinate. -/
theorem exists_finiteStalkPreimage_globalGerm_iff
    (j : Elliptic.Kind) (s : ActualRegularH1Sections) :
    (∃ a : ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
        (W4W1.CenterHigherNearbyUnit.R 0 1).obj (finitePoint j)) : Type),
      finiteNearbyUnit 0 1 j a =
        ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
          (W4W1.CenterHigherNearbyUnit.R 0 1)).presheaf.germ
            (⊤ : Opens W4W1.CenterHigherNearbyUnit.Base)
            (finitePoint j) (by trivial) s) ↔
      (j.order : ℤ) ∣ actualRegularH1GlobalSectionsEquivInt s := by
  rw [exists_finiteStalkPreimage_iff_coordinate_mem_range,
    evaluatedFiniteNearbyUnitOne_range,
    finiteTargetCoordinateOne_globalGerm,
    smul_commonCharacterOne_mem_evaluatedFinitePullback_range_iff]

/-- Simultaneous liftability of an actual regular global section at the two finite punctures
cuts out exactly `12ℤ`. -/
theorem exists_both_finiteStalkPreimages_globalGerm_iff
    (s : ActualRegularH1Sections) :
    ((∃ a : ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
          (W4W1.CenterHigherNearbyUnit.R 0 1).obj (finitePoint .three)) : Type),
        finiteNearbyUnit 0 1 .three a =
          ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
            (W4W1.CenterHigherNearbyUnit.R 0 1)).presheaf.germ
              (⊤ : Opens W4W1.CenterHigherNearbyUnit.Base)
              (finitePoint .three) (by trivial) s) ∧
      (∃ a : ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
          (W4W1.CenterHigherNearbyUnit.R 0 1).obj (finitePoint .four)) : Type),
        finiteNearbyUnit 0 1 .four a =
          ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
            (W4W1.CenterHigherNearbyUnit.R 0 1)).presheaf.germ
              (⊤ : Opens W4W1.CenterHigherNearbyUnit.Base)
              (finitePoint .four) (by trivial) s)) ↔
      (12 : ℤ) ∣ actualRegularH1GlobalSectionsEquivInt s := by
  rw [exists_finiteStalkPreimage_globalGerm_iff .three,
    exists_finiteStalkPreimage_globalGerm_iff .four]
  simp only [Elliptic.Kind.order]
  omega

end W4W1.CenterFiniteH1GlobalGerms
