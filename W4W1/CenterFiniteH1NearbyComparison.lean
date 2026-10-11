/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.LinearAlgebra.Dual.TriangularRankTwoInjective
import W4W1.CenterHigherNearbyNativeGeometry
import W4W1.CenterNormalizedRadiusEvaluationCore

/-!
# Actual finite-puncture nearby comparison in degree one

This CHARGED application owner specializes the all-positive regular comparison, normalized
punctured-radius evaluation, and native radius identity to `q = 0`.  It identifies the actual
finite-point open-restriction unit for `R¹` with the literal finite-filling pullback and proves
that the unit is a monomorphism.

The result concerns only the two finite elliptic punctures.  It proves no cusp extension, no
surjectivity on global sections, no Leray-page coordinate, and no spectral-sequence abutment.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 4000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace W4W1.CenterFiniteH1NearbyComparison

open TopCat.Sheaf.OpenRestriction
open W4W1.CenterFiniteCofinalEvaluation
open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherNearbyComparison
open W4W1.CenterHigherNearbyCompatibility
open W4W1.CenterHigherNearbyNativeRadius
open W4W1.CenterHigherNearbyRegularRadiusBridge
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterPuncturedRadiusSections
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherComparisonActual
open W4W1.CenterRegularHigherLocalSystem
open W4W1.CenterRegularHigherMonodromy
open W4W1.CenterRegularHigherNearbyModels
open W4W1.CenterRegularHigherProductConstancy

attribute [local instance]
  SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
  W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction

abbrev Coeff : AddCommGrpCat.{0} :=
  W4W1.CenterHigherCohomologySpecialization.A

abbrev NearbyH1 := FibreHomology 1

abbrev FiniteFillingH1 (j : Elliptic.Kind) :=
  SingularMayerVietoris.SingularHomology (FiniteFilling j) 1

/-- The literal degree-one homology specialization from the nearby torus to a finite filling. -/
def finiteSpecializationOne (j : Elliptic.Kind) : NearbyH1 →ₗ[ℤ] FiniteFillingH1 j :=
  SingularMayerVietoris.singularHomologyMap
    (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j)) 1

/-- Degree-one homology of the finite filling in its established rank-two coordinates. -/
def finiteTargetCoordinatesOne (j : Elliptic.Kind) :
    FiniteFillingH1 j ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 1).trans
    (Elliptic.HigherHomology.surfaceH1Equiv j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)

/-- The actual specialization expressed in finite-filling coordinates. -/
def finiteActualSpecializationCoordinatesOne (j : Elliptic.Kind) :
    NearbyH1 →ₗ[ℤ] (Fin 2 → ℤ) :=
  (finiteTargetCoordinatesOne j).toLinearMap.comp (finiteSpecializationOne j)

/-- Nearby degree-one homology modulo the finite meridian, in the established rank-two
deck-coinvariant coordinates. -/
def finiteSourceCoordinatesOne (j : Elliptic.Kind) :
    NearbyH1 →ₗ[ℤ] (Fin 2 → ℤ) :=
  let p := (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  PeriodTorusHigherHomology.intLinearMapOfAddHom
    { toFun := fun a ↦ Elliptic.HigherHomology.periodDeckCoinvariantsH1Equiv j p
        (Submodule.Quotient.mk
          (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 1 a))
      map_zero' := by simp
      map_add' := by simp }

theorem finiteSourceCoordinatesOne_surjective (j : Elliptic.Kind) :
    Function.Surjective (finiteSourceCoordinatesOne j) := by
  intro v
  let p := (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  let q : Elliptic.HigherHomology.PeriodDeckCoinvariants j p 1 :=
    (Elliptic.HigherHomology.periodDeckCoinvariantsH1Equiv j p).symm v
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective
    (LinearMap.range (Elliptic.HigherHomology.periodDeckDifference j p 1)) q
  refine ⟨(ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 1).symm b, ?_⟩
  change Elliptic.HigherHomology.periodDeckCoinvariantsH1Equiv j p
      (Submodule.Quotient.mk
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 1
          ((ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 1).symm b))) = v
  rw [LinearEquiv.apply_symm_apply, hb]
  exact (Elliptic.HigherHomology.periodDeckCoinvariantsH1Equiv j p).apply_symm_apply v

/-- The literal finite specialization factors through the rank-two meridian coinvariants and
the actual triangular period-cover map. -/
theorem finiteActualSpecializationCoordinatesOne_factor (j : Elliptic.Kind) :
    finiteActualSpecializationCoordinatesOne j =
      (Elliptic.HigherHomology.periodCoverCoinvariantH1Map j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).comp
          (finiteSourceCoordinatesOne j) := by
  apply LinearMap.ext
  intro a
  let p := (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  let q : Elliptic.HigherHomology.PeriodDeckCoinvariants j p 1 :=
    Submodule.Quotient.mk
      (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 1 a)
  have hret := LinearMap.congr_fun
    (ThreefoldHomology.EllipticFibre.fibreToFilling_homology_retraction j 1) a
  change
    ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 1
        (finiteSpecializationOne j a) =
      SingularMayerVietoris.singularHomologyMap
        (Elliptic.HigherHomology.periodCover j p j.twist
          (Elliptic.mainTwist_admissible j)) 1
        (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 1 a) at hret
  change
    Elliptic.HigherHomology.surfaceH1Equiv j p
        (ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 1
          (finiteSpecializationOne j a)) = _
  rw [hret]
  change
    Elliptic.HigherHomology.surfaceH1Equiv j p
        (SingularMayerVietoris.singularHomologyMap
          (Elliptic.HigherHomology.periodCover j p j.twist
            (Elliptic.mainTwist_admissible j)) 1
          (ThreefoldHomology.EllipticFibre.centralPeriodHomologyEquiv j 1 a)) =
      Elliptic.HigherHomology.surfaceH1Equiv j p
        (Elliptic.HigherHomology.periodCoverFromDeckCoinvariants j p 1
          ((Elliptic.HigherHomology.periodDeckCoinvariantsH1Equiv j p).symm
            (finiteSourceCoordinatesOne j a)))
  rw [show finiteSourceCoordinatesOne j a =
      Elliptic.HigherHomology.periodDeckCoinvariantsH1Equiv j p q from rfl,
    LinearEquiv.symm_apply_apply]
  exact congrArg (Elliptic.HigherHomology.surfaceH1Equiv j p)
    (Elliptic.HigherHomology.periodCoverFromDeckCoinvariants_mk j p 1 _).symm

/-- The dual of the literal finite degree-one homology specialization is injective. -/
theorem finiteSpecializationOne_dualMap_injective (j : Elliptic.Kind) :
    Function.Injective (finiteSpecializationOne j).dualMap := by
  let F := Elliptic.HigherHomology.periodCoverCoinvariantH1Map j
    (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  have hF : Function.Injective F.dualMap :=
    LinearMap.dualMap_injective_of_finTwo_triangular F (j.order : ℤ)
      (Elliptic.HigherHomology.periodCoverCoinvariantH1Map_firstAxis j _ 1)
      (Elliptic.HigherHomology.periodCoverCoinvariantH1Map_second j _)
      (by exact_mod_cast j.order_pos.ne')
  have hsource : Function.Injective (finiteSourceCoordinatesOne j).dualMap :=
    LinearMap.dualMap_injective_of_surjective (finiteSourceCoordinatesOne_surjective j)
  have hactual : Function.Injective
      (finiteActualSpecializationCoordinatesOne j).dualMap := by
    rw [finiteActualSpecializationCoordinatesOne_factor,
      ← LinearMap.dualMap_comp_dualMap]
    exact hsource.comp hF
  let E := (finiteTargetCoordinatesOne j).toLinearMap
  have hcomp : Function.Injective
      ((finiteSpecializationOne j).dualMap.comp E.dualMap) := by
    rw [LinearMap.dualMap_comp_dualMap]
    exact hactual
  exact Function.Injective.of_comp_right hcomp
    (finiteTargetCoordinatesOne j).dualMap.surjective

/-- Native degree-one singular cohomology of a finite filling. -/
abbrev FiniteCohomologyOne (j : Elliptic.Kind) :=
  (complex (FiniteFilling j) Coeff).homology 1

/-- Literal degree-one singular-cohomology pullback along the finite filling map. -/
def finitePullbackOne (j : Elliptic.Kind) :
    FiniteCohomologyOne j ⟶ (complex RealTorus₄ Coeff).homology 1 :=
  HomologicalComplex.homologyMap
    (dualMap Coeff (SingularChains.singularChainMap
      (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j)))) 1

theorem finitePullbackOne_eq_actual_pullback (j : Elliptic.Kind) :
    finitePullbackOne j = HomologicalComplex.homologyMap
      (pullback Coeff (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) 1 := by
  rfl

/-- Coefficient-normalized UCT evaluation on the nearby torus in degree one. -/
abbrev nearbyUCTEvaluationOne :
    (complex RealTorus₄ Coeff).homology 1 ⟶
      AddCommGrpCat.of (Module.Dual ℤ NearbyH1) :=
  uliftIntCohomologyEvaluation (chains RealTorus₄) 0

/-- Coefficient-normalized UCT evaluation on a finite filling in degree one. -/
abbrev finiteEvaluationOne (j : Elliptic.Kind) :
    FiniteCohomologyOne j ⟶ AddCommGrpCat.of (Module.Dual ℤ (FiniteFillingH1 j)) :=
  uliftIntCohomologyEvaluation (chains (FiniteFilling j)) 0

/-- Degree-zero homology coordinates on a finite filling, used for the degree-one UCT. -/
def finiteTargetCoordinatesZero (j : Elliptic.Kind) :
    (chains (FiniteFilling j)).homology 0 ≃ₗ[ℤ] ℤ :=
  (ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 0).trans
    (Elliptic.HigherHomology.surfaceH0Equiv j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)

theorem finiteEvaluationOne_isIso (j : Elliptic.Kind) :
    IsIso (finiteEvaluationOne j) := by
  let hfree : Module.Free ℤ ((chains (FiniteFilling j)).homology 0) := by
    exact Module.Free.of_equiv (finiteTargetCoordinatesZero j).symm
  let hprojective : Module.Projective ℤ ((chains (FiniteFilling j)).homology 0) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact singularUliftIntCohomologyEvaluation_isIso_of_projective (FiniteFilling j) 0

/-- Kronecker naturality identifies the finite pullback with the dual homology
specialization. -/
theorem finitePullbackOne_evaluation (j : Elliptic.Kind) :
    finitePullbackOne j ≫ nearbyUCTEvaluationOne =
      finiteEvaluationOne j ≫
        AddCommGrpCat.ofHom (finiteSpecializationOne j).dualMap.toAddMonoidHom := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  apply LinearMap.ext
  intro x
  have h := ConcreteCategory.congr_hom
    (uliftIntCohomologyEvaluation_natural
      (SingularChains.singularChainMap
        (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) 0) a
  exact congrArg (fun phi ↦ phi x) h

theorem finitePullbackOne_injective (j : Elliptic.Kind) :
    Function.Injective (finitePullbackOne j) := by
  intro a b hab
  have hcomp :
      (finitePullbackOne j ≫ nearbyUCTEvaluationOne) a =
        (finitePullbackOne j ≫ nearbyUCTEvaluationOne) b :=
    congrArg (fun x ↦ nearbyUCTEvaluationOne x) hab
  rw [finitePullbackOne_evaluation] at hcomp
  have heval : finiteEvaluationOne j a = finiteEvaluationOne j b :=
    finiteSpecializationOne_dualMap_injective j hcomp
  exact ((ConcreteCategory.isIso_iff_bijective (finiteEvaluationOne j)).mp
    (finiteEvaluationOne_isIso j)).1 heval

/-- The literal finite-filling pullback on degree-one cohomology is a monomorphism. -/
theorem finitePullbackOne_mono (j : Elliptic.Kind) : Mono (finitePullbackOne j) :=
  (AddCommGrpCat.mono_iff_injective _).mpr (finitePullbackOne_injective j)

/-- Native integral singular cohomology of the marked nearby four-torus in degree one. -/
abbrev NearbyCohomologyOne := (complex RealTorus₄ Coeff).homology 1

/-- Coefficient-normalized Kronecker evaluation in degree one. -/
abbrev nearbyEvaluationOne :
    NearbyCohomologyOne ⟶ AddCommGrpCat.of (Module.Dual ℤ (FibreHomology 1)) :=
  torusNativeToDual 0

/-- Degree-one Kronecker evaluation is an isomorphism. -/
theorem nearbyEvaluationOne_isIso : IsIso nearbyEvaluationOne := by
  let hfree := PeriodTorusHigherHomology.realTorus_homology_free 0
  let hprojective : Module.Projective ℤ ((chains RealTorus₄).homology 0) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  dsimp [nearbyEvaluationOne, torusNativeToDual, coordinateEvaluationPositive]
  apply IsIso.comp_isIso'
  · exact @cohomologyEvaluation_isIso_of_free_of_projective Coeff
      (chains RealTorus₄) (fun n ↦ singularChains_free RealTorus₄ n)
      0 hprojective
  · change IsIso (AddEquiv.toAddCommGrpIso
      (X := AddCommGrpCat.of ((chains RealTorus₄).homology 1 →+ ULift.{0} ℤ))
      (Y := AddCommGrpCat.of (Module.Dual ℤ (FibreHomology 1)))
      ((W4W1.CoreAH1LocalSystem.PointwiseComparison.uliftDownHomEquiv
          ((chains RealTorus₄).homology 1)).trans
        ((addHomIntLinearEquiv ((chains RealTorus₄).homology 1) ℤ).trans
          (LinearEquiv.refl ℤ (FibreHomology 1)).dualMap.symm.toAddEquiv))).hom
    infer_instance

/-- Tautological inclusion of the degree-one single-meridian invariant lattice. -/
def localInvariantOneCoordinate (j : Elliptic.Kind) :
    AddCommGrpCat.of (LocalInvariantCoefficients 1 j) ⟶
      AddCommGrpCat.of (Module.Dual ℤ (FibreHomology 1)) :=
  AddCommGrpCat.ofHom (localInvariantSubmodule 1 j).subtype.toAddMonoidHom

theorem localInvariantOneCoordinate_mono (j : Elliptic.Kind) :
    Mono (localInvariantOneCoordinate j) := by
  apply ConcreteCategory.mono_of_injective
  exact Subtype.val_injective

/-- The full finite-meridian invariant lattice embedded in native nearby `H¹`. -/
def localInvariantOneToNearby (j : Elliptic.Kind) :
    AddCommGrpCat.of (LocalInvariantCoefficients 1 j) ⟶ NearbyCohomologyOne := by
  letI : IsIso nearbyEvaluationOne := nearbyEvaluationOne_isIso
  exact localInvariantOneCoordinate j ≫ inv nearbyEvaluationOne

theorem localInvariantOneToNearby_evaluation (j : Elliptic.Kind) :
    localInvariantOneToNearby j ≫ nearbyEvaluationOne = localInvariantOneCoordinate j := by
  letI : IsIso nearbyEvaluationOne := nearbyEvaluationOne_isIso
  unfold localInvariantOneToNearby
  simp

theorem localInvariantOneToNearby_mono (j : Elliptic.Kind) :
    Mono (localInvariantOneToNearby j) := by
  unfold localInvariantOneToNearby
  letI : Mono (localInvariantOneCoordinate j) := localInvariantOneCoordinate_mono j
  infer_instance

/-- The normalized finite-puncture evaluation, bundled as the required stalk isomorphism. -/
def regularNearbyIsoOne (j : Elliptic.Kind) :
    TopCat.Presheaf.stalk
        ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
          (regularGeometricLocalSystem 0)).obj (finitePoint j) ≅
      AddCommGrpCat.of (LocalInvariantCoefficients 1 j) := by
  change TopCat.Presheaf.stalk (regularNearbyDegreePresheaf 1) (finitePoint j) ≅
    AddCommGrpCat.of (LocalInvariantCoefficients 1 j)
  letI := normalizedDegreeOneNeighborhoodEvaluation_stalkMap_isIso j
  exact asIso (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
    (regularNearbyDegreePresheaf 1) (finitePoint j)
    (AddCommGrpCat.of (LocalInvariantCoefficients 1 j))
    (normalizedDegreeOneNeighborhoodEvaluation j))

/-- Actual regular `R¹`, its normalized finite-puncture stalk evaluation, and the native
single-meridian inclusion. -/
def regularNearbyControlOne (j : Elliptic.Kind) :
    RequiredRegularNearbyControl 0 1 j where
  RegularModel := regularGeometricLocalSystem 0
  regularComparison := by
    letI : IsIso (comparisonHomActual 0) := comparisonHomActual_isIso 0
    exact asIso (comparisonHomActual 0)
  Invariants := AddCommGrpCat.of (LocalInvariantCoefficients 1 j)
  regularNearbyIso := regularNearbyIsoOne j
  invariantsToNearby := localInvariantOneToNearby j
  invariantsToNearby_mono := localInvariantOneToNearby_mono j

/-- The normalized neighborhood evaluation is the displayed forward map of the nearby-stalk
isomorphism used by `regularNearbyControlOne`. -/
def characterizedRegularNearbyEvaluationOne (j : Elliptic.Kind) :
    CharacterizedRegularNearbyEvaluation (regularNearbyControlOne j) where
  evaluation := normalizedDegreeOneNeighborhoodEvaluation j
  iso_hom := by
    change (regularNearbyIsoOne j).hom = _
    unfold regularNearbyIsoOne
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The all-degree native radius identity supplies the degree-one finite-puncture identity. -/
theorem degreeOne_native_of_radiusNativeCoordinateIdentity
    (j : Elliptic.Kind) (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (base : RadiusLiftedOpen j r) (H : RadiusComponentStabilizer j r base)
    (h : RequiredRadiusNativeCoordinateIdentity 0 j r hrpos hradius base H)
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) Coeff) 1
      ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r))) :
    localInvariantOneToNearby j
        (radiusSectionEvaluation 1 j hrpos hradius base H
          (comparedCoordinateSection 0 j r
            (coordinateHigherDirectImageSection 0 0 j r a))) =
      coordinateNativeToNearby 0 0 j r hrpos
        (coordinateIntrinsicOpenClass 0 0 j r a) := by
  letI : IsIso nearbyEvaluationOne := nearbyEvaluationOne_isIso
  apply (AddCommGrpCat.mono_iff_injective nearbyEvaluationOne).mp inferInstance
  have heval := ConcreteCategory.congr_hom
    (localInvariantOneToNearby_evaluation j)
    (radiusSectionEvaluation 1 j hrpos hradius base H
      (comparedCoordinateSection 0 j r
        (coordinateHigherDirectImageSection 0 0 j r a)))
  simp only [ConcreteCategory.comp_apply] at heval
  rw [heval]
  exact h a

set_option backward.isDefEq.respectTransparency false in
/-- Section-level finite-puncture compatibility in actual degree one. -/
theorem normalizedSectionNativeCoordinateCompatibilityOne (j : Elliptic.Kind) :
    RequiredSectionNativeCoordinateCompatibility 0 0 j
      (regularNearbyControlOne j) (characterizedRegularNearbyEvaluationOne j) := by
  intro r hr hradius a
  unfold evaluatedCoordinateSectionToNearby
  change localInvariantOneToNearby j
      ((normalizedDegreeOneNeighborhoodEvaluation j).app
        ⟨finiteCoordinateDisc j r, finitePoint_mem_finiteCoordinateDisc j hr⟩
        (comparedCoordinateSection 0 j r
          (coordinateHigherDirectImageSection 0 0 j r a))) = _
  rw [normalizedNeighborhoodEvaluation_app_coordinateDisc 1 j r hr hradius]
  exact degreeOne_native_of_radiusNativeCoordinateIdentity j r hr hradius
    (normalizedRadiusBase j r hr hradius)
    (normalizedRadiusComponentStabilizer j r hr hradius)
    (normalizedRadiusNativeCoordinateIdentity 0 j r hr hradius) a

/-- Complete actual degree-one nearby comparison at a finite elliptic puncture. -/
def finiteH1NearbyComparison (j : Elliptic.Kind) :
    RequiredHigherNearbyComparison 0 0 j := by
  let regular := regularNearbyControlOne j
  let D := characterizedRegularNearbyEvaluationOne j
  let hsection : RequiredSectionNativeCoordinateCompatibility 0 0 j regular D :=
    normalizedSectionNativeCoordinateCompatibilityOne j
  let hevaluated : RequiredEvaluatedNativeCoordinateCompatibility 0 0 j regular D :=
    evaluatedNativeCoordinateCompatibility_of_section 0 0 j regular D hsection
  let hnative : RequiredNativeCoordinateCompatibility 0 0 j regular :=
    nativeCoordinateCompatibility_of_evaluation 0 0 j regular D hevaluated
  let hcoordinate : RequiredCoordinateCompatibility 0 0 j regular :=
    coordinateCompatibility_of_native 0 0 j regular hnative
  exact
    { special := requiredSpecialFibreComparison 0 0 j
      regular := regular
      compatibility := compatibility_of_coordinate 0 0 j regular hcoordinate }

/-- The actual degree-one finite-puncture open-restriction stalk unit is injective. -/
theorem finiteNearbyUnitOne_mono (j : Elliptic.Kind) :
    Mono (finiteNearbyUnit 0 1 j) := by
  let c := finiteH1NearbyComparison j
  letI : Mono (finitePullbackOne j) := finitePullbackOne_mono j
  let rhs := c.special.specialStalkToFilling.hom ≫ finitePullbackOne j
  haveI : Mono rhs := by
    dsimp only [rhs]
    infer_instance
  apply mono_of_mono_fac (h := rhs)
  simpa only [rhs, finitePullbackOne_eq_actual_pullback, Category.assoc] using c.compatibility

end W4W1.CenterFiniteH1NearbyComparison
