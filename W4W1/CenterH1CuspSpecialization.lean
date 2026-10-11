/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Hopf.Proof.LCP.Specialization
import Hopf.Proof.LCP.IntegralHomology
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization
import Lib.LinearAlgebra.Dual.SurjectiveSpecialization

/-!
# Degree-one cusp specialization

This CHARGED owner isolates the unconditional topological endpoint needed by the degree-one
constructible-sheaf calculation.  The actual nearby torus maps to the actual cusp filling.  The
map on integral singular homology is surjective, so its contravariant degree-one cohomology map is
injective.  In Kronecker coordinates its image is exactly the fixed submodule of the dual cusp
monodromy.

No stalk comparison, proper-base-change theorem, or identification of an open-restriction unit is
asserted here.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace W4W1.CenterH1CuspSpecialization

/-- The integral coefficient object used on the sheaf side of the repository. -/
abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

/-- The actual cusp filling occurring as the cusp local piece of the zero-center family. -/
abbrev CuspFilling :=
  SpecialPeriods.Threefold.localPiece (Option.some Option.none)

abbrev NearbyH1 := SingularMayerVietoris.SingularHomology RealTorus₄ 1

abbrev CuspFillingH1 := SingularMayerVietoris.SingularHomology CuspFilling 1

abbrev NearbyCohomologyOne := (complex RealTorus₄ A).homology 1

abbrev CuspCohomologyOne := (complex CuspFilling A).homology 1

/-- The actual homology specialization from the nearby torus to the cusp filling. -/
def cuspSpecializationOne : NearbyH1 →ₗ[ℤ] CuspFillingH1 :=
  SingularMayerVietoris.singularHomologyMap
    (ThreefoldOverlapMappingTorus.fibreToFilling Option.none) 1

/-- The actual cusp monodromy on nearby degree-one homology. -/
def cuspMonodromyOne : NearbyH1 →ₗ[ℤ] NearbyH1 :=
  MappingTorusHomology.monodromyHomologyMap
    (ThreefoldOverlapMappingTorus.monodromy Option.none) 1

/-- The cusp homology specialization is onto. -/
theorem cuspSpecializationOne_surjective :
    Function.Surjective cuspSpecializationOne :=
  ThreefoldHomologyCuspFibre.fibreToFilling_homology_surjective 1

/-- Its kernel is the monodromy-difference lattice, in the `A - 1` convention used by the
generic duality lemma. -/
theorem cuspSpecializationOne_ker :
    LinearMap.ker cuspSpecializationOne =
      LinearMap.range (cuspMonodromyOne - LinearMap.id) := by
  rw [cuspSpecializationOne,
    ThreefoldHomologyCuspFibre.fibreToFilling_cusp_kernel_eq_wangDifference_range]
  have hdiff :
      MappingTorusHomology.wangDifference
          (ThreefoldOverlapMappingTorus.monodromy Option.none) 1 =
        -(cuspMonodromyOne - LinearMap.id) := by
    ext a
    simp [cuspMonodromyOne, MappingTorusHomology.wangDifference_apply]
  rw [hdiff, LinearMap.range_neg]

/-- The algebraic dual of actual cusp specialization is injective. -/
theorem cuspSpecializationOne_dualMap_injective :
    Function.Injective cuspSpecializationOne.dualMap :=
  LinearMap.dualMap_injective_of_surjective cuspSpecializationOne_surjective

/-- The algebraic dual of the cusp filling is canonically the invariant part of nearby dual
homology. -/
def cuspDualEquivInvariants :
    Module.Dual ℤ CuspFillingH1 ≃ₗ[ℤ] cuspMonodromyOne.dualMap.fixedSubmodule :=
  LinearMap.dualEquivFixedSubmoduleOfSurjectiveOfKerEqRangeSubId
    cuspSpecializationOne cuspMonodromyOne cuspSpecializationOne_surjective
    cuspSpecializationOne_ker

@[simp]
theorem cuspDualEquivInvariants_coe (phi : Module.Dual ℤ CuspFillingH1) :
    ((cuspDualEquivInvariants phi : cuspMonodromyOne.dualMap.fixedSubmodule) :
        Module.Dual ℤ NearbyH1) =
      cuspSpecializationOne.dualMap phi :=
  LinearMap.dualEquivFixedSubmoduleOfSurjectiveOfKerEqRangeSubId_apply_coe
    cuspSpecializationOne cuspMonodromyOne cuspSpecializationOne_surjective
    cuspSpecializationOne_ker phi

/-- Honest singular-cohomology pullback along the actual cusp filling map. -/
def cuspPullbackOne : CuspCohomologyOne ⟶ NearbyCohomologyOne :=
  HomologicalComplex.homologyMap
    (dualMap A (SingularChains.singularChainMap
      (ThreefoldOverlapMappingTorus.fibreToFilling Option.none))) 1

theorem cuspPullbackOne_eq_actual_pullback :
    cuspPullbackOne = HomologicalComplex.homologyMap
      (pullback A (ThreefoldOverlapMappingTorus.fibreToFilling Option.none)) 1 :=
  rfl

/-- Kronecker evaluation on nearby degree-one cohomology. -/
abbrev nearbyEvaluationOne :
    NearbyCohomologyOne ⟶ AddCommGrpCat.of (Module.Dual ℤ NearbyH1) :=
  uliftIntCohomologyEvaluation (chains RealTorus₄) 0

/-- Kronecker evaluation on cusp-filling degree-one cohomology. -/
abbrev cuspEvaluationOne :
    CuspCohomologyOne ⟶ AddCommGrpCat.of (Module.Dual ℤ CuspFillingH1) :=
  uliftIntCohomologyEvaluation (chains CuspFilling) 0

theorem nearbyEvaluationOne_isIso : IsIso nearbyEvaluationOne := by
  let hfree := PeriodTorusHigherHomology.realTorus_homology_free 0
  let hprojective : Module.Projective ℤ ((chains RealTorus₄).homology 0) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact singularUliftIntCohomologyEvaluation_isIso_of_projective RealTorus₄ 0

theorem cuspEvaluationOne_isIso : IsIso cuspEvaluationOne := by
  let hfree : Module.Free ℤ ((chains CuspFilling).homology 0) :=
    ThreefoldHomologyFinitenessCusp.fullHomology_free
      ThreefoldOverlapMappingTorus.Cusp.specialData 0
  let hprojective : Module.Projective ℤ ((chains CuspFilling).homology 0) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact singularUliftIntCohomologyEvaluation_isIso_of_projective CuspFilling 0

/-- Native cusp-filling degree-one cohomology is canonically the full invariant submodule of
nearby dual homology.  This is the strongest intrinsic endpoint: it is an actual categorical
isomorphism, not only a rank or range calculation. -/
def cuspCohomologyIsoInvariants :
    CuspCohomologyOne ≅
      AddCommGrpCat.of cuspMonodromyOne.dualMap.fixedSubmodule := by
  letI : IsIso cuspEvaluationOne := cuspEvaluationOne_isIso
  exact asIso cuspEvaluationOne ≪≫
    AddEquiv.toAddCommGrpIso cuspDualEquivInvariants.toAddEquiv

/-- Tautological inclusion of cusp monodromy invariants in the ambient nearby dual. -/
def cuspInvariantInclusion :
    AddCommGrpCat.of cuspMonodromyOne.dualMap.fixedSubmodule ⟶
      AddCommGrpCat.of (Module.Dual ℤ NearbyH1) :=
  AddCommGrpCat.ofHom
    cuspMonodromyOne.dualMap.fixedSubmodule.subtype.toAddMonoidHom

/-- Kronecker naturality identifies actual cusp pullback with the algebraic dual of actual cusp
homology specialization. -/
theorem cuspPullbackOne_evaluation :
    cuspPullbackOne ≫ nearbyEvaluationOne =
      cuspEvaluationOne ≫
        AddCommGrpCat.ofHom cuspSpecializationOne.dualMap.toAddMonoidHom := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  apply LinearMap.ext
  intro x
  have h := ConcreteCategory.congr_hom
    (uliftIntCohomologyEvaluation_natural
      (SingularChains.singularChainMap
        (ThreefoldOverlapMappingTorus.fibreToFilling Option.none)) 0) a
  exact congrArg (fun phi ↦ phi x) h

/-- The invariant-submodule isomorphism followed by inclusion is exactly actual cusp pullback
in Kronecker coordinates. -/
theorem cuspCohomologyIsoInvariants_hom_comp_inclusion :
    cuspCohomologyIsoInvariants.hom ≫ cuspInvariantInclusion =
      cuspPullbackOne ≫ nearbyEvaluationOne := by
  rw [cuspPullbackOne_evaluation]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  apply LinearMap.ext
  intro x
  rfl

/-- The actual degree-one cusp pullback is injective. -/
theorem cuspPullbackOne_injective : Function.Injective cuspPullbackOne := by
  intro a b hab
  have hcomp :
      (cuspPullbackOne ≫ nearbyEvaluationOne) a =
        (cuspPullbackOne ≫ nearbyEvaluationOne) b :=
    congrArg (fun x ↦ nearbyEvaluationOne x) hab
  rw [cuspPullbackOne_evaluation] at hcomp
  have heval : cuspEvaluationOne a = cuspEvaluationOne b :=
    cuspSpecializationOne_dualMap_injective hcomp
  exact ((ConcreteCategory.isIso_iff_bijective cuspEvaluationOne).mp
    cuspEvaluationOne_isIso).1 heval

/-- Categorical form of cusp-pullback injectivity. -/
theorem cuspPullbackOne_mono : Mono cuspPullbackOne :=
  (AddCommGrpCat.mono_iff_injective _).mpr cuspPullbackOne_injective

/-- Cusp pullback followed by nearby Kronecker evaluation, as an integral-linear map. -/
def evaluatedCuspPullbackOne :
    CuspCohomologyOne →ₗ[ℤ] Module.Dual ℤ NearbyH1 :=
  addHomToIntLinear (cuspPullbackOne ≫ nearbyEvaluationOne).hom

def cuspEvaluationOneLinear :
    CuspCohomologyOne →ₗ[ℤ] Module.Dual ℤ CuspFillingH1 :=
  addHomToIntLinear cuspEvaluationOne.hom

theorem evaluatedCuspPullbackOne_eq :
    evaluatedCuspPullbackOne =
      cuspSpecializationOne.dualMap.comp cuspEvaluationOneLinear := by
  apply LinearMap.ext
  intro a
  exact ConcreteCategory.congr_hom cuspPullbackOne_evaluation a

/-- In nearby Kronecker coordinates, the image of actual cusp pullback is exactly the full
monodromy-invariant submodule. -/
theorem evaluatedCuspPullbackOne_range :
    LinearMap.range evaluatedCuspPullbackOne =
      cuspMonodromyOne.dualMap.fixedSubmodule := by
  rw [evaluatedCuspPullbackOne_eq]
  calc
    LinearMap.range (cuspSpecializationOne.dualMap.comp cuspEvaluationOneLinear) =
        LinearMap.range cuspSpecializationOne.dualMap := by
      apply LinearMap.range_comp_of_range_eq_top
      exact LinearMap.range_eq_top.mpr
        ((ConcreteCategory.isIso_iff_bijective cuspEvaluationOne).mp
          cuspEvaluationOne_isIso).2
    _ = cuspMonodromyOne.dualMap.fixedSubmodule :=
      LinearMap.range_dualMap_eq_fixedSubmodule_of_surjective_of_ker_eq_range_sub_id
        cuspSpecializationOne cuspMonodromyOne cuspSpecializationOne_surjective
        cuspSpecializationOne_ker

end W4W1.CenterH1CuspSpecialization
