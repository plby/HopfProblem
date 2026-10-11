/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterH1CuspSpecialization
import W4W1.CenterRegularHigherMonodromy

/-!
# Positive-degree cusp specialization

This CHARGED owner isolates the native topological input at the cusp in every positive degree.
The actual nearby torus maps to the actual cusp filling.  Its integral homology map is
surjective, so contravariant singular cohomology pullback is a monomorphism.  Under Kronecker
evaluation, its image is exactly the fixed submodule of the actual cusp monodromy.

No stalk comparison or identification with an open-restriction unit is asserted here.  In
particular, this file does not use a defect sheaf, positive-degree sheaf cohomology on the base,
or any Leray differential or convergence datum.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace W4W1.CenterHigherCuspSpecialization

open W4W1.CenterH1CuspSpecialization

/-- Integral homology of the actual nearby four-torus. -/
abbrev NearbyHomology (n : ℕ) :=
  SingularMayerVietoris.SingularHomology RealTorus₄ n

/-- Integral homology of the actual cusp filling. -/
abbrev CuspFillingHomology (n : ℕ) :=
  SingularMayerVietoris.SingularHomology CuspFilling n

/-- The actual homology specialization from the nearby torus to the cusp filling. -/
def cuspSpecialization (n : ℕ) :
    NearbyHomology n →ₗ[ℤ] CuspFillingHomology n :=
  SingularMayerVietoris.singularHomologyMap
    (ThreefoldOverlapMappingTorus.fibreToFilling Option.none) n

/-- The actual cusp monodromy on nearby homology. -/
def cuspMonodromy (n : ℕ) : NearbyHomology n →ₗ[ℤ] NearbyHomology n :=
  MappingTorusHomology.monodromyHomologyMap
    (ThreefoldOverlapMappingTorus.monodromy Option.none) n

/-- Actual cusp homology specialization is onto in every degree. -/
theorem cuspSpecialization_surjective (n : ℕ) :
    Function.Surjective (cuspSpecialization n) :=
  ThreefoldHomologyCuspFibre.fibreToFilling_homology_surjective n

/-- The kernel is the monodromy-difference lattice, in the `M - 1` convention used by the
generic duality lemma. -/
theorem cuspSpecialization_ker (n : ℕ) :
    LinearMap.ker (cuspSpecialization n) =
      LinearMap.range (cuspMonodromy n - LinearMap.id) := by
  rw [cuspSpecialization,
    ThreefoldHomologyCuspFibre.fibreToFilling_cusp_kernel_eq_wangDifference_range]
  have hdiff :
      MappingTorusHomology.wangDifference
          (ThreefoldOverlapMappingTorus.monodromy Option.none) n =
        -(cuspMonodromy n - LinearMap.id) := by
    ext a
    simp [cuspMonodromy, MappingTorusHomology.wangDifference_apply]
  rw [hdiff, LinearMap.range_neg]

/-- The algebraic dual of actual cusp specialization is injective in every degree. -/
theorem cuspSpecialization_dualMap_injective (n : ℕ) :
    Function.Injective (cuspSpecialization n).dualMap :=
  LinearMap.dualMap_injective_of_surjective (cuspSpecialization_surjective n)

/-- The algebraic dual of cusp-filling homology is canonically the fixed submodule of actual
cusp monodromy on nearby dual homology. -/
def cuspDualEquivInvariants (n : ℕ) :
    Module.Dual ℤ (CuspFillingHomology n) ≃ₗ[ℤ]
      (cuspMonodromy n).dualMap.fixedSubmodule :=
  LinearMap.dualEquivFixedSubmoduleOfSurjectiveOfKerEqRangeSubId
    (cuspSpecialization n) (cuspMonodromy n)
    (cuspSpecialization_surjective n) (cuspSpecialization_ker n)

@[simp]
theorem cuspDualEquivInvariants_coe (n : ℕ)
    (phi : Module.Dual ℤ (CuspFillingHomology n)) :
    ((cuspDualEquivInvariants n phi : (cuspMonodromy n).dualMap.fixedSubmodule) :
        Module.Dual ℤ (NearbyHomology n)) =
      (cuspSpecialization n).dualMap phi :=
  LinearMap.dualEquivFixedSubmoduleOfSurjectiveOfKerEqRangeSubId_apply_coe
    (cuspSpecialization n) (cuspMonodromy n)
    (cuspSpecialization_surjective n) (cuspSpecialization_ker n) phi

/-! ## Native singular cohomology -/

/-- Positive-degree native cohomology of the nearby torus, indexed so the degree is `m + 1`. -/
abbrev NearbyCohomologyPositive (m : ℕ) :=
  (complex RealTorus₄ A).homology (m + 1)

/-- Positive-degree native cohomology of the actual cusp filling. -/
abbrev CuspCohomologyPositive (m : ℕ) :=
  (complex CuspFilling A).homology (m + 1)

/-- Honest singular-cohomology pullback along the actual cusp filling map. -/
def cuspPullbackPositive (m : ℕ) :
    CuspCohomologyPositive m ⟶ NearbyCohomologyPositive m :=
  HomologicalComplex.homologyMap
    (pullback A (ThreefoldOverlapMappingTorus.fibreToFilling Option.none)) (m + 1)

/-- Kronecker evaluation on positive-degree nearby cohomology. -/
abbrev nearbyEvaluationPositive (m : ℕ) :
    NearbyCohomologyPositive m ⟶
      AddCommGrpCat.of (Module.Dual ℤ (NearbyHomology (m + 1))) :=
  uliftIntCohomologyEvaluation (chains RealTorus₄) m

/-- Kronecker evaluation on positive-degree cusp-filling cohomology. -/
abbrev cuspEvaluationPositive (m : ℕ) :
    CuspCohomologyPositive m ⟶
      AddCommGrpCat.of (Module.Dual ℤ (CuspFillingHomology (m + 1))) :=
  uliftIntCohomologyEvaluation (chains CuspFilling) m

theorem nearbyEvaluationPositive_isIso (m : ℕ) :
    IsIso (nearbyEvaluationPositive m) := by
  let hfree := PeriodTorusHigherHomology.realTorus_homology_free m
  let hprojective : Module.Projective ℤ ((chains RealTorus₄).homology m) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact singularUliftIntCohomologyEvaluation_isIso_of_projective RealTorus₄ m

theorem cuspEvaluationPositive_isIso (m : ℕ) :
    IsIso (cuspEvaluationPositive m) := by
  let hfree : Module.Free ℤ ((chains CuspFilling).homology m) :=
    ThreefoldHomologyFinitenessCusp.fullHomology_free
      ThreefoldOverlapMappingTorus.Cusp.specialData m
  let hprojective : Module.Projective ℤ ((chains CuspFilling).homology m) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact singularUliftIntCohomologyEvaluation_isIso_of_projective CuspFilling m

/-- Kronecker naturality identifies actual positive-degree cusp pullback with the algebraic dual
of actual cusp homology specialization. -/
theorem cuspPullbackPositive_evaluation (m : ℕ) :
    cuspPullbackPositive m ≫ nearbyEvaluationPositive m =
      cuspEvaluationPositive m ≫
        AddCommGrpCat.ofHom
          (cuspSpecialization (m + 1)).dualMap.toAddMonoidHom := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  apply LinearMap.ext
  intro x
  have h := ConcreteCategory.congr_hom
    (uliftIntCohomologyEvaluation_natural
      (SingularChains.singularChainMap
        (ThreefoldOverlapMappingTorus.fibreToFilling Option.none)) m) a
  exact congrArg (fun phi ↦ phi x) h

/-- Actual cusp pullback is injective in every positive degree. -/
theorem cuspPullbackPositive_injective (m : ℕ) :
    Function.Injective (cuspPullbackPositive m) := by
  intro a b hab
  have hcomp :
      (cuspPullbackPositive m ≫ nearbyEvaluationPositive m) a =
        (cuspPullbackPositive m ≫ nearbyEvaluationPositive m) b :=
    congrArg (fun x ↦ nearbyEvaluationPositive m x) hab
  rw [cuspPullbackPositive_evaluation] at hcomp
  have heval : cuspEvaluationPositive m a = cuspEvaluationPositive m b :=
    cuspSpecialization_dualMap_injective (m + 1) hcomp
  exact ((ConcreteCategory.isIso_iff_bijective (cuspEvaluationPositive m)).mp
    (cuspEvaluationPositive_isIso m)).1 heval

/-- Categorical form of positive-degree cusp-pullback injectivity. -/
theorem cuspPullbackPositive_mono (m : ℕ) : Mono (cuspPullbackPositive m) :=
  (AddCommGrpCat.mono_iff_injective _).mpr (cuspPullbackPositive_injective m)

/-- Actual cusp pullback followed by nearby Kronecker evaluation, as an integral-linear map. -/
def evaluatedCuspPullbackPositive (m : ℕ) :
    CuspCohomologyPositive m →ₗ[ℤ] Module.Dual ℤ (NearbyHomology (m + 1)) :=
  addHomToIntLinear (cuspPullbackPositive m ≫ nearbyEvaluationPositive m).hom

def cuspEvaluationPositiveLinear (m : ℕ) :
    CuspCohomologyPositive m →ₗ[ℤ] Module.Dual ℤ (CuspFillingHomology (m + 1)) :=
  addHomToIntLinear (cuspEvaluationPositive m).hom

theorem evaluatedCuspPullbackPositive_eq (m : ℕ) :
    evaluatedCuspPullbackPositive m =
      (cuspSpecialization (m + 1)).dualMap.comp (cuspEvaluationPositiveLinear m) := by
  apply LinearMap.ext
  intro a
  exact ConcreteCategory.congr_hom (cuspPullbackPositive_evaluation m) a

/-- In nearby Kronecker coordinates, the image of actual positive-degree cusp pullback is exactly
the full actual cusp-monodromy invariant submodule. -/
theorem evaluatedCuspPullbackPositive_range (m : ℕ) :
    LinearMap.range (evaluatedCuspPullbackPositive m) =
      (cuspMonodromy (m + 1)).dualMap.fixedSubmodule := by
  rw [evaluatedCuspPullbackPositive_eq]
  calc
    LinearMap.range
        ((cuspSpecialization (m + 1)).dualMap.comp (cuspEvaluationPositiveLinear m)) =
        LinearMap.range (cuspSpecialization (m + 1)).dualMap := by
      apply LinearMap.range_comp_of_range_eq_top
      exact LinearMap.range_eq_top.mpr
        ((ConcreteCategory.isIso_iff_bijective (cuspEvaluationPositive m)).mp
          (cuspEvaluationPositive_isIso m)).2
    _ = (cuspMonodromy (m + 1)).dualMap.fixedSubmodule :=
      LinearMap.range_dualMap_eq_fixedSubmodule_of_surjective_of_ker_eq_range_sub_id
        (cuspSpecialization (m + 1)) (cuspMonodromy (m + 1))
        (cuspSpecialization_surjective (m + 1)) (cuspSpecialization_ker (m + 1))

/-! ## Named degree-two and degree-three endpoints -/

abbrev cuspPullbackTwo := cuspPullbackPositive 1

abbrev cuspPullbackThree := cuspPullbackPositive 2

abbrev evaluatedCuspPullbackTwo := evaluatedCuspPullbackPositive 1

abbrev evaluatedCuspPullbackThree := evaluatedCuspPullbackPositive 2

theorem cuspPullbackTwo_mono : Mono cuspPullbackTwo :=
  cuspPullbackPositive_mono 1

theorem cuspPullbackThree_mono : Mono cuspPullbackThree :=
  cuspPullbackPositive_mono 2

theorem evaluatedCuspPullbackTwo_range :
    LinearMap.range evaluatedCuspPullbackTwo =
      (cuspMonodromy 2).dualMap.fixedSubmodule :=
  evaluatedCuspPullbackPositive_range 1

theorem evaluatedCuspPullbackThree_range :
    LinearMap.range evaluatedCuspPullbackThree =
      (cuspMonodromy 3).dualMap.fixedSubmodule :=
  evaluatedCuspPullbackPositive_range 2

/-! ## The global primitive characters extend across the native cusp filling -/

/-- The free word whose contragredient action is the actual cusp action.  Its inverse maps to
the triangle cusp generator because the latter is the inverse product of the two elliptic
generators. -/
def cuspCohomologyFreeWord : FreeGroup Bool :=
  FreeGroup.of Bool.false * FreeGroup.of Bool.true

theorem sourceFreeTriangleHom_cuspCohomologyFreeWord_inv :
    PeriodFamily.Meridians.sourceFreeTriangleHom cuspCohomologyFreeWord⁻¹ =
      SpecialPeriods.triangleCuspGenerator := by
  simp [cuspCohomologyFreeWord, PeriodFamily.Meridians.sourceFreeTriangleHom_of,
    PeriodFamily.Meridians.compatibleMeridianGenerator,
    SpecialPeriods.triangleCuspGenerator]

/-- The dual of actual cusp monodromy is precisely the regular contragredient action of the
displayed free word. -/
theorem cuspMonodromy_dualMap_eq_regularCohomologyRepresentation (n : ℕ) :
    (cuspMonodromy n).dualMap =
      (W4W1.CenterRegularHigherMonodromy.regularCohomologyRepresentation n
        cuspCohomologyFreeWord).toLinearMap := by
  rw [W4W1.CenterRegularHigherMonodromy.regularCohomologyRepresentation,
    LinearRepresentation.contragredient]
  change (cuspMonodromy n).dualMap =
    (W4W1.CenterRegularHigherMonodromy.regularHomologyRepresentation n
      cuspCohomologyFreeWord⁻¹).dualMap
  congr 1
  change
    SingularMayerVietoris.singularHomologyMap
        (ThreefoldOverlapMappingTorus.Cusp.monodromy : C(RealTorus₄, RealTorus₄)) n =
      (W4W1.CenterRegularHigherMonodromy.regularHomologyRepresentation n
        cuspCohomologyFreeWord⁻¹).toLinearMap
  rw [PeriodFamily.Boundary.Cusp.monodromyHomology_triangle]
  change
    (PeriodFamily.Homology.triangleHomologyEquiv
      SpecialPeriods.triangleCuspGenerator n).toLinearMap =
      (PeriodFamily.Homology.triangleHomologyEquiv
        (PeriodFamily.Meridians.sourceFreeTriangleHom cuspCohomologyFreeWord⁻¹)
        n).toLinearMap
  rw [sourceFreeTriangleHom_cuspCohomologyFreeWord_inv]

open W4W1.CenterRegularHigherMonodromy

/-- The primitive global degree-two character is fixed by actual cusp monodromy. -/
theorem commonCharacterTwo_cusp_fixed :
    (cuspMonodromy 2).dualMap commonCharacterTwo = commonCharacterTwo := by
  rw [cuspMonodromy_dualMap_eq_regularCohomologyRepresentation]
  exact (regularCohomologyTwo_invariant_iff commonCharacterTwo).mpr
    ⟨1, by simp⟩ cuspCohomologyFreeWord

/-- The primitive global degree-three character is fixed by actual cusp monodromy. -/
theorem commonCharacterThree_cusp_fixed :
    (cuspMonodromy 3).dualMap commonCharacterThree = commonCharacterThree := by
  rw [cuspMonodromy_dualMap_eq_regularCohomologyRepresentation]
  exact (regularCohomologyThree_invariant_iff commonCharacterThree).mpr
    ⟨1, by simp⟩ cuspCohomologyFreeWord

/-- Every multiple of the global degree-two primitive, in particular the doubled witness used
by the literal `E₂^{0,2}` coordinate, is in the actual cusp-pullback range. -/
theorem smul_commonCharacterTwo_mem_evaluatedCuspPullbackTwo_range (z : ℤ) :
    z • commonCharacterTwo ∈ LinearMap.range evaluatedCuspPullbackTwo := by
  rw [evaluatedCuspPullbackTwo_range, LinearMap.mem_fixedSubmodule_iff,
    map_smul, commonCharacterTwo_cusp_fixed]

/-- Every multiple of the global degree-three primitive, in particular the doubled witness used
by the literal `E₂^{0,3}` coordinate, is in the actual cusp-pullback range. -/
theorem smul_commonCharacterThree_mem_evaluatedCuspPullbackThree_range (z : ℤ) :
    z • commonCharacterThree ∈ LinearMap.range evaluatedCuspPullbackThree := by
  rw [evaluatedCuspPullbackThree_range, LinearMap.mem_fixedSubmodule_iff,
    map_smul, commonCharacterThree_cusp_fixed]

end W4W1.CenterHigherCuspSpecialization
