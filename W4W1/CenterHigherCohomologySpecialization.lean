/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization
import W4W1.CenterHigherFiniteSpecialization

/-!
# Finite singular-cohomology specialization in degrees two and three

This CHARGED module compares the actual finite-filling pullbacks on integral singular cohomology
with the algebraic duals of the corresponding homology specialization maps.  Projectivity of the
relevant integral homology groups supplies the universal-coefficient evaluation isomorphisms, so
the paper's corrected common-character extension lattices have index one at the order-three cap
and index two at the order-four cap in both degrees.

These are native singular-cohomology and UCT statements.  No higher-direct-image stalk,
proper-base-change isomorphism, or sheaf-level generization compatibility is asserted here.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace W4W1.CenterHigherCohomologySpecialization

open W4W1.CenterHigherFiniteSpecialization

/-- The small integral coefficient object used by the sheaf side of the repository. -/
abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

abbrev FiniteFilling (j : Elliptic.Kind) :=
  SpecialPeriods.Threefold.localPiece (Option.some (Option.some j))

abbrev NearbyCohomologyTwo := (complex RealTorus₄ A).homology 2
abbrev NearbyCohomologyThree := (complex RealTorus₄ A).homology 3

abbrev FiniteCohomologyTwo (j : Elliptic.Kind) :=
  (complex (FiniteFilling j) A).homology 2

abbrev FiniteCohomologyThree (j : Elliptic.Kind) :=
  (complex (FiniteFilling j) A).homology 3

/-- The honest singular-cohomology pullback in degree two along the actual finite filling map.
This is the expected coordinate model for a future stalk generization; no sheaf-level
identification is asserted here. -/
def finitePullbackTwo (j : Elliptic.Kind) :
    FiniteCohomologyTwo j ⟶ NearbyCohomologyTwo :=
  HomologicalComplex.homologyMap
    (dualMap A (SingularChains.singularChainMap
      (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j)))) 2

theorem finitePullbackTwo_eq_actual_pullback (j : Elliptic.Kind) :
    finitePullbackTwo j = HomologicalComplex.homologyMap
      (pullback A (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) 2 := by
  rfl

/-- The honest singular-cohomology pullback in degree three along the actual finite filling map. -/
def finitePullbackThree (j : Elliptic.Kind) :
    FiniteCohomologyThree j ⟶ NearbyCohomologyThree :=
  HomologicalComplex.homologyMap
    (dualMap A (SingularChains.singularChainMap
      (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j)))) 3

theorem finitePullbackThree_eq_actual_pullback (j : Elliptic.Kind) :
    finitePullbackThree j = HomologicalComplex.homologyMap
      (pullback A (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) 3 := by
  rfl

/-- `ULift ℤ`-normalized Kronecker evaluation on nearby degree-two cohomology. -/
abbrev nearbyEvaluationTwo :
    NearbyCohomologyTwo ⟶ AddCommGrpCat.of (Module.Dual ℤ NearbyH2) :=
  uliftIntCohomologyEvaluation (chains RealTorus₄) 1

/-- `ULift ℤ`-normalized Kronecker evaluation on nearby degree-three cohomology. -/
abbrev nearbyEvaluationThree :
    NearbyCohomologyThree ⟶ AddCommGrpCat.of (Module.Dual ℤ NearbyH3) :=
  uliftIntCohomologyEvaluation (chains RealTorus₄) 2

/-- `ULift ℤ`-normalized Kronecker evaluation on finite-filling degree-two cohomology. -/
abbrev finiteEvaluationTwo (j : Elliptic.Kind) :
    FiniteCohomologyTwo j ⟶ AddCommGrpCat.of (Module.Dual ℤ (FiniteFillingH2 j)) :=
  uliftIntCohomologyEvaluation (chains (FiniteFilling j)) 1

/-- `ULift ℤ`-normalized Kronecker evaluation on finite-filling degree-three cohomology. -/
abbrev finiteEvaluationThree (j : Elliptic.Kind) :
    FiniteCohomologyThree j ⟶ AddCommGrpCat.of (Module.Dual ℤ (FiniteFillingH3 j)) :=
  uliftIntCohomologyEvaluation (chains (FiniteFilling j)) 2

/-- Degree-one homology coordinates on the actual finite filling, used only to discharge the
degree-two UCT hypothesis. -/
def finiteTargetCoordinatesOne (j : Elliptic.Kind) :
    (chains (FiniteFilling j)).homology 1 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 1).trans
    (Elliptic.HigherHomology.surfaceH1Equiv j
      (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod)

theorem nearbyEvaluationTwo_isIso : IsIso nearbyEvaluationTwo := by
  let hfree := PeriodTorusHigherHomology.realTorus_homology_free 1
  let hprojective : Module.Projective ℤ ((chains RealTorus₄).homology 1) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact singularUliftIntCohomologyEvaluation_isIso_of_projective RealTorus₄ 1

theorem nearbyEvaluationThree_isIso : IsIso nearbyEvaluationThree := by
  let hfree := PeriodTorusHigherHomology.realTorus_homology_free 2
  let hprojective : Module.Projective ℤ ((chains RealTorus₄).homology 2) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact singularUliftIntCohomologyEvaluation_isIso_of_projective RealTorus₄ 2

theorem finiteEvaluationTwo_isIso (j : Elliptic.Kind) :
    IsIso (finiteEvaluationTwo j) := by
  let hfree : Module.Free ℤ ((chains (FiniteFilling j)).homology 1) := by
    exact Module.Free.of_equiv (finiteTargetCoordinatesOne j).symm
  let hprojective : Module.Projective ℤ ((chains (FiniteFilling j)).homology 1) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact singularUliftIntCohomologyEvaluation_isIso_of_projective (FiniteFilling j) 1

theorem finiteEvaluationThree_isIso (j : Elliptic.Kind) :
    IsIso (finiteEvaluationThree j) := by
  let hfree : Module.Free ℤ ((chains (FiniteFilling j)).homology 2) := by
    exact Module.Free.of_equiv (finiteTargetCoordinatesTwo j).symm
  let hprojective : Module.Projective ℤ ((chains (FiniteFilling j)).homology 2) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact singularUliftIntCohomologyEvaluation_isIso_of_projective (FiniteFilling j) 2

/-- Degree-two Kronecker evaluation identifies actual filling pullback with the algebraic dual of
the actual filling homology map. -/
theorem finitePullbackTwo_evaluation (j : Elliptic.Kind) :
    finitePullbackTwo j ≫ nearbyEvaluationTwo =
      finiteEvaluationTwo j ≫
        AddCommGrpCat.ofHom (finiteSpecializationTwo j).dualMap.toAddMonoidHom := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  apply LinearMap.ext
  intro x
  have h := ConcreteCategory.congr_hom
    (uliftIntCohomologyEvaluation_natural
      (SingularChains.singularChainMap
        (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) 1) a
  exact congrArg (fun phi ↦ phi x) h

/-- Degree-three Kronecker evaluation identifies actual filling pullback with the algebraic dual
of the actual filling homology map. -/
theorem finitePullbackThree_evaluation (j : Elliptic.Kind) :
    finitePullbackThree j ≫ nearbyEvaluationThree =
      finiteEvaluationThree j ≫
        AddCommGrpCat.ofHom (finiteSpecializationThree j).dualMap.toAddMonoidHom := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  apply LinearMap.ext
  intro x
  have h := ConcreteCategory.congr_hom
    (uliftIntCohomologyEvaluation_natural
      (SingularChains.singularChainMap
        (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) 2) a
  exact congrArg (fun phi ↦ phi x) h

/-- Evaluated degree-two filling pullback as an ordinary integral-linear map. -/
def evaluatedFinitePullbackTwo (j : Elliptic.Kind) :
    FiniteCohomologyTwo j →ₗ[ℤ] Module.Dual ℤ NearbyH2 :=
  addHomToIntLinear (finitePullbackTwo j ≫ nearbyEvaluationTwo).hom

/-- Evaluated degree-three filling pullback as an ordinary integral-linear map. -/
def evaluatedFinitePullbackThree (j : Elliptic.Kind) :
    FiniteCohomologyThree j →ₗ[ℤ] Module.Dual ℤ NearbyH3 :=
  addHomToIntLinear (finitePullbackThree j ≫ nearbyEvaluationThree).hom

def finiteEvaluationTwoLinear (j : Elliptic.Kind) :
    FiniteCohomologyTwo j →ₗ[ℤ] Module.Dual ℤ (FiniteFillingH2 j) :=
  addHomToIntLinear (finiteEvaluationTwo j).hom

def finiteEvaluationThreeLinear (j : Elliptic.Kind) :
    FiniteCohomologyThree j →ₗ[ℤ] Module.Dual ℤ (FiniteFillingH3 j) :=
  addHomToIntLinear (finiteEvaluationThree j).hom

theorem evaluatedFinitePullbackTwo_eq (j : Elliptic.Kind) :
    evaluatedFinitePullbackTwo j =
      (finiteSpecializationTwo j).dualMap.comp (finiteEvaluationTwoLinear j) := by
  apply LinearMap.ext
  intro a
  exact ConcreteCategory.congr_hom (finitePullbackTwo_evaluation j) a

theorem evaluatedFinitePullbackThree_eq (j : Elliptic.Kind) :
    evaluatedFinitePullbackThree j =
      (finiteSpecializationThree j).dualMap.comp (finiteEvaluationThreeLinear j) := by
  apply LinearMap.ext
  intro a
  exact ConcreteCategory.congr_hom (finitePullbackThree_evaluation j) a

/-- Exact degree-two coordinate range of the actual singular-cohomology pullback. -/
theorem evaluatedFinitePullbackTwo_range (j : Elliptic.Kind) :
    LinearMap.range (evaluatedFinitePullbackTwo j) =
      LinearMap.range (finiteSpecializationTwo j).dualMap := by
  rw [evaluatedFinitePullbackTwo_eq]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr
    ((ConcreteCategory.isIso_iff_bijective (finiteEvaluationTwo j)).mp
      (finiteEvaluationTwo_isIso j)).2

/-- Exact degree-three coordinate range of the actual singular-cohomology pullback. -/
theorem evaluatedFinitePullbackThree_range (j : Elliptic.Kind) :
    LinearMap.range (evaluatedFinitePullbackThree j) =
      LinearMap.range (finiteSpecializationThree j).dualMap := by
  rw [evaluatedFinitePullbackThree_eq]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr
    ((ConcreteCategory.isIso_iff_bijective (finiteEvaluationThree j)).mp
      (finiteEvaluationThree_isIso j)).2

/-! ## Paper common-line consequences

These statements reuse the already-verified cap-to-paper adapters.  In degree two the character
is the corrected shear `c₀ + j.twist 1 * c₁`; in degree three it is normalized by the explicit
orientation unit. -/

theorem smul_paperCommonCharacterTwo_mem_evaluatedFinitePullback_range_iff
    (j : Elliptic.Kind) (z : ℤ) :
    z • paperCommonCharacterTwo ∈ LinearMap.range (evaluatedFinitePullbackTwo j) ↔
      (Elliptic.HigherHomology.fibreNormIndex j : ℤ) ∣ z * j.twist 1 := by
  rw [evaluatedFinitePullbackTwo_range,
    smul_paperCommonCharacterTwo_mem_actual_dualRange_iff]

theorem smul_paperCommonCharacterThree_mem_evaluatedFinitePullback_range_iff
    (j : Elliptic.Kind) (z : ℤ) :
    z • paperCommonCharacterThree ∈ LinearMap.range (evaluatedFinitePullbackThree j) ↔
      (Elliptic.HigherHomology.fibreNormIndex j : ℤ) ∣ z := by
  rw [evaluatedFinitePullbackThree_range,
    smul_paperCommonCharacterThree_mem_actual_dualRange_iff]

theorem orderThree_paperTwo_all_in_evaluatedFinitePullback_range (z : ℤ) :
    z • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFinitePullbackTwo .three) := by
  rw [smul_paperCommonCharacterTwo_mem_evaluatedFinitePullback_range_iff,
    Elliptic.HigherHomology.fibreNormIndex_three]
  exact one_dvd _

theorem orderFour_paperTwo_mem_evaluatedFinitePullback_range_iff (z : ℤ) :
    z • paperCommonCharacterTwo ∈
        LinearMap.range (evaluatedFinitePullbackTwo .four) ↔
      (2 : ℤ) ∣ z := by
  rw [evaluatedFinitePullbackTwo_range]
  exact orderFour_paperTwo_extend_iff_even z

theorem orderThree_paperThree_all_in_evaluatedFinitePullback_range (z : ℤ) :
    z • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFinitePullbackThree .three) := by
  rw [smul_paperCommonCharacterThree_mem_evaluatedFinitePullback_range_iff,
    Elliptic.HigherHomology.fibreNormIndex_three]
  exact one_dvd _

theorem orderFour_paperThree_mem_evaluatedFinitePullback_range_iff (z : ℤ) :
    z • paperCommonCharacterThree ∈
        LinearMap.range (evaluatedFinitePullbackThree .four) ↔
      (2 : ℤ) ∣ z := by
  rw [evaluatedFinitePullbackThree_range]
  exact orderFour_paperThree_extend_iff_even z

def evaluatedCommonExtensionCoefficientsTwo (j : Elliptic.Kind) : AddSubgroup ℤ where
  carrier := {z | z • paperCommonCharacterTwo ∈
    LinearMap.range (evaluatedFinitePullbackTwo j)}
  zero_mem' := by
    change 0 • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFinitePullbackTwo j)
    rw [zero_smul]
    exact Submodule.zero_mem _
  add_mem' {x y} hx hy := by
    change (x + y) • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFinitePullbackTwo j)
    change x • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFinitePullbackTwo j) at hx
    change y • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFinitePullbackTwo j) at hy
    rw [add_smul]
    exact Submodule.add_mem _ hx hy
  neg_mem' {x} hx := by
    change (-x) • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFinitePullbackTwo j)
    change x • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFinitePullbackTwo j) at hx
    rw [neg_smul]
    exact Submodule.neg_mem _ hx

def evaluatedCommonExtensionCoefficientsThree (j : Elliptic.Kind) : AddSubgroup ℤ where
  carrier := {z | z • paperCommonCharacterThree ∈
    LinearMap.range (evaluatedFinitePullbackThree j)}
  zero_mem' := by
    change 0 • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFinitePullbackThree j)
    rw [zero_smul]
    exact Submodule.zero_mem _
  add_mem' {x y} hx hy := by
    change (x + y) • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFinitePullbackThree j)
    change x • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFinitePullbackThree j) at hx
    change y • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFinitePullbackThree j) at hy
    rw [add_smul]
    exact Submodule.add_mem _ hx hy
  neg_mem' {x} hx := by
    change (-x) • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFinitePullbackThree j)
    change x • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFinitePullbackThree j) at hx
    rw [neg_smul]
    exact Submodule.neg_mem _ hx

theorem evaluatedCommonExtensionCoefficientsTwo_eq (j : Elliptic.Kind) :
    evaluatedCommonExtensionCoefficientsTwo j = paperCommonExtensionCoefficientsTwo j := by
  ext z
  change (z • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFinitePullbackTwo j)) ↔
    z • paperCommonCharacterTwo ∈ LinearMap.range (finiteSpecializationTwo j).dualMap
  rw [evaluatedFinitePullbackTwo_range]

theorem evaluatedCommonExtensionCoefficientsThree_eq (j : Elliptic.Kind) :
    evaluatedCommonExtensionCoefficientsThree j = paperCommonExtensionCoefficientsThree j := by
  ext z
  change (z • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFinitePullbackThree j)) ↔
    z • paperCommonCharacterThree ∈ LinearMap.range (finiteSpecializationThree j).dualMap
  rw [evaluatedFinitePullbackThree_range]

theorem evaluatedCommonExtensionCoefficientsTwo_three_index :
    (evaluatedCommonExtensionCoefficientsTwo .three).index = 1 := by
  rw [evaluatedCommonExtensionCoefficientsTwo_eq,
    paperCommonExtensionCoefficientsTwo_three_index]

theorem evaluatedCommonExtensionCoefficientsTwo_four_index :
    (evaluatedCommonExtensionCoefficientsTwo .four).index = 2 := by
  rw [evaluatedCommonExtensionCoefficientsTwo_eq,
    paperCommonExtensionCoefficientsTwo_four_index]

theorem evaluatedCommonExtensionCoefficientsThree_three_index :
    (evaluatedCommonExtensionCoefficientsThree .three).index = 1 := by
  rw [evaluatedCommonExtensionCoefficientsThree_eq,
    paperCommonExtensionCoefficientsThree_three_index]

theorem evaluatedCommonExtensionCoefficientsThree_four_index :
    (evaluatedCommonExtensionCoefficientsThree .four).index = 2 := by
  rw [evaluatedCommonExtensionCoefficientsThree_eq,
    paperCommonExtensionCoefficientsThree_four_index]

/-! The range equalities above are the maximal unconditional result at this layer.  Calling
`finitePullbackTwo` or `finitePullbackThree` a higher-direct-image stalk generization requires a
separate sheaf/stalk comparison and its compatibility with the relevant germ map. -/

end W4W1.CenterHigherCohomologySpecialization
