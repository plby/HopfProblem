/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CanonicalPositive
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CofinalCriterion
import Lib.Topology.Sheaves.OpenRestriction.StalkUnit
import W4W1.CenterHigherNearbyUnit
import W4W1.CenterHigherCohomologySpecialization
import W4W1.CenterTopology

/-!
# Factored comparison boundary for the center higher nearby map

The actual open-immersion unit and the actual singular-cohomology filling pullback are already
constructed.  Identifying them requires two logically different pieces of mathematics:

* finite-point base change, factored into the canonical stalk-to-literal-fibre Ext map and an
  Ext-to-native filling model; and
* control of the regular restriction by a geometric model and its puncture invariants.

This module gives those requirements separate types and derives the exact degree-two and
degree-three range, shear, orientation, and index consequences from an explicit comparison.
It constructs no inhabitant of any requirement structure and therefore makes no unconditional
base-change, local-system, invariant, or compatibility claim.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT
open TopCat.Sheaf.OpenRestriction


namespace W4W1.CenterHigherNearbyComparison

open CategoryTheory.Sheaf.Leray
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherFiniteSpecialization

/-- The literal fibre of the actual center projection at an elliptic finite point. -/
abbrev SpecialFibre (ell : ℤ) (j : Elliptic.Kind) : Type :=
  Fibre (CenterPageEntrance.centerProjection ell) (finitePoint j)

/-- Ext-defined positive-degree cohomology of the literal finite fibre. -/
def SpecialFibreExt (ell : ℤ) (j : Elliptic.Kind) (m : ℕ) : AddCommGrpCat.{0} :=
  @AddCommGrpCat.of
    (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of (SpecialFibre ell j)) A) (m + 1))
    (CategoryTheory.Sheaf.instAddCommGroupH
      (TopCat.ConstantSheaf.sheaf (TopCat.of (SpecialFibre ell j)) A) (m + 1))

/-- The canonical positive-degree map from the actual higher-direct-image stalk to the literal
finite-fibre Ext group.  No isomorphism is asserted by this definition. -/
def specialStalkToFibreExt (ell : ℤ) (j : Elliptic.Kind) (m : ℕ) :
    TopCat.Presheaf.stalk (R ell (m + 1)).obj (finitePoint j) ⟶
      SpecialFibreExt ell j m :=
  canonicalStalkToFibrePositive (CenterPageEntrance.centerProjection ell) (finitePoint j) A
    (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m

/-- The remaining local finite-base-change obligation after the generic filtered-colimit
argument: every neighborhood contains one on which literal neighborhood-to-fibre Ext evaluation
is bijective.  The coordinate-radius deformation supplies the topology; an all-degree
Ext-to-singular comparison and its pullback naturality supply the bijectivity. -/
def RequiredCofinalFibreEvaluation
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) : Prop :=
  ∀ (U : TopologicalSpace.Opens (TopCat.of Base)) (_hjU : finitePoint j ∈ U),
    ∃ (V : TopologicalSpace.Opens (TopCat.of Base)) (_hVU : V ≤ U)
      (hjV : finitePoint j ∈ V),
      Function.Bijective
        (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.cohomologyEvaluation
          (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
          (fibreInclusion_isClosedMap
            (CenterPageEntrance.centerProjection ell) (finitePoint j))
          (fibreInclusion_finite_fibres
            (CenterPageEntrance.centerProjection ell) (finitePoint j))
          (TopCat.ConstantSheaf.pushforwardHom A
            (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j)))
          ((TopologicalSpace.Opens.map (CenterPageEntrance.centerProjection ell)).obj V)
          (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.fibre_mem_preimage
            (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
            (CenterPageEntrance.centerProjection ell) (finitePoint j)
            (map_fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
            V hjV) (m + 1))

theorem specialStalkToFibreExt_isIso_of_cofinalEvaluation
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind)
    (hlocal : RequiredCofinalFibreEvaluation ell m j) :
    IsIso (specialStalkToFibreExt ell j m) := by
  exact canonicalStalkToFibrePositive_isIso_of_cofinal_bijective
    (CenterPageEntrance.centerProjection ell) (finitePoint j) A
    (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m hlocal

section

-- Keep record generation from expanding the native quotient inside the Ext object.
-- Its definition and the comparison fields remain unchanged.
attribute [local irreducible] SpecialFibreExt

/-- The finite-point comparison is deliberately split into its base-change part and its
Ext-to-native topological model part.  The all-degree singular-cochain resolution addresses the
second field; the first field still requires the actual radius-local lift/kill argument. -/
structure RequiredSpecialFibreComparison
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) where
  stalkToFibreExt_isIso : IsIso (specialStalkToFibreExt ell j m)
  fibreExtToFilling :
    SpecialFibreExt ell j m ≅ (complex (FiniteFilling j) A).homology (m + 1)

end

namespace RequiredSpecialFibreComparison

/-- Constructor exposing exactly how the cofinal evaluation criterion and the all-degree
Ext-to-native comparison fill the two finite-point fields. -/
def ofCofinalEvaluation {ell : ℤ} {m : ℕ} {j : Elliptic.Kind}
    (hlocal : RequiredCofinalFibreEvaluation ell m j)
    (fibreExtToFilling :
      SpecialFibreExt ell j m ≅ (complex (FiniteFilling j) A).homology (m + 1)) :
    RequiredSpecialFibreComparison ell m j where
  stalkToFibreExt_isIso := specialStalkToFibreExt_isIso_of_cofinalEvaluation ell m j hlocal
  fibreExtToFilling := fibreExtToFilling

/-- Composition of the two explicit finite-point comparison factors. -/
def specialStalkToFilling {ell : ℤ} {m : ℕ} {j : Elliptic.Kind}
    (c : RequiredSpecialFibreComparison ell m j) :
    TopCat.Presheaf.stalk (R ell (m + 1)).obj (finitePoint j) ≅
      (complex (FiniteFilling j) A).homology (m + 1) := by
  letI : IsIso (specialStalkToFibreExt ell j m) := c.stalkToFibreExt_isIso
  exact asIso (specialStalkToFibreExt ell j m) ≪≫ c.fibreExtToFilling

end RequiredSpecialFibreComparison

/-- Regular-locus and puncture-invariant control still required after finite-point base change.
The field name `RegularModel` intentionally does not itself claim local constancy; a producer must
construct the intended geometric local-system sheaf and the displayed isomorphism. -/
structure RequiredRegularNearbyControl
    (ell : ℤ) (n : ℕ) (j : Elliptic.Kind) where
  RegularModel : TopCat.Sheaf AddCommGrpCat (TopCat.of regularOpen)
  regularComparison :
    (restriction regularOpen).obj (R ell n) ≅ RegularModel
  Invariants : AddCommGrpCat.{0}
  regularNearbyIso :
    TopCat.Presheaf.stalk
        ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj RegularModel).obj
        (finitePoint j) ≅ Invariants
  invariantsToNearby : Invariants ⟶ (complex RealTorus₄ A).homology n
  invariantsToNearby_mono : Mono invariantsToNearby

/-- Exact data required to identify the actual positive-degree open-unit with the actual filling
pullback.  The cohomological degree is `m + 1`. -/
structure RequiredHigherNearbyComparison
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) where
  special : RequiredSpecialFibreComparison ell m j
  regular : RequiredRegularNearbyControl ell (m + 1) j
  compatibility :
    finiteNearbyUnit ell (m + 1) j ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
            (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
              regular.regularComparison.hom).hom) ≫
        regular.regularNearbyIso.hom ≫ regular.invariantsToNearby =
      special.specialStalkToFilling.hom ≫
        HomologicalComplex.homologyMap
          (pullback A
            (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) (m + 1)

abbrev RequiredDegreeTwoNearbyComparison (ell : ℤ) (j : Elliptic.Kind) :=
  RequiredHigherNearbyComparison ell 1 j

abbrev RequiredDegreeThreeNearbyComparison (ell : ℤ) (j : Elliptic.Kind) :=
  RequiredHigherNearbyComparison ell 2 j

/-- The actual open-unit after the displayed regular model and invariant inclusion. -/
def controlledNearbyMap {ell : ℤ} {m : ℕ} {j : Elliptic.Kind}
    (c : RequiredHigherNearbyComparison ell m j) :
    TopCat.Presheaf.stalk (R ell (m + 1)).obj (finitePoint j) ⟶
      (complex RealTorus₄ A).homology (m + 1) :=
  finiteNearbyUnit ell (m + 1) j ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
          (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
            c.regular.regularComparison.hom).hom) ≫
      c.regular.regularNearbyIso.hom ≫ c.regular.invariantsToNearby

/-- The sole sheaf-to-singular compatibility field, exposed without additional rewriting. -/
theorem controlledNearbyMap_eq_actual_pullback {ell : ℤ} {m : ℕ}
    {j : Elliptic.Kind} (c : RequiredHigherNearbyComparison ell m j) :
    controlledNearbyMap c =
      c.special.specialStalkToFilling.hom ≫
        HomologicalComplex.homologyMap
          (pullback A
            (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) (m + 1) :=
  c.compatibility

/-- Integral-linear form of the factored finite-point comparison. -/
def specialStalkToFillingLinear {ell : ℤ} {m : ℕ} {j : Elliptic.Kind}
    (c : RequiredHigherNearbyComparison ell m j) :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
      (R ell (m + 1)).obj (finitePoint j)) : Type) →ₗ[ℤ]
      (complex (FiniteFilling j) A).homology (m + 1) :=
  addHomToIntLinear c.special.specialStalkToFilling.hom.hom

/-- Degree-two actual open-unit, after explicit comparison data and Kronecker evaluation. -/
def evaluatedFiniteNearbyTwo {ell : ℤ} {j : Elliptic.Kind}
    (c : RequiredDegreeTwoNearbyComparison ell j) :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
      (R ell 2).obj (finitePoint j)) : Type) →ₗ[ℤ] Module.Dual ℤ NearbyH2 :=
  addHomToIntLinear (controlledNearbyMap c ≫ nearbyEvaluationTwo).hom

/-- Degree-three actual open-unit, after explicit comparison data and Kronecker evaluation. -/
def evaluatedFiniteNearbyThree {ell : ℤ} {j : Elliptic.Kind}
    (c : RequiredDegreeThreeNearbyComparison ell j) :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat)
      (R ell 3).obj (finitePoint j)) : Type) →ₗ[ℤ] Module.Dual ℤ NearbyH3 :=
  addHomToIntLinear (controlledNearbyMap c ≫ nearbyEvaluationThree).hom

theorem evaluatedFiniteNearbyTwo_eq {ell : ℤ} {j : Elliptic.Kind}
    (c : RequiredDegreeTwoNearbyComparison ell j) :
    evaluatedFiniteNearbyTwo c =
      (evaluatedFinitePullbackTwo j).comp (specialStalkToFillingLinear c) := by
  apply LinearMap.ext
  intro a
  have h := controlledNearbyMap_eq_actual_pullback c
  rw [← finitePullbackTwo_eq_actual_pullback] at h
  change (controlledNearbyMap c ≫ nearbyEvaluationTwo).hom a =
    (finitePullbackTwo j ≫ nearbyEvaluationTwo).hom
      (c.special.specialStalkToFilling.hom.hom a)
  rw [h]
  rfl

theorem evaluatedFiniteNearbyThree_eq {ell : ℤ} {j : Elliptic.Kind}
    (c : RequiredDegreeThreeNearbyComparison ell j) :
    evaluatedFiniteNearbyThree c =
      (evaluatedFinitePullbackThree j).comp (specialStalkToFillingLinear c) := by
  apply LinearMap.ext
  intro a
  have h := controlledNearbyMap_eq_actual_pullback c
  rw [← finitePullbackThree_eq_actual_pullback] at h
  change (controlledNearbyMap c ≫ nearbyEvaluationThree).hom a =
    (finitePullbackThree j ≫ nearbyEvaluationThree).hom
      (c.special.specialStalkToFilling.hom.hom a)
  rw [h]
  rfl

/-- Exact degree-two evaluated range of the actual open-unit under explicit comparison data. -/
theorem evaluatedFiniteNearbyTwo_range {ell : ℤ} {j : Elliptic.Kind}
    (c : RequiredDegreeTwoNearbyComparison ell j) :
    LinearMap.range (evaluatedFiniteNearbyTwo c) =
      LinearMap.range (finiteSpecializationTwo j).dualMap := by
  rw [evaluatedFiniteNearbyTwo_eq]
  calc
    LinearMap.range
        ((evaluatedFinitePullbackTwo j).comp (specialStalkToFillingLinear c)) =
        LinearMap.range (evaluatedFinitePullbackTwo j) := by
      apply LinearMap.range_comp_of_range_eq_top
      apply LinearMap.range_eq_top.mpr
      intro y
      obtain ⟨x, hx⟩ :=
        ((ConcreteCategory.isIso_iff_bijective c.special.specialStalkToFilling.hom).mp
          (by infer_instance)).2 y
      exact ⟨x, hx⟩
    _ = LinearMap.range (finiteSpecializationTwo j).dualMap :=
      evaluatedFinitePullbackTwo_range j

/-- Exact degree-three evaluated range of the actual open-unit under explicit comparison data. -/
theorem evaluatedFiniteNearbyThree_range {ell : ℤ} {j : Elliptic.Kind}
    (c : RequiredDegreeThreeNearbyComparison ell j) :
    LinearMap.range (evaluatedFiniteNearbyThree c) =
      LinearMap.range (finiteSpecializationThree j).dualMap := by
  rw [evaluatedFiniteNearbyThree_eq]
  calc
    LinearMap.range
        ((evaluatedFinitePullbackThree j).comp (specialStalkToFillingLinear c)) =
        LinearMap.range (evaluatedFinitePullbackThree j) := by
      apply LinearMap.range_comp_of_range_eq_top
      apply LinearMap.range_eq_top.mpr
      intro y
      obtain ⟨x, hx⟩ :=
        ((ConcreteCategory.isIso_iff_bijective c.special.specialStalkToFilling.hom).mp
          (by infer_instance)).2 y
      exact ⟨x, hx⟩
    _ = LinearMap.range (finiteSpecializationThree j).dualMap :=
      evaluatedFinitePullbackThree_range j

/-- Corrected-shear criterion for the actual degree-two open-unit under comparison data. -/
theorem smul_paperCommonCharacterTwo_mem_evaluatedFiniteNearby_range_iff
    {ell : ℤ} {j : Elliptic.Kind} (c : RequiredDegreeTwoNearbyComparison ell j) (z : ℤ) :
    z • paperCommonCharacterTwo ∈ LinearMap.range (evaluatedFiniteNearbyTwo c) ↔
      (Elliptic.HigherHomology.fibreNormIndex j : ℤ) ∣ z * j.twist 1 := by
  rw [evaluatedFiniteNearbyTwo_range,
    smul_paperCommonCharacterTwo_mem_actual_dualRange_iff]

/-- Orientation-normalized criterion for the actual degree-three open-unit under comparison
data.  The underlying cap character carries the explicit `+1`/`-1` orientation unit. -/
theorem smul_paperCommonCharacterThree_mem_evaluatedFiniteNearby_range_iff
    {ell : ℤ} {j : Elliptic.Kind} (c : RequiredDegreeThreeNearbyComparison ell j) (z : ℤ) :
    z • paperCommonCharacterThree ∈ LinearMap.range (evaluatedFiniteNearbyThree c) ↔
      (Elliptic.HigherHomology.fibreNormIndex j : ℤ) ∣ z := by
  rw [evaluatedFiniteNearbyThree_range,
    smul_paperCommonCharacterThree_mem_actual_dualRange_iff]

/-- Coefficients on the paper's degree-two common line which occur in the compared actual
open-unit range. -/
def evaluatedCommonExtensionCoefficientsTwo {ell : ℤ} {j : Elliptic.Kind}
    (c : RequiredDegreeTwoNearbyComparison ell j) : AddSubgroup ℤ where
  carrier := {z | z • paperCommonCharacterTwo ∈ LinearMap.range (evaluatedFiniteNearbyTwo c)}
  zero_mem' := by
    change 0 • paperCommonCharacterTwo ∈ LinearMap.range (evaluatedFiniteNearbyTwo c)
    rw [zero_smul]
    exact Submodule.zero_mem _
  add_mem' {x y} hx hy := by
    change (x + y) • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFiniteNearbyTwo c)
    change x • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFiniteNearbyTwo c) at hx
    change y • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFiniteNearbyTwo c) at hy
    rw [add_smul]
    exact Submodule.add_mem _ hx hy
  neg_mem' {x} hx := by
    change (-x) • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFiniteNearbyTwo c)
    change x • paperCommonCharacterTwo ∈
      LinearMap.range (evaluatedFiniteNearbyTwo c) at hx
    rw [neg_smul]
    exact Submodule.neg_mem _ hx

/-- Coefficients on the orientation-normalized degree-three common line which occur in the
compared actual open-unit range. -/
def evaluatedCommonExtensionCoefficientsThree {ell : ℤ} {j : Elliptic.Kind}
    (c : RequiredDegreeThreeNearbyComparison ell j) : AddSubgroup ℤ where
  carrier := {z | z • paperCommonCharacterThree ∈ LinearMap.range (evaluatedFiniteNearbyThree c)}
  zero_mem' := by
    change 0 • paperCommonCharacterThree ∈ LinearMap.range (evaluatedFiniteNearbyThree c)
    rw [zero_smul]
    exact Submodule.zero_mem _
  add_mem' {x y} hx hy := by
    change (x + y) • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFiniteNearbyThree c)
    change x • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFiniteNearbyThree c) at hx
    change y • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFiniteNearbyThree c) at hy
    rw [add_smul]
    exact Submodule.add_mem _ hx hy
  neg_mem' {x} hx := by
    change (-x) • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFiniteNearbyThree c)
    change x • paperCommonCharacterThree ∈
      LinearMap.range (evaluatedFiniteNearbyThree c) at hx
    rw [neg_smul]
    exact Submodule.neg_mem _ hx

theorem evaluatedCommonExtensionCoefficientsTwo_eq {ell : ℤ} {j : Elliptic.Kind}
    (c : RequiredDegreeTwoNearbyComparison ell j) :
    evaluatedCommonExtensionCoefficientsTwo c = paperCommonExtensionCoefficientsTwo j := by
  ext z
  change (z • paperCommonCharacterTwo ∈ LinearMap.range (evaluatedFiniteNearbyTwo c)) ↔
    z • paperCommonCharacterTwo ∈ LinearMap.range (finiteSpecializationTwo j).dualMap
  rw [evaluatedFiniteNearbyTwo_range]

theorem evaluatedCommonExtensionCoefficientsThree_eq {ell : ℤ} {j : Elliptic.Kind}
    (c : RequiredDegreeThreeNearbyComparison ell j) :
    evaluatedCommonExtensionCoefficientsThree c = paperCommonExtensionCoefficientsThree j := by
  ext z
  change (z • paperCommonCharacterThree ∈ LinearMap.range (evaluatedFiniteNearbyThree c)) ↔
    z • paperCommonCharacterThree ∈ LinearMap.range (finiteSpecializationThree j).dualMap
  rw [evaluatedFiniteNearbyThree_range]

theorem evaluatedCommonExtensionCoefficientsTwo_three_index {ell : ℤ}
    (c : RequiredDegreeTwoNearbyComparison ell .three) :
    (evaluatedCommonExtensionCoefficientsTwo c).index = 1 := by
  rw [evaluatedCommonExtensionCoefficientsTwo_eq,
    paperCommonExtensionCoefficientsTwo_three_index]

theorem evaluatedCommonExtensionCoefficientsTwo_four_index {ell : ℤ}
    (c : RequiredDegreeTwoNearbyComparison ell .four) :
    (evaluatedCommonExtensionCoefficientsTwo c).index = 2 := by
  rw [evaluatedCommonExtensionCoefficientsTwo_eq,
    paperCommonExtensionCoefficientsTwo_four_index]

theorem evaluatedCommonExtensionCoefficientsThree_three_index {ell : ℤ}
    (c : RequiredDegreeThreeNearbyComparison ell .three) :
    (evaluatedCommonExtensionCoefficientsThree c).index = 1 := by
  rw [evaluatedCommonExtensionCoefficientsThree_eq,
    paperCommonExtensionCoefficientsThree_three_index]

theorem evaluatedCommonExtensionCoefficientsThree_four_index {ell : ℤ}
    (c : RequiredDegreeThreeNearbyComparison ell .four) :
    (evaluatedCommonExtensionCoefficientsThree c).index = 2 := by
  rw [evaluatedCommonExtensionCoefficientsThree_eq,
    paperCommonExtensionCoefficientsThree_four_index]

end W4W1.CenterHigherNearbyComparison
