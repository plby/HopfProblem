/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterRegularHigherComparison
import Lib.Topology.Sheaves.ConstantProductPositiveFibreIndependence
import W4W1.CoreAH1LocalSystem.CompactProduct
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.HomeomorphCoordinates

/-!
# Positive-degree constancy in coherent compact-product coordinates

This CHARGED production owner is the degree-`q+1` analogue of the committed H¹
compact-product calculation. Canonical finite-closed naturality and contractible-product fibre
independence show that the coherent dual-homology coordinate of one product class is independent
of the chosen base point. It does not by itself prove germwise local constancy or discharge the
conditional regular comparison.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory ContinuousMap

open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace W4W1.CenterRegularHigherProductConstancy

open W4W1.CenterRegularLocalProductZero
open W4W1.CenterRegularHigherMonodromy
open W4W1.CenterZeroCompactProductH1
open W4W1.CoreAH1LocalSystem.ZeroFibreMarking
open W4W1.CoreAH1LocalSystem.CompactProduct
open W4W1.CoreAH1LocalSystem.LocalProductChart
open W4W1.CenterRegularHigherComparison

abbrev Coeff : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

local instance torusExtAddCommGroup (q : ℕ) :
    AddCommGroup
      (Sheaf.H (TopCat.ConstantSheaf.sheaf (TopCat.of RealTorus₄) Coeff) (q + 1)) :=
  Sheaf.instAddCommGroupH _ _

local instance fibreExtAddCommGroup (q : ℕ) (b : Regular) :
    AddCommGroup
      (Sheaf.H (TopCat.ConstantSheaf.sheaf (TopCat.of (zeroFibre b)) Coeff) (q + 1)) :=
  Sheaf.instAddCommGroupH _ _

local instance compactProductExtAddCommGroup
    (q : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    AddCommGroup (Sheaf.H
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (CompactBallAtLift b z hz U hb × RealTorus₄)) Coeff) (q + 1)) :=
  Sheaf.instAddCommGroupH _ _

/-- Positive-degree Kronecker evaluation transported through arbitrary homology coordinates. -/
def coordinateEvaluationPositive
    (q : ℕ) (X L : Type) [TopologicalSpace X]
    [AddCommGroup L] [Module ℤ L]
    (e : (chains X).homology (q + 1) ≃ₗ[ℤ] L) :
    (complex X Coeff).homology (q + 1) ⟶ AddCommGrpCat.of (Module.Dual ℤ L) :=
  cohomologyEvaluation Coeff (chains X) q ≫
    AddCommGrpCat.ofHom
      ((W4W1.CoreAH1LocalSystem.PointwiseComparison.uliftDownHomEquiv
          ((chains X).homology (q + 1))).trans
        ((addHomIntLinearEquiv ((chains X).homology (q + 1)) ℤ).trans
          e.dualMap.symm.toAddEquiv)).toAddMonoidHom

/-- Pullback preserves positive-degree coordinates when the homology markings commute. -/
theorem coordinateEvaluationPositive_pullback
    (q : ℕ) {X Y L : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup L] [Module ℤ L]
    (g : C(X, Y))
    (eX : (chains X).homology (q + 1) ≃ₗ[ℤ] L)
    (eY : (chains Y).homology (q + 1) ≃ₗ[ℤ] L)
    (hcoord : ∀ c : L,
      (HomologicalComplex.homologyMap
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)) (q + 1)).hom (eX.symm c) =
        eY.symm c) :
    HomologicalComplex.homologyMap (pullback Coeff g) (q + 1) ≫
        coordinateEvaluationPositive q X L eX =
      coordinateEvaluationPositive q Y L eY := by
  let f : chains X ⟶ chains Y :=
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)
  have hnat := cohomologyEvaluation_natural Coeff f q
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  apply LinearMap.ext
  intro c
  have happ := ConcreteCategory.congr_hom hnat a
  have happc := congrArg (fun phi ↦ phi (eX.symm c)) happ
  change cohomologyEvaluation Coeff (chains X) q
      (HomologicalComplex.homologyMap (pullback Coeff g) (q + 1) a) (eX.symm c) =
    cohomologyEvaluation Coeff (chains Y) q a
      ((HomologicalComplex.homologyMap f (q + 1)).hom (eX.symm c)) at happc
  have hraw := happc.trans
    (congrArg (cohomologyEvaluation Coeff (chains Y) q a) (hcoord c))
  change AddEquiv.ulift _ = AddEquiv.ulift _
  exact congrArg AddEquiv.ulift hraw

/-- Fixed positive-degree Kronecker coordinates on the real torus. -/
def torusNativeToDual (q : ℕ) :
    (complex RealTorus₄ Coeff).homology (q + 1) ⟶
      AddCommGrpCat.of (Module.Dual ℤ (FibreHomology (q + 1))) :=
  coordinateEvaluationPositive q RealTorus₄ (FibreHomology (q + 1))
    (LinearEquiv.refl ℤ (FibreHomology (q + 1)))

theorem fibreNativeToDual_eq_coordinateEvaluation
    (q : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    fibreNativeToDual q b z hz =
      coordinateEvaluationPositive q (Fibre b) (FibreHomology (q + 1))
        (homologyCoordinates q b z hz) := by
  rfl

/-- The coherent marking with its domain normalized to the literal `Fibre` abbreviation used
by the higher-direct-image comparison. -/
def coherentMarkingContinuousMap
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) : C(Fibre b, RealTorus₄) where
  toFun := coherentZeroFibreHomeomorph b z hz
  continuous_toFun := (coherentZeroFibreHomeomorph b z hz).continuous

/-- The singular-homology map of a coherent marking commutes with its displayed coordinates. -/
theorem coherentMarking_homologyCoordinates
    (q : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (c : FibreHomology (q + 1)) :
    (HomologicalComplex.homologyMap
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (coherentMarkingContinuousMap b z hz))) (q + 1)).hom
        ((homologyCoordinates q b z hz).symm c) = c := by
  change (PeriodTorusHigherHomology.homeomorphHomologyEquiv
      (coherentZeroFibreHomeomorph b z hz) (q + 1))
      ((homologyCoordinates q b z hz).symm c) = c
  exact (homologyCoordinates q b z hz).apply_symm_apply c

/-- Native singular pullback through a coherent marking preserves the fixed coordinate. -/
theorem nativePullback_coherentMarking_comp_fibreEvaluation
    (q : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    HomologicalComplex.homologyMap
        (pullback Coeff (coherentMarkingContinuousMap b z hz)) (q + 1) ≫
      fibreNativeToDual q b z hz = torusNativeToDual q := by
  rw [fibreNativeToDual_eq_coordinateEvaluation]
  apply coordinateEvaluationPositive_pullback
  intro c
  exact coherentMarking_homologyCoordinates q b z hz c

/-- Canonical constant-sheaf Ext to native singular comparison on the fixed torus. -/
def torusExtComparison (q : ℕ) :
    AddCommGrpCat.of
        (Sheaf.H (TopCat.ConstantSheaf.sheaf (TopCat.of RealTorus₄) Coeff) (q + 1)) ≅
      (complex RealTorus₄ Coeff).homology (q + 1) := by
  let hLC : LocallyContractibleSpace RealTorus₄ :=
    StronglyLocallyContractibleSpace.locallyContractible
  exact TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
    (TopCat.of RealTorus₄) Coeff hLC q

def coherentMarkingMap
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    TopCat.of (Fibre b) ⟶ TopCat.of RealTorus₄ :=
  TopCat.ofHom (coherentMarkingContinuousMap b z hz)

theorem coherentMarkingMap_isClosedMap
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    IsClosedMap (coherentMarkingMap b z hz) := by
  let _ : CompactSpace (Fibre b) := fibreAtCompact b
  exact (coherentMarkingMap b z hz).hom.continuous.isClosedMap

theorem coherentMarkingMap_finite_fibres
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (y : RealTorus₄) :
    ((coherentMarkingMap b z hz) ⁻¹' ({y} : Set RealTorus₄)).Finite :=
  Set.Finite.preimage (coherentZeroFibreHomeomorph b z hz).injective.injOn
    (Set.finite_singleton y)

/-- Ext pullback through the marking followed by pointwise evaluation is the fixed torus
coordinate. -/
theorem extPullback_coherentMarking_comp_fibreEvaluation
    (q : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    TopCat.ConstantSheafCohomology.pullback
        (coherentMarkingMap b z hz)
        (coherentMarkingMap_isClosedMap b z hz)
        (coherentMarkingMap_finite_fibres b z hz) Coeff (q + 1) ≫
      (fibreExtToNative q b).hom ≫ fibreNativeToDual q b z hz =
        (torusExtComparison q).hom ≫ torusNativeToDual q := by
  let _ : StronglyLocallyContractibleSpace (Fibre b) :=
    fibreAtStronglyLocallyContractible b
  let hF : LocallyContractibleSpace (Fibre b) :=
    StronglyLocallyContractibleSpace.locallyContractible
  let hT : LocallyContractibleSpace RealTorus₄ :=
    StronglyLocallyContractibleSpace.locallyContractible
  have hnat := TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular_naturality
    (coherentMarkingMap b z hz)
    (coherentMarkingMap_isClosedMap b z hz)
    (coherentMarkingMap_finite_fibres b z hz) Coeff hF hT q
  have hnative := nativePullback_coherentMarking_comp_fibreEvaluation q b z hz
  change HomologicalComplex.homologyMap
      (pullback Coeff (coherentMarkingMap b z hz).hom) (q + 1) ≫
        fibreNativeToDual q b z hz = torusNativeToDual q at hnative
  change
    TopCat.ConstantSheafCohomology.pullback
        (coherentMarkingMap b z hz)
        (coherentMarkingMap_isClosedMap b z hz)
        (coherentMarkingMap_finite_fibres b z hz) Coeff (q + 1) ≫
      (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
        (TopCat.of (Fibre b)) Coeff hF q).hom ≫ fibreNativeToDual q b z hz =
      (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
        (TopCat.of RealTorus₄) Coeff hT q).hom ≫ torusNativeToDual q
  rw [← Category.assoc, hnat, Category.assoc, hnative]

theorem fibreToCompactProductMapAtLift_eq_marking_comp_basedFibre
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (x : CompactBallAtLift b z hz U hb) :
    fibreToCompactProductMapAtLift b z hz U hb x =
      coherentMarkingMap
          (compactBallToRegularAtLift b z hz U hb x)
          (compactBallLocalLift b z hz U hb x)
          (localLiftAtRegularPoint_baseQuotient z
            (compactBallToRegularAtLift b z hz U hb x)
            (compactBallToRegularAtLift_mem_patch b z hz U hb x)) ≫
        TopCat.ConstantProductH1.basedFibreInclusion
          (CompactBallAtLift b z hz U hb) RealTorus₄ x := by
  apply ConcreteCategory.hom_ext
  intro y
  rfl

/-- Coherent coordinate of a compact-product Ext class on the fibre over `x`. -/
def coherentFibreExtEvaluation
    (q : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (x : CompactBallAtLift b z hz U hb) :
    AddCommGrpCat.of
        (Sheaf.H (TopCat.ConstantSheaf.sheaf
          (TopCat.of (CompactBallAtLift b z hz U hb × RealTorus₄)) Coeff) (q + 1)) ⟶
      AddCommGrpCat.of (Module.Dual ℤ (FibreHomology (q + 1))) :=
  TopCat.ConstantSheafCohomology.pullback
      (fibreToCompactProductMapAtLift b z hz U hb x)
      (fibreToCompactProductMapAtLift_isClosedMap b z hz U hb x)
      (fibreToCompactProductMapAtLift_finite_fibres b z hz U hb x) Coeff (q + 1) ≫
    (fibreExtToNative q (compactBallToRegularAtLift b z hz U hb x)).hom ≫
      fibreNativeToDual q
        (compactBallToRegularAtLift b z hz U hb x)
        (compactBallLocalLift b z hz U hb x)
        (localLiftAtRegularPoint_baseQuotient z
          (compactBallToRegularAtLift b z hz U hb x)
          (compactBallToRegularAtLift_mem_patch b z hz U hb x))

set_option maxHeartbeats 1000000 in
/-- Evaluation factors through the based torus fibre and the one fixed torus coordinate. -/
theorem coherentFibreExtEvaluation_eq_basedFibre
    (q : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (x : CompactBallAtLift b z hz U hb) :
    coherentFibreExtEvaluation q b z hz U hb x =
      TopCat.ConstantSheafCohomology.pullback
          (TopCat.ConstantProductH1.basedFibreInclusion
            (CompactBallAtLift b z hz U hb) RealTorus₄ x)
          (TopCat.ConstantProductH1.basedFibreInclusion_isClosedMap
            (CompactBallAtLift b z hz U hb) RealTorus₄ x)
          (TopCat.ConstantProductH1.basedFibreInclusion_finite_fibres
            (CompactBallAtLift b z hz U hb) RealTorus₄ x) Coeff (q + 1) ≫
        (torusExtComparison q).hom ≫ torusNativeToDual q := by
  let bx := compactBallToRegularAtLift b z hz U hb x
  let zx := compactBallLocalLift b z hz U hb x
  let hzx := localLiftAtRegularPoint_baseQuotient z bx
    (compactBallToRegularAtLift_mem_patch b z hz U hb x)
  let f := coherentMarkingMap bx zx hzx
  let g := TopCat.ConstantProductH1.basedFibreInclusion
    (CompactBallAtLift b z hz U hb) RealTorus₄ x
  have hmap := fibreToCompactProductMapAtLift_eq_marking_comp_basedFibre
    b z hz U hb x
  have hcomp := TopCat.ConstantSheafCohomology.pullback_comp
    f g
    (coherentMarkingMap_isClosedMap bx zx hzx)
    (coherentMarkingMap_finite_fibres bx zx hzx)
    (TopCat.ConstantProductH1.basedFibreInclusion_isClosedMap
      (CompactBallAtLift b z hz U hb) RealTorus₄ x)
    (TopCat.ConstantProductH1.basedFibreInclusion_finite_fibres
      (CompactBallAtLift b z hz U hb) RealTorus₄ x)
    (by rw [← hmap]; exact fibreToCompactProductMapAtLift_isClosedMap b z hz U hb x)
    (by rw [← hmap]; exact fibreToCompactProductMapAtLift_finite_fibres b z hz U hb x)
    Coeff (q + 1)
  have hpull :
      TopCat.ConstantSheafCohomology.pullback
          (fibreToCompactProductMapAtLift b z hz U hb x)
          (fibreToCompactProductMapAtLift_isClosedMap b z hz U hb x)
          (fibreToCompactProductMapAtLift_finite_fibres b z hz U hb x) Coeff (q + 1) =
        TopCat.ConstantSheafCohomology.pullback g
            (TopCat.ConstantProductH1.basedFibreInclusion_isClosedMap
              (CompactBallAtLift b z hz U hb) RealTorus₄ x)
            (TopCat.ConstantProductH1.basedFibreInclusion_finite_fibres
              (CompactBallAtLift b z hz U hb) RealTorus₄ x) Coeff (q + 1) ≫
          TopCat.ConstantSheafCohomology.pullback f
            (coherentMarkingMap_isClosedMap bx zx hzx)
            (coherentMarkingMap_finite_fibres bx zx hzx) Coeff (q + 1) := by
    cases hmap
    exact hcomp.symm
  unfold coherentFibreExtEvaluation
  rw [hpull]
  have hmark := extPullback_coherentMarking_comp_fibreEvaluation q bx zx hzx
  exact congrArg
    (fun k ↦ TopCat.ConstantSheafCohomology.pullback g
      (TopCat.ConstantProductH1.basedFibreInclusion_isClosedMap
        (CompactBallAtLift b z hz U hb) RealTorus₄ x)
      (TopCat.ConstantProductH1.basedFibreInclusion_finite_fibres
        (CompactBallAtLift b z hz U hb) RealTorus₄ x) Coeff (q + 1) ≫ k) hmark

/-- Coherent evaluation of one product class is independent of the chosen point. -/
theorem coherentFibreExtEvaluation_eq
    (q : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (x y : CompactBallAtLift b z hz U hb) :
    coherentFibreExtEvaluation q b z hz U hb x =
      coherentFibreExtEvaluation q b z hz U hb y := by
  let hProd : LocallyContractibleSpace
      (CompactBallAtLift b z hz U hb × RealTorus₄) :=
    StronglyLocallyContractibleSpace.locallyContractible
  let hTorus : LocallyContractibleSpace RealTorus₄ :=
    StronglyLocallyContractibleSpace.locallyContractible
  have hind := TopCat.ConstantProductPositive.nativePullback_basedFibreInclusion_eq
    (CompactBallAtLift b z hz U hb) RealTorus₄ Coeff x y hProd hTorus q
  rw [coherentFibreExtEvaluation_eq_basedFibre q b z hz U hb x,
    coherentFibreExtEvaluation_eq_basedFibre q b z hz U hb y, hind]

end W4W1.CenterRegularHigherProductConstancy
