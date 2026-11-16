/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Sheaves.ConstantProductH1Comparison
import W4W1.CoreAH1LocalSystem.CompactProduct
import W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison
import Lib.Topology.Sheaves.ConstantProductH1FibreIndependence
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.HomeomorphCoordinates

/-!
# H¹ constancy in coherent compact-product coordinates

This charged adapter combines the displayed-lift product chart with naturality of the canonical
constant-sheaf/singular-cochain comparison and Kronecker evaluation.  It proves that restriction
of one compact-product `H¹` class has the same coherent dual-lattice coordinate on every fibre.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory ContinuousMap

open AlgebraicTopology.SingularCochains

namespace W4W1.CoreAH1LocalSystem.ProductH1Constancy

open W4W1.CenterRegularLocalProductZero
open W4W1.CenterZeroCompactProductH1
open W4W1.CoreAH1LocalSystem.ZeroFibreMarking
open W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison
open W4W1.CoreAH1LocalSystem.CompactProduct
open W4W1.CoreAH1LocalSystem.LocalProductChart
open AlgebraicTopology.SingularCochains.DualEvaluation.HomeomorphCoordinates

abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

local instance torusExtH1AddCommGroup :
    AddCommGroup
      (Sheaf.H (TopCat.ConstantSheaf.sheaf (TopCat.of RealTorus₄) A) 1) :=
  Sheaf.instAddCommGroupH _ 1

local instance fibreExtH1AddCommGroup (b : Regular) :
    AddCommGroup
      (Sheaf.H (TopCat.ConstantSheaf.sheaf (TopCat.of (zeroFibre b)) A) 1) :=
  Sheaf.instAddCommGroupH _ 1

local instance compactProductExtH1AddCommGroup
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    AddCommGroup (Sheaf.H
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of (CompactBallAtLift b z hz U hb × RealTorus₄)) A) 1) :=
  Sheaf.instAddCommGroupH _ 1

/-- The fixed `ULift ℤ` Kronecker coordinate on the marked real torus. -/
abbrev torusNativeH1ToDualLattice :
    (complex RealTorus₄ A).homology 1 ⟶ AddCommGrpCat.of (Module.Dual ℤ PeriodLattice) :=
  coordinateEvaluation RealTorus₄ PeriodLattice PeriodFamily.FlatTorus.singularH1Equiv

theorem fibreNativeH1ToDualLattice_eq_coordinateEvaluation
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    fibreNativeH1ToDualLattice b z hz =
      coordinateEvaluation (zeroFibre b) PeriodLattice (h1Coordinates b z hz) := by
  rfl

/-- The singular-homology map of a coherent fibre marking commutes with its displayed lattice
coordinates. -/
theorem coherentMarking_h1Coordinates
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (c : PeriodLattice) :
    (HomologicalComplex.homologyMap
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (coherentZeroFibreHomeomorph b z hz))) 1).hom
        ((h1Coordinates b z hz).symm c) =
      PeriodFamily.FlatTorus.singularH1Equiv.symm c := by
  change (PeriodTorusHigherHomology.homeomorphHomologyEquiv
      (coherentZeroFibreHomeomorph b z hz) 1)
      ((h1Coordinates b z hz).symm c) =
    PeriodFamily.FlatTorus.singularH1Equiv.symm c
  apply PeriodFamily.FlatTorus.singularH1Equiv.injective
  change h1Coordinates b z hz ((h1Coordinates b z hz).symm c) =
    PeriodFamily.FlatTorus.singularH1Equiv
      (PeriodFamily.FlatTorus.singularH1Equiv.symm c)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Native singular `H¹` pullback through the coherent marking preserves the fixed torus
Kronecker coordinate. -/
theorem nativePullback_coherentMarking_comp_fibreEvaluation
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    HomologicalComplex.homologyMap
        (pullback A (coherentZeroFibreHomeomorph b z hz)) 1 ≫
      fibreNativeH1ToDualLattice b z hz =
        torusNativeH1ToDualLattice := by
  rw [fibreNativeH1ToDualLattice_eq_coordinateEvaluation]
  apply coordinateEvaluation_pullback
  intro c
  exact coherentMarking_h1Coordinates b z hz c

/-- Canonical constant-sheaf `H¹` to native singular `H¹` comparison on the fixed torus. -/
def torusExtH1Comparison :
    AddCommGrpCat.of
        (Sheaf.H (TopCat.ConstantSheaf.sheaf (TopCat.of RealTorus₄) A) 1) ≅
      (complex RealTorus₄ A).homology 1 := by
  let hLC : LocallyContractibleSpace RealTorus₄ := by
    exact StronglyLocallyContractibleSpace.locallyContractible
  let _ : IsIso (HomologicalComplex.homologyMap
      (TopCat.SingularCochainSheaf.globalCochainComparison
        (TopCat.of RealTorus₄) A) 1) :=
    TopCat.SingularCochainSheaf.globalCochainComparison_homology_isIso_succ
      (TopCat.of RealTorus₄) A
      (TopCat.SingularCochainSheaf.hasSmallChainEquivalences_barycentric
        (TopCat.of RealTorus₄)) 0
  exact TopCat.SingularCochainSheaf.h1Comparison (TopCat.of RealTorus₄) A hLC

/-- The coherent geometric fibre marking as a morphism of topological spaces. -/
def coherentMarkingMap
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    TopCat.of (zeroFibre b) ⟶ TopCat.of RealTorus₄ :=
  TopCat.ofHom (coherentZeroFibreHomeomorph b z hz)

theorem coherentMarkingMap_isClosedMap
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    IsClosedMap (coherentMarkingMap b z hz) :=
  (coherentZeroFibreHomeomorph b z hz).isClosedMap

theorem coherentMarkingMap_finite_fibres
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (y : RealTorus₄) :
    ((coherentMarkingMap b z hz) ⁻¹' ({y} : Set RealTorus₄)).Finite :=
  Set.Finite.preimage (coherentZeroFibreHomeomorph b z hz).injective.injOn
    (Set.finite_singleton y)

/-- Constant-sheaf pullback through the coherent marking, followed by the pointwise native
Kronecker coordinate, is the fixed torus coordinate. -/
theorem extPullback_coherentMarking_comp_fibreEvaluation
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    TopCat.ConstantSheafCohomology.pullback
        (coherentMarkingMap b z hz)
        (coherentMarkingMap_isClosedMap b z hz)
        (coherentMarkingMap_finite_fibres b z hz) A 1 ≫
    (W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison b).hom ≫
        fibreNativeH1ToDualLattice b z hz =
      torusExtH1Comparison.hom ≫ torusNativeH1ToDualLattice := by
  letI : CompactSpace (zeroFibre b) :=
    (coherentZeroFibreHomeomorph b z hz).symm.compactSpace
  letI : T2Space (zeroFibre b) :=
    (coherentZeroFibreHomeomorph b z hz).symm.t2Space
  letI : StronglyLocallyContractibleSpace (zeroFibre b) :=
    (coherentZeroFibreHomeomorph b z hz).isOpenEmbedding
      |>.stronglyLocallyContractibleSpace
  let hF : LocallyContractibleSpace (zeroFibre b) := by
    exact StronglyLocallyContractibleSpace.locallyContractible
  let hT : LocallyContractibleSpace RealTorus₄ := by
    exact StronglyLocallyContractibleSpace.locallyContractible
  let _ : IsIso (HomologicalComplex.homologyMap
      (TopCat.SingularCochainSheaf.globalCochainComparison
        (TopCat.of (zeroFibre b)) A) 1) :=
    TopCat.SingularCochainSheaf.globalCochainComparison_homology_isIso_succ
      (TopCat.of (zeroFibre b)) A
      (TopCat.SingularCochainSheaf.hasSmallChainEquivalences_barycentric
        (TopCat.of (zeroFibre b))) 0
  let _ : IsIso (HomologicalComplex.homologyMap
      (TopCat.SingularCochainSheaf.globalCochainComparison
        (TopCat.of RealTorus₄) A) 1) :=
    TopCat.SingularCochainSheaf.globalCochainComparison_homology_isIso_succ
      (TopCat.of RealTorus₄) A
      (TopCat.SingularCochainSheaf.hasSmallChainEquivalences_barycentric
        (TopCat.of RealTorus₄)) 0
  have hnat := TopCat.SingularCochainSheaf.h1Comparison_naturality
    (coherentMarkingMap b z hz)
    (coherentMarkingMap_isClosedMap b z hz)
    (coherentMarkingMap_finite_fibres b z hz) A hF hT
  have hnative := nativePullback_coherentMarking_comp_fibreEvaluation b z hz
  change HomologicalComplex.homologyMap
      (pullback A (coherentMarkingMap b z hz).hom) 1 ≫
        fibreNativeH1ToDualLattice b z hz =
      torusNativeH1ToDualLattice at hnative
  change
    TopCat.ConstantSheafCohomology.pullback
        (coherentMarkingMap b z hz)
        (coherentMarkingMap_isClosedMap b z hz)
        (coherentMarkingMap_finite_fibres b z hz) A 1 ≫
      (TopCat.SingularCochainSheaf.h1Comparison
        (TopCat.of (zeroFibre b)) A hF).hom ≫
        fibreNativeH1ToDualLattice b z hz =
      (TopCat.SingularCochainSheaf.h1Comparison
        (TopCat.of RealTorus₄) A hT).hom ≫ torusNativeH1ToDualLattice
  rw [← Category.assoc, hnat, Category.assoc, hnative]

theorem fibreToCompactProductMapAtLift_eq_marking_comp_basedFibre
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    fibreToCompactProductMapAtLift b z hz U hb q =
      coherentMarkingMap
          (compactBallToRegularAtLift b z hz U hb q)
          (compactBallLocalLift b z hz U hb q)
          (localLiftAtRegularPoint_baseQuotient z
            (compactBallToRegularAtLift b z hz U hb q)
            (compactBallToRegularAtLift_mem_patch b z hz U hb q)) ≫
        TopCat.ConstantProductH1.basedFibreInclusion
          (CompactBallAtLift b z hz U hb) RealTorus₄ q := by
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- Coherent dual-lattice evaluation of a compact-product class on the fibre over `q`. -/
def coherentFibreExtEvaluation
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    AddCommGrpCat.of
        (Sheaf.H (TopCat.ConstantSheaf.sheaf
          (TopCat.of (CompactBallAtLift b z hz U hb × RealTorus₄)) A) 1) ⟶
      AddCommGrpCat.of (Module.Dual ℤ PeriodLattice) :=
  TopCat.ConstantSheafCohomology.pullback
      (fibreToCompactProductMapAtLift b z hz U hb q)
      (fibreToCompactProductMapAtLift_isClosedMap b z hz U hb q)
      (fibreToCompactProductMapAtLift_finite_fibres b z hz U hb q) A 1 ≫
    (W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison
      (compactBallToRegularAtLift b z hz U hb q)).hom ≫
      fibreNativeH1ToDualLattice
        (compactBallToRegularAtLift b z hz U hb q)
        (compactBallLocalLift b z hz U hb q)
        (localLiftAtRegularPoint_baseQuotient z
          (compactBallToRegularAtLift b z hz U hb q)
          (compactBallToRegularAtLift_mem_patch b z hz U hb q))

/-- Evaluation on the literal fibre factors as restriction to the canonically based torus fibre,
followed by the one fixed torus Ext/Kronecker coordinate. -/
theorem coherentFibreExtEvaluation_eq_basedFibre
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    coherentFibreExtEvaluation b z hz U hb q =
      TopCat.ConstantSheafCohomology.pullback
          (TopCat.ConstantProductH1.basedFibreInclusion
            (CompactBallAtLift b z hz U hb) RealTorus₄ q)
          (TopCat.ConstantProductH1.basedFibreInclusion_isClosedMap
            (CompactBallAtLift b z hz U hb) RealTorus₄ q)
          (TopCat.ConstantProductH1.basedFibreInclusion_finite_fibres
            (CompactBallAtLift b z hz U hb) RealTorus₄ q) A 1 ≫
        torusExtH1Comparison.hom ≫ torusNativeH1ToDualLattice := by
  let bq := compactBallToRegularAtLift b z hz U hb q
  let zq := compactBallLocalLift b z hz U hb q
  let hzq := localLiftAtRegularPoint_baseQuotient z bq
    (compactBallToRegularAtLift_mem_patch b z hz U hb q)
  let f := coherentMarkingMap bq zq hzq
  let g := TopCat.ConstantProductH1.basedFibreInclusion
    (CompactBallAtLift b z hz U hb) RealTorus₄ q
  have hmap := fibreToCompactProductMapAtLift_eq_marking_comp_basedFibre
    b z hz U hb q
  have hcomp := TopCat.ConstantSheafCohomology.pullback_comp
    f g
    (coherentMarkingMap_isClosedMap bq zq hzq)
    (coherentMarkingMap_finite_fibres bq zq hzq)
    (TopCat.ConstantProductH1.basedFibreInclusion_isClosedMap
      (CompactBallAtLift b z hz U hb) RealTorus₄ q)
    (TopCat.ConstantProductH1.basedFibreInclusion_finite_fibres
      (CompactBallAtLift b z hz U hb) RealTorus₄ q)
    (by rw [← hmap]; exact fibreToCompactProductMapAtLift_isClosedMap b z hz U hb q)
    (by rw [← hmap]; exact fibreToCompactProductMapAtLift_finite_fibres b z hz U hb q)
    A 1
  have hpull :
      TopCat.ConstantSheafCohomology.pullback
          (fibreToCompactProductMapAtLift b z hz U hb q)
          (fibreToCompactProductMapAtLift_isClosedMap b z hz U hb q)
          (fibreToCompactProductMapAtLift_finite_fibres b z hz U hb q) A 1 =
        TopCat.ConstantSheafCohomology.pullback g
            (TopCat.ConstantProductH1.basedFibreInclusion_isClosedMap
              (CompactBallAtLift b z hz U hb) RealTorus₄ q)
            (TopCat.ConstantProductH1.basedFibreInclusion_finite_fibres
              (CompactBallAtLift b z hz U hb) RealTorus₄ q) A 1 ≫
          TopCat.ConstantSheafCohomology.pullback f
            (coherentMarkingMap_isClosedMap bq zq hzq)
            (coherentMarkingMap_finite_fibres bq zq hzq) A 1 := by
    cases hmap
    exact hcomp.symm
  unfold coherentFibreExtEvaluation
  rw [hpull]
  have hmark := extPullback_coherentMarking_comp_fibreEvaluation bq zq hzq
  exact congrArg
    (fun k ↦ TopCat.ConstantSheafCohomology.pullback g
      (TopCat.ConstantProductH1.basedFibreInclusion_isClosedMap
        (CompactBallAtLift b z hz U hb) RealTorus₄ q)
      (TopCat.ConstantProductH1.basedFibreInclusion_finite_fibres
        (CompactBallAtLift b z hz U hb) RealTorus₄ q) A 1 ≫ k) hmark

/-- The coherent dual-lattice evaluation of one compact-product class is independent of the
chosen base point of the contractible compact ball. -/
theorem coherentFibreExtEvaluation_eq
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q r : CompactBallAtLift b z hz U hb) :
    coherentFibreExtEvaluation b z hz U hb q =
      coherentFibreExtEvaluation b z hz U hb r := by
  let hProd : LocallyContractibleSpace
      (CompactBallAtLift b z hz U hb × RealTorus₄) := by
    exact StronglyLocallyContractibleSpace.locallyContractible
  let hTorus : LocallyContractibleSpace RealTorus₄ := by
    exact StronglyLocallyContractibleSpace.locallyContractible
  have hind := TopCat.ConstantProductH1.nativePullback_basedFibreInclusion_eq
    (CompactBallAtLift b z hz U hb) RealTorus₄ A q r hProd hTorus
  rw [coherentFibreExtEvaluation_eq_basedFibre b z hz U hb q,
    coherentFibreExtEvaluation_eq_basedFibre b z hz U hb r, hind]

end W4W1.CoreAH1LocalSystem.ProductH1Constancy
