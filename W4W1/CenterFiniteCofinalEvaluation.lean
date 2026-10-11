/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Analysis.Normed.LocallyContractible
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantEvaluationBijective
import Lib.Geometry.Manifold.ChartedSpace.LocallyContractible
import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
import Mathlib.Topology.Metrizable.Urysohn
import W4W1.CenterFamily
import W4W1.CenterFiniteFibreComparison

/-!
# Cofinal finite-center evaluation

The explicit radius deformation identifies the literal finite fibre with the preimage of every
sufficiently small coordinate disc, and its forward map is exactly the induced fibre inclusion
used by Leray evaluation. This CHARGED production owner packages that geometry in the precise
open-subspace type, proves that native constant-sheaf pullback is an isomorphism on those
coordinate inclusions, and discharges the finite-center cofinal evaluation and comparison.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory TopologicalSpace
open scoped ContinuousMap

namespace W4W1.CenterFiniteCofinalEvaluation

open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization
open SpecialPeriods.Threefold.EllipticGeometry
open W4W1.CenterFamily
open W4W1.CenterFiniteFibreComparison
open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterHigherNearbyComparison
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterHigherCohomologySpecialization

/-- Carrier normalization between the actual inverse-image open used by evaluation and the
coordinate-preimage subtype used by the radius deformation. -/
def coordinateOpenPreimageHomeomorph (ell : ℤ) (j : Elliptic.Kind) (r : ℝ) :
    ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
      (finiteCoordinateDisc j r)) ≃ₜ finiteCoordinatePreimage ell j r :=
  Homeomorph.refl _

/-- The exact source and target of finite-center evaluation are homotopy equivalent. -/
def coordinateEvaluationHomotopyEquiv (ell : ℤ) (j : Elliptic.Kind) {r : ℝ}
    (hr : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    ContinuousMap.HomotopyEquiv
      (Fibre (CenterPageEntrance.centerProjection ell) (finitePoint j))
      ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
        (finiteCoordinateDisc j r)) :=
  (specialFibreHomeomorph ell j).toHomotopyEquiv.trans
    ((finiteFibreCoordinatePreimageHomotopyEquiv ell j hr hradius).trans
      (coordinateOpenPreimageHomeomorph ell j r).symm.toHomotopyEquiv)

/-- The forward map of the coordinate evaluation equivalence is literally the induced map from
the finite fibre into the inverse-image open. -/
theorem coordinateEvaluationHomotopyEquiv_toFun
    (ell : ℤ) (j : Elliptic.Kind) {r : ℝ} (hr : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    (coordinateEvaluationHomotopyEquiv ell j hr hradius).toFun =
      (induced
        (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
        ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
          (finiteCoordinateDisc j r))
        (fibre_mem_preimage
          (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
          (CenterPageEntrance.centerProjection ell) (finitePoint j)
          (map_fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
          (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr))).hom := by
  ext x
  change ((finiteFibreCoordinatePreimageHomotopyEquiv ell j hr hradius).toFun
    ((specialFibreHomeomorph ell j) x)).1 = x.1
  rw [finiteFibreCoordinatePreimageHomotopyEquiv_toFun]
  rfl

/-- Exact remaining local obligation after the coordinate-radius topology: native Ext pullback
along every sufficiently small induced fibre inclusion is an isomorphism. -/
def RequiredCoordinatePullbackIso
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r)
    (_hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    IsIso (TopCat.ConstantSheafCohomology.pullback
      (induced
        (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
        ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
          (finiteCoordinateDisc j r))
        (fibre_mem_preimage
          (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
          (CenterPageEntrance.centerProjection ell) (finitePoint j)
          (map_fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
          (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr)))
      (induced_isClosedMap
        (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
        ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
          (finiteCoordinateDisc j r))
        (fibre_mem_preimage
          (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
          (CenterPageEntrance.centerProjection ell) (finitePoint j)
          (map_fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
          (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr))
        (fibreInclusion_isClosedMap
          (CenterPageEntrance.centerProjection ell) (finitePoint j)))
      (induced_finite_fibres
        (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
        ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
          (finiteCoordinateDisc j r))
        (fibre_mem_preimage
          (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
          (CenterPageEntrance.centerProjection ell) (finitePoint j)
          (map_fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
          (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr))
        (fibreInclusion_finite_fibres
          (CenterPageEntrance.centerProjection ell) (finitePoint j))) A (m + 1))

/-- Every sufficiently small coordinate inclusion induces an isomorphism on positive-degree
native constant-sheaf cohomology.  The proof is the canonical all-degree Ext-to-singular
naturality square, together with the literal radius homotopy equivalence. -/
theorem requiredCoordinatePullbackIso
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) :
    RequiredCoordinatePullbackIso ell m j := by
  intro r hr hradius
  let V := finiteCoordinateDisc j r
  let i := fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j)
  let W := (Opens.map (CenterPageEntrance.centerProjection ell)).obj V
  let hW := fibre_mem_preimage i (CenterPageEntrance.centerProjection ell) (finitePoint j)
    (map_fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
    V (finitePoint_mem_finiteCoordinateDisc j hr)
  let hi := fibreInclusion_isClosedMap
    (CenterPageEntrance.centerProjection ell) (finitePoint j)
  let hfinite := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection ell) (finitePoint j)
  let f := induced i W hW
  let hf := induced_isClosedMap i W hW hi
  let hff := induced_finite_fibres i W hW hfinite
  let p := (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  letI : MulAction (Elliptic.CyclicGroup j) p.val.Torus :=
    Elliptic.affineAction j p j.twist (Elliptic.mainTwist_admissible j).1
  letI : ContinuousConstSMul (Elliptic.CyclicGroup j) p.val.Torus :=
    Elliptic.affineAction_continuous j p j.twist (Elliptic.mainTwist_admissible j).1
  letI : IsCancelSMul (Elliptic.CyclicGroup j) p.val.Torus :=
    Elliptic.affineAction_free j p j.twist (Elliptic.mainTwist_admissible j)
  letI : T2Space (SpecialPeriods.EllipticFilling.SpecialCentralSurface j) :=
    Elliptic.FiniteQuotient.spaceT2Space (Elliptic.CyclicGroup j) p.val.Torus
  letI : SecondCountableTopology
      (SpecialPeriods.EllipticFilling.SpecialCentralSurface j) :=
    Elliptic.FiniteQuotient.spaceSecondCountableTopology
      (Elliptic.CyclicGroup j) p.val.Torus
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : ChartedSpace ComplexPlane₂
      (SpecialPeriods.EllipticFilling.SpecialCentralSurface j) :=
    Elliptic.FiniteQuotient.chartedSpace
      (E := ComplexPlane₂) (Elliptic.CyclicGroup j) p.val.Torus
  letI : StronglyLocallyContractibleSpace
      (SpecialPeriods.EllipticFilling.SpecialCentralSurface j) :=
    chartedSpaceStronglyLocallyContractible ComplexPlane₂ _
  letI : StronglyLocallyContractibleSpace
      (Fibre (CenterPageEntrance.centerProjection ell) (finitePoint j)) :=
    (centralSurfaceFiniteFibreHomeomorph ell j).symm.isOpenEmbedding
      |>.stronglyLocallyContractibleSpace
  letI : MetrizableSpace (CenterSpace ell) :=
    metrizableSpace_of_t3_secondCountable _
  letI : ChartedSpace (ℂ × ComplexPlane₂) (CenterSpace ell) := chartedSpace ell
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (CenterSpace ell) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  letI : StronglyLocallyContractibleSpace W :=
    W.isOpen.stronglyLocallyContractibleSpace
  let hSourceLC : LocallyContractibleSpace
      (Fibre (CenterPageEntrance.centerProjection ell) (finitePoint j)) :=
    StronglyLocallyContractibleSpace.locallyContractible
  let hTargetLC : LocallyContractibleSpace W :=
    StronglyLocallyContractibleSpace.locallyContractible
  let e := coordinateEvaluationHomotopyEquiv ell j hr hradius
  have he : e.toFun = f.hom := by
    exact coordinateEvaluationHomotopyEquiv_toFun ell j hr hradius
  have hsing : IsIso (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback A f.hom) (m + 1)) := by
    rw [← he, ← AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
    infer_instance
  letI : IsIso (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback A f.hom) (m + 1)) := hsing
  have hcomm :=
    TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular_naturality
      f hf hff A hSourceLC hTargetLC m
  let q := TopCat.ConstantSheafCohomology.pullback f hf hff A (m + 1)
  let cSource := TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
    (TopCat.of (Fibre (CenterPageEntrance.centerProjection ell) (finitePoint j)))
    A hSourceLC m
  have hqc : IsIso (q ≫ cSource.hom) := by
    rw [hcomm]
    infer_instance
  exact (isIso_comp_right_iff q cSource.hom).mp hqc

/-- Coordinate pullback isomorphisms discharge the cofinal evaluation-bijectivity obligation. -/
theorem requiredCofinalFibreEvaluation_of_coordinatePullbackIso
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind)
    (hpull : RequiredCoordinatePullbackIso ell m j) :
    RequiredCofinalFibreEvaluation ell m j := by
  intro U hjU
  obtain ⟨r, hr, hradius, hrU⟩ := exists_finiteCoordinateDisc_subset j U hjU
  let V := finiteCoordinateDisc j r
  let i := fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j)
  let W := (Opens.map (CenterPageEntrance.centerProjection ell)).obj V
  let hW := fibre_mem_preimage i (CenterPageEntrance.centerProjection ell) (finitePoint j)
    (map_fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
    V (finitePoint_mem_finiteCoordinateDisc j hr)
  let hi := fibreInclusion_isClosedMap
    (CenterPageEntrance.centerProjection ell) (finitePoint j)
  let hfinite := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection ell) (finitePoint j)
  refine ⟨V, hrU, finitePoint_mem_finiteCoordinateDisc j hr, ?_⟩
  letI : ChartedSpace (ℂ × ComplexPlane₂) (CenterSpace ell) := chartedSpace ell
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (CenterSpace ell) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  letI : StronglyLocallyContractibleSpace W :=
    W.isOpen.stronglyLocallyContractibleSpace
  letI : IsIso (TopCat.ConstantSheafCohomology.pullback
      (induced i W hW) (induced_isClosedMap i W hW hi)
      (induced_finite_fibres i W hW hfinite) A (m + 1)) := by
    exact hpull r hr hradius.le
  exact canonicalConstantEvaluation_bijective_of_pullback_isIso
    i W hW hi hfinite A (m + 1)

/-- The cofinal neighborhood-evaluation condition holds for every charge, positive degree, and
finite center point. -/
theorem requiredCofinalFibreEvaluation
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) :
    RequiredCofinalFibreEvaluation ell m j :=
  requiredCofinalFibreEvaluation_of_coordinatePullbackIso ell m j
    (requiredCoordinatePullbackIso ell m j)

/-- Canonical finite-center higher-direct-image stalk evaluation to literal fibre Ext is an
isomorphism in every positive degree. -/
theorem specialStalkToFibreExt_isIso
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) :
    IsIso (specialStalkToFibreExt ell j m) :=
  specialStalkToFibreExt_isIso_of_cofinalEvaluation ell m j
    (requiredCofinalFibreEvaluation ell m j)

/-- Complete finite-point comparison: the actual higher-direct-image stalk is identified with
native singular cohomology of the fixed filling model in every positive degree. -/
def requiredSpecialFibreComparison
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) :
    RequiredSpecialFibreComparison ell m j :=
  requiredSpecialComparisonOfCofinalEvaluation ell m j
    (requiredCofinalFibreEvaluation ell m j)

end W4W1.CenterFiniteCofinalEvaluation
