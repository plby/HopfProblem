/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Analysis.Normed.LocallyContractible
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CofinalCriterion
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantEvaluationBijective
import Lib.Geometry.Manifold.ChartedSpace.LocallyContractible
import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
import Mathlib.Topology.Metrizable.Urysohn
import W4W1.CenterCuspLocalContractible
import W4W1.CenterFamily
import W4W1.CenterPageEntrance

/-!
# Cofinal evaluation at the actual center cusp

The coordinate-radius deformation supplies a cofinal family of literal inverse-image opens at
the cusp.  This CHARGED owner combines it with the all-positive constant-sheaf/singular
naturality theorem to identify the actual higher-direct-image stalk with constant-sheaf
cohomology of the literal cusp fibre, and then with native singular cohomology of the cusp
filling.

This file does not compare the open-restriction stalk unit with cusp specialization, compute
whole-base sections or a Leray-page coordinate, or assert a spectral sequence, abutment,
filtration, differential, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory TopologicalSpace
open scoped ContinuousMap

namespace W4W1.CenterCuspCofinalEvaluation

open CategoryTheory.Sheaf.Leray
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization
open W4W1.CenterCuspLocalContractible
open W4W1.CenterCuspRadiusPreimage

abbrev Coeff : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

abbrev SpecialCuspFibre : Type :=
  Fibre (CenterPageEntrance.centerProjection 0) cuspPoint

abbrev CuspFilling : Type :=
  SpecialPeriods.Threefold.localPiece (Option.some Option.none)

/-- Carrier normalization between the literal point fibre used by Leray evaluation and the
zero-center cusp fibre used by the radius deformation. -/
def specialCuspFibreHomeomorph : SpecialCuspFibre ≃ₜ cuspFibre :=
  Homeomorph.refl _

/-- Carrier normalization between the inverse-image open used by evaluation and the coordinate
preimage used by the radius deformation. -/
def coordinateOpenPreimageHomeomorph (r : ℝ) :
    ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
      (cuspCoordinateDisc r)) ≃ₜ cuspCoordinatePreimage r :=
  Homeomorph.refl _

/-- A radius equivalence, transported to the exact source and target of cusp evaluation. -/
def coordinateEvaluationHomotopyEquiv {r : ℝ}
    (e : cuspFibre ≃ₕ cuspCoordinatePreimage r) :
    SpecialCuspFibre ≃ₕ
      ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
        (cuspCoordinateDisc r)) :=
  specialCuspFibreHomeomorph.toHomotopyEquiv.trans
    (e.trans (coordinateOpenPreimageHomeomorph r).symm.toHomotopyEquiv)

/-- The forward map of a transported radius equivalence is exactly the induced literal fibre
inclusion whenever the native radius equivalence has its established forward map. -/
theorem coordinateEvaluationHomotopyEquiv_toFun {r : ℝ} (hr : 0 < r)
    (e : cuspFibre ≃ₕ cuspCoordinatePreimage r)
    (he : e.toFun = cuspFibreIntoCoordinatePreimage hr) :
    (coordinateEvaluationHomotopyEquiv e).toFun =
      (induced
        (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
          (cuspCoordinateDisc r))
        (fibre_mem_preimage
          (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          (CenterPageEntrance.centerProjection 0) cuspPoint
          (map_fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          (cuspCoordinateDisc r) (cuspPoint_mem_cuspCoordinateDisc hr))).hom := by
  ext x
  change (e (specialCuspFibreHomeomorph x)).1 = x.1
  rw [he]
  rfl

/-- Pullback from a cofinal coordinate preimage to the literal cusp fibre is an isomorphism in
every positive degree. -/
theorem coordinatePullback_positive_isIso (q : ℕ) {r : ℝ} (hr : 0 < r)
    (e : cuspFibre ≃ₕ cuspCoordinatePreimage r)
    (he : e.toFun = cuspFibreIntoCoordinatePreimage hr) :
    IsIso (TopCat.ConstantSheafCohomology.pullback
      (induced
        (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
          (cuspCoordinateDisc r))
        (fibre_mem_preimage
          (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          (CenterPageEntrance.centerProjection 0) cuspPoint
          (map_fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          (cuspCoordinateDisc r) (cuspPoint_mem_cuspCoordinateDisc hr)))
      (induced_isClosedMap
        (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
          (cuspCoordinateDisc r))
        (fibre_mem_preimage
          (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          (CenterPageEntrance.centerProjection 0) cuspPoint
          (map_fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          (cuspCoordinateDisc r) (cuspPoint_mem_cuspCoordinateDisc hr))
        (fibreInclusion_isClosedMap
          (CenterPageEntrance.centerProjection 0) cuspPoint))
      (induced_finite_fibres
        (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
          (cuspCoordinateDisc r))
        (fibre_mem_preimage
          (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          (CenterPageEntrance.centerProjection 0) cuspPoint
          (map_fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
          (cuspCoordinateDisc r) (cuspPoint_mem_cuspCoordinateDisc hr))
        (fibreInclusion_finite_fibres
          (CenterPageEntrance.centerProjection 0) cuspPoint)) Coeff (q + 1)) := by
  let V := cuspCoordinateDisc r
  let i := fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint
  let W := (Opens.map (CenterPageEntrance.centerProjection 0)).obj V
  let hW := fibre_mem_preimage i (CenterPageEntrance.centerProjection 0) cuspPoint
    (map_fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
    V (cuspPoint_mem_cuspCoordinateDisc hr)
  let hi := fibreInclusion_isClosedMap
    (CenterPageEntrance.centerProjection 0) cuspPoint
  let hfinite := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection 0) cuspPoint
  let f := induced i W hW
  let hf := induced_isClosedMap i W hW hi
  let hff := induced_finite_fibres i W hW hfinite
  let hSourceLC : LocallyContractibleSpace SpecialCuspFibre := by
    change LocallyContractibleSpace cuspFibre
    exact cuspFibre_locallyContractibleSpace
  letI : MetrizableSpace (W4W1.CenterFamily.CenterSpace 0) :=
    metrizableSpace_of_t3_secondCountable _
  letI : ChartedSpace (ℂ × ComplexPlane₂) (W4W1.CenterFamily.CenterSpace 0) :=
    W4W1.CenterFamily.chartedSpace 0
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (W4W1.CenterFamily.CenterSpace 0) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  letI : StronglyLocallyContractibleSpace W :=
    W.isOpen.stronglyLocallyContractibleSpace
  let hTargetLC : LocallyContractibleSpace W :=
    StronglyLocallyContractibleSpace.locallyContractible
  let E := coordinateEvaluationHomotopyEquiv e
  have hE : E.toFun = f.hom := coordinateEvaluationHomotopyEquiv_toFun hr e he
  letI : IsIso (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback Coeff f.hom) (q + 1)) := by
    rw [← hE, ← AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
    infer_instance
  exact TopCat.SingularCochainSheaf.constantSheafCohomology_pullback_isIso_of_singular
    f hf hff Coeff hSourceLC hTargetLC q

/-- Every cusp neighborhood contains a coordinate neighborhood on which literal
neighborhood-to-fibre evaluation is bijective. -/
theorem cofinalEvaluation_bijective (q : ℕ) :
    ∀ (U : Opens (TopCat.of Base)) (_hcU : cuspPoint ∈ U),
      ∃ (V : Opens (TopCat.of Base)) (_hVU : V ≤ U) (hcV : cuspPoint ∈ V),
        Function.Bijective
          (cohomologyEvaluation
            (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
            (fibreInclusion_isClosedMap
              (CenterPageEntrance.centerProjection 0) cuspPoint)
            (fibreInclusion_finite_fibres
              (CenterPageEntrance.centerProjection 0) cuspPoint)
            (TopCat.ConstantSheaf.pushforwardHom Coeff
              (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint))
            ((Opens.map (CenterPageEntrance.centerProjection 0)).obj V)
            (fibre_mem_preimage
              (fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
              (CenterPageEntrance.centerProjection 0) cuspPoint
              (map_fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
              V hcV) (q + 1)) := by
  intro U hcU
  obtain ⟨r, hr, _hradius, hrU, e, he⟩ :=
    exists_cuspCoordinatePreimage_homotopyEquiv U hcU
  let V := cuspCoordinateDisc r
  let i := fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint
  let W := (Opens.map (CenterPageEntrance.centerProjection 0)).obj V
  let hW := fibre_mem_preimage i (CenterPageEntrance.centerProjection 0) cuspPoint
    (map_fibreInclusion (CenterPageEntrance.centerProjection 0) cuspPoint)
    V (cuspPoint_mem_cuspCoordinateDisc hr)
  let hi := fibreInclusion_isClosedMap
    (CenterPageEntrance.centerProjection 0) cuspPoint
  let hfinite := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection 0) cuspPoint
  refine ⟨V, hrU, cuspPoint_mem_cuspCoordinateDisc hr, ?_⟩
  letI : MetrizableSpace (W4W1.CenterFamily.CenterSpace 0) :=
    metrizableSpace_of_t3_secondCountable _
  letI : ChartedSpace (ℂ × ComplexPlane₂) (W4W1.CenterFamily.CenterSpace 0) :=
    W4W1.CenterFamily.chartedSpace 0
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (W4W1.CenterFamily.CenterSpace 0) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  letI : StronglyLocallyContractibleSpace W :=
    W.isOpen.stronglyLocallyContractibleSpace
  letI : IsIso (TopCat.ConstantSheafCohomology.pullback
      (induced i W hW) (induced_isClosedMap i W hW hi)
      (induced_finite_fibres i W hW hfinite) Coeff (q + 1)) :=
    coordinatePullback_positive_isIso q hr e he
  exact canonicalConstantEvaluation_bijective_of_pullback_isIso
    i W hW hi hfinite Coeff (q + 1)

/-- Ext-defined positive-degree cohomology of the literal cusp fibre. -/
abbrev CuspFibreExt (q : ℕ) : AddCommGrpCat.{0} :=
  @AddCommGrpCat.of
    (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of SpecialCuspFibre) Coeff) (q + 1))
    (CategoryTheory.Sheaf.instAddCommGroupH
      (TopCat.ConstantSheaf.sheaf (TopCat.of SpecialCuspFibre) Coeff) (q + 1))

/-- The canonical positive-degree map from the actual cusp higher-direct-image stalk to literal
cusp-fibre Ext cohomology. -/
def stalkToFibreExt (q : ℕ) :
    TopCat.Presheaf.stalk
        (higherDirectImageSheaf (CenterPageEntrance.centerProjection 0)
          (CenterPageEntrance.integralCoefficients 0) (q + 1)).obj cuspPoint ⟶
      CuspFibreExt q :=
  canonicalStalkToFibrePositive (CenterPageEntrance.centerProjection 0) cuspPoint Coeff
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q

/-- Actual positive-degree base change at the cusp. -/
theorem stalkToFibreExt_isIso (q : ℕ) : IsIso (stalkToFibreExt q) := by
  exact canonicalStalkToFibrePositive_isIso_of_cofinal_bijective
    (CenterPageEntrance.centerProjection 0) cuspPoint Coeff
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q
    (cofinalEvaluation_bijective q)

/-- Literal inclusion of the actual point fibre into the native cusp filling. -/
def specialCuspFibreIntoFilling : C(SpecialCuspFibre, CuspFilling) :=
  (ThreefoldHomologyFinitenessCusp.fullCentralInclusion
      ThreefoldOverlapMappingTorus.Cusp.specialData).comp
    ((cuspPieceZeroFibreHomeomorph.symm : C(cuspFibre, cuspPieceZeroFibre)).comp
      (specialCuspFibreHomeomorph : C(SpecialCuspFibre, cuspFibre)))

/-- The literal cusp fibre and the native cusp filling are homotopy equivalent. -/
def specialCuspFibreFillingHomotopyEquiv : SpecialCuspFibre ≃ₕ CuspFilling :=
  specialCuspFibreHomeomorph.toHomotopyEquiv.trans
    (cuspPieceZeroFibreHomeomorph.symm.toHomotopyEquiv.trans
      (ThreefoldHomologyFinitenessCusp.fullCentralHomotopyEquiv
        ThreefoldOverlapMappingTorus.Cusp.specialData))

/-- The forward map of the cusp fibre/filling equivalence is the literal inclusion. -/
theorem specialCuspFibreFillingHomotopyEquiv_toFun :
    specialCuspFibreFillingHomotopyEquiv.toFun = specialCuspFibreIntoFilling := by
  ext x
  change
    (ThreefoldHomologyFinitenessCusp.fullCentralHomotopyEquiv
      ThreefoldOverlapMappingTorus.Cusp.specialData)
        (cuspPieceZeroFibreHomeomorph.symm (specialCuspFibreHomeomorph x)) =
      ThreefoldHomologyFinitenessCusp.fullCentralInclusion
        ThreefoldOverlapMappingTorus.Cusp.specialData
          (cuspPieceZeroFibreHomeomorph.symm (specialCuspFibreHomeomorph x))
  exact ContinuousMap.congr_fun
    (ThreefoldHomologyFinitenessCusp.fullCentralHomotopyEquiv_toFun
      ThreefoldOverlapMappingTorus.Cusp.specialData) _

/-- Positive-degree literal cusp-fibre Ext cohomology agrees with native singular cohomology of
the cusp filling. -/
def fibreExtToFilling (q : ℕ) :
    CuspFibreExt q ≅
      (AlgebraicTopology.SingularCochains.complex CuspFilling Coeff).homology (q + 1) := by
  let hFibreLC : LocallyContractibleSpace SpecialCuspFibre := by
    change LocallyContractibleSpace cuspFibre
    exact cuspFibre_locallyContractibleSpace
  letI : T2Space CuspFilling :=
    SpecialPeriods.Threefold.localPiece_t2Space (Option.some Option.none)
  letI : SecondCountableTopology CuspFilling :=
    SpecialPeriods.Threefold.localPiece_secondCountable (Option.some Option.none)
  letI : ChartedSpace (ℂ × ComplexPlane₂) CuspFilling :=
    SpecialPeriods.Threefold.localPieceChartedSpace (Option.some Option.none)
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace CuspFilling :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  let hFillingLC : LocallyContractibleSpace CuspFilling :=
    StronglyLocallyContractibleSpace.locallyContractible
  exact (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
      (TopCat.of SpecialCuspFibre) Coeff hFibreLC q).trans
    (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Coeff
      specialCuspFibreFillingHomotopyEquiv (q + 1)).symm

/-- Complete actual cusp comparison in every positive degree. -/
def stalkToFilling (q : ℕ) :
    TopCat.Presheaf.stalk
        (higherDirectImageSheaf (CenterPageEntrance.centerProjection 0)
          (CenterPageEntrance.integralCoefficients 0) (q + 1)).obj cuspPoint ≅
      (AlgebraicTopology.SingularCochains.complex CuspFilling Coeff).homology (q + 1) := by
  letI : IsIso (stalkToFibreExt q) := stalkToFibreExt_isIso q
  exact asIso (stalkToFibreExt q) ≪≫ fibreExtToFilling q

end W4W1.CenterCuspCofinalEvaluation
