/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterR1ZeroStalkIso
import W4W1.CenterH1DualEvaluation

/-!
# Pointwise Core-A H¹ comparison prototype

This file composes the current literal `R¹` stalk comparison with the canonical
constant-sheaf/singular-cochain comparison and Kronecker evaluation.  It deliberately stops
before local constancy and deck equivariance.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace W4W1.CoreAH1LocalSystem.PointwiseComparison

abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

local instance fibreH1AddCommGroup
    (b : W4W1.CenterR1ResolutionModel.regularOpen) :
    AddCommGroup
      (Sheaf.H
        (TopCat.ConstantSheaf.sheaf
          (TopCat.of (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)) A) 1) :=
  Sheaf.instAddCommGroupH _ 1

/-- Postcomposition with `ULift.down`, bundled on additive homomorphisms. -/
def uliftDownHomEquiv (H : Type) [AddCommGroup H] :
    (H →+ ULift.{0} ℤ) ≃+ (H →+ ℤ) where
  toFun phi := AddEquiv.ulift.toAddMonoidHom.comp phi
  invFun psi := AddEquiv.ulift.symm.toAddMonoidHom.comp psi
  left_inv phi := by
    ext x
    rfl
  right_inv psi := by
    ext x
    rfl
  map_add' phi psi := by
    ext x
    rfl

/-- Coefficient-down and homology-coordinate transport on the Kronecker target. -/
def evaluationTargetEquiv
    (b : W4W1.CenterR1ResolutionModel.regularOpen) :
    (((chains (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)).homology 1 →+
        ULift.{0} ℤ)) ≃+
      Module.Dual ℤ PeriodLattice :=
  (uliftDownHomEquiv
      ((chains (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)).homology 1)).trans
    ((addHomIntLinearEquiv
      ((chains (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)).homology 1) ℤ).trans
        (W4W1.CenterH1DualEvaluation.ZeroFibre.h1Coordinates b).dualMap.symm.toAddEquiv)

/-- Canonical native singular-H¹ evaluation with the exact `ULift ℤ` coefficient convention
used by the current derived sheaf. -/
def fibreNativeH1ToDualLattice
    (b : W4W1.CenterR1ResolutionModel.regularOpen) :
    (complex (W4W1.CenterR1ZeroStalkCriterion.centerFibre b) A).homology 1 ⟶
      AddCommGrpCat.of (Module.Dual ℤ PeriodLattice) :=
  cohomologyEvaluation A
      (chains (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)) 0 ≫
    AddCommGrpCat.ofHom (evaluationTargetEquiv b).toAddMonoidHom

/-- The coefficient-corrected Kronecker evaluation is an isomorphism on every regular
zero-fibre. -/
theorem fibreNativeH1ToDualLattice_isIso
    (b : W4W1.CenterR1ResolutionModel.regularOpen) :
    IsIso (fibreNativeH1ToDualLattice b) := by
  let htorus := PeriodTorusHigherHomology.realTorus_homology_free 0
  let hfibre : Module.Free ℤ
      ((chains (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)).homology 0) := by
    let _ := htorus
    exact Module.Free.of_equiv
      (PeriodTorusHigherHomology.homeomorphHomologyEquiv
        (W4W1.CenterRegularCompactBallZero.zeroFibreHomeomorph b) 0).symm
  let hprojective : Module.Projective ℤ
      ((chains (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)).homology 0) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfibre
  dsimp [fibreNativeH1ToDualLattice]
  apply IsIso.comp_isIso'
  · exact @cohomologyEvaluation_isIso_of_free_of_projective A
      (chains (W4W1.CenterR1ZeroStalkCriterion.centerFibre b))
      (fun n ↦ singularChains_free
        (W4W1.CenterR1ZeroStalkCriterion.centerFibre b) n)
      0 hprojective
  · change IsIso (AddEquiv.toAddCommGrpIso
      (X := AddCommGrpCat.of
        ((chains (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)).homology 1 →+
          ULift.{0} ℤ))
      (Y := AddCommGrpCat.of (Module.Dual ℤ PeriodLattice))
      (evaluationTargetEquiv b)).hom
    infer_instance

/-- The canonical constant-sheaf-H¹ to native singular-H¹ comparison on a literal regular
zero-fibre. -/
def fibreExtH1Comparison
    (b : W4W1.CenterR1ResolutionModel.regularOpen) :
    AddCommGrpCat.of
        (Sheaf.H
          (TopCat.ConstantSheaf.sheaf
            (TopCat.of (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)) A) 1) ≅
      (complex (W4W1.CenterR1ZeroStalkCriterion.centerFibre b) A).homology 1 := by
  let _ : CompactSpace
      (W4W1.CenterR1ZeroStalkCriterion.centerFibre b) :=
    W4W1.CenterZeroCompactProductH1.fibreAtCompact b
  let _ : T2Space
      (W4W1.CenterR1ZeroStalkCriterion.centerFibre b) :=
    (W4W1.CenterRegularCompactBallZero.zeroFibreHomeomorph b).symm.t2Space
  let _ : StronglyLocallyContractibleSpace
      (W4W1.CenterR1ZeroStalkCriterion.centerFibre b) :=
    W4W1.CenterZeroCompactProductH1.fibreAtStronglyLocallyContractible b
  let hLC : LocallyContractibleSpace
      (W4W1.CenterR1ZeroStalkCriterion.centerFibre b) := by
    exact StronglyLocallyContractibleSpace.locallyContractible
  let _ : IsIso (HomologicalComplex.homologyMap
      (TopCat.SingularCochainSheaf.globalCochainComparison
        (TopCat.of (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)) A) 1) :=
    TopCat.SingularCochainSheaf.globalCochainComparison_homology_isIso_succ
      (TopCat.of (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)) A
      (TopCat.SingularCochainSheaf.hasSmallChainEquivalences_barycentric
        (TopCat.of (W4W1.CenterR1ZeroStalkCriterion.centerFibre b))) 0
  exact TopCat.SingularCochainSheaf.h1Comparison
    (TopCat.of (W4W1.CenterR1ZeroStalkCriterion.centerFibre b)) A hLC

/-- The actual current `R¹` stalk, evaluated in the fixed dual-lattice marking. -/
def r1StalkToDualLattice
    (b : W4W1.CenterR1ResolutionModel.regularOpen) :
    TopCat.Presheaf.stalk (W4W1.CenterR1ResolutionModel.R1 0).obj b.1 ⟶
      AddCommGrpCat.of (Module.Dual ℤ PeriodLattice) :=
  W4W1.CenterR1ZeroStalkCriterion.r1StalkToFibreExtH1 b ≫
    (fibreExtH1Comparison b).hom ≫
      fibreNativeH1ToDualLattice b

/-- Pointwise strict-green endpoint: the actual current zero-centre `R¹` stalk comparison is
an isomorphism after canonical H¹ comparison, coefficient lowering, and Kronecker evaluation. -/
theorem r1StalkToDualLattice_isIso
    (b : W4W1.CenterR1ResolutionModel.regularOpen) :
    IsIso (r1StalkToDualLattice b) := by
  let _ : IsIso
      (W4W1.CenterR1ZeroStalkCriterion.r1StalkToFibreExtH1 b) :=
    W4W1.CenterR1ZeroStalkIso.r1StalkToFibreExtH1_isIso_actual b
  let _ : IsIso (fibreNativeH1ToDualLattice b) :=
    fibreNativeH1ToDualLattice_isIso b
  dsimp [r1StalkToDualLattice]
  infer_instance

end W4W1.CoreAH1LocalSystem.PointwiseComparison
