/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CoreAH1LocalSystem.PointwiseComparison
import W4W1.CoreAH1LocalSystem.ZeroFibreMarking

/-!
# Pointwise H¹ evaluation from a coherent geometric fibre marking

This replaces the arbitrary pointwise lift used by the earlier zero-fibre coordinate with an
explicit displayed lift of the regular base.  The construction remains pointwise here; continuity
and deck equivariance are proved in the subsequent family-level owner.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison

open W4W1.CenterRegularLocalProductZero
open W4W1.CenterR1ResolutionModel
open W4W1.CenterR1ZeroStalkCriterion
open W4W1.CoreAH1LocalSystem.ZeroFibreMarking

abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

local instance fibreH1AddCommGroup (b : Regular) :
    AddCommGroup
      (Sheaf.H
        (TopCat.ConstantSheaf.sheaf (TopCat.of (zeroFibre b)) A) 1) :=
  Sheaf.instAddCommGroupH _ 1

/-- Homology coordinates transported through the fibre marking determined by a displayed lift. -/
def h1Coordinates (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    (chains (zeroFibre b)).homology 1 ≃ₗ[ℤ] PeriodLattice :=
  (PeriodTorusHigherHomology.homeomorphHomologyEquiv
      (coherentZeroFibreHomeomorph b z hz) 1).trans
    PeriodFamily.FlatTorus.singularH1Equiv

/-- Coefficient lowering followed by the dual of the coherent homology marking. -/
def evaluationTargetEquiv (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    ((chains (zeroFibre b)).homology 1 →+ ULift.{0} ℤ) ≃+
      Module.Dual ℤ PeriodLattice :=
  (W4W1.CoreAH1LocalSystem.PointwiseComparison.uliftDownHomEquiv
      ((chains (zeroFibre b)).homology 1)).trans
    ((addHomIntLinearEquiv ((chains (zeroFibre b)).homology 1) ℤ).trans
      (h1Coordinates b z hz).dualMap.symm.toAddEquiv)

/-- Native singular H¹ evaluation in the coherent lift-dependent marking. -/
def fibreNativeH1ToDualLattice (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    (complex (zeroFibre b) A).homology 1 ⟶
      AddCommGrpCat.of (Module.Dual ℤ PeriodLattice) :=
  cohomologyEvaluation A (chains (zeroFibre b)) 0 ≫
    AddCommGrpCat.ofHom (evaluationTargetEquiv b z hz).toAddMonoidHom

/-- Coherent native evaluation is an isomorphism at every displayed lift. -/
theorem fibreNativeH1ToDualLattice_isIso
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    IsIso (fibreNativeH1ToDualLattice b z hz) := by
  let htorus := PeriodTorusHigherHomology.realTorus_homology_free 0
  let hfibre : Module.Free ℤ ((chains (zeroFibre b)).homology 0) := by
    let _ := htorus
    exact Module.Free.of_equiv
      (PeriodTorusHigherHomology.homeomorphHomologyEquiv
        (coherentZeroFibreHomeomorph b z hz) 0).symm
  let hprojective : Module.Projective ℤ ((chains (zeroFibre b)).homology 0) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfibre
  dsimp [fibreNativeH1ToDualLattice]
  apply IsIso.comp_isIso'
  · exact @cohomologyEvaluation_isIso_of_free_of_projective A
      (chains (zeroFibre b)) (fun n ↦ singularChains_free (zeroFibre b) n)
      0 hprojective
  · change IsIso (AddEquiv.toAddCommGrpIso
      (X := AddCommGrpCat.of ((chains (zeroFibre b)).homology 1 →+ ULift.{0} ℤ))
      (Y := AddCommGrpCat.of (Module.Dual ℤ PeriodLattice))
      (evaluationTargetEquiv b z hz)).hom
    infer_instance

/-- The actual current R¹ stalk evaluated in the coherent marking attached to a displayed lift. -/
def r1StalkToDualLattice (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    TopCat.Presheaf.stalk (R1 0).obj b.1 ⟶
      AddCommGrpCat.of (Module.Dual ℤ PeriodLattice) :=
  W4W1.CenterR1ZeroStalkCriterion.r1StalkToFibreExtH1 b ≫
    (W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison b).hom ≫
      fibreNativeH1ToDualLattice b z hz

/-- Pointwise proper-base-change plus coherent Kronecker evaluation is an isomorphism. -/
theorem r1StalkToDualLattice_isIso
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    IsIso (r1StalkToDualLattice b z hz) := by
  dsimp only [r1StalkToDualLattice]
  exact IsIso.comp_isIso'
    (W4W1.CenterR1ZeroStalkIso.r1StalkToFibreExtH1_isIso_actual b)
    (IsIso.comp_isIso'
      (Iso.isIso_hom
        (W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison b))
      (fibreNativeH1ToDualLattice_isIso b z hz))

end W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison
