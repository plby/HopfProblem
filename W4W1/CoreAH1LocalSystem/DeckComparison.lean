/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CoreAH1LocalSystem.CoverPointwiseComparison
import W4W1.CoreAH1LocalSystem.DeckVariance

/-!
# Deck variance of the coherent H¹ pointwise comparison

The displayed geometric lift changes the fibre marking covariantly.  This file transports that
identity through singular `H₁` coordinates and Kronecker duality, yielding the contragredient
coefficient action used by the regular local system.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 10000

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology
open AlgebraicTopology.SingularCochains

namespace W4W1.CoreAH1LocalSystem.DeckComparison

open W4W1.CenterRegularLocalProductZero
open W4W1.CenterRegularH1Monodromy
open W4W1.CenterRegularH1LocalSystem
open W4W1.CoreAH1LocalSystem.ZeroFibreMarking
open W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison

attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleOrbitChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.triangleTorusAction
  SpecialPeriods.triangleTorusAction_continuous
attribute [local instance] regularCohomologyAction

/-- The coherent marking after a free deck transformation is the old marking followed by the
corresponding geometric torus automorphism. -/
theorem coherentZeroFibreHomeomorph_sourceFree_deck
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (g : FreeGroup Bool) :
    coherentZeroFibreHomeomorph b
        (PeriodFamily.Meridians.sourceFreeTriangleHom g • z)
        (deckTranslatedLift_eq b z hz
          (PeriodFamily.Meridians.sourceFreeTriangleHom g)) =
      (coherentZeroFibreHomeomorph b z hz).trans
        (SpecialPeriods.triangleTorusHomeomorph
          (PeriodFamily.Meridians.sourceFreeTriangleHom g)) := by
  apply Homeomorph.ext
  intro x
  exact coherentZeroFibreHomeomorph_deck_apply b z hz
    (PeriodFamily.Meridians.sourceFreeTriangleHom g) x

/-- Homology coordinates change by the covariant lattice representation. -/
theorem h1Coordinates_sourceFree_deck
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (g : FreeGroup Bool) :
    h1Coordinates b
        (PeriodFamily.Meridians.sourceFreeTriangleHom g • z)
        (deckTranslatedLift_eq b z hz
          (PeriodFamily.Meridians.sourceFreeTriangleHom g)) =
      (h1Coordinates b z hz).trans (regularHomologyRepresentation g) := by
  rw [h1Coordinates,
    coherentZeroFibreHomeomorph_sourceFree_deck b z hz g,
    PeriodTorusHigherHomology.homeomorphHomologyEquiv_trans]
  apply LinearEquiv.ext
  intro a
  exact W4W1.CoreAH1LocalSystem.DeckVariance.singularH1Coordinates_sourceFree_deck g
    (PeriodTorusHigherHomology.homeomorphHomologyEquiv
      (coherentZeroFibreHomeomorph b z hz) 1 a)

/-- Native coherent Kronecker coordinates have the exact contragredient deck variance. -/
theorem fibreNativeH1ToDualLattice_sourceFree_deck_apply
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (g : FreeGroup Bool)
    (a : (complex (zeroFibre b) A).homology 1) :
    fibreNativeH1ToDualLattice b
        (PeriodFamily.Meridians.sourceFreeTriangleHom g • z)
        (deckTranslatedLift_eq b z hz
          (PeriodFamily.Meridians.sourceFreeTriangleHom g)) a =
      regularCohomologyRepresentation g
        (fibreNativeH1ToDualLattice b z hz a) := by
  rw [fibreNativeH1ToDualLattice, fibreNativeH1ToDualLattice]
  change
    evaluationTargetEquiv b
        (PeriodFamily.Meridians.sourceFreeTriangleHom g • z)
        (deckTranslatedLift_eq b z hz
          (PeriodFamily.Meridians.sourceFreeTriangleHom g))
        (AlgebraicTopology.SingularCochains.DualEvaluation.cohomologyEvaluation
          A (chains (zeroFibre b)) 0 a) =
      regularCohomologyRepresentation g
        (evaluationTargetEquiv b z hz
          (AlgebraicTopology.SingularCochains.DualEvaluation.cohomologyEvaluation
            A (chains (zeroFibre b)) 0 a))
  unfold evaluationTargetEquiv
  rw [h1Coordinates_sourceFree_deck b z hz g]
  let phi : Module.Dual ℤ ((chains (zeroFibre b)).homology 1) :=
    AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.addHomIntLinearEquiv
      ((chains (zeroFibre b)).homology 1) ℤ
      (W4W1.CoreAH1LocalSystem.PointwiseComparison.uliftDownHomEquiv
        ((chains (zeroFibre b)).homology 1)
        (AlgebraicTopology.SingularCochains.DualEvaluation.cohomologyEvaluation
          A (chains (zeroFibre b)) 0 a))
  apply LinearMap.ext
  intro x
  change
    phi (((h1Coordinates b z hz).trans (regularHomologyRepresentation g)).symm x) =
      phi ((h1Coordinates b z hz).symm
        (regularHomologyRepresentation g⁻¹ x))
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  rw [map_inv]
  apply congrArg phi
  apply congrArg (h1Coordinates b z hz).symm
  exact (congrFun (LinearEquiv.coe_inv (regularHomologyRepresentation g)) x).symm

/-- The full actual-`R¹` pointwise comparison inherits the same deck variance; the
proper-base-change and constant-sheaf comparison factors do not depend on the displayed lift. -/
theorem r1StalkToDualLattice_sourceFree_deck_apply
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (g : FreeGroup Bool)
    (a : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat)
      (W4W1.CenterR1ResolutionModel.R1 0).obj b.1)) :
    r1StalkToDualLattice b
        (PeriodFamily.Meridians.sourceFreeTriangleHom g • z)
        (deckTranslatedLift_eq b z hz
          (PeriodFamily.Meridians.sourceFreeTriangleHom g)) a =
      regularCohomologyRepresentation g (r1StalkToDualLattice b z hz a) := by
  change
    fibreNativeH1ToDualLattice b
        (PeriodFamily.Meridians.sourceFreeTriangleHom g • z)
        (deckTranslatedLift_eq b z hz
          (PeriodFamily.Meridians.sourceFreeTriangleHom g))
        (((W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison b).hom)
          (W4W1.CenterR1ZeroStalkCriterion.r1StalkToFibreExtH1 b a)) =
      regularCohomologyRepresentation g
        (fibreNativeH1ToDualLattice b z hz
          (((W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison b).hom)
            (W4W1.CenterR1ZeroStalkCriterion.r1StalkToFibreExtH1 b a)))
  exact fibreNativeH1ToDualLattice_sourceFree_deck_apply b z hz g _

/-- Germwise comparison on the actual free cover is equivariant for the coefficient action used
by `regularGeometricH1LocalSystem`. -/
theorem stalkMap_section_equivariant
    (U : Opens SpecialPeriods.Threefold.regularPatch)
    (s : W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.restrictedR1.obj.obj (op U))
    (g : FreeGroup Bool)
    (e : PrincipalCoverLocalSystem.LiftedOpen regularCoverProjection U) :
    W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.stalkMap (g • e.1)
        (W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.restrictedR1.presheaf.germ U
          (regularCoverProjection (g • e.1))
          (by
            simpa only [regularCoverProjection_isQuotientCoveringMap.map_smul] using e.2) s) =
      g • W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.stalkMap e.1
        (W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.restrictedR1.presheaf.germ U
          (regularCoverProjection e.1) e.2 s) := by
  change _ = regularCohomologyRepresentation g _
  unfold W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.stalkMap
  simp only [SpecialPeriods.Triangle.freeCoverLift_equivariant g]
  exact r1StalkToDualLattice_sourceFree_deck_apply
    (regularCoverProjection e.1)
    (W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.sourceLift e.1)
    (W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.sourceLift_baseQuotient e.1) g _

end W4W1.CoreAH1LocalSystem.DeckComparison
