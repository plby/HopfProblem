/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterRegularHigherLocalSystem
import W4W1.CoreAH1LocalSystem.CoverPointwiseComparison
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CanonicalPositive
import Lib.Topology.Sheaves.SingularCochainSheaf.ComparisonPositive
import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.Comparison

/-!
# Conditional regular-locus comparison in positive higher degree

This CHARGED conditional-comparison owner constructs the literal positive-degree
higher-direct-image stalk-to-fibre map, the all-positive Ext-to-native-singular comparison, the
marked Kronecker isomorphism, and its exact contragredient deck variance.  The two genuinely unresolved inputs
are kept as fields of `RequiredRegularComparison`: proper-base-change at the displayed regular
stalks and local constancy of the resulting germwise family.

For predecessor `q`, the cohomological degree is `q + 1`; hence `q = 1, 2` give the actual
`R^2` and `R^3` comparisons.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace W4W1.CenterRegularHigherComparison

open CategoryTheory.Sheaf.Leray
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open W4W1.CenterRegularLocalProductZero
open W4W1.CenterRegularHigherMonodromy
open W4W1.CenterRegularHigherLocalSystem
open W4W1.CoreAH1LocalSystem.ZeroFibreMarking

attribute [local instance] SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleOrbitChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.triangleTorusAction
  SpecialPeriods.triangleTorusAction_continuous
attribute [local instance] regularCohomologyAction

/-- Integral coefficients in the exact convention used by the literal center direct image. -/
abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

/-- The genuine positive-degree direct image, with degree represented as `q + 1`. -/
abbrev RPositive (q : ℕ) :
    AbelianSheaf (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace) :=
  higherDirectImageSheaf (W4W1.CenterPageEntrance.centerProjection 0)
    (W4W1.CenterPageEntrance.integralCoefficients 0) (q + 1)

/-- Restriction of the literal positive-degree direct image to the regular patch. -/
abbrev restrictedRPositive (q : ℕ) :
    TopCat.Sheaf AddCommGrpCat (TopCat.of SpecialPeriods.Threefold.regularPatch) :=
  (TopCat.Sheaf.OpenRestriction.restriction
    W4W1.CenterR1ResolutionModel.regularOpen).obj (RPositive q)

/-- The literal zero-center fibre over a regular point. -/
abbrev Fibre (b : Regular) : Type :=
  W4W1.CenterR1ZeroStalkCriterion.centerFibre b

local instance fibreCohomologyAddCommGroup (q : ℕ) (b : Regular) :
    AddCommGroup
      (CategoryTheory.Sheaf.H.{0}
        (TopCat.ConstantSheaf.sheaf (TopCat.of (Fibre b)) A) (q + 1)) :=
  CategoryTheory.Sheaf.instAddCommGroupH _ _

/-- The canonical normalized map from the actual `R^(q+1)` stalk to Ext cohomology of the
literal point fibre.  No isomorphism claim is made here. -/
def stalkToFibreExt (q : ℕ) (b : Regular) :
    TopCat.Presheaf.stalk (RPositive q).obj b.1 ⟶
      AddCommGrpCat.of
        (CategoryTheory.Sheaf.H.{0}
          (TopCat.ConstantSheaf.sheaf (TopCat.of (Fibre b)) A) (q + 1)) :=
  canonicalStalkToFibrePositive
    (W4W1.CenterPageEntrance.centerProjection 0) b.1 A
    (W4W1.CenterR1ResolutionModel.integralResolution 0) q

/-- The strict-green all-positive comparison from fibre Ext cohomology to native singular
cohomology. -/
def fibreExtToNative (q : ℕ) (b : Regular) :
    AddCommGrpCat.of
        (CategoryTheory.Sheaf.H.{0}
          (TopCat.ConstantSheaf.sheaf (TopCat.of (Fibre b)) A) (q + 1)) ≅
      (complex (Fibre b) A).homology (q + 1) := by
  let _ : CompactSpace (Fibre b) :=
    W4W1.CenterZeroCompactProductH1.fibreAtCompact b
  let _ : T2Space (Fibre b) :=
    (W4W1.CenterRegularCompactBallZero.zeroFibreHomeomorph b).symm.t2Space
  let _ : StronglyLocallyContractibleSpace (Fibre b) :=
    W4W1.CenterZeroCompactProductH1.fibreAtStronglyLocallyContractible b
  let hLC : LocallyContractibleSpace (Fibre b) :=
    StronglyLocallyContractibleSpace.locallyContractible
  exact TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
    (TopCat.of (Fibre b)) A hLC q

/-- Homology coordinates transported through the coherent marking attached to a displayed
regular lift. -/
def homologyCoordinates (q : ℕ) (b : Regular)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    (chains (Fibre b)).homology (q + 1) ≃ₗ[ℤ] FibreHomology (q + 1) :=
  PeriodTorusHigherHomology.homeomorphHomologyEquiv
    (coherentZeroFibreHomeomorph b z hz) (q + 1)

/-- Coefficient lowering followed by the dual of the coherent homology marking. -/
def evaluationTargetEquiv (q : ℕ) (b : Regular)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    ((chains (Fibre b)).homology (q + 1) →+ ULift.{0} ℤ) ≃+
      Module.Dual ℤ (FibreHomology (q + 1)) :=
  (W4W1.CoreAH1LocalSystem.PointwiseComparison.uliftDownHomEquiv
      ((chains (Fibre b)).homology (q + 1))).trans
    ((addHomIntLinearEquiv ((chains (Fibre b)).homology (q + 1)) ℤ).trans
      (homologyCoordinates q b z hz).dualMap.symm.toAddEquiv)

/-- Native singular cohomology evaluated in the coherent degree-`q+1` torus marking. -/
def fibreNativeToDual (q : ℕ) (b : Regular)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    (complex (Fibre b) A).homology (q + 1) ⟶
      AddCommGrpCat.of (Module.Dual ℤ (FibreHomology (q + 1))) :=
  cohomologyEvaluation A (chains (Fibre b)) q ≫
    AddCommGrpCat.ofHom (evaluationTargetEquiv q b z hz).toAddMonoidHom

/-- The marked Kronecker evaluation is an isomorphism in every positive degree on the torus
fibre. -/
theorem fibreNativeToDual_isIso (q : ℕ) (b : Regular)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    IsIso (fibreNativeToDual q b z hz) := by
  let htorus := PeriodTorusHigherHomology.realTorus_homology_free q
  let hfibre : Module.Free ℤ ((chains (Fibre b)).homology q) := by
    let _ := htorus
    exact Module.Free.of_equiv
      (PeriodTorusHigherHomology.homeomorphHomologyEquiv
        (coherentZeroFibreHomeomorph b z hz) q).symm
  let hprojective : Module.Projective ℤ ((chains (Fibre b)).homology q) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfibre
  dsimp [fibreNativeToDual]
  apply IsIso.comp_isIso'
  · exact @cohomologyEvaluation_isIso_of_free_of_projective A
      (chains (Fibre b)) (fun n ↦ singularChains_free (Fibre b) n)
      q hprojective
  · change IsIso (AddEquiv.toAddCommGrpIso
      (X := AddCommGrpCat.of
        ((chains (Fibre b)).homology (q + 1) →+ ULift.{0} ℤ))
      (Y := AddCommGrpCat.of (Module.Dual ℤ (FibreHomology (q + 1))))
      (evaluationTargetEquiv q b z hz)).hom
    infer_instance

/-- The actual `R^(q+1)` stalk evaluated in coherent geometric coordinates. -/
def stalkToDual (q : ℕ) (b : Regular)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    TopCat.Presheaf.stalk (RPositive q).obj b.1 ⟶
      AddCommGrpCat.of (Module.Dual ℤ (FibreHomology (q + 1))) :=
  stalkToFibreExt q b ≫ (fibreExtToNative q b).hom ≫ fibreNativeToDual q b z hz

/-- The pointwise comparison is an isomorphism once—and only once—the displayed actual
stalk-to-fibre map is supplied as an isomorphism. -/
theorem stalkToDual_isIso (q : ℕ) (b : Regular)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b)
    [IsIso (stalkToFibreExt q b)] :
    IsIso (stalkToDual q b z hz) := by
  let _ : IsIso (fibreNativeToDual q b z hz) :=
    fibreNativeToDual_isIso q b z hz
  dsimp [stalkToDual]
  infer_instance

/-! ## Exact deck variance -/

/-- The coherent marking after a free deck transformation is the old marking followed by the
corresponding torus automorphism. -/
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

/-- Homology coordinates change by the actual covariant degree-`q+1` representation. -/
theorem homologyCoordinates_sourceFree_deck
    (q : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (g : FreeGroup Bool) :
    homologyCoordinates q b
        (PeriodFamily.Meridians.sourceFreeTriangleHom g • z)
        (deckTranslatedLift_eq b z hz
          (PeriodFamily.Meridians.sourceFreeTriangleHom g)) =
      (homologyCoordinates q b z hz).trans
        (regularHomologyRepresentation (q + 1) g) := by
  rw [homologyCoordinates,
    coherentZeroFibreHomeomorph_sourceFree_deck b z hz g,
    PeriodTorusHigherHomology.homeomorphHomologyEquiv_trans]
  rfl

/-- The native marked Kronecker coordinates have exactly the contragredient action used by the
geometric higher local system. -/
theorem fibreNativeToDual_sourceFree_deck_apply
    (q : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (g : FreeGroup Bool)
    (a : (complex (Fibre b) A).homology (q + 1)) :
    fibreNativeToDual q b
        (PeriodFamily.Meridians.sourceFreeTriangleHom g • z)
        (deckTranslatedLift_eq b z hz
          (PeriodFamily.Meridians.sourceFreeTriangleHom g)) a =
      regularCohomologyRepresentation (q + 1) g
        (fibreNativeToDual q b z hz a) := by
  rw [fibreNativeToDual, fibreNativeToDual]
  change
    evaluationTargetEquiv q b
        (PeriodFamily.Meridians.sourceFreeTriangleHom g • z)
        (deckTranslatedLift_eq b z hz
          (PeriodFamily.Meridians.sourceFreeTriangleHom g))
        (cohomologyEvaluation A (chains (Fibre b)) q a) =
      regularCohomologyRepresentation (q + 1) g
        (evaluationTargetEquiv q b z hz
          (cohomologyEvaluation A (chains (Fibre b)) q a))
  unfold evaluationTargetEquiv
  rw [homologyCoordinates_sourceFree_deck q b z hz g]
  let phi : Module.Dual ℤ ((chains (Fibre b)).homology (q + 1)) :=
    addHomIntLinearEquiv ((chains (Fibre b)).homology (q + 1)) ℤ
      (W4W1.CoreAH1LocalSystem.PointwiseComparison.uliftDownHomEquiv
        ((chains (Fibre b)).homology (q + 1))
        (cohomologyEvaluation A (chains (Fibre b)) q a))
  apply LinearMap.ext
  intro x
  change
    phi (((homologyCoordinates q b z hz).trans
      (regularHomologyRepresentation (q + 1) g)).symm x) =
      phi ((homologyCoordinates q b z hz).symm
        (regularHomologyRepresentation (q + 1) g⁻¹ x))
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  rw [map_inv]
  apply congrArg phi
  apply congrArg (homologyCoordinates q b z hz).symm
  exact (congrFun (LinearEquiv.coe_inv
    (regularHomologyRepresentation (q + 1) g)) x).symm

/-- The full pointwise actual-direct-image comparison inherits the same deck variance. -/
theorem stalkToDual_sourceFree_deck_apply
    (q : ℕ) (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (g : FreeGroup Bool)
    (a : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat)
      (RPositive q).obj b.1)) :
    stalkToDual q b
        (PeriodFamily.Meridians.sourceFreeTriangleHom g • z)
        (deckTranslatedLift_eq b z hz
          (PeriodFamily.Meridians.sourceFreeTriangleHom g)) a =
      regularCohomologyRepresentation (q + 1) g (stalkToDual q b z hz a) := by
  change
    fibreNativeToDual q b
        (PeriodFamily.Meridians.sourceFreeTriangleHom g • z)
        (deckTranslatedLift_eq b z hz
          (PeriodFamily.Meridians.sourceFreeTriangleHom g))
        ((fibreExtToNative q b).hom (stalkToFibreExt q b a)) =
      regularCohomologyRepresentation (q + 1) g
        (fibreNativeToDual q b z hz
          ((fibreExtToNative q b).hom (stalkToFibreExt q b a)))
  exact fibreNativeToDual_sourceFree_deck_apply q b z hz g _

/-! ## Principal-cover descent with exact seams -/

/-- The actual free principal-cover source. -/
abbrev CoverSource := SpecialPeriods.Triangle.freeGroupCover.TotalSpace

/-- Projection of the actual free cover to the regular center patch. -/
abbrev coverProjection : CoverSource → SpecialPeriods.Threefold.regularPatch :=
  W4W1.CenterRegularH1LocalSystem.regularCoverProjection

/-- The proved principal-cover property of the actual free cover. -/
abbrev coverProjection_isQuotientCoveringMap :
    IsQuotientCoveringMap coverProjection (FreeGroup Bool) :=
  W4W1.CenterRegularH1LocalSystem.regularCoverProjection_isQuotientCoveringMap

/-- The based equivariant lift used for coherent markings. -/
abbrev sourceLift : CoverSource → SpecialPeriods.TriangleRegularPoint :=
  W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.sourceLift

/-- The source lift lies over the same regular point as the free-cover point. -/
theorem sourceLift_baseQuotient (e : CoverSource) :
    D.baseQuotient (sourceLift e) = quotientPoint (coverProjection e) :=
  W4W1.CoreAH1LocalSystem.CoverPointwiseComparison.sourceLift_baseQuotient e

/-- Pointwise comparison on the actual free cover, including the canonical open-restriction
stalk isomorphism. -/
def coverStalkMap (q : ℕ) (e : CoverSource) :
    (restrictedRPositive q).presheaf.stalk (coverProjection e) ⟶
      AddCommGrpCat.of (Module.Dual ℤ (FibreHomology (q + 1))) :=
  (TopCat.Sheaf.OpenRestriction.stalkIso
      W4W1.CenterR1ResolutionModel.regularOpen (RPositive q)
      (coverProjection e)).inv ≫
    stalkToDual q (coverProjection e) (sourceLift e) (sourceLift_baseQuotient e)

/-- Cover-point comparison is an isomorphism conditional precisely on actual regular-stalk
base change. -/
theorem coverStalkMap_isIso (q : ℕ) (e : CoverSource)
    [IsIso (stalkToFibreExt q (coverProjection e))] :
    IsIso (coverStalkMap q e) := by
  dsimp only [coverStalkMap]
  exact IsIso.comp_isIso'
    (Iso.isIso_inv
      (TopCat.Sheaf.OpenRestriction.stalkIso
        W4W1.CenterR1ResolutionModel.regularOpen (RPositive q)
        (coverProjection e)))
    (stalkToDual_isIso q (coverProjection e) (sourceLift e)
      (sourceLift_baseQuotient e))

/-- Germwise comparison on the actual free cover is already equivariant for the exact
contragredient higher-cohomology action.  This requires neither proper base change nor
cross-fibre naturality. -/
theorem coverStalkMap_section_equivariant
    (q : ℕ) (U : Opens SpecialPeriods.Threefold.regularPatch)
    (s : (restrictedRPositive q).obj.obj (op U))
    (g : FreeGroup Bool)
    (e : PrincipalCoverLocalSystem.LiftedOpen coverProjection U) :
    coverStalkMap q (g • e.1)
        ((restrictedRPositive q).presheaf.germ U
          (coverProjection (g • e.1))
          (by simpa only [coverProjection_isQuotientCoveringMap.map_smul] using e.2) s) =
      g • coverStalkMap q e.1
        ((restrictedRPositive q).presheaf.germ U
          (coverProjection e.1) e.2 s) := by
  change _ = regularCohomologyRepresentation (q + 1) g _
  unfold coverStalkMap
  simp only [SpecialPeriods.Triangle.freeCoverLift_equivariant g]
  exact stalkToDual_sourceFree_deck_apply q (coverProjection e.1)
    (sourceLift e.1) (sourceLift_baseQuotient e.1) g _

/-- The associated geometric local system in degree `q+1`.  At `q = 1, 2` this is
definitionally the released geometric H²/H³ model. -/
def regularGeometricLocalSystem (q : ℕ) :
    TopCat.Sheaf AddCommGrpCat (TopCat.of SpecialPeriods.Threefold.regularPatch) :=
  PrincipalCoverLocalSystem.sheaf
    (M := Module.Dual ℤ (FibreHomology (q + 1)))
    coverProjection coverProjection_isQuotientCoveringMap

theorem regularGeometricLocalSystem_two :
    regularGeometricLocalSystem 1 = regularGeometricH2LocalSystem := rfl

theorem regularGeometricLocalSystem_three :
    regularGeometricLocalSystem 2 = regularGeometricH3LocalSystem := rfl

/-- Exact residual assumptions for the actual regular comparison.  Deck equivariance,
Ext-to-singular comparison, Kronecker duality, torus marking, and coefficient normalization
are not fields because they are proved above. -/
structure RequiredRegularComparison (q : ℕ) : Prop where
  /-- Proper-base-change seam for every actual regular stalk. -/
  stalkToFibre_isIso : ∀ b : Regular, IsIso (stalkToFibreExt q b)
  /-- Cross-fibre seam: germwise marked evaluation varies locally constantly on the lifted
  regular open. -/
  section_isLocallyConstant : ∀
      (U : Opens SpecialPeriods.Threefold.regularPatch)
      (s : (restrictedRPositive q).obj.obj (op U)),
    IsLocallyConstant fun e :
        PrincipalCoverLocalSystem.LiftedOpen coverProjection U ↦
      coverStalkMap q e.1
        ((restrictedRPositive q).presheaf.germ U
          (coverProjection e.1) e.2 s)

/-- All principal-cover descent data, constructed from exactly the two residual inputs. -/
def comparisonData (q : ℕ) (H : RequiredRegularComparison q) :
    PrincipalCoverLocalSystem.StalkComparisonData
      (M := Module.Dual ℤ (FibreHomology (q + 1)))
      coverProjection coverProjection_isQuotientCoveringMap (restrictedRPositive q) where
  stalkMap := coverStalkMap q
  section_isLocallyConstant := H.section_isLocallyConstant
  section_equivariant := coverStalkMap_section_equivariant q

/-- The conditional descended comparison from actual `R^(q+1)` to the geometric local system. -/
def comparisonHom (q : ℕ) (H : RequiredRegularComparison q) :
    restrictedRPositive q ⟶ regularGeometricLocalSystem q :=
  (comparisonData q H).hom

/-- Once the two explicit residual fields hold, descent produces an isomorphism of actual
sheaves on the regular locus. -/
theorem comparisonHom_isIso (q : ℕ) (H : RequiredRegularComparison q) :
    IsIso (comparisonHom q H) := by
  let _ : ∀ e : CoverSource, IsIso ((comparisonData q H).stalkMap e) := fun e ↦ by
    let _ : IsIso (stalkToFibreExt q (coverProjection e)) :=
      H.stalkToFibre_isIso (coverProjection e)
    exact coverStalkMap_isIso q e
  exact (comparisonData q H).hom_isIso

/-- Exact degree-two endpoint. -/
def comparisonHomTwo (H : RequiredRegularComparison 1) :
    restrictedRPositive 1 ⟶ regularGeometricH2LocalSystem :=
  comparisonHom 1 H

/-- Exact degree-three endpoint. -/
def comparisonHomThree (H : RequiredRegularComparison 2) :
    restrictedRPositive 2 ⟶ regularGeometricH3LocalSystem :=
  comparisonHom 2 H

theorem comparisonHomTwo_isIso (H : RequiredRegularComparison 1) :
    IsIso (comparisonHomTwo H) :=
  comparisonHom_isIso 1 H

theorem comparisonHomThree_isIso (H : RequiredRegularComparison 2) :
    IsIso (comparisonHomThree H) :=
  comparisonHom_isIso 2 H

end W4W1.CenterRegularHigherComparison
