/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CanonicalPositiveCofinalExt
import Lib.CategoryTheory.Sites.Leray.CanonicalPositiveNeighborhoodSection
import W4W1.CenterHigherNearbyRemainder

/-!
# Coordinate reduction of the higher nearby compatibility square

This CHARGED production owner does not take the global compatibility square as an input.
Cofinal extensionality reduces it to an equality on the explicit coordinate-disc basis at a
finite center point.  The finite side of that equality is the literal finite-closed Ext
evaluation, followed by the already constructed Ext-to-filling comparison and the actual
singular pullback from the filling to the nearby torus.

Thus the residual charged seam is local and geometric: on each sufficiently small coordinate
disc, the regular-model/meridian evaluation must agree with this explicit finite evaluation.  The
owner reduces the square to explicit coordinate, native, evaluated-native, and section identities;
it does not construct the remaining regular sheaf links, compatible puncture-stalk evaluation,
or any of those coordinate/native/section identities.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Abelian TopologicalSpace
open AlgebraicTopology.SingularCochains

namespace W4W1.CenterHigherNearbyCompatibility

open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization
open TopCat.Sheaf.OpenRestriction
open W4W1.CenterFiniteCofinalEvaluation
open W4W1.CenterFiniteFibreComparison
open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherNearbyComparison
open W4W1.CenterHigherNearbyRemainder
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterRegularHigherNearbyModels

/-- The controlled regular-side map, without bundling any special-fibre comparison. -/
def regularNearbyMap {ell : ℤ} {m : ℕ} {j : Elliptic.Kind}
    (c : RequiredRegularNearbyControl ell (m + 1) j) :
    TopCat.Presheaf.stalk (R ell (m + 1)).obj (finitePoint j) ⟶
      (complex RealTorus₄ A).homology (m + 1) :=
  finiteNearbyUnit ell (m + 1) j ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat (finitePoint j)).map
          (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
            c.regularComparison.hom).hom) ≫
      c.regularNearbyIso.hom ≫ c.invariantsToNearby

/-- The pushed regular-comparison morphism occurring between the open-unit target and the
geometric local-system model. -/
def pushedRegularComparisonHom {ell : ℤ} {n : ℕ} {j : Elliptic.Kind}
    (c : RequiredRegularNearbyControl ell n j) :
    ((nearbyExtension regularOpen).obj (R ell n)).obj ⟶
      ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
        c.RegularModel).obj :=
  (((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).map
    c.regularComparison.hom).hom)

/-- A puncture-stalk isomorphism together with the compatible neighborhood evaluation that
actually defines its forward map.  Retaining this characterization prevents later proofs from
using an arbitrary isomorphism whose coordinates are unknown. -/
structure CharacterizedRegularNearbyEvaluation
    {ell : ℤ} {n : ℕ} {j : Elliptic.Kind}
    (c : RequiredRegularNearbyControl ell n j) where
  evaluation : TopCat.Presheaf.CompatibleNeighborhoodEvaluation
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      c.RegularModel).obj (finitePoint j) c.Invariants
  iso_hom : c.regularNearbyIso.hom =
    TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
      ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
        c.RegularModel).obj (finitePoint j) c.Invariants evaluation

/-- The literal finite-closed Ext evaluation from a coordinate-disc preimage to the special
fibre. -/
def coordinateSpecialEvaluation
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) :
    AddCommGrpCat.of
        (CategoryTheory.Sheaf.H'.{0}
          (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace ell) A) (m + 1)
          ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
            (finiteCoordinateDisc j r))) ⟶
      SpecialFibreExt ell j m :=
  @AddCommGrpCat.ofHom
    (CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace ell) A) (m + 1)
      ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
        (finiteCoordinateDisc j r)))
    (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of (SpecialFibre ell j)) A) (m + 1))
    Ext.instAddCommGroup
    (CategoryTheory.Sheaf.instAddCommGroupH
      (TopCat.ConstantSheaf.sheaf (TopCat.of (SpecialFibre ell j)) A) (m + 1))
    (cohomologyEvaluation
      (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
      (fibreInclusion_isClosedMap
        (CenterPageEntrance.centerProjection ell) (finitePoint j))
      (fibreInclusion_finite_fibres
        (CenterPageEntrance.centerProjection ell) (finitePoint j))
      (TopCat.ConstantSheaf.pushforwardHom A
        (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j)))
      ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
        (finiteCoordinateDisc j r))
      (fibre_mem_preimage
        (fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
        (CenterPageEntrance.centerProjection ell) (finitePoint j)
        (map_fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
        (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr))
      (m + 1))

/-- Canonical all-positive comparison from constant-sheaf Ext on the actual coordinate-disc
preimage to its native singular cohomology. -/
def coordinateOpenExtToNative
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) (r : ℝ) :
    @AddCommGrpCat.of
        (CategoryTheory.Sheaf.H.{0}
          (TopCat.ConstantSheaf.sheaf
            (TopCat.of ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
              (finiteCoordinateDisc j r))) A) (m + 1))
        (CategoryTheory.Sheaf.instAddCommGroupH
          (TopCat.ConstantSheaf.sheaf
            (TopCat.of ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
              (finiteCoordinateDisc j r))) A) (m + 1)) ≅
      (complex ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
        (finiteCoordinateDisc j r)) A).homology (m + 1) := by
  letI : MetrizableSpace (W4W1.CenterFamily.CenterSpace ell) :=
    metrizableSpace_of_t3_secondCountable _
  letI : ChartedSpace (ℂ × ComplexPlane₂) (W4W1.CenterFamily.CenterSpace ell) :=
    W4W1.CenterFamily.chartedSpace ell
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (W4W1.CenterFamily.CenterSpace ell) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  let W := (Opens.map (CenterPageEntrance.centerProjection ell)).obj
    (finiteCoordinateDisc j r)
  letI : StronglyLocallyContractibleSpace W :=
    W.isOpen.stronglyLocallyContractibleSpace
  let hW : LocallyContractibleSpace W :=
    StronglyLocallyContractibleSpace.locallyContractible
  exact TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
    (TopCat.of W) A hW m

/-- Intrinsic constant-sheaf Ext class on the actual coordinate preimage represented by an
ambient open higher-cohomology class. -/
def coordinateIntrinsicOpenClass
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) (r : ℝ)
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace ell) A) (m + 1)
      ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
        (finiteCoordinateDisc j r))) :
    CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf
        (TopCat.of ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
          (finiteCoordinateDisc j r))) A) (m + 1) := by
  letI : MetrizableSpace (W4W1.CenterFamily.CenterSpace ell) :=
    metrizableSpace_of_t3_secondCountable _
  letI : ChartedSpace (ℂ × ComplexPlane₂) (W4W1.CenterFamily.CenterSpace ell) :=
    W4W1.CenterFamily.chartedSpace ell
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (W4W1.CenterFamily.CenterSpace ell) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  let W := (Opens.map (CenterPageEntrance.centerProjection ell)).obj
    (finiteCoordinateDisc j r)
  letI : StronglyLocallyContractibleSpace W :=
    W.isOpen.stronglyLocallyContractibleSpace
  exact intrinsicOpenClass W A (m + 1) a

/-- The fully native finite-side coordinate map.  It first compares Ext on the actual
coordinate preimage with native singular cohomology, then restricts to the finite fibre,
transports back along the explicit fibre/filling homotopy equivalence, and finally restricts to
the marked nearby torus. -/
def coordinateNativeToNearby
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) :
    @AddCommGrpCat.of
        (CategoryTheory.Sheaf.H.{0}
          (TopCat.ConstantSheaf.sheaf
            (TopCat.of ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
              (finiteCoordinateDisc j r))) A) (m + 1))
        (CategoryTheory.Sheaf.instAddCommGroupH
          (TopCat.ConstantSheaf.sheaf
            (TopCat.of ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
              (finiteCoordinateDisc j r))) A) (m + 1)) ⟶
      (complex RealTorus₄ A).homology (m + 1) := by
  let i := fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j)
  let W := (Opens.map (CenterPageEntrance.centerProjection ell)).obj
    (finiteCoordinateDisc j r)
  let hW := fibre_mem_preimage i
    (CenterPageEntrance.centerProjection ell) (finitePoint j)
    (map_fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
    (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr)
  exact (coordinateOpenExtToNative ell m j r).hom ≫
      HomologicalComplex.homologyMap
        (pullback A
          (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.induced i W hW).hom) (m + 1) ≫
      HomologicalComplex.homologyMap
        (pullback A (specialFibreFillingHomotopyEquiv ell j).invFun) (m + 1) ≫
      HomologicalComplex.homologyMap
        (pullback A (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) (m + 1)

/-- The finite-side coordinate evaluation, expressed in the fixed nearby-torus target. -/
def coordinateSpecialToNearby
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) :
    AddCommGrpCat.of
        (CategoryTheory.Sheaf.H'.{0}
          (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace ell) A) (m + 1)
          ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
            (finiteCoordinateDisc j r))) ⟶
      (complex RealTorus₄ A).homology (m + 1) :=
  coordinateSpecialEvaluation ell m j r hr ≫
    (fibreExtToFilling ell m j).hom ≫
    HomologicalComplex.homologyMap
      (pullback A (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) (m + 1)

set_option backward.isDefEq.respectTransparency false in
/-- All-degree finite-closed naturality identifies the Ext-defined finite coordinate route with
the fully native singular-cohomology route. -/
theorem coordinateSpecialToNearby_apply_eq_native
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace ell) A) (m + 1)
      ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
        (finiteCoordinateDisc j r))) :
    coordinateSpecialToNearby ell m j r hr a =
      coordinateNativeToNearby ell m j r hr
        (coordinateIntrinsicOpenClass ell m j r a) := by
  let i := fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j)
  let W := (Opens.map (CenterPageEntrance.centerProjection ell)).obj
    (finiteCoordinateDisc j r)
  let hW := fibre_mem_preimage i
    (CenterPageEntrance.centerProjection ell) (finitePoint j)
    (map_fibreInclusion (CenterPageEntrance.centerProjection ell) (finitePoint j))
    (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr)
  let hi := fibreInclusion_isClosedMap
    (CenterPageEntrance.centerProjection ell) (finitePoint j)
  let hfinite := fibreInclusion_finite_fibres
    (CenterPageEntrance.centerProjection ell) (finitePoint j)
  let f := CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.induced i W hW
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
  letI : T2Space (SpecialFibre ell j) :=
    (centralSurfaceFiniteFibreHomeomorph ell j).t2Space
  letI : SecondCountableTopology (SpecialFibre ell j) :=
    (centralSurfaceFiniteFibreHomeomorph ell j).symm.secondCountableTopology
  letI : StronglyLocallyContractibleSpace (SpecialFibre ell j) :=
    (centralSurfaceFiniteFibreHomeomorph ell j).symm.isOpenEmbedding
      |>.stronglyLocallyContractibleSpace
  letI : MetrizableSpace (SpecialFibre ell j) := by infer_instance
  let hSourceLC : LocallyContractibleSpace (SpecialFibre ell j) :=
    StronglyLocallyContractibleSpace.locallyContractible
  letI : MetrizableSpace (W4W1.CenterFamily.CenterSpace ell) :=
    metrizableSpace_of_t3_secondCountable _
  letI : ChartedSpace (ℂ × ComplexPlane₂) (W4W1.CenterFamily.CenterSpace ell) :=
    W4W1.CenterFamily.chartedSpace ell
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (W4W1.CenterFamily.CenterSpace ell) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  letI : StronglyLocallyContractibleSpace W :=
    W.isOpen.stronglyLocallyContractibleSpace
  let hTargetLC : LocallyContractibleSpace W :=
    StronglyLocallyContractibleSpace.locallyContractible
  let cSource := TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
    (TopCat.of (SpecialFibre ell j)) A hSourceLC m
  let cTarget := coordinateOpenExtToNative ell m j r
  let q := TopCat.ConstantSheafCohomology.pullback f hf hff A (m + 1)
  let s := HomologicalComplex.homologyMap (pullback A f.hom) (m + 1)
  let e := HomologicalComplex.homologyMap
    (pullback A (specialFibreFillingHomotopyEquiv ell j).invFun) (m + 1)
  let t := HomologicalComplex.homologyMap
    (pullback A (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) (m + 1)
  let aW := coordinateIntrinsicOpenClass ell m j r a
  have hnorm := canonicalConstantEvaluation_eq_intrinsicConstantPullback
    i W hW hi hfinite A (m + 1) a
  have hnat := TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular_naturality
    f hf hff A hSourceLC hTargetLC m
  have hnat_a := ConcreteCategory.congr_hom hnat aW
  have hfilling : (fibreExtToFilling ell m j).hom = cSource.hom ≫ e := by
    rfl
  change t ((fibreExtToFilling ell m j).hom
      (coordinateSpecialEvaluation ell m j r hr a)) =
    t (e (s (cTarget.hom aW)))
  rw [hfilling]
  have hnorm' : coordinateSpecialEvaluation ell m j r hr a = q aW := by
    exact hnorm
  rw [hnorm']
  exact congrArg (fun z ↦ t (e z)) hnat_a

/-- The canonical finite comparison has exactly the displayed coordinate formula. -/
theorem canonicalNeighborhoodGerm_comp_specialPullback
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) :
    canonicalNeighborhoodGermPositive
          (CenterPageEntrance.centerProjection ell) (finitePoint j) A
          (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m
          (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr) ≫
        (requiredSpecialFibreComparison ell m j).specialStalkToFilling.hom ≫
        HomologicalComplex.homologyMap
          (pullback A
            (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) (m + 1) =
      coordinateSpecialToNearby ell m j r hr := by
  have hspecial :
      (requiredSpecialFibreComparison ell m j).specialStalkToFilling.hom =
        specialStalkToFibreExt ell j m ≫ (fibreExtToFilling ell m j).hom := rfl
  have hcanonical :
      canonicalNeighborhoodGermPositive
            (CenterPageEntrance.centerProjection ell) (finitePoint j) A
            (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m
            (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr) ≫
          specialStalkToFibreExt ell j m =
        coordinateSpecialEvaluation ell m j r hr := by
    exact canonicalStalkToFibre_neighborhoodGermPositive
      (CenterPageEntrance.centerProjection ell) (finitePoint j) A
      (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m
      (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr)
  have hpost := congrArg
    (fun k ↦ k ≫ (fibreExtToFilling ell m j).hom ≫
      HomologicalComplex.homologyMap
        (pullback A
          (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) (m + 1))
    hcanonical
  simpa only [hspecial, coordinateSpecialToNearby, Category.assoc] using hpost

/-- The smallest charged compatibility obligation: equality of the regular and finite
evaluations on each sufficiently small coordinate disc.  This is not a sheaf-stalk square. -/
def RequiredCoordinateCompatibility
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind)
    (regular : RequiredRegularNearbyControl ell (m + 1) j) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r)
    (_hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    canonicalNeighborhoodGermPositive
          (CenterPageEntrance.centerProjection ell) (finitePoint j) A
          (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m
          (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr) ≫
        regularNearbyMap regular =
      coordinateSpecialToNearby ell m j r hr

/-- Purely native form of the remaining charged coordinate identity.  The all-degree
finite-closed naturality theorem proves that this is sufficient; no Ext-to-singular
compatibility remains in the field. -/
def RequiredNativeCoordinateCompatibility
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind)
    (regular : RequiredRegularNearbyControl ell (m + 1) j) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r)
    (_hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace ell) A) (m + 1)
      ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
        (finiteCoordinateDisc j r))),
    (canonicalNeighborhoodGermPositive
          (CenterPageEntrance.centerProjection ell) (finitePoint j) A
          (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m
          (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr) ≫
        regularNearbyMap regular) a =
      coordinateNativeToNearby ell m j r hr
        (coordinateIntrinsicOpenClass ell m j r a)

/-- The controlled regular-side map expressed through the compatible neighborhood evaluation
that defines the puncture-stalk isomorphism. -/
def evaluatedRegularNearbyMap
    {ell : ℤ} {m : ℕ} {j : Elliptic.Kind}
    (regular : RequiredRegularNearbyControl ell (m + 1) j)
    (D : CharacterizedRegularNearbyEvaluation regular) :
    TopCat.Presheaf.stalk (R ell (m + 1)).obj (finitePoint j) ⟶
      (complex RealTorus₄ A).homology (m + 1) :=
  TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
      (R ell (m + 1)).obj (finitePoint j) regular.Invariants
      (pullbackNearbyEvaluation regularOpen (R ell (m + 1)) (finitePoint j)
        regular.Invariants (D.evaluation.precomp (pushedRegularComparisonHom regular))) ≫
    regular.invariantsToNearby

/-- The canonical actual higher-direct-image section represented by an Ext class on a finite
coordinate disc. -/
def coordinateHigherDirectImageSection
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) (r : ℝ) :
    AddCommGrpCat.of
        (CategoryTheory.Sheaf.H'.{0}
          (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace ell) A) (m + 1)
          ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
            (finiteCoordinateDisc j r))) ⟶
      (R ell (m + 1)).obj.obj (Opposite.op (finiteCoordinateDisc j r)) :=
  canonicalDerivedNeighborhoodSectionPositive
    (CenterPageEntrance.centerProjection ell)
    (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m
    (finiteCoordinateDisc j r)

/-- Section-level regular coordinate evaluation: take the canonical actual section, restrict it
to the regular locus, apply the geometric-model comparison, evaluate the punctured section, and
include the resulting local invariant in native nearby cohomology. -/
def evaluatedCoordinateSectionToNearby
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (regular : RequiredRegularNearbyControl ell (m + 1) j)
    (D : CharacterizedRegularNearbyEvaluation regular) :
    AddCommGrpCat.of
        (CategoryTheory.Sheaf.H'.{0}
          (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace ell) A) (m + 1)
          ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
            (finiteCoordinateDisc j r))) ⟶
      (complex RealTorus₄ A).homology (m + 1) :=
  coordinateHigherDirectImageSection ell m j r ≫
    ((nearbyRestrictionUnit regularOpen).app (R ell (m + 1))).hom.app
      (Opposite.op (finiteCoordinateDisc j r)) ≫
    (pushedRegularComparisonHom regular).app
      (Opposite.op (finiteCoordinateDisc j r)) ≫
    D.evaluation.app
      ⟨finiteCoordinateDisc j r, finitePoint_mem_finiteCoordinateDisc j hr⟩ ≫
    regular.invariantsToNearby

set_option backward.isDefEq.respectTransparency false in
/-- The abstract controlled map is the evaluated map when the puncture isomorphism retains its
constructive neighborhood-evaluation characterization. -/
theorem regularNearbyMap_eq_evaluated
    {ell : ℤ} {m : ℕ} {j : Elliptic.Kind}
    (regular : RequiredRegularNearbyControl ell (m + 1) j)
    (D : CharacterizedRegularNearbyEvaluation regular) :
    regularNearbyMap regular = evaluatedRegularNearbyMap regular D := by
  rw [regularNearbyMap, D.iso_hom]
  have h := nearbyStalkUnit_comp_map_comp_stalkMap
    regularOpen (R ell (m + 1)) (finitePoint j) regular.Invariants
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      regular.RegularModel).obj
    (pushedRegularComparisonHom regular) D.evaluation
  have hpost := congrArg (fun k ↦ k ≫ regular.invariantsToNearby) h
  simpa only [finiteNearbyUnit, pushedRegularComparisonHom, evaluatedRegularNearbyMap,
    Category.assoc] using hpost

set_option backward.isDefEq.respectTransparency false in
/-- A normalized Ext neighborhood germ evaluated by the constructive nearby map is literally
the evaluation of its canonical actual higher-direct-image section on that neighborhood. -/
theorem canonicalNeighborhoodGerm_comp_evaluatedRegularNearbyMap
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (regular : RequiredRegularNearbyControl ell (m + 1) j)
    (D : CharacterizedRegularNearbyEvaluation regular) :
    canonicalNeighborhoodGermPositive
          (CenterPageEntrance.centerProjection ell) (finitePoint j) A
          (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m
          (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr) ≫
        evaluatedRegularNearbyMap regular D =
      evaluatedCoordinateSectionToNearby ell m j r hr regular D := by
  let U := finiteCoordinateDisc j r
  let hx := finitePoint_mem_finiteCoordinateDisc j hr
  let S := coordinateHigherDirectImageSection ell m j r
  let g := pushedRegularComparisonHom regular
  have hsection := canonicalDerivedNeighborhoodSectionPositive_comp_germ
    (CenterPageEntrance.centerProjection ell) (finitePoint j)
    (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m U hx
  change
    coordinateHigherDirectImageSection ell m j r ≫
        (R ell (m + 1)).presheaf.germ (finiteCoordinateDisc j r)
          (finitePoint j) (finitePoint_mem_finiteCoordinateDisc j hr) =
      canonicalNeighborhoodGermPositive
        (CenterPageEntrance.centerProjection ell) (finitePoint j) A
        (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m
        (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr)
    at hsection
  have heval := germ_nearbyStalkUnit_comp_map_comp_stalkMap
    regularOpen (R ell (m + 1)) (finitePoint j) regular.Invariants
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      regular.RegularModel).obj g D.evaluation U hx
  have hmap := nearbyStalkUnit_comp_map_comp_stalkMap
    regularOpen (R ell (m + 1)) (finitePoint j) regular.Invariants
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      regular.RegularModel).obj g D.evaluation
  rw [← hsection]
  unfold evaluatedRegularNearbyMap evaluatedCoordinateSectionToNearby
  rw [← hmap]
  have hprepost := congrArg
    (fun k ↦ S ≫ k ≫ regular.invariantsToNearby) heval
  simpa only [S, g, U, hx, coordinateHigherDirectImageSection,
    Category.assoc] using hprepost

/-- Exact residual identity after eliminating the arbitrary puncture isomorphism in favor of
its compatible neighborhood evaluation.  Unlike a same-neighborhood section formula, this is
honest for a sheafified higher direct image: an Ext neighborhood class canonically gives a
stalk germ, but need only acquire a sheaf-section representative after further shrinking. -/
def RequiredEvaluatedNativeCoordinateCompatibility
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind)
    (regular : RequiredRegularNearbyControl ell (m + 1) j)
    (D : CharacterizedRegularNearbyEvaluation regular) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r)
    (_hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace ell) A) (m + 1)
      ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
        (finiteCoordinateDisc j r))),
    (canonicalNeighborhoodGermPositive
          (CenterPageEntrance.centerProjection ell) (finitePoint j) A
          (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m
          (finiteCoordinateDisc j r) (finitePoint_mem_finiteCoordinateDisc j hr) ≫
        evaluatedRegularNearbyMap regular D) a =
      coordinateNativeToNearby ell m j r hr
        (coordinateIntrinsicOpenClass ell m j r a)

/-- Fully section-level residual identity.  Every term now lives on one explicit coordinate
disc: the actual higher-direct-image section, the open restriction, the canonical regular
comparison, the punctured-section evaluation, and the native finite pullback. -/
def RequiredSectionNativeCoordinateCompatibility
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind)
    (regular : RequiredRegularNearbyControl ell (m + 1) j)
    (D : CharacterizedRegularNearbyEvaluation regular) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r)
    (_hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace ell) A) (m + 1)
      ((Opens.map (CenterPageEntrance.centerProjection ell)).obj
        (finiteCoordinateDisc j r))),
    evaluatedCoordinateSectionToNearby ell m j r hr regular D a =
      coordinateNativeToNearby ell m j r hr
        (coordinateIntrinsicOpenClass ell m j r a)

/-- The actual-section coordinate identity supplies the evaluation-characterized stalk
identity. -/
theorem evaluatedNativeCoordinateCompatibility_of_section
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind)
    (regular : RequiredRegularNearbyControl ell (m + 1) j)
    (D : CharacterizedRegularNearbyEvaluation regular)
    (hlocal : RequiredSectionNativeCoordinateCompatibility ell m j regular D) :
    RequiredEvaluatedNativeCoordinateCompatibility ell m j regular D := by
  intro r hr hradius a
  rw [canonicalNeighborhoodGerm_comp_evaluatedRegularNearbyMap]
  exact hlocal r hr hradius a

/-- The evaluation-characterized coordinate identity implies the former native coordinate
obligation. -/
theorem nativeCoordinateCompatibility_of_evaluation
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind)
    (regular : RequiredRegularNearbyControl ell (m + 1) j)
    (D : CharacterizedRegularNearbyEvaluation regular)
    (hlocal : RequiredEvaluatedNativeCoordinateCompatibility ell m j regular D) :
    RequiredNativeCoordinateCompatibility ell m j regular := by
  intro r hr hradius a
  rw [regularNearbyMap_eq_evaluated regular D]
  exact hlocal r hr hradius a

/-- The native coordinate identity implies the Ext-form coordinate identity by the proved
all-degree finite-closed naturality square. -/
theorem coordinateCompatibility_of_native
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind)
    (regular : RequiredRegularNearbyControl ell (m + 1) j)
    (hnative : RequiredNativeCoordinateCompatibility ell m j regular) :
    RequiredCoordinateCompatibility ell m j regular := by
  intro r hr hradius
  ext a
  exact (hnative r hr hradius a).trans
    (coordinateSpecialToNearby_apply_eq_native ell m j r hr a).symm

/-- Coordinate compatibility on the cofinal finite-disc basis implies the full open-unit versus
filling-pullback square. -/
theorem compatibility_of_coordinate
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind)
    (regular : RequiredRegularNearbyControl ell (m + 1) j)
    (hcoordinate : RequiredCoordinateCompatibility ell m j regular) :
    regularNearbyMap regular =
      (requiredSpecialFibreComparison ell m j).specialStalkToFilling.hom ≫
        HomologicalComplex.homologyMap
          (pullback A
            (ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j))) (m + 1) := by
  apply canonicalNeighborhoodGermPositive_hom_ext_of_cofinal
    (CenterPageEntrance.centerProjection ell) (finitePoint j) A
    (injectiveResolution (CenterPageEntrance.integralCoefficients ell)) m
  intro U hjU
  obtain ⟨r, hr, hradius, hrU⟩ := exists_finiteCoordinateDisc_subset j U hjU
  refine ⟨finiteCoordinateDisc j r, hrU,
    finitePoint_mem_finiteCoordinateDisc j hr, ?_⟩
  rw [hcoordinate r hr hradius.le,
    canonicalNeighborhoodGerm_comp_specialPullback]

/-- Degree-two sheaf links plus the local coordinate identity replace the formerly global
compatibility field. -/
structure RequiredDegreeTwoCoordinateLinks (ell : ℤ) (j : Elliptic.Kind) where
  sheaf : RequiredDegreeTwoSheafLinks ell j
  coordinate : RequiredCoordinateCompatibility ell 1 j (degreeTwoControl sheaf)

/-- Degree-three analogue of `RequiredDegreeTwoCoordinateLinks`. -/
structure RequiredDegreeThreeCoordinateLinks (ell : ℤ) (j : Elliptic.Kind) where
  sheaf : RequiredDegreeThreeSheafLinks ell j
  coordinate : RequiredCoordinateCompatibility ell 2 j (degreeThreeControl sheaf)

/-- Degree-two links with only the fully native charged coordinate identity left as a field. -/
structure RequiredDegreeTwoNativeCoordinateLinks (ell : ℤ) (j : Elliptic.Kind) where
  sheaf : RequiredDegreeTwoSheafLinks ell j
  coordinate : RequiredNativeCoordinateCompatibility ell 1 j (degreeTwoControl sheaf)

/-- Degree-three links with only the fully native charged coordinate identity left as a field. -/
structure RequiredDegreeThreeNativeCoordinateLinks (ell : ℤ) (j : Elliptic.Kind) where
  sheaf : RequiredDegreeThreeSheafLinks ell j
  coordinate : RequiredNativeCoordinateCompatibility ell 2 j (degreeThreeControl sheaf)

/-- Degree-two final data retaining the compatible radius/neighborhood evaluation that
constructs the puncture-stalk isomorphism. -/
structure RequiredDegreeTwoEvaluatedNativeLinks (ell : ℤ) (j : Elliptic.Kind) where
  sheaf : RequiredDegreeTwoSheafLinks ell j
  evaluation : CharacterizedRegularNearbyEvaluation (degreeTwoControl sheaf)
  coordinate : RequiredEvaluatedNativeCoordinateCompatibility ell 1 j
    (degreeTwoControl sheaf) evaluation

/-- Degree-three analogue of `RequiredDegreeTwoEvaluatedNativeLinks`. -/
structure RequiredDegreeThreeEvaluatedNativeLinks (ell : ℤ) (j : Elliptic.Kind) where
  sheaf : RequiredDegreeThreeSheafLinks ell j
  evaluation : CharacterizedRegularNearbyEvaluation (degreeThreeControl sheaf)
  coordinate : RequiredEvaluatedNativeCoordinateCompatibility ell 2 j
    (degreeThreeControl sheaf) evaluation

/-- Degree-two links whose only compatibility field is the actual-section identity on each
coordinate disc. -/
structure RequiredDegreeTwoSectionEvaluatedLinks (ell : ℤ) (j : Elliptic.Kind) where
  sheaf : RequiredDegreeTwoSheafLinks ell j
  evaluation : CharacterizedRegularNearbyEvaluation (degreeTwoControl sheaf)
  coordinate : RequiredSectionNativeCoordinateCompatibility ell 1 j
    (degreeTwoControl sheaf) evaluation

/-- Degree-three actual-section analogue. -/
structure RequiredDegreeThreeSectionEvaluatedLinks (ell : ℤ) (j : Elliptic.Kind) where
  sheaf : RequiredDegreeThreeSheafLinks ell j
  evaluation : CharacterizedRegularNearbyEvaluation (degreeThreeControl sheaf)
  coordinate : RequiredSectionNativeCoordinateCompatibility ell 2 j
    (degreeThreeControl sheaf) evaluation

/-- Assemble the old degree-two final-link interface from the strictly smaller coordinate
obligation. -/
def degreeTwoFinalLinks {ell : ℤ} {j : Elliptic.Kind}
    (h : RequiredDegreeTwoCoordinateLinks ell j) :
    RequiredDegreeTwoFinalLinks ell j where
  sheaf := h.sheaf
  compatibility := compatibility_of_coordinate ell 1 j
    (degreeTwoControl h.sheaf) h.coordinate

/-- Assemble the old degree-three final-link interface from the coordinate obligation. -/
def degreeThreeFinalLinks {ell : ℤ} {j : Elliptic.Kind}
    (h : RequiredDegreeThreeCoordinateLinks ell j) :
    RequiredDegreeThreeFinalLinks ell j where
  sheaf := h.sheaf
  compatibility := compatibility_of_coordinate ell 2 j
    (degreeThreeControl h.sheaf) h.coordinate

/-- Assemble all degree-two final links from the native coordinate seam. -/
def degreeTwoFinalLinksOfNative {ell : ℤ} {j : Elliptic.Kind}
    (h : RequiredDegreeTwoNativeCoordinateLinks ell j) :
    RequiredDegreeTwoFinalLinks ell j :=
  degreeTwoFinalLinks
    { sheaf := h.sheaf
      coordinate := coordinateCompatibility_of_native ell 1 j
        (degreeTwoControl h.sheaf) h.coordinate }

/-- Assemble all degree-three final links from the native coordinate seam. -/
def degreeThreeFinalLinksOfNative {ell : ℤ} {j : Elliptic.Kind}
    (h : RequiredDegreeThreeNativeCoordinateLinks ell j) :
    RequiredDegreeThreeFinalLinks ell j :=
  degreeThreeFinalLinks
    { sheaf := h.sheaf
      coordinate := coordinateCompatibility_of_native ell 2 j
        (degreeThreeControl h.sheaf) h.coordinate }

/-- Assemble all degree-two final links from a constructively characterized puncture
evaluation and the resulting native coordinate identity. -/
def degreeTwoFinalLinksOfEvaluation {ell : ℤ} {j : Elliptic.Kind}
    (h : RequiredDegreeTwoEvaluatedNativeLinks ell j) :
    RequiredDegreeTwoFinalLinks ell j :=
  degreeTwoFinalLinksOfNative
    { sheaf := h.sheaf
      coordinate := nativeCoordinateCompatibility_of_evaluation ell 1 j
        (degreeTwoControl h.sheaf) h.evaluation h.coordinate }

/-- Degree-three assembly from a characterized puncture evaluation. -/
def degreeThreeFinalLinksOfEvaluation {ell : ℤ} {j : Elliptic.Kind}
    (h : RequiredDegreeThreeEvaluatedNativeLinks ell j) :
    RequiredDegreeThreeFinalLinks ell j :=
  degreeThreeFinalLinksOfNative
    { sheaf := h.sheaf
      coordinate := nativeCoordinateCompatibility_of_evaluation ell 2 j
        (degreeThreeControl h.sheaf) h.evaluation h.coordinate }

/-- Final degree-two assembly from the actual-section coordinate identity. -/
def degreeTwoFinalLinksOfSectionEvaluation {ell : ℤ} {j : Elliptic.Kind}
    (h : RequiredDegreeTwoSectionEvaluatedLinks ell j) :
    RequiredDegreeTwoFinalLinks ell j :=
  degreeTwoFinalLinksOfEvaluation
    { sheaf := h.sheaf
      evaluation := h.evaluation
      coordinate := evaluatedNativeCoordinateCompatibility_of_section ell 1 j
        (degreeTwoControl h.sheaf) h.evaluation h.coordinate }

/-- Final degree-three assembly from the actual-section coordinate identity. -/
def degreeThreeFinalLinksOfSectionEvaluation {ell : ℤ} {j : Elliptic.Kind}
    (h : RequiredDegreeThreeSectionEvaluatedLinks ell j) :
    RequiredDegreeThreeFinalLinks ell j :=
  degreeThreeFinalLinksOfEvaluation
    { sheaf := h.sheaf
      evaluation := h.evaluation
      coordinate := evaluatedNativeCoordinateCompatibility_of_section ell 2 j
        (degreeThreeControl h.sheaf) h.evaluation h.coordinate }

end W4W1.CenterHigherNearbyCompatibility
