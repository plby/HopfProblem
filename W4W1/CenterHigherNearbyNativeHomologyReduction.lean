/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterHigherNearbyRelativeFrameReduction
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.HomeomorphCoordinates

/-!
# Native-homology reduction for the zero-center radius comparison

This CHARGED application owner expresses the remaining normalized native-coordinate identity in
terms of one explicit equality between the integral singular-homology maps of the coherently
marked regular-fibre route and the finite central route. It proves the cohomological reduction by
Kronecker naturality and the live cover-stalk, relative-frame, and finite-route comparisons.

It does not prove the required geometric homology-map equality, construct the route homotopy,
compute a Leray page or differential, or establish a world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 10000000

noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.HomeomorphCoordinates

namespace W4W1.CenterHigherNearbyNativeRadius

open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherNearbyCompatibility
open W4W1.CenterHigherNearbyRegularRadiusBridge
open W4W1.CenterPuncturedRadiusSections
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherProductConstancy
open W4W1.CenterRegularLocalProductZero

/-- The inverse coherent marking, with the exact continuous-map normalization used by the
marked regular-fibre inclusion. -/
def coherentMarkingInverseContinuousMap
    (b : W4W1.CenterRegularLocalProductZero.Regular)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : W4W1.CenterRegularLocalProductZero.D.baseQuotient z =
      W4W1.CenterRegularLocalProductZero.quotientPoint b) :
    C(RealTorus₄, Fibre b) :=
  ⟨(W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph
      b z hz).symm,
    (W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph
      b z hz).symm.continuous⟩

/-- A regular fibre included in the radius preimage and parameterized by any displayed
coherent lift over that fibre. -/
def markedRegularFibreIntoCoordinatePreimageAt
    (j : Elliptic.Kind) (r : ℝ) (base : RadiusLiftedOpen j r)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : W4W1.CenterRegularLocalProductZero.D.baseQuotient z =
      W4W1.CenterRegularLocalProductZero.quotientPoint
        (W4W1.CenterRegularHigherComparison.coverProjection base.1)) :
    C(RealTorus₄,
      (Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r)) :=
  (regularFibreIntoCoordinatePreimage j r base).comp
    (coherentMarkingInverseContinuousMap
      (W4W1.CenterRegularHigherComparison.coverProjection base.1) z hz)

/-- Exact smallest geometric remainder: equality of the native-marked regular and finite-route
degree-`q+1` integral homology maps into the literal radius preimage. -/
def RequiredRadiusNativeHomologyMapIdentity
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (base : RadiusLiftedOpen j r)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : W4W1.CenterRegularLocalProductZero.D.baseQuotient z =
      W4W1.CenterRegularLocalProductZero.quotientPoint
        (W4W1.CenterRegularHigherComparison.coverProjection base.1)) : Prop :=
  SingularMayerVietoris.singularHomologyMap
      (markedRegularFibreIntoCoordinatePreimageAt j r base z hz) (q + 1) =
    SingularMayerVietoris.singularHomologyMap
      (finiteRouteIntoCoordinatePreimage j r hr) (q + 1)

/-- The source-lift marking used by the radius owner is the corresponding explicitly marked
regular-fibre inclusion. -/
theorem markedRegularFibreIntoCoordinatePreimage_eq_comp
    (j : Elliptic.Kind) (r : ℝ) (base : RadiusLiftedOpen j r) :
    markedRegularFibreIntoCoordinatePreimage j r base =
      (regularFibreIntoCoordinatePreimage j r base).comp
        (coherentMarkingInverseContinuousMap
          (W4W1.CenterRegularHigherComparison.coverProjection base.1)
          (sourceLift base.1) (sourceLift_baseQuotient base.1)) := by
  rfl

/-- Pulling a fibre class back along the inverse coherent marking and then taking the fixed
torus coordinate is the original fibre coordinate. -/
theorem nativePullback_coherentMarkingInverse_comp_torusEvaluation
    (q : ℕ) (b : W4W1.CenterRegularLocalProductZero.Regular)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : W4W1.CenterRegularLocalProductZero.D.baseQuotient z =
      W4W1.CenterRegularLocalProductZero.quotientPoint b) :
    HomologicalComplex.homologyMap
        (pullback Coeff (coherentMarkingInverseContinuousMap b z hz)) (q + 1) ≫
      torusNativeToDual q = fibreNativeToDual q b z hz := by
  rw [fibreNativeToDual_eq_coordinateEvaluation]
  apply W4W1.CenterRegularHigherProductConstancy.coordinateEvaluationPositive_pullback
  intro c
  change SingularMayerVietoris.singularHomologyMap
      (coherentMarkingInverseContinuousMap b z hz) (q + 1) c =
    (homologyCoordinates q b z hz).symm c
  apply (homologyCoordinates q b z hz).injective
  rw [LinearEquiv.apply_symm_apply]
  change SingularMayerVietoris.singularHomologyMap
      (coherentMarkingContinuousMap b z hz) (q + 1)
        (SingularMayerVietoris.singularHomologyMap
          (coherentMarkingInverseContinuousMap b z hz) (q + 1) c) = c
  rw [← LinearMap.comp_apply,
    ← PeriodTorusHigherHomology.singularHomologyMap_comp]
  have hcomp :
      (coherentMarkingContinuousMap b z hz).comp
          (coherentMarkingInverseContinuousMap b z hz) =
        ContinuousMap.id RealTorus₄ := by
    ext x
    exact (W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph
      b z hz).apply_symm_apply x
  rw [hcomp, PeriodTorusHigherHomology.singularHomologyMap_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The native fibre coordinate of a class pulled back from the radius preimage is its fixed
torus coordinate after pullback along the marked regular-fibre inclusion. -/
theorem fibreNativeValue_eq_markedPullback_torusValue
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (base : RadiusLiftedOpen j r)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : W4W1.CenterRegularLocalProductZero.D.baseQuotient z =
      W4W1.CenterRegularLocalProductZero.quotientPoint
        (W4W1.CenterRegularHigherComparison.coverProjection base.1))
    (alpha : (complex
      ((Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r)) Coeff).homology (q + 1)) :
    fibreNativeToDual q
        (W4W1.CenterRegularHigherComparison.coverProjection base.1) z hz
        (HomologicalComplex.homologyMap
          (pullback Coeff (regularFibreIntoCoordinatePreimage j r base)) (q + 1) alpha) =
      torusNativeToDual q
        (HomologicalComplex.homologyMap
          (pullback Coeff
            (markedRegularFibreIntoCoordinatePreimageAt j r base z hz))
          (q + 1) alpha) := by
  have heval := ConcreteCategory.congr_hom
    (nativePullback_coherentMarkingInverse_comp_torusEvaluation q
      (W4W1.CenterRegularHigherComparison.coverProjection base.1)
      z hz)
    (HomologicalComplex.homologyMap
      (pullback Coeff (regularFibreIntoCoordinatePreimage j r base)) (q + 1) alpha)
  simp only [ConcreteCategory.comp_apply] at heval
  rw [heval.symm]
  rw [markedRegularFibreIntoCoordinatePreimageAt,
    pullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The displayed finite-side composite is the single native pullback along the literal finite
route into the coordinate preimage. -/
theorem coordinateNativeToNearby_eq_finiteRoutePullback
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (alpha : (complex
      ((Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r)) Coeff).homology (q + 1)) :
    coordinateNativeToNearby 0 q j r hr
        ((coordinateOpenExtToNative 0 q j r).inv alpha) =
      HomologicalComplex.homologyMap
        (pullback Coeff (finiteRouteIntoCoordinatePreimage j r hr)) (q + 1) alpha := by
  simp only [coordinateNativeToNearby, Iso.inv_hom_id_apply,
    finiteRouteIntoCoordinatePreimage, pullback_comp,
    HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The all-degree normalized radius native-coordinate field follows from exactly one geometric
homology-map identity.  This is the final adapter used in degrees one, two, and three. -/
theorem normalizedRadiusNativeCoordinateIdentity_of_homologyMapIdentity
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hgeom : RequiredRadiusNativeHomologyMapIdentity q j r hr
      (normalizedRadiusBase j r hr hrsmall)
      (normalizedRadiusNativePoint j r hr)
      (by
        obtain ⟨h, hframe, _hcomm⟩ :=
          exists_freeCoverLift_normalizedRadiusBase_eq_smul_native_commute
            j r hr hrsmall
        calc
          W4W1.CenterRegularLocalProductZero.D.baseQuotient
                (normalizedRadiusNativePoint j r hr) =
              W4W1.CenterRegularLocalProductZero.D.baseQuotient
                (h • normalizedRadiusNativePoint j r hr) :=
            (covering.map_smul h).symm
          _ = W4W1.CenterRegularLocalProductZero.D.baseQuotient
                (sourceLift (normalizedRadiusBase j r hr hrsmall).1) :=
            congrArg W4W1.CenterRegularLocalProductZero.D.baseQuotient hframe.symm
          _ = W4W1.CenterRegularLocalProductZero.quotientPoint
                (W4W1.CenterRegularHigherComparison.coverProjection
                  (normalizedRadiusBase j r hr hrsmall).1) :=
            sourceLift_baseQuotient (normalizedRadiusBase j r hr hrsmall).1)) :
    RequiredRadiusNativeCoordinateIdentity q j r hr hrsmall
      (normalizedRadiusBase j r hr hrsmall)
      (normalizedRadiusComponentStabilizer j r hr hrsmall) := by
  let base := normalizedRadiusBase j r hr hrsmall
  let H := normalizedRadiusComponentStabilizer j r hr hrsmall
  let z := normalizedRadiusNativePoint j r hr
  let hz : W4W1.CenterRegularLocalProductZero.D.baseQuotient z =
      W4W1.CenterRegularLocalProductZero.quotientPoint
        (W4W1.CenterRegularHigherComparison.coverProjection base.1) := by
    obtain ⟨h, hframe, _hcomm⟩ :=
      exists_freeCoverLift_normalizedRadiusBase_eq_smul_native_commute j r hr hrsmall
    calc
      W4W1.CenterRegularLocalProductZero.D.baseQuotient z =
          W4W1.CenterRegularLocalProductZero.D.baseQuotient (h • z) :=
        (covering.map_smul h).symm
      _ = W4W1.CenterRegularLocalProductZero.D.baseQuotient (sourceLift base.1) :=
        congrArg W4W1.CenterRegularLocalProductZero.D.baseQuotient hframe.symm
      _ = W4W1.CenterRegularLocalProductZero.quotientPoint
          (W4W1.CenterRegularHigherComparison.coverProjection base.1) :=
        sourceLift_baseQuotient base.1
  intro a
  let aW := coordinateIntrinsicOpenClass 0 q j r a
  let alpha := (coordinateOpenExtToNative 0 q j r).hom aW
  have hbridge := radiusSectionEvaluation_comparedCoordinateSection_val
    q j hr hrsmall base H (coordinateHigherDirectImageSection 0 q j r a)
  change
    (radiusSectionEvaluation (q + 1) j hr hrsmall base H
      (comparedCoordinateSection q j r
        (coordinateHigherDirectImageSection 0 q j r a))).1 =
      coordinateCoverStalkValue q j r base a at hbridge
  calc
    (radiusSectionEvaluation (q + 1) j hr hrsmall base H
        (comparedCoordinateSection q j r
          (coordinateHigherDirectImageSection 0 q j r a))).1 =
        coordinateCoverStalkValue q j r base a := hbridge
    _ = coordinateRegularNativeValue q j r base a :=
      coordinateCoverStalkValue_eq_coordinateRegularNativeValue q j r base a
    _ = fibreNativeToDual q
          (W4W1.CenterRegularHigherComparison.coverProjection base.1) z hz
          (HomologicalComplex.homologyMap
            (pullback Coeff (regularFibreIntoCoordinatePreimage j r base))
            (q + 1) alpha) := by
      exact normalizedCoordinateRegularNativeValue_eq_nativePoint q j r hr hrsmall a
    _ = torusNativeToDual q
          (HomologicalComplex.homologyMap
            (pullback Coeff
              (markedRegularFibreIntoCoordinatePreimageAt j r base z hz))
            (q + 1) alpha) :=
      fibreNativeValue_eq_markedPullback_torusValue q j r base z hz alpha
    _ = torusNativeToDual q
          (HomologicalComplex.homologyMap
            (pullback Coeff (finiteRouteIntoCoordinatePreimage j r hr))
            (q + 1) alpha) := by
      have hpull := pullback_comp_coordinateEvaluationPositive_eq_of_homologyMap_eq
        q
        (markedRegularFibreIntoCoordinatePreimageAt j r base z hz)
        (finiteRouteIntoCoordinatePreimage j r hr)
        (LinearEquiv.refl ℤ (W4W1.CenterRegularHigherMonodromy.FibreHomology (q + 1)))
        hgeom
      exact ConcreteCategory.congr_hom hpull alpha
    _ = torusNativeToDual q (coordinateNativeToNearby 0 q j r hr aW) := by
      have hfinite := coordinateNativeToNearby_eq_finiteRoutePullback q j r hr alpha
      have hainv : (coordinateOpenExtToNative 0 q j r).inv alpha = aW := by
        simp only [alpha, Iso.hom_inv_id_apply]
      rw [hainv] at hfinite
      exact congrArg (torusNativeToDual q) hfinite.symm

end W4W1.CenterHigherNearbyNativeRadius
