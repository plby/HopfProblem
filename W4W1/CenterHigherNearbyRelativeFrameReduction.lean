/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterHigherNearbyNativeReduction
import W4W1.CenterRelativeFrameInvariant
import W4W1.CenterNormalizedPunctureMonodromy

/-!
# Removing the relative frame from normalized native coordinates

This CHARGED application adapter proves that changing the coherent regular-fibre marking by a
deck frame centralizing the local elliptic generator does not change a local-invariant native
coordinate. It applies that statement to the normalized radius base and native attaching lift,
using the actual cover-stalk/native-coordinate comparison and the normalized puncture-monodromy
frame.

It does not compute the resulting native homology coordinate, construct a nonzero radius output,
calculate a Leray page or differential, or prove a world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 3000000

noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicTopology.SingularCochains

namespace W4W1.CenterHigherNearbyNativeRadius

open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterHigherNearbyCompatibility
open W4W1.CenterHigherNearbyRegularRadiusBridge
open W4W1.CenterPuncturedRadiusSections
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherMonodromy
open W4W1.CenterRegularHigherNearbyModels
open W4W1.CenterRegularLocalProductZero
open W4W1.CenterRelativeFrameInvariant

/-- Changing the coherent marking by a frame centralizing the local elliptic generator does not
change a local-invariant native coordinate. -/
theorem coordinateRegularNativeValue_eq_of_relativeFrame
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (base : RadiusLiftedOpen j r)
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) Coeff) (q + 1)
      ((Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r)))
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z =
      quotientPoint (W4W1.CenterRegularHigherComparison.coverProjection base.1))
    (h : SpecialPeriods.TriangleGroup)
    (hframe : sourceLift base.1 = h • z)
    (hcomm : Commute h (SpecialPeriods.Triangle.ellipticGenerator j))
    (phi : LocalInvariantCoefficients (q + 1) j)
    (hphi : phi.1 = coordinateRegularNativeValue q j r base a) :
    coordinateRegularNativeValue q j r base a =
      fibreNativeToDual q
        (W4W1.CenterRegularHigherComparison.coverProjection base.1) z hz
        (HomologicalComplex.homologyMap
          (pullback Coeff (regularFibreIntoCoordinatePreimage j r base)) (q + 1)
          ((coordinateOpenExtToNative 0 q j r).hom
            (coordinateIntrinsicOpenClass 0 q j r a))) := by
  let b := W4W1.CenterRegularHigherComparison.coverProjection base.1
  let alpha := HomologicalComplex.homologyMap
    (pullback Coeff (regularFibreIntoCoordinatePreimage j r base)) (q + 1)
    ((coordinateOpenExtToNative 0 q j r).hom
      (coordinateIntrinsicOpenClass 0 q j r a))
  obtain ⟨g, hg, hgphi⟩ :=
    exists_freeWord_relativeFrame_inv_fixed_localInvariant (q + 1) j h hcomm phi
  have hdeck := fibreNativeToDual_sourceFree_deck_apply q b
    (sourceLift base.1) (sourceLift_baseQuotient base.1) g alpha
  have hpoint : PeriodFamily.Meridians.sourceFreeTriangleHom g • sourceLift base.1 = z := by
    rw [hg, hframe, inv_smul_smul]
  have hsource :
      fibreNativeToDual q b (sourceLift base.1) (sourceLift_baseQuotient base.1) alpha =
        coordinateRegularNativeValue q j r base a := by
    rfl
  rw [hsource] at hdeck
  subst z
  have hdeck' :
      fibreNativeToDual q b
          (PeriodFamily.Meridians.sourceFreeTriangleHom g • sourceLift base.1) hz alpha =
        regularCohomologyRepresentation (q + 1) g
          (coordinateRegularNativeValue q j r base a) := by
    exact hdeck
  have hfix : regularCohomologyRepresentation (q + 1) g
      (coordinateRegularNativeValue q j r base a) =
        coordinateRegularNativeValue q j r base a := by
    rw [← hphi, hgphi]
  exact (hdeck'.trans hfix).symm

/-- For the normalized radius base, the coherent source-lift coordinate is the same as the
coordinate obtained from the native attaching lift. -/
theorem normalizedCoordinateRegularNativeValue_eq_nativePoint
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (a : CategoryTheory.Sheaf.H'.{0}
      (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0) Coeff) (q + 1)
      ((Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r))) :
    coordinateRegularNativeValue q j r
        (normalizedRadiusBase j r hr hrsmall) a =
      fibreNativeToDual q
        (W4W1.CenterRegularHigherComparison.coverProjection
          (normalizedRadiusBase j r hr hrsmall).1)
        (normalizedRadiusNativePoint j r hr)
        (by
          obtain ⟨h, hframe, _hcomm⟩ :=
            exists_freeCoverLift_normalizedRadiusBase_eq_smul_native_commute
              j r hr hrsmall
          calc
            D.baseQuotient (normalizedRadiusNativePoint j r hr) =
                D.baseQuotient (h • normalizedRadiusNativePoint j r hr) :=
              (covering.map_smul h).symm
            _ = D.baseQuotient
                (sourceLift (normalizedRadiusBase j r hr hrsmall).1) :=
              congrArg D.baseQuotient hframe.symm
            _ = quotientPoint
                (W4W1.CenterRegularHigherComparison.coverProjection
                  (normalizedRadiusBase j r hr hrsmall).1) :=
              sourceLift_baseQuotient (normalizedRadiusBase j r hr hrsmall).1)
        (HomologicalComplex.homologyMap
          (pullback Coeff
            (regularFibreIntoCoordinatePreimage j r
              (normalizedRadiusBase j r hr hrsmall))) (q + 1)
          ((coordinateOpenExtToNative 0 q j r).hom
            (coordinateIntrinsicOpenClass 0 q j r a))) := by
  let base := normalizedRadiusBase j r hr hrsmall
  let H := normalizedRadiusComponentStabilizer j r hr hrsmall
  let phi : LocalInvariantCoefficients (q + 1) j :=
    radiusSectionEvaluation (q + 1) j hr hrsmall base H
      (comparedCoordinateSection q j r
        (coordinateHigherDirectImageSection 0 q j r a))
  have hbridge := radiusSectionEvaluation_comparedCoordinateSection_val
    q j hr hrsmall base H (coordinateHigherDirectImageSection 0 q j r a)
  have hphi : phi.1 = coordinateRegularNativeValue q j r base a := by
    change coordinateCoverStalkValue q j r base a = _ at hbridge
    exact hbridge.trans (coordinateCoverStalkValue_eq_coordinateRegularNativeValue q j r base a)
  obtain ⟨h, hframe, hcomm⟩ :=
    exists_freeCoverLift_normalizedRadiusBase_eq_smul_native_commute j r hr hrsmall
  let hz : D.baseQuotient (normalizedRadiusNativePoint j r hr) =
      quotientPoint (W4W1.CenterRegularHigherComparison.coverProjection base.1) := by
    calc
      D.baseQuotient (normalizedRadiusNativePoint j r hr) =
          D.baseQuotient (h • normalizedRadiusNativePoint j r hr) :=
        (covering.map_smul h).symm
      _ = D.baseQuotient (sourceLift base.1) := congrArg D.baseQuotient hframe.symm
      _ = quotientPoint (W4W1.CenterRegularHigherComparison.coverProjection base.1) :=
        sourceLift_baseQuotient base.1
  exact coordinateRegularNativeValue_eq_of_relativeFrame q j r base a
    (normalizedRadiusNativePoint j r hr) hz h hframe hcomm phi hphi

end W4W1.CenterHigherNearbyNativeRadius
