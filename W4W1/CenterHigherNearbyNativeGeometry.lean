/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterHigherNearbyNativeHomologyReduction

/-!
# Native radius geometry for higher nearby comparison

This CHARGED application owner proves the final geometric compatibility at a finite elliptic point
of the zero center. It identifies the coherently marked regular fibre with the inverse-log-gauge
filling fibre inside the literal coordinate preimage, retracts both the marked and finite routes
to the same central cover, and cancels the explicit radius-local homotopy equivalence on integral
singular homology in every degree.

The final statement feeds the already proved sheaf, cofinal-stalk, and puncture-evaluation
adapters. This owner does not construct a radius-output record, prove a new proper-base-change or
sheaf-link theorem, calculate a Leray page or differential, or establish a world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option linter.style.haveILetI false

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace W4W1.CenterHigherNearbyNativeRadius

attribute [local instance] SpecialPeriods.triangleTorusAction
  SpecialPeriods.triangleTorusAction_continuous

open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterFiniteRadiusRetraction
open W4W1.CenterPuncturedRadiusSections
open W4W1.CenterRegularLocalProductZero

abbrev NativeData (j : Elliptic.Kind) :=
  SpecialPeriods.EllipticFilling.specialLocalData j

abbrev nativeRootStar (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im) :
    Elliptic.LogGauge.BaseStar :=
  Elliptic.LogGauge.logMeridianRootStar (j := j) s hs 0

/-- The filling-family representative whose logarithmic gauge is the literal torus
coordinate `x` in the regular family. -/
def nativeFillingFamilyStar (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im)
    (x : RealTorus₄) : Elliptic.LogGauge.FamilyStar (NativeData j).periods :=
  ⟨((nativeRootStar j s hs).1,
      x - Elliptic.LogGauge.sectionCoordinate (NativeData j).periods j.twist
        (nativeRootStar j s hs).1),
    (nativeRootStar j s hs).2⟩

def nativeTautologicalFamilyStar (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im)
    (x : RealTorus₄) : Elliptic.LogGauge.FamilyStar (NativeData j).periods :=
  ⟨((nativeRootStar j s hs).1, x), (nativeRootStar j s hs).2⟩

def nativeFillingStar (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im)
    (x : RealTorus₄) :
    Elliptic.LogGauge.FillingStar (NativeData j) j.twist
      (Elliptic.mainTwist_admissible j) :=
  Elliptic.LogGauge.fillingStarProject (NativeData j) j.twist
    (Elliptic.mainTwist_admissible j) (nativeFillingFamilyStar j s hs x)

theorem nativeFillingStar_projection
    (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im) (x : RealTorus₄) :
    ((NativeData j).projection j.twist (Elliptic.mainTwist_admissible j)
        (nativeFillingStar j s hs x) : ℂ) =
      ((nativeRootStar j s hs).1 : ℂ) ^ j.order := by
  rw [nativeFillingStar, Elliptic.LogGauge.fillingStarProject,
    (NativeData j).projection_quotient]
  rfl

/-- The regular fibre over the logarithmic attaching point, written in the filling chart with
the inverse gauge correction. -/
def nativeLocalFibrePoint (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im)
    (hfill : ‖CuspUniformization.exponential s‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (x : RealTorus₄) :
    SpecialPeriods.Threefold.EllipticGeometry.LocalSpace j :=
  ⟨(nativeFillingStar j s hs x).1, by
    change ‖((NativeData j).projection j.twist (Elliptic.mainTwist_admissible j)
      (nativeFillingStar j s hs x) : ℂ)‖ < _
    rw [nativeFillingStar_projection]
    change ‖(Elliptic.LogGauge.logMeridianRoot j s hs 0 : ℂ) ^ j.order‖ < _
    rw [Elliptic.LogGauge.logMeridianRoot_pow_norm]
    exact hfill⟩

/-- Continuous-map form of the inverse-gauge filling fibre. -/
def nativeLocalFibre (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im)
    (hfill : ‖CuspUniformization.exponential s‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    C(RealTorus₄, SpecialPeriods.Threefold.EllipticGeometry.LocalSpace j) where
  toFun := nativeLocalFibrePoint j s hs hfill
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun x : RealTorus₄ ↦
      (NativeData j).quotient j.twist (Elliptic.mainTwist_admissible j)
        (nativeFillingFamilyStar j s hs x))
    apply ((NativeData j).quotient_continuous j.twist
      (Elliptic.mainTwist_admissible j)).comp
    apply Continuous.prodMk continuous_const
    exact continuous_id.sub continuous_const

theorem parameter_nativeLocalFibrePoint_ne_zero
    (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im)
    (hfill : ‖CuspUniformization.exponential s‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (x : RealTorus₄) :
    SpecialPeriods.Threefold.EllipticGeometry.parameter j
      (nativeLocalFibrePoint j s hs hfill x) ≠ 0 := by
  change ((nativeRootStar j s hs).1 : ℂ) ^ j.order ≠ 0
  exact pow_ne_zero _ (nativeRootStar j s hs).2

theorem gaugeMap_nativeFillingFamilyStar
    (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im) (x : RealTorus₄) :
    Elliptic.LogGauge.gaugeMap (NativeData j).periods j.twist
        (nativeFillingFamilyStar j s hs x) =
      nativeTautologicalFamilyStar j s hs x := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change
      x - Elliptic.LogGauge.sectionCoordinate (NativeData j).periods j.twist
          (nativeRootStar j s hs).1 +
          Elliptic.LogGauge.sectionCoordinate (NativeData j).periods j.twist
            (nativeRootStar j s hs).1 = x
    abel

theorem specialEllipticOverlap_nativeLocalFibre
    (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im)
    (hfill : ‖CuspUniformization.exponential s‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (x : RealTorus₄) :
    SpecialPeriods.Threefold.specialEllipticOverlap j
        (nativeLocalFibrePoint j s hs hfill x) =
      W4W1.CenterRegularLocalProductZero.D.quotient
        (SpecialPeriods.Threefold.EllipticGeometry.attachingUpstairsPoint j s hs 0, x) := by
  change
    SpecialPeriods.EllipticFilling.smallOverlap SpecialPeriods.specialPeriodMap
        SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂
        SpecialPeriods.Threefold.specialBaseCover j
        (nativeLocalFibrePoint j s hs hfill x) = _
  rw [SpecialPeriods.EllipticFilling.smallOverlap_apply_mainStar
      SpecialPeriods.specialPeriodMap SpecialPeriods.specialPeriodMap_generator₁
      SpecialPeriods.specialPeriodMap_generator₂
      SpecialPeriods.Threefold.specialBaseCover j _
      (parameter_nativeLocalFibrePoint_ne_zero j s hs hfill x),
    SpecialPeriods.Threefold.EllipticGeometry.specialPuncturedOverlap_eq_gauge]
  change
    (SpecialPeriods.EllipticFilling.tautologicalOverlapBiholomorph
      SpecialPeriods.specialPeriodMap j SpecialPeriods.specialPeriodMap_generator₁
      SpecialPeriods.specialPeriodMap_generator₂
      (Elliptic.LogGauge.fillingToTautologicalBiholomorph
        (NativeData j) j.twist (Elliptic.mainTwist_admissible j)
        (nativeFillingStar j s hs x))).val = _
  rw [nativeFillingStar, Elliptic.LogGauge.fillingToTautologicalBiholomorph_project,
    gaugeMap_nativeFillingFamilyStar]
  refine (congrArg Subtype.val
    (SpecialPeriods.EllipticFilling.tautologicalOverlapBiholomorph_project
      SpecialPeriods.specialPeriodMap j SpecialPeriods.specialPeriodMap_generator₁
      SpecialPeriods.specialPeriodMap_generator₂
      (nativeTautologicalFamilyStar j s hs x))).trans ?_
  rfl

theorem patchHomeomorph_quotient
    (z : SpecialPeriods.TriangleRegularPoint) (x : RealTorus₄) :
    DiagonalQuotient.patchHomeomorph
        W4W1.CenterRegularLocalProductZero.covering z
        ⟨W4W1.CenterRegularLocalProductZero.D.quotient (z, x), by
          exact DiagonalQuotient.baseQuotient_mem_patch
            W4W1.CenterRegularLocalProductZero.covering z⟩ =
      (⟨W4W1.CenterRegularLocalProductZero.D.baseQuotient z,
          DiagonalQuotient.baseQuotient_mem_patch
            W4W1.CenterRegularLocalProductZero.covering z⟩, x) := by
  apply (DiagonalQuotient.patchHomeomorph
    W4W1.CenterRegularLocalProductZero.covering z).symm.injective
  rw [(DiagonalQuotient.patchHomeomorph
    W4W1.CenterRegularLocalProductZero.covering z).symm_apply_apply]
  apply Subtype.ext
  change W4W1.CenterRegularLocalProductZero.D.quotient (z, x) =
    W4W1.CenterRegularLocalProductZero.D.quotient
      ((W4W1.CenterRegularLocalProductZero.covering.isCoveringMap.isLocalHomeomorph.localInverseAt z)
        (W4W1.CenterRegularLocalProductZero.D.baseQuotient z), x)
  rw [IsLocalHomeomorph.localInverseAt_apply_self]

theorem fibreHomeomorphOver_quotient
    (z : SpecialPeriods.TriangleRegularPoint) (x : RealTorus₄) :
    DiagonalQuotient.fibreHomeomorphOver
        W4W1.CenterRegularLocalProductZero.covering z
        ⟨W4W1.CenterRegularLocalProductZero.D.quotient (z, x), rfl⟩ = x := by
  simp [DiagonalQuotient.fibreHomeomorphOver,
    DiagonalQuotient.fibreHomeomorphOfLocalTrivializations,
    patchHomeomorph_quotient]

theorem zeroFibreToRegularFamily_coherent_symm
    (b : W4W1.CenterRegularLocalProductZero.Regular)
    (z : SpecialPeriods.TriangleRegularPoint)
    (hz : W4W1.CenterRegularLocalProductZero.D.baseQuotient z =
      W4W1.CenterRegularLocalProductZero.quotientPoint b)
    (x : RealTorus₄) :
    W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreToRegularFamily b
        ((W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph
          b z hz).symm x) =
      W4W1.CenterRegularLocalProductZero.D.quotient (z, x) := by
  have hsub :
      (W4W1.CoreAH1LocalSystem.ZeroFibreMarking.regularFamilyFibreCongr b z hz)
          (W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreRegularFamilyHomeomorph b
            ((W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph
              b z hz).symm x)) =
        ⟨W4W1.CenterRegularLocalProductZero.D.quotient (z, x), rfl⟩ := by
    apply (DiagonalQuotient.fibreHomeomorphOver
      W4W1.CenterRegularLocalProductZero.covering z).injective
    calc
      (DiagonalQuotient.fibreHomeomorphOver
          W4W1.CenterRegularLocalProductZero.covering z)
          ((W4W1.CoreAH1LocalSystem.ZeroFibreMarking.regularFamilyFibreCongr b z hz)
            (W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreRegularFamilyHomeomorph b
              ((W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph
                b z hz).symm x))) = x := by
        have h :=
          ((W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreRegularFamilyHomeomorph b).trans
            ((W4W1.CoreAH1LocalSystem.ZeroFibreMarking.regularFamilyFibreCongr b z hz).trans
              (DiagonalQuotient.fibreHomeomorphOver
                W4W1.CenterRegularLocalProductZero.covering z))).apply_symm_apply x
        exact h
      _ = (DiagonalQuotient.fibreHomeomorphOver
          W4W1.CenterRegularLocalProductZero.covering z)
          ⟨W4W1.CenterRegularLocalProductZero.D.quotient (z, x), rfl⟩ :=
        (fibreHomeomorphOver_quotient z x).symm
  exact congrArg Subtype.val hsub

theorem nativeLocalFibrePoint_mem_overlap
    (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im)
    (hfill : ‖CuspUniformization.exponential s‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (x : RealTorus₄) :
    nativeLocalFibrePoint j s hs hfill x ∈
      (SpecialPeriods.Threefold.specialEllipticOverlap j).source := by
  rw [SpecialPeriods.Threefold.specialEllipticOverlap_source]
  exact (SpecialPeriods.EllipticFilling.pieceProjectionToBase_mem_regular_iff
    SpecialPeriods.specialPeriodMap SpecialPeriods.specialPeriodMap_generator₁
    SpecialPeriods.specialPeriodMap_generator₂
    SpecialPeriods.Threefold.specialBaseCover j _).mpr
      (parameter_nativeLocalFibrePoint_ne_zero j s hs hfill x)

/-- The coherent marking at the native logarithmic lift is literally the inverse-gauge filling
fibre after passing through the two gluing-patch inclusions. -/
theorem coherentMarkedPoint_eq_nativeLocalInclusion
    (j : Elliptic.Kind) (s : ℂ) (hs : 0 < s.im)
    (hfill : ‖CuspUniformization.exponential s‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (b : W4W1.CenterRegularLocalProductZero.Regular)
    (hz : W4W1.CenterRegularLocalProductZero.D.baseQuotient
        (SpecialPeriods.Threefold.EllipticGeometry.attachingUpstairsPoint j s hs 0) =
      W4W1.CenterRegularLocalProductZero.quotientPoint b)
    (x : RealTorus₄) :
    ((W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph b
      (SpecialPeriods.Threefold.EllipticGeometry.attachingUpstairsPoint j s hs 0) hz).symm x).1 =
      (W4W1.CenterFamily.twistedStar 0).toData.inclusion (Option.some (Option.some j))
        (nativeLocalFibrePoint j s hs hfill x) := by
  let p :=
    (W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph b
      (SpecialPeriods.Threefold.EllipticGeometry.attachingUpstairsPoint j s hs 0) hz).symm x
  have hpatch := W4W1.CenterRegularLocalProductZero.zeroRegularPreimageHomeomorph.apply_symm_apply
    (W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreToRegularPreimage b p)
  have hp :
      (W4W1.CenterFamily.twistedStar 0).toData.inclusion Option.none
          (W4W1.CoreAH1LocalSystem.ZeroFibreMarking.zeroFibreToRegularFamily b p) = p.1 := by
    exact congrArg Subtype.val hpatch
  have hreg := zeroFibreToRegularFamily_coherent_symm b
    (SpecialPeriods.Threefold.EllipticGeometry.attachingUpstairsPoint j s hs 0) hz x
  have hoverlap := SpecialPeriods.Threefold.EllipticGeometry.inclusion_eq_regular_overlap j
    (nativeLocalFibrePoint j s hs hfill x)
    (nativeLocalFibrePoint_mem_overlap j s hs hfill x)
  rw [specialEllipticOverlap_nativeLocalFibre j s hs hfill x] at hoverlap
  apply W4W1.CenterFamily.zeroComparison.injective
  exact (congrArg W4W1.CenterFamily.zeroComparison hp.symm).trans
    ((W4W1.CenterFamily.zeroComparison_inclusion Option.none _).trans
      ((congrArg SpecialPeriods.Threefold.regularFamilyInclusionMap hreg).trans
        (hoverlap.symm.trans
          (W4W1.CenterFamily.zeroComparison_inclusion (Option.some (Option.some j)) _).symm)))

/-- The native inverse-gauge fibre lies in the chosen radius piece. -/
def normalizedNativeRadiusFibre
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) :
    C(RealTorus₄, RadiusPiece j r) where
  toFun x := ⟨nativeLocalFibrePoint j (radiusParameter j r hr)
      (radiusParameterImPos j r hr) (radiusParameterFillingBound j r hr) x, by
    change ‖(Elliptic.LogGauge.logMeridianRoot j (radiusParameter j r hr)
      (radiusParameterImPos j r hr) 0 : ℂ) ^ j.order‖ < r
    rw [Elliptic.LogGauge.logMeridianRoot_pow_norm]
    exact radiusAttachingParameter_bound_radius j r hr⟩
  continuous_toFun :=
    (nativeLocalFibre j (radiusParameter j r hr)
      (radiusParameterImPos j r hr) (radiusParameterFillingBound j r hr)).continuous.subtype_mk _

theorem radiusPieceActualPreimageHomeomorph_zero_val
    (j : Elliptic.Kind) {r : ℝ}
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (y : RadiusPiece j r) :
    (radiusPieceActualPreimageHomeomorph 0 j hrsmall y).1 =
      (W4W1.CenterFamily.twistedStar 0).toData.inclusion (Option.some (Option.some j)) y.1 := by
  rfl

/-- Carrier-normalized form of the radius chart with the exact `Opens.map` codomain used by
the higher-direct-image section APIs. -/
def radiusPieceToCoordinateOpen
    (j : Elliptic.Kind) {r : ℝ}
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    C(RadiusPiece j r,
      (TopologicalSpace.Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r)) where
  toFun y := ⟨(radiusPieceActualPreimageHomeomorph 0 j hrsmall y).1, by
    change W4W1.CenterFamily.projection 0
      (radiusPieceActualPreimageHomeomorph 0 j hrsmall y).1 ∈ finiteCoordinateDisc j r
    exact (radiusPieceActualPreimageHomeomorph 0 j hrsmall y).2⟩
  continuous_toFun :=
    (continuous_subtype_val.comp
      (radiusPieceActualPreimageHomeomorph 0 j hrsmall).continuous).subtype_mk _

@[simp]
theorem radiusPieceToCoordinateOpen_val
    (j : Elliptic.Kind) {r : ℝ}
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (y : RadiusPiece j r) :
    (radiusPieceToCoordinateOpen j hrsmall y).1 =
      (radiusPieceActualPreimageHomeomorph 0 j hrsmall y).1 := rfl

theorem normalizedRadiusNativePoint_baseQuotient
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    W4W1.CenterRegularLocalProductZero.D.baseQuotient
          (normalizedRadiusNativePoint j r hr) =
      W4W1.CenterRegularLocalProductZero.quotientPoint
        (W4W1.CenterRegularHigherComparison.coverProjection
          (normalizedRadiusBase j r hr hrsmall).1) := by
  obtain ⟨h, hframe, _hcomm⟩ :=
    exists_freeCoverLift_normalizedRadiusBase_eq_smul_native_commute j r hr hrsmall
  calc
    W4W1.CenterRegularLocalProductZero.D.baseQuotient
          (normalizedRadiusNativePoint j r hr) =
        W4W1.CenterRegularLocalProductZero.D.baseQuotient
          (h • normalizedRadiusNativePoint j r hr) :=
      (W4W1.CenterRegularLocalProductZero.covering.map_smul h).symm
    _ = W4W1.CenterRegularLocalProductZero.D.baseQuotient
          (W4W1.CenterRegularHigherComparison.sourceLift
            (normalizedRadiusBase j r hr hrsmall).1) :=
      congrArg W4W1.CenterRegularLocalProductZero.D.baseQuotient hframe.symm
    _ = W4W1.CenterRegularLocalProductZero.quotientPoint
        (W4W1.CenterRegularHigherComparison.coverProjection
          (normalizedRadiusBase j r hr hrsmall).1) :=
      W4W1.CenterRegularHigherComparison.sourceLift_baseQuotient
        (normalizedRadiusBase j r hr hrsmall).1

/-- In the literal coordinate preimage, the native coherent marking is exactly the filling
fibre supplied by the inverse logarithmic gauge. -/
theorem normalizedMarkedRegularFibre_eq_radiusHomeomorph_nativeFibre
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    markedRegularFibreIntoCoordinatePreimageAt j r
        (normalizedRadiusBase j r hr hrsmall)
        (normalizedRadiusNativePoint j r hr)
        (normalizedRadiusNativePoint_baseQuotient j r hr hrsmall) =
      (radiusPieceToCoordinateOpen j hrsmall).comp
        (normalizedNativeRadiusFibre j r hr) := by
  ext x
  change
    ((W4W1.CoreAH1LocalSystem.ZeroFibreMarking.coherentZeroFibreHomeomorph
      (W4W1.CenterRegularHigherComparison.coverProjection
        (normalizedRadiusBase j r hr hrsmall).1)
      (normalizedRadiusNativePoint j r hr)
      (normalizedRadiusNativePoint_baseQuotient j r hr hrsmall)).symm x).1 =
    (radiusPieceActualPreimageHomeomorph 0 j hrsmall
      (normalizedNativeRadiusFibre j r hr x)).1
  rw [radiusPieceActualPreimageHomeomorph_zero_val]
  exact coherentMarkedPoint_eq_nativeLocalInclusion j (radiusParameter j r hr)
    (radiusParameterImPos j r hr) (radiusParameterFillingBound j r hr)
    (W4W1.CenterRegularHigherComparison.coverProjection
      (normalizedRadiusBase j r hr hrsmall).1)
    (normalizedRadiusNativePoint_baseQuotient j r hr hrsmall) x

/-- Retracting the inverse-gauge filling fibre gives the central real cover, translated by
the (constant) logarithmic gauge coordinate. -/
theorem radiusPieceRetraction_normalizedNativeRadiusFibre_apply
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) (x : RealTorus₄) :
    radiusPieceRetraction j r (normalizedNativeRadiusFibre j r hr x) =
      ThreefoldHomology.EllipticFibre.centralRealCover j
        (PeriodTorusHigherHomology.rightTranslation
          (- Elliptic.LogGauge.sectionCoordinate (NativeData j).periods j.twist
            (nativeRootStar j (radiusParameter j r hr)
              (radiusParameterImPos j r hr)).1) x) := by
  obtain ⟨u, hu⟩ := standardLattice.mkQ_surjective
    (x - Elliptic.LogGauge.sectionCoordinate (NativeData j).periods j.twist
      (nativeRootStar j (radiusParameter j r hr) (radiusParameterImPos j r hr)).1)
  change
    (NativeData j).fillingSurfaceRetraction j.twist (Elliptic.mainTwist_admissible j)
        ((NativeData j).quotient j.twist (Elliptic.mainTwist_admissible j)
          ((nativeRootStar j (radiusParameter j r hr)
            (radiusParameterImPos j r hr)).1,
            x - Elliptic.LogGauge.sectionCoordinate (NativeData j).periods j.twist
              (nativeRootStar j (radiusParameter j r hr)
                (radiusParameterImPos j r hr)).1)) = _
  rw [← hu]
  rw [Elliptic.LogGauge.fillingSurfaceRetraction_quotient_flat]
  change Elliptic.affineCoverProjection j (NativeData j).centralPeriod j.twist
      (Elliptic.mainTwist_admissible j) u =
    ThreefoldHomology.EllipticFibre.centralRealCover j
      (x + (- Elliptic.LogGauge.sectionCoordinate (NativeData j).periods j.twist
        (nativeRootStar j (radiusParameter j r hr) (radiusParameterImPos j r hr)).1))
  rw [← sub_eq_add_neg, ← hu]
  rfl

/-- The fixed translation occurring in the inverse logarithmic gauge. -/
def normalizedNativeTranslation
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) : C(RealTorus₄, RealTorus₄) :=
  PeriodTorusHigherHomology.rightTranslation
    (- Elliptic.LogGauge.sectionCoordinate (NativeData j).periods j.twist
      (nativeRootStar j (radiusParameter j r hr) (radiusParameterImPos j r hr)).1)

/-- Map-level form of the inverse-gauge retraction formula. -/
theorem radiusPieceRetraction_comp_normalizedNativeRadiusFibre
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) :
    (radiusPieceRetraction j r).comp (normalizedNativeRadiusFibre j r hr) =
      (ThreefoldHomology.EllipticFibre.centralRealCover j).comp
        (normalizedNativeTranslation j r hr) := by
  ext x
  exact radiusPieceRetraction_normalizedNativeRadiusFibre_apply j r hr x

/-- The constant inverse-gauge translation disappears on integral singular homology in every
degree. -/
theorem radiusPieceRetraction_normalizedNativeRadiusFibre_homology
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    SingularMayerVietoris.singularHomologyMap
        ((radiusPieceRetraction j r).comp (normalizedNativeRadiusFibre j r hr)) n =
      SingularMayerVietoris.singularHomologyMap
        (ThreefoldHomology.EllipticFibre.centralRealCover j) n := by
  rw [radiusPieceRetraction_comp_normalizedNativeRadiusFibre,
    PeriodTorusHigherHomology.singularHomologyMap_comp]
  rw [show SingularMayerVietoris.singularHomologyMap
      (normalizedNativeTranslation j r hr) n = LinearMap.id by
    exact PeriodTorusHigherHomology.rightTranslation_singularHomologyMap _ n,
    LinearMap.comp_id]

/-- Carrier-normalized radius chart whose target is the exact `Opens.map` object used by the
higher-direct-image APIs. -/
def radiusPieceCoordinateOpenHomeomorph
    (j : Elliptic.Kind) (r : ℝ)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    RadiusPiece j r ≃ₜ
      (TopologicalSpace.Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r) where
  toFun := radiusPieceToCoordinateOpen j hrsmall
  invFun x := (radiusPieceActualPreimageHomeomorph 0 j hrsmall).symm
    ⟨x.1, by exact x.2⟩
  left_inv x := by
    apply (radiusPieceActualPreimageHomeomorph 0 j hrsmall).injective
    rw [(radiusPieceActualPreimageHomeomorph 0 j hrsmall).apply_symm_apply]
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    exact congrArg Subtype.val
      ((radiusPieceActualPreimageHomeomorph 0 j hrsmall).apply_symm_apply ⟨x.1, by exact x.2⟩)
  continuous_toFun := (radiusPieceToCoordinateOpen j hrsmall).continuous
  continuous_invFun := by
    apply (radiusPieceActualPreimageHomeomorph 0 j hrsmall).symm.continuous.comp
    exact (continuous_subtype_val : Continuous (fun x :
      (TopologicalSpace.Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r) ↦ x.1)).subtype_mk _

/-- Pull the literal coordinate-disc preimage back through the radius chart and retract it to
the central surface. -/
def coordinatePreimageRadiusRetraction
    (j : Elliptic.Kind) (r : ℝ)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    C((TopologicalSpace.Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj
        (finiteCoordinateDisc j r),
      SpecialPeriods.EllipticFilling.SpecialCentralSurface j) :=
  (radiusPieceRetraction j r).comp
    ⟨(radiusPieceCoordinateOpenHomeomorph j r hrsmall).symm,
      (radiusPieceCoordinateOpenHomeomorph j r hrsmall).symm.continuous⟩

/-- The inverse chosen in the finite Ext comparison is literally central-surface retraction,
followed by the central-surface identification with the finite fibre. -/
theorem specialFibreFillingHomotopyEquiv_invFun_val
    (j : Elliptic.Kind)
    (y : W4W1.CenterHigherCohomologySpecialization.FiniteFilling j) :
    ((W4W1.CenterFiniteFibreComparison.specialFibreFillingHomotopyEquiv 0 j).invFun y).1 =
      (centralSurfaceFiniteFibreHomeomorph 0 j
        (SpecialPeriods.Threefold.EllipticGeometry.pieceSurfaceRetraction j y)).1 := by
  rfl

/-- Inverse radius-chart normalization on a central-fibre point. -/
theorem radiusPieceActualPreimageHomeomorph_symm_central
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (a : SpecialPeriods.EllipticFilling.SpecialCentralSurface j) :
    (radiusPieceCoordinateOpenHomeomorph j r hrsmall).symm
        ⟨(centralSurfaceFiniteFibreHomeomorph 0 j a).1, by
          change W4W1.CenterFamily.projection 0
            (centralSurfaceFiniteFibreHomeomorph 0 j a).1 ∈ finiteCoordinateDisc j r
          rw [(centralSurfaceFiniteFibreHomeomorph 0 j a).2]
          exact finitePoint_mem_finiteCoordinateDisc j hr⟩ =
      centralIntoRadiusPiece j hr a := by
  apply (radiusPieceCoordinateOpenHomeomorph j r hrsmall).injective
  rw [(radiusPieceCoordinateOpenHomeomorph j r hrsmall).apply_symm_apply]
  apply Subtype.ext
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- After the coordinate-preimage retraction, the finite comparison route is exactly the
canonical central real cover. -/
theorem coordinatePreimageRadiusRetraction_comp_finiteRoute
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    (coordinatePreimageRadiusRetraction j r hrsmall).comp
        (finiteRouteIntoCoordinatePreimage j r hr) =
      ThreefoldHomology.EllipticFibre.centralRealCover j := by
  ext x
  let y := ThreefoldOverlapMappingTorus.fibreToFilling (Option.some j) x
  let a := SpecialPeriods.Threefold.EllipticGeometry.pieceSurfaceRetraction j y
  let p : (TopologicalSpace.Opens.map
      (W4W1.CenterPageEntrance.centerProjection 0)).obj (finiteCoordinateDisc j r) :=
    ⟨(centralSurfaceFiniteFibreHomeomorph 0 j a).1, by
      change W4W1.CenterFamily.projection 0
        (centralSurfaceFiniteFibreHomeomorph 0 j a).1 ∈ finiteCoordinateDisc j r
      rw [(centralSurfaceFiniteFibreHomeomorph 0 j a).2]
      exact finitePoint_mem_finiteCoordinateDisc j hr⟩
  have hroute : finiteRouteIntoCoordinatePreimage j r hr x = p := by
    apply Subtype.ext
    exact specialFibreFillingHomotopyEquiv_invFun_val j y
  change coordinatePreimageRadiusRetraction j r hrsmall
      (finiteRouteIntoCoordinatePreimage j r hr x) = _
  rw [hroute]
  change radiusPieceRetraction j r
      ((radiusPieceCoordinateOpenHomeomorph j r hrsmall).symm p) = _
  rw [show (radiusPieceCoordinateOpenHomeomorph j r hrsmall).symm p =
      centralIntoRadiusPiece j hr a by
    exact radiusPieceActualPreimageHomeomorph_symm_central j r hr hrsmall a]
  have hrad := congrArg (fun f : C(
      SpecialPeriods.EllipticFilling.SpecialCentralSurface j,
      SpecialPeriods.EllipticFilling.SpecialCentralSurface j) ↦ f a)
    (radiusPieceRetraction_comp_centralIntoRadiusPiece j hr)
  change radiusPieceRetraction j r (centralIntoRadiusPiece j hr a) = a at hrad
  rw [hrad]
  change SpecialPeriods.Threefold.EllipticGeometry.pieceSurfaceRetraction j y = _
  exact congrArg (fun f : C(RealTorus₄,
      SpecialPeriods.EllipticFilling.SpecialCentralSurface j) ↦ f x)
    (ThreefoldHomology.EllipticFibre.fibreToFilling_centralRetraction j)

/-- The coordinate-preimage retraction is the inverse of the explicit radius-local homotopy
equivalence, so its integral homology map is injective in every degree. -/
theorem coordinatePreimageRadiusRetraction_homology_injective
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (n : ℕ) :
    Function.Injective (SingularMayerVietoris.singularHomologyMap
      (coordinatePreimageRadiusRetraction j r hrsmall) n) := by
  change Function.Injective
    (PeriodTorusHigherHomology.homotopyEquivHomologyEquiv
      ((radiusPieceSurfaceHomotopyEquiv j hr).trans
        (radiusPieceCoordinateOpenHomeomorph j r hrsmall).toHomotopyEquiv) n).symm
  exact (PeriodTorusHigherHomology.homotopyEquivHomologyEquiv
    ((radiusPieceSurfaceHomotopyEquiv j hr).trans
      (radiusPieceCoordinateOpenHomeomorph j r hrsmall).toHomotopyEquiv) n).symm.injective

/-- The retracted marked regular fibre is the retracted inverse-gauge radius representative. -/
theorem coordinatePreimageRadiusRetraction_comp_normalizedMarkedRegularFibre
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    (coordinatePreimageRadiusRetraction j r hrsmall).comp
        (markedRegularFibreIntoCoordinatePreimageAt j r
          (normalizedRadiusBase j r hr hrsmall)
          (normalizedRadiusNativePoint j r hr)
          (normalizedRadiusNativePoint_baseQuotient j r hr hrsmall)) =
      (radiusPieceRetraction j r).comp (normalizedNativeRadiusFibre j r hr) := by
  rw [normalizedMarkedRegularFibre_eq_radiusHomeomorph_nativeFibre]
  ext x
  change radiusPieceRetraction j r
      ((radiusPieceCoordinateOpenHomeomorph j r hrsmall).symm
        (radiusPieceCoordinateOpenHomeomorph j r hrsmall
          (normalizedNativeRadiusFibre j r hr x))) = _
  rw [(radiusPieceCoordinateOpenHomeomorph j r hrsmall).symm_apply_apply]
  rfl

/-- Unconditional all-degree geometric endpoint: the normalized marked regular fibre and the
finite specialization route induce the same integral homology map in the literal coordinate
preimage. -/
theorem normalizedRadiusNativeHomologyMapIdentity
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    RequiredRadiusNativeHomologyMapIdentity q j r hr
      (normalizedRadiusBase j r hr hrsmall)
      (normalizedRadiusNativePoint j r hr)
      (normalizedRadiusNativePoint_baseQuotient j r hr hrsmall) := by
  let post := coordinatePreimageRadiusRetraction j r hrsmall
  let marked := markedRegularFibreIntoCoordinatePreimageAt j r
    (normalizedRadiusBase j r hr hrsmall)
    (normalizedRadiusNativePoint j r hr)
    (normalizedRadiusNativePoint_baseQuotient j r hr hrsmall)
  let finite := finiteRouteIntoCoordinatePreimage j r hr
  apply LinearMap.ext
  intro a
  apply coordinatePreimageRadiusRetraction_homology_injective j r hr hrsmall (q + 1)
  calc
    SingularMayerVietoris.singularHomologyMap post (q + 1)
          (SingularMayerVietoris.singularHomologyMap marked (q + 1) a) =
        SingularMayerVietoris.singularHomologyMap (post.comp marked) (q + 1) a := by
      rw [PeriodTorusHigherHomology.singularHomologyMap_comp]
      rfl
    _ = SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomology.EllipticFibre.centralRealCover j) (q + 1) a := by
      rw [show post.comp marked =
          (radiusPieceRetraction j r).comp (normalizedNativeRadiusFibre j r hr) by
        exact coordinatePreimageRadiusRetraction_comp_normalizedMarkedRegularFibre
          j r hr hrsmall]
      exact LinearMap.congr_fun
        (radiusPieceRetraction_normalizedNativeRadiusFibre_homology j r hr (q + 1)) a
    _ = SingularMayerVietoris.singularHomologyMap (post.comp finite) (q + 1) a := by
      rw [show post.comp finite = ThreefoldHomology.EllipticFibre.centralRealCover j by
        exact coordinatePreimageRadiusRetraction_comp_finiteRoute j r hr hrsmall]
    _ = SingularMayerVietoris.singularHomologyMap post (q + 1)
          (SingularMayerVietoris.singularHomologyMap finite (q + 1) a) := by
      rw [PeriodTorusHigherHomology.singularHomologyMap_comp]
      rfl

/-- The sole remaining native radius field is therefore unconditional in every positive
cohomological degree (including the `q = 0` input used for actual `R¹`). -/
theorem normalizedRadiusNativeCoordinateIdentity
    (q : ℕ) (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    W4W1.CenterHigherNearbyNativeRadius.RequiredRadiusNativeCoordinateIdentity
      q j r hr hrsmall
      (normalizedRadiusBase j r hr hrsmall)
      (normalizedRadiusComponentStabilizer j r hr hrsmall) :=
  normalizedRadiusNativeCoordinateIdentity_of_homologyMapIdentity
    q j r hr hrsmall (normalizedRadiusNativeHomologyMapIdentity q j r hr hrsmall)

end W4W1.CenterHigherNearbyNativeRadius
