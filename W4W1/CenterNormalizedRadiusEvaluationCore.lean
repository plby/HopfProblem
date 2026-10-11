/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterNormalizedPunctureMonodromy
import W4W1.CenterRelativeFrameInvariant
import Lib.Topology.Sheaves.CofinalNeighborhoodEvaluation
import W4W1.CenterHigherNearbyRegularRadiusBridge

/-!
# Compatible normalized evaluation at a finite elliptic puncture

The normalized radius bases have exact cyclic component stabilizer.  This file proves that
evaluation at those bases is compatible under every radius shrinking, extends it to all
neighborhoods of the finite point, and identifies the induced stalk with the single-meridian
invariant coefficient group.  It then packages fields 1--5 of the degree-two and degree-three
radius outputs, leaving the native coordinate field to its independent owner.

This CHARGED application owner proves only the normalized finite-puncture radius geometry,
restriction-compatible neighborhood evaluation, stalk isomorphism, and the regular/topological
cores described above.  It does not supply either native-coordinate field, complete the final
higher-nearby records, calculate a Leray page or differential, or establish a world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace Topology


namespace W4W1.CenterPuncturedRadiusSections

open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterRegularHigherLocalSystem
open W4W1.CenterRegularHigherMonodromy
open W4W1.CenterRegularHigherNearbyModels

attribute [local instance]
  SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
  SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.triangleRegularQuotientChartedSpace
  W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction

theorem localBase_mem_regularCoordinateDisc
    (j : Elliptic.Kind) (r : ℝ) (_hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (z : Elliptic.LogGauge.BaseStar) (hz : ‖(z.1 : ℂ)‖ ^ j.order < r) :
    SpecialPeriods.Threefold.regularBiholomorph
        (SpecialPeriods.triangleRegularProject
          (SpecialPeriods.EllipticFilling.localBase j z)) ∈
      regularCoordinateDisc j r := by
  let s : ℂ := CuspUniformization.logarithm (z.1 : ℂ)
  have hzne : (z.1 : ℂ) ≠ 0 := z.2
  have hexp : CuspUniformization.exponential s = (z.1 : ℂ) :=
    CuspUniformization.exponential_logarithm hzne
  have hs : 0 < s.im := by
    apply SpecialPeriods.TauCusp.upperHalfPlane_of_exponential_norm_lt_one
    rw [hexp]
    exact SpecialPeriods.disc_norm_lt_one z.1
  have hfill :
      ‖CuspUniformization.exponential s‖ ^ j.order <
        SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j) := by
    rw [hexp]
    exact hz.trans_le hrsmall
  have hpoint :
      SpecialPeriods.Threefold.EllipticGeometry.attachingUpstairsPoint j s hs 0 =
        SpecialPeriods.EllipticFilling.localBase j z := by
    apply congrArg (SpecialPeriods.EllipticFilling.localBase j)
    apply Subtype.ext
    apply Subtype.ext
    simpa only [Elliptic.LogGauge.logMeridianRootStar,
      Elliptic.LogGauge.logMeridianRoot_coe,
      Elliptic.LogGauge.logMeridianParameter_zero] using hexp
  have hm := attachingRegularPatchLoop_mem_regularCoordinateDisc j r s hs
    (by simpa only [hexp] using hz) hfill hrsmall 0
  change SpecialPeriods.Threefold.regularBiholomorph
      (SpecialPeriods.triangleRegularProject
        (SpecialPeriods.Threefold.EllipticGeometry.attachingUpstairsPoint j s hs 0)) ∈
    regularCoordinateDisc j r at hm
  rw [hpoint] at hm
  exact hm

abbrev normalizedRadiusRootStar
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) : Elliptic.LogGauge.BaseStar :=
  Elliptic.LogGauge.logMeridianRootStar
    (j := j) (radiusParameter j r hr) (radiusParameterImPos j r hr) 0

theorem normalizedRadiusRootStar_norm_pow_lt
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) :
    ‖((normalizedRadiusRootStar j r hr).1 : ℂ)‖ ^ j.order < r := by
  simpa only [normalizedRadiusRootStar, Elliptic.LogGauge.logMeridianRootStar,
    Elliptic.LogGauge.logMeridianRoot_coe,
    Elliptic.LogGauge.logMeridianParameter_zero] using
    radiusAttachingParameter_bound_radius j r hr

def normalizedRadiusRootPowerDisc
    (j : Elliptic.Kind) (r : ℝ) (hr : 0 < r) :
    {z : SpecialPeriods.EllipticAttachingSurjectivity.powerDisc j.order r |
      ((z : SpecialPeriods.Disc) : ℂ) ≠ 0} :=
  ⟨⟨(normalizedRadiusRootStar j r hr).1,
      normalizedRadiusRootStar_norm_pow_lt j r hr⟩,
    (normalizedRadiusRootStar j r hr).2⟩

theorem radius_lt_one
    (j : Elliptic.Kind) (r : ℝ)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    r < 1 := by
  exact hrsmall.trans_lt (by
    simpa only [SpecialPeriods.Threefold.punctureChartRadius] using
      SpecialPeriods.Threefold.specialBaseCover.radius_lt_chart (Option.some j))

def normalizedRadiusRootPath
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    Path (normalizedRadiusRootPowerDisc j r hrpos)
      ⟨⟨(normalizedRadiusRootStar j r' hr'pos).1,
          (normalizedRadiusRootStar_norm_pow_lt j r' hr'pos).trans_le hrr⟩,
        (normalizedRadiusRootStar j r' hr'pos).2⟩ :=
  by
    let _ : PathConnectedSpace
        {z : SpecialPeriods.EllipticAttachingSurjectivity.powerDisc j.order r |
          ((z : SpecialPeriods.Disc) : ℂ) ≠ 0} :=
      isPathConnected_iff_pathConnectedSpace.mp
        (SpecialPeriods.EllipticAttachingSurjectivity.powerDisc_punctured_isPathConnected
          j.order r j.order_pos hrpos (radius_lt_one j r hrsmall))
    exact PathConnectedSpace.somePath _ _

def powerDiscPuncturedToBaseStar (m : ℕ) (r : ℝ) :
    C({z : SpecialPeriods.EllipticAttachingSurjectivity.powerDisc m r |
        ((z : SpecialPeriods.Disc) : ℂ) ≠ 0}, Elliptic.LogGauge.BaseStar) where
  toFun z := ⟨z.1.1, z.2⟩
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def normalizedRadiusNativeConnectingPath
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    Path (normalizedRadiusNativePoint j r hrpos)
      (normalizedRadiusNativePoint j r' hr'pos) :=
  (normalizedRadiusRootPath j hr'pos hrpos hrsmall hrr).map
    ((SpecialPeriods.EllipticFilling.localBase_continuous j).comp
      (powerDiscPuncturedToBaseStar j.order r).continuous)

def normalizedRadiusRegularConnectingPath
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    Path
      (PrincipalCoverLocalSystem.liftedOpenBase
        (normalizedRadiusBase j r hrpos hrsmall))
      (⟨coverProjection (normalizedRadiusBase j r' hr'pos hr'small).1,
        regularCoordinateDisc_mono j hrr
          (normalizedRadiusBase j r' hr'pos hr'small).2⟩ : regularCoordinateDisc j r) where
  toFun t :=
    let z := normalizedRadiusRootPath j hr'pos hrpos hrsmall hrr t
    ⟨SpecialPeriods.Threefold.regularBiholomorph
        (SpecialPeriods.triangleRegularProject
          (SpecialPeriods.EllipticFilling.localBase j
            (powerDiscPuncturedToBaseStar j.order r z))),
      localBase_mem_regularCoordinateDisc j r hrpos hrsmall
        (powerDiscPuncturedToBaseStar j.order r z) z.1.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact SpecialPeriods.Threefold.regularBiholomorph.continuous.comp
      (SpecialPeriods.triangleRegularProject_covering.continuous.comp
        ((SpecialPeriods.EllipticFilling.localBase_continuous j).comp
          ((powerDiscPuncturedToBaseStar j.order r).continuous.comp
            (normalizedRadiusRootPath j hr'pos hrpos hrsmall hrr).continuous)))
  source' := by
    apply Subtype.ext
    rw [(normalizedRadiusRootPath j hr'pos hrpos hrsmall hrr).source]
    exact (normalizedRadiusBase_project j r hrpos hrsmall).symm
  target' := by
    apply Subtype.ext
    rw [(normalizedRadiusRootPath j hr'pos hrpos hrsmall hrr).target]
    exact (normalizedRadiusBase_project j r' hr'pos hr'small).symm

def normalizedRadiusAmbientConnectingPath
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    Path
      (coverProjection (normalizedRadiusBase j r hrpos hrsmall).1)
      (coverProjection (normalizedRadiusBase j r' hr'pos hr'small).1) :=
  (normalizedRadiusRegularConnectingPath j hr'pos hrpos hr'small hrsmall hrr).map
    continuous_subtype_val

def normalizedRadiusFreeConnectingLift
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    C(unitInterval, SpecialPeriods.Triangle.freeGroupCover.TotalSpace) :=
  coverProjection_isQuotientCoveringMap.isCoveringMap.liftPath
    (normalizedRadiusAmbientConnectingPath j hr'pos hrpos hr'small hrsmall hrr)
    (normalizedRadiusBase j r hrpos hrsmall).1
    (normalizedRadiusAmbientConnectingPath j hr'pos hrpos hr'small hrsmall hrr).source

theorem normalizedRadiusFreeConnectingLift_project
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    coverProjection ∘
        normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr =
      normalizedRadiusAmbientConnectingPath j hr'pos hrpos hr'small hrsmall hrr :=
  coverProjection_isQuotientCoveringMap.isCoveringMap.liftPath_lifts _ _ _

def normalizedRadiusFreeConnectingEndpoint
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) : RadiusLiftedOpen j r :=
  ⟨normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr 1, by
    have hp := congrFun
      (normalizedRadiusFreeConnectingLift_project j hr'pos hrpos hr'small hrsmall hrr) 1
    rw [Function.comp_apply] at hp
    rw [hp]
    exact
      (normalizedRadiusRegularConnectingPath j hr'pos hrpos hr'small hrsmall hrr 1).2⟩

def normalizedRadiusLiftedConnectingPath
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    Path (normalizedRadiusBase j r hrpos hrsmall)
      (normalizedRadiusFreeConnectingEndpoint j hr'pos hrpos hr'small hrsmall hrr) where
  toFun t :=
    ⟨normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr t, by
      have hp := congrFun
        (normalizedRadiusFreeConnectingLift_project j hr'pos hrpos hr'small hrsmall hrr) t
      rw [Function.comp_apply] at hp
      rw [hp]
      exact
        (normalizedRadiusRegularConnectingPath j hr'pos hrpos hr'small hrsmall hrr t).2⟩
  continuous_toFun :=
    (normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr).continuous.subtype_mk _
  source' := by
    apply Subtype.ext
    exact coverProjection_isQuotientCoveringMap.isCoveringMap.liftPath_zero _ _ _
  target' := rfl

def normalizedRadiusFramedNativeConnectingMap
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    C(unitInterval, SpecialPeriods.TriangleRegularPoint) where
  toFun t := normalizedRadiusNativeFrame j r hrpos hrsmall •
    normalizedRadiusNativeConnectingPath j hr'pos hrpos hrsmall hrr t
  continuous_toFun :=
    SpecialPeriods.triangleRegularProject_covering.continuous_const_smul
      (normalizedRadiusNativeFrame j r hrpos hrsmall) |>.comp
        (normalizedRadiusNativeConnectingPath j hr'pos hrpos hrsmall hrr).continuous

theorem freeCoverLift_normalizedRadiusFreeConnectingLift
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    SpecialPeriods.Triangle.freeCoverLift ∘
        normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr =
      normalizedRadiusFramedNativeConnectingMap j hr'pos hrpos hrsmall hrr := by
  refine SpecialPeriods.triangleRegularProject_covering.isCoveringMap.eq_of_comp_eq
    (SpecialPeriods.Triangle.freeCoverLift.continuous.comp
      (normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr).continuous)
    (normalizedRadiusFramedNativeConnectingMap j hr'pos hrpos hrsmall hrr).continuous ?_ 0 ?_
  · funext t
    have hp := congrFun
      (normalizedRadiusFreeConnectingLift_project j hr'pos hrpos hr'small hrsmall hrr) t
    have hleft :
        SpecialPeriods.Threefold.regularBiholomorph
            (SpecialPeriods.triangleRegularProject
              (SpecialPeriods.Triangle.freeCoverLift
                (normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr t))) =
          SpecialPeriods.Threefold.regularBiholomorph
            (SpecialPeriods.triangleRegularProject
              (normalizedRadiusNativeConnectingPath j hr'pos hrpos hrsmall hrr t)) := by
      calc
        _ = coverProjection
              (normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr t) := by
          rw [SpecialPeriods.Triangle.freeCoverLift_project]
          rfl
        _ = normalizedRadiusAmbientConnectingPath j hr'pos hrpos hr'small hrsmall hrr t := by
          simpa only [Function.comp_apply] using hp
        _ = _ := rfl
    calc
      SpecialPeriods.triangleRegularProject
          ((SpecialPeriods.Triangle.freeCoverLift ∘
            normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr) t) =
        SpecialPeriods.triangleRegularProject
          (normalizedRadiusNativeConnectingPath j hr'pos hrpos hrsmall hrr t) :=
            SpecialPeriods.Threefold.regularBiholomorph.injective hleft
      _ = SpecialPeriods.triangleRegularProject
          (normalizedRadiusFramedNativeConnectingMap j hr'pos hrpos hrsmall hrr t) := by
        exact (SpecialPeriods.triangleRegularProject_covering.map_smul
          (normalizedRadiusNativeFrame j r hrpos hrsmall)).symm
  · rw [Function.comp_apply,
      normalizedRadiusFreeConnectingLift,
      coverProjection_isQuotientCoveringMap.isCoveringMap.liftPath_zero]
    change SpecialPeriods.Triangle.freeCoverLift
        (normalizedRadiusBase j r hrpos hrsmall).1 =
      normalizedRadiusNativeFrame j r hrpos hrsmall •
        normalizedRadiusNativeConnectingPath j hr'pos hrpos hrsmall hrr 0
    rw [(normalizedRadiusNativeConnectingPath j hr'pos hrpos hrsmall hrr).source]
    exact (normalizedRadiusNativeFrame_smul j r hrpos hrsmall).symm

theorem freeCoverLift_normalizedRadiusFreeConnectingEndpoint
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    SpecialPeriods.Triangle.freeCoverLift
        (normalizedRadiusFreeConnectingEndpoint j hr'pos hrpos hr'small hrsmall hrr).1 =
      normalizedRadiusNativeFrame j r hrpos hrsmall •
        normalizedRadiusNativePoint j r' hr'pos := by
  have h := congrFun
    (freeCoverLift_normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr) 1
  change SpecialPeriods.Triangle.freeCoverLift
      (normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr 1) = _
  change SpecialPeriods.Triangle.freeCoverLift
      (normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr 1) = _ at h
  rw [h]
  change normalizedRadiusNativeFrame j r hrpos hrsmall •
      normalizedRadiusNativeConnectingPath j hr'pos hrpos hrsmall hrr 1 = _
  rw [(normalizedRadiusNativeConnectingPath j hr'pos hrpos hrsmall hrr).target]

theorem normalizedRadiusFreeConnectingEndpoint_project
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    coverProjection
        (normalizedRadiusFreeConnectingEndpoint j hr'pos hrpos hr'small hrsmall hrr).1 =
      coverProjection (normalizedRadiusBase j r' hr'pos hr'small).1 := by
  have hp := congrFun
    (normalizedRadiusFreeConnectingLift_project j hr'pos hrpos hr'small hrsmall hrr) 1
  change coverProjection
      (normalizedRadiusFreeConnectingLift j hr'pos hrpos hr'small hrsmall hrr 1) = _
  simpa only [Function.comp_apply,
    (normalizedRadiusAmbientConnectingPath j hr'pos hrpos hr'small hrsmall hrr).target] using hp

noncomputable def normalizedRadiusEndpointDeck
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) : FreeGroup Bool :=
  (coverProjection_isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
    (normalizedRadiusFreeConnectingEndpoint_project j hr'pos hrpos hr'small hrsmall hrr).symm).choose

theorem normalizedRadiusEndpointDeck_smul
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    normalizedRadiusEndpointDeck j hr'pos hrpos hr'small hrsmall hrr •
        (normalizedRadiusFreeConnectingEndpoint j hr'pos hrpos hr'small hrsmall hrr).1 =
      (normalizedRadiusBase j r' hr'pos hr'small).1 :=
  (coverProjection_isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
    (normalizedRadiusFreeConnectingEndpoint_project j hr'pos hrpos hr'small hrsmall hrr).symm).choose_spec

theorem sourceFreeTriangleHom_normalizedRadiusEndpointDeck
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    PeriodFamily.Meridians.sourceFreeTriangleHom
        (normalizedRadiusEndpointDeck j hr'pos hrpos hr'small hrsmall hrr) =
      normalizedRadiusNativeFrame j r' hr'pos hr'small *
        (normalizedRadiusNativeFrame j r hrpos hrsmall)⁻¹ := by
  let _ := SpecialPeriods.triangleRegularProject_covering.isCancelSMul
  let g := normalizedRadiusEndpointDeck j hr'pos hrpos hr'small hrsmall hrr
  let h := normalizedRadiusNativeFrame j r hrpos hrsmall
  let h' := normalizedRadiusNativeFrame j r' hr'pos hr'small
  let z := normalizedRadiusNativePoint j r' hr'pos
  have heq : h' • z = (PeriodFamily.Meridians.sourceFreeTriangleHom g * h) • z := by
    calc
      h' • z = SpecialPeriods.Triangle.freeCoverLift
          (normalizedRadiusBase j r' hr'pos hr'small).1 :=
            normalizedRadiusNativeFrame_smul j r' hr'pos hr'small
      _ = SpecialPeriods.Triangle.freeCoverLift
          (g • (normalizedRadiusFreeConnectingEndpoint j hr'pos hrpos
            hr'small hrsmall hrr).1) := by
          rw [normalizedRadiusEndpointDeck_smul]
      _ = PeriodFamily.Meridians.sourceFreeTriangleHom g •
          SpecialPeriods.Triangle.freeCoverLift
            (normalizedRadiusFreeConnectingEndpoint j hr'pos hrpos
              hr'small hrsmall hrr).1 :=
          SpecialPeriods.Triangle.freeCoverLift_equivariant g _
      _ = PeriodFamily.Meridians.sourceFreeTriangleHom g • (h • z) := by
          rw [freeCoverLift_normalizedRadiusFreeConnectingEndpoint]
      _ = _ := (mul_smul _ _ _).symm
  have hframe : h' = PeriodFamily.Meridians.sourceFreeTriangleHom g * h :=
    IsCancelSMul.right_cancel h' (PeriodFamily.Meridians.sourceFreeTriangleHom g * h) z heq
  calc
    PeriodFamily.Meridians.sourceFreeTriangleHom g =
        (PeriodFamily.Meridians.sourceFreeTriangleHom g * h) * h⁻¹ := by simp
    _ = h' * h⁻¹ := congrArg (fun q => q * h⁻¹) hframe.symm

theorem sourceFreeTriangleHom_normalizedRadiusEndpointDeck_commute
    (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) :
    Commute
      (PeriodFamily.Meridians.sourceFreeTriangleHom
        (normalizedRadiusEndpointDeck j hr'pos hrpos hr'small hrsmall hrr))
      (SpecialPeriods.Triangle.ellipticGenerator j) := by
  rw [sourceFreeTriangleHom_normalizedRadiusEndpointDeck]
  exact (normalizedRadiusNativeFrame_commute j r' hr'pos hr'small).mul_left
    (normalizedRadiusNativeFrame_commute j r hrpos hrsmall).inv_left

theorem regularHomologyRepresentation_eq_of_sourceFreeTriangleHom_eq
    (n : ℕ) {g h : FreeGroup Bool}
    (hgh : PeriodFamily.Meridians.sourceFreeTriangleHom g =
      PeriodFamily.Meridians.sourceFreeTriangleHom h) :
    regularHomologyRepresentation n g = regularHomologyRepresentation n h := by
  apply LinearEquiv.ext
  intro x
  exact congrArg
    (fun q : SpecialPeriods.TriangleGroup =>
      PeriodFamily.Homology.triangleHomologyEquiv q n x) hgh

theorem regularCohomologyRepresentation_eq_of_sourceFreeTriangleHom_eq
    (n : ℕ) {g h : FreeGroup Bool}
    (hgh : PeriodFamily.Meridians.sourceFreeTriangleHom g =
      PeriodFamily.Meridians.sourceFreeTriangleHom h) :
    regularCohomologyRepresentation n g = regularCohomologyRepresentation n h := by
  rw [regularCohomologyRepresentation, LinearRepresentation.contragredient]
  apply LinearEquiv.ext
  intro phi
  apply LinearMap.ext
  intro x
  change phi (regularHomologyRepresentation n g⁻¹ x) =
    phi (regularHomologyRepresentation n h⁻¹ x)
  have hinv : PeriodFamily.Meridians.sourceFreeTriangleHom g⁻¹ =
      PeriodFamily.Meridians.sourceFreeTriangleHom h⁻¹ := by
    rw [map_inv, map_inv, hgh]
  rw [regularHomologyRepresentation_eq_of_sourceFreeTriangleHom_eq
    (g := g⁻¹) (h := h⁻¹) n hinv]

theorem regularCohomologyRepresentation_fixed_of_source_commute
    (n : ℕ) (j : Elliptic.Kind) (g : FreeGroup Bool)
    (hg : Commute (PeriodFamily.Meridians.sourceFreeTriangleHom g)
      (SpecialPeriods.Triangle.ellipticGenerator j))
    (phi : Module.Dual ℤ (FibreHomology n))
    (hphi : regularCohomologyRepresentation n
      (FreeGroup.of (ellipticGenerator j)) phi = phi) :
    regularCohomologyRepresentation n g phi = phi := by
  cases j with
  | three =>
      obtain ⟨k, _hklt, hk⟩ :=
        SpecialPeriods.triangleGenerator₁_commute_eq_pow
          (PeriodFamily.Meridians.sourceFreeTriangleHom g) hg.symm
      have himage : PeriodFamily.Meridians.sourceFreeTriangleHom g =
          PeriodFamily.Meridians.sourceFreeTriangleHom
            ((FreeGroup.of (ellipticGenerator .three)) ^ k) := by
        rw [map_pow,
          W4W1.CenterRelativeFrameInvariant.sourceFreeTriangleHom_localEllipticGenerator]
        exact hk
      rw [regularCohomologyRepresentation_eq_of_sourceFreeTriangleHom_eq n himage]
      exact W4W1.CenterRelativeFrameInvariant.regularCohomologyRepresentation_pow_fixed
        n (ellipticGenerator .three) phi hphi k
  | four =>
      obtain ⟨k, _hklt, hk⟩ :=
        SpecialPeriods.triangleGenerator₂_commute_eq_pow
          (PeriodFamily.Meridians.sourceFreeTriangleHom g) hg.symm
      have himage : PeriodFamily.Meridians.sourceFreeTriangleHom g =
          PeriodFamily.Meridians.sourceFreeTriangleHom
            ((FreeGroup.of (ellipticGenerator .four)) ^ k) := by
        rw [map_pow,
          W4W1.CenterRelativeFrameInvariant.sourceFreeTriangleHom_localEllipticGenerator]
        exact hk
      rw [regularCohomologyRepresentation_eq_of_sourceFreeTriangleHom_eq n himage]
      exact W4W1.CenterRelativeFrameInvariant.regularCohomologyRepresentation_pow_fixed
        n (ellipticGenerator .four) phi hphi k

theorem normalizedRadiusEndpointDeck_fixed
    (n : ℕ) (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r) (phi : LocalInvariantCoefficients n j) :
    normalizedRadiusEndpointDeck j hr'pos hrpos hr'small hrsmall hrr • phi.1 = phi.1 := by
  exact regularCohomologyRepresentation_fixed_of_source_commute n j _
    (sourceFreeTriangleHom_normalizedRadiusEndpointDeck_commute j hr'pos hrpos
      hr'small hrsmall hrr) phi.1
    ((mem_localInvariantSubmodule_iff n j phi.1).mp phi.2)

theorem normalizedRadiusSectionEvaluation_restrict
    (n : ℕ) (j : Elliptic.Kind) {r' r : ℝ}
    (hr'pos : 0 < r') (hrpos : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrr : r' ≤ r)
    (s : PrincipalCoverLocalSystem.equivariantSections
      (M := Module.Dual ℤ (FibreHomology n)) coverProjection
      coverProjection_isQuotientCoveringMap (regularCoordinateDisc j r)) :
    radiusSectionEvaluation n j hr'pos hr'small
        (normalizedRadiusBase j r' hr'pos hr'small)
        (normalizedRadiusComponentStabilizer j r' hr'pos hr'small)
        (PrincipalCoverLocalSystem.restrict coverProjection
          coverProjection_isQuotientCoveringMap (regularCoordinateDisc_mono j hrr) s) =
      radiusSectionEvaluation n j hrpos hrsmall
        (normalizedRadiusBase j r hrpos hrsmall)
        (normalizedRadiusComponentStabilizer j r hrpos hrsmall) s := by
  apply Subtype.ext
  let base := normalizedRadiusBase j r hrpos hrsmall
  let base' := normalizedRadiusBase j r' hr'pos hr'small
  let endpoint :=
    normalizedRadiusFreeConnectingEndpoint j hr'pos hrpos hr'small hrsmall hrr
  let g := normalizedRadiusEndpointDeck j hr'pos hrpos hr'small hrsmall hrr
  have hendpoint : endpoint ∈
      (radiusCyclicComponentData j hrpos hrsmall base
        (normalizedRadiusComponentStabilizer j r hrpos hrsmall)).component := by
    exact pathComponent_subset_component base
      ⟨normalizedRadiusLiftedConnectingPath j hr'pos hrpos hr'small hrsmall hrr⟩
  have hlocal : s.1 endpoint = s.1 base :=
    s.1.apply_eq_of_isPreconnected
      (radiusCyclicComponentData j hrpos hrsmall base
        (normalizedRadiusComponentStabilizer j r hrpos hrsmall)).component_isPreconnected
      hendpoint
      (radiusCyclicComponentData j hrpos hrsmall base
        (normalizedRadiusComponentStabilizer j r hrpos hrsmall)).base_mem
  have hbase' :
      (⟨base'.1, regularCoordinateDisc_mono j hrr base'.2⟩ : RadiusLiftedOpen j r) =
        PrincipalCoverLocalSystem.liftedAction coverProjection
          coverProjection_isQuotientCoveringMap (regularCoordinateDisc j r) g endpoint := by
    apply Subtype.ext
    exact (normalizedRadiusEndpointDeck_smul j hr'pos hrpos hr'small hrsmall hrr).symm
  let phi : LocalInvariantCoefficients n j :=
    radiusSectionEvaluation n j hrpos hrsmall base
      (normalizedRadiusComponentStabilizer j r hrpos hrsmall) s
  have hfix : g • phi.1 = phi.1 :=
    normalizedRadiusEndpointDeck_fixed n j hr'pos hrpos hr'small hrsmall hrr phi
  change s.1 ⟨base'.1, regularCoordinateDisc_mono j hrr base'.2⟩ = s.1 base
  calc
    s.1 ⟨base'.1, regularCoordinateDisc_mono j hrr base'.2⟩ =
        s.1 (PrincipalCoverLocalSystem.liftedAction coverProjection
          coverProjection_isQuotientCoveringMap (regularCoordinateDisc j r) g endpoint) := by
      rw [← hbase']
    _ = g • s.1 endpoint := s.2 g endpoint
    _ = g • s.1 base := congrArg (g • ·) hlocal
    _ = s.1 base := hfix

/-! ## Compatible evaluation on arbitrary neighborhoods -/

abbrev regularGeometricDegreeLocalSystem (n : ℕ) :
    TopCat.Sheaf AddCommGrpCat (TopCat.of SpecialPeriods.Threefold.regularPatch) :=
  PrincipalCoverLocalSystem.sheaf
    (M := Module.Dual ℤ (FibreHomology n)) coverProjection
    coverProjection_isQuotientCoveringMap

abbrev regularNearbyDegreePresheaf (n : ℕ) :
    TopCat.Presheaf AddCommGrpCat (TopCat.of Base) :=
  ((TopCat.Sheaf.pushforward AddCommGrpCat
    (TopCat.Sheaf.OpenRestriction.inclusion regularOpen)).obj
      (regularGeometricDegreeLocalSystem n)).obj

noncomputable def chosenNeighborhoodRadius
    (j : Elliptic.Kind)
    (U : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)) : ℝ :=
  (exists_finiteCoordinateDisc_subset j U.1 U.2).choose

theorem chosenNeighborhoodRadius_pos
    (j : Elliptic.Kind)
    (U : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)) :
    0 < chosenNeighborhoodRadius j U :=
  (exists_finiteCoordinateDisc_subset j U.1 U.2).choose_spec.1

theorem chosenNeighborhoodRadius_small
    (j : Elliptic.Kind)
    (U : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)) :
    chosenNeighborhoodRadius j U ≤
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j) :=
  (exists_finiteCoordinateDisc_subset j U.1 U.2).choose_spec.2.1.le

theorem chosenNeighborhoodDisc_subset
    (j : Elliptic.Kind)
    (U : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)) :
    finiteCoordinateDisc j (chosenNeighborhoodRadius j U) ≤ U.1 :=
  (exists_finiteCoordinateDisc_subset j U.1 U.2).choose_spec.2.2

def normalizedNeighborhoodEvaluationApp
    (n : ℕ) (j : Elliptic.Kind)
    (U : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)) :
    (regularNearbyDegreePresheaf n).obj (op U.1) ⟶
      AddCommGrpCat.of (LocalInvariantCoefficients n j) :=
  (regularNearbyDegreePresheaf n).map
      (homOfLE (chosenNeighborhoodDisc_subset j U)).op ≫
    AddCommGrpCat.ofHom
      (radiusSectionEvaluation n j (chosenNeighborhoodRadius_pos j U)
        (chosenNeighborhoodRadius_small j U)
        (normalizedRadiusBase j (chosenNeighborhoodRadius j U)
          (chosenNeighborhoodRadius_pos j U) (chosenNeighborhoodRadius_small j U))
        (normalizedRadiusComponentStabilizer j (chosenNeighborhoodRadius j U)
          (chosenNeighborhoodRadius_pos j U) (chosenNeighborhoodRadius_small j U)))

abbrev commonNeighborhoodRadius
    (j : Elliptic.Kind)
    (U V : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)) : ℝ :=
  Min.min (chosenNeighborhoodRadius j U) (chosenNeighborhoodRadius j V)

theorem commonNeighborhoodRadius_pos
    (j : Elliptic.Kind)
    (U V : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)) :
    0 < commonNeighborhoodRadius j U V :=
  lt_min (chosenNeighborhoodRadius_pos j U) (chosenNeighborhoodRadius_pos j V)

theorem commonNeighborhoodRadius_le_left
    (j : Elliptic.Kind)
    (U V : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)) :
    commonNeighborhoodRadius j U V ≤ chosenNeighborhoodRadius j U :=
  min_le_left _ _

theorem commonNeighborhoodRadius_le_right
    (j : Elliptic.Kind)
    (U V : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)) :
    commonNeighborhoodRadius j U V ≤ chosenNeighborhoodRadius j V :=
  min_le_right _ _

theorem commonNeighborhoodRadius_small
    (j : Elliptic.Kind)
    (U V : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)) :
    commonNeighborhoodRadius j U V ≤
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j) :=
  (commonNeighborhoodRadius_le_left j U V).trans (chosenNeighborhoodRadius_small j U)

theorem normalizedNeighborhoodEvaluationApp_naturality
    (n : ℕ) (j : Elliptic.Kind)
    {U V : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)}
    (i : U ⟶ V) :
    (regularNearbyDegreePresheaf n).map i.op ≫
        normalizedNeighborhoodEvaluationApp n j U =
      normalizedNeighborhoodEvaluationApp n j V := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  let rU := chosenNeighborhoodRadius j U
  let rV := chosenNeighborhoodRadius j V
  let rW := commonNeighborhoodRadius j U V
  let sU : PrincipalCoverLocalSystem.equivariantSections
      (M := Module.Dual ℤ (FibreHomology n)) coverProjection
      coverProjection_isQuotientCoveringMap (regularCoordinateDisc j rU) :=
    (regularNearbyDegreePresheaf n).map
      (homOfLE (chosenNeighborhoodDisc_subset j U)).op
      ((regularNearbyDegreePresheaf n).map i.op s)
  let sV : PrincipalCoverLocalSystem.equivariantSections
      (M := Module.Dual ℤ (FibreHomology n)) coverProjection
      coverProjection_isQuotientCoveringMap (regularCoordinateDisc j rV) :=
    (regularNearbyDegreePresheaf n).map
      (homOfLE (chosenNeighborhoodDisc_subset j V)).op s
  have hsections :
      PrincipalCoverLocalSystem.restrict coverProjection
          coverProjection_isQuotientCoveringMap
          (regularCoordinateDisc_mono j (commonNeighborhoodRadius_le_left j U V)) sU =
        PrincipalCoverLocalSystem.restrict coverProjection
          coverProjection_isQuotientCoveringMap
          (regularCoordinateDisc_mono j (commonNeighborhoodRadius_le_right j U V)) sV := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro z
    rfl
  have hU := normalizedRadiusSectionEvaluation_restrict n j
    (commonNeighborhoodRadius_pos j U V) (chosenNeighborhoodRadius_pos j U)
    (commonNeighborhoodRadius_small j U V) (chosenNeighborhoodRadius_small j U)
    (commonNeighborhoodRadius_le_left j U V) sU
  have hV := normalizedRadiusSectionEvaluation_restrict n j
    (commonNeighborhoodRadius_pos j U V) (chosenNeighborhoodRadius_pos j V)
    (commonNeighborhoodRadius_small j U V) (chosenNeighborhoodRadius_small j V)
    (commonNeighborhoodRadius_le_right j U V) sV
  have heq :
      radiusSectionEvaluation n j (chosenNeighborhoodRadius_pos j U)
          (chosenNeighborhoodRadius_small j U)
          (normalizedRadiusBase j rU (chosenNeighborhoodRadius_pos j U)
            (chosenNeighborhoodRadius_small j U))
          (normalizedRadiusComponentStabilizer j rU (chosenNeighborhoodRadius_pos j U)
            (chosenNeighborhoodRadius_small j U)) sU =
        radiusSectionEvaluation n j (chosenNeighborhoodRadius_pos j V)
          (chosenNeighborhoodRadius_small j V)
          (normalizedRadiusBase j rV (chosenNeighborhoodRadius_pos j V)
            (chosenNeighborhoodRadius_small j V))
          (normalizedRadiusComponentStabilizer j rV (chosenNeighborhoodRadius_pos j V)
            (chosenNeighborhoodRadius_small j V)) sV := by
    exact hU.symm.trans ((congrArg
      (radiusSectionEvaluation n j (commonNeighborhoodRadius_pos j U V)
        (commonNeighborhoodRadius_small j U V)
        (normalizedRadiusBase j rW (commonNeighborhoodRadius_pos j U V)
          (commonNeighborhoodRadius_small j U V))
        (normalizedRadiusComponentStabilizer j rW (commonNeighborhoodRadius_pos j U V)
          (commonNeighborhoodRadius_small j U V))) hsections).trans hV)
  exact heq

def normalizedNeighborhoodEvaluation
    (n : ℕ) (j : Elliptic.Kind) :
    TopCat.Presheaf.CompatibleNeighborhoodEvaluation
      (regularNearbyDegreePresheaf n) (finitePoint j)
      (AddCommGrpCat.of (LocalInvariantCoefficients n j)) where
  app := normalizedNeighborhoodEvaluationApp n j
  naturality := normalizedNeighborhoodEvaluationApp_naturality n j

theorem normalizedNeighborhoodEvaluationApp_eq_radius_of_subset
    (n : ℕ) (j : Elliptic.Kind)
    (U : TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j))
    (r : ℝ) (hrpos : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (hrU : finiteCoordinateDisc j r ≤ U.1) :
    normalizedNeighborhoodEvaluationApp n j U =
      (regularNearbyDegreePresheaf n).map (homOfLE hrU).op ≫
        AddCommGrpCat.ofHom
          (radiusSectionEvaluation n j hrpos hrsmall
            (normalizedRadiusBase j r hrpos hrsmall)
            (normalizedRadiusComponentStabilizer j r hrpos hrsmall)) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  let rU := chosenNeighborhoodRadius j U
  let rW := Min.min rU r
  have hrWpos : 0 < rW := lt_min (chosenNeighborhoodRadius_pos j U) hrpos
  have hrWU : rW ≤ rU := min_le_left _ _
  have hrWr : rW ≤ r := min_le_right _ _
  have hrWsmall : rW ≤
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j) :=
    hrWU.trans (chosenNeighborhoodRadius_small j U)
  let sU : PrincipalCoverLocalSystem.equivariantSections
      (M := Module.Dual ℤ (FibreHomology n)) coverProjection
      coverProjection_isQuotientCoveringMap (regularCoordinateDisc j rU) :=
    (regularNearbyDegreePresheaf n).map
      (homOfLE (chosenNeighborhoodDisc_subset j U)).op s
  let sr : PrincipalCoverLocalSystem.equivariantSections
      (M := Module.Dual ℤ (FibreHomology n)) coverProjection
      coverProjection_isQuotientCoveringMap (regularCoordinateDisc j r) :=
    (regularNearbyDegreePresheaf n).map (homOfLE hrU).op s
  have hsections :
      PrincipalCoverLocalSystem.restrict coverProjection
          coverProjection_isQuotientCoveringMap (regularCoordinateDisc_mono j hrWU) sU =
        PrincipalCoverLocalSystem.restrict coverProjection
          coverProjection_isQuotientCoveringMap (regularCoordinateDisc_mono j hrWr) sr := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro z
    rfl
  have hU := normalizedRadiusSectionEvaluation_restrict n j
    hrWpos (chosenNeighborhoodRadius_pos j U) hrWsmall
    (chosenNeighborhoodRadius_small j U) hrWU sU
  have hradius := normalizedRadiusSectionEvaluation_restrict n j
    hrWpos hrpos hrWsmall hrsmall hrWr sr
  exact hU.symm.trans ((congrArg
    (radiusSectionEvaluation n j hrWpos hrWsmall
      (normalizedRadiusBase j rW hrWpos hrWsmall)
      (normalizedRadiusComponentStabilizer j rW hrWpos hrWsmall)) hsections).trans hradius)

theorem normalizedNeighborhoodEvaluation_app_coordinateDisc
    (n : ℕ) (j : Elliptic.Kind) (r : ℝ) (hrpos : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    (normalizedNeighborhoodEvaluation n j).app
        ⟨finiteCoordinateDisc j r, finitePoint_mem_finiteCoordinateDisc j hrpos⟩ =
      AddCommGrpCat.ofHom
        (radiusSectionEvaluation n j hrpos hrsmall
          (normalizedRadiusBase j r hrpos hrsmall)
          (normalizedRadiusComponentStabilizer j r hrpos hrsmall)) := by
  change normalizedNeighborhoodEvaluationApp n j
      (⟨finiteCoordinateDisc j r,
        finitePoint_mem_finiteCoordinateDisc j hrpos⟩ :
          TopologicalSpace.OpenNhds (X := TopCat.of Base) (finitePoint j)) = _
  rw [normalizedNeighborhoodEvaluationApp_eq_radius_of_subset n j
      ⟨finiteCoordinateDisc j r, finitePoint_mem_finiteCoordinateDisc j hrpos⟩
      r hrpos hrsmall le_rfl]
  exact CategoryTheory.Category.id_comp _

theorem normalizedNeighborhoodEvaluation_stalkMap_isIso
    (n : ℕ) (j : Elliptic.Kind) :
    IsIso
      (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
        (regularNearbyDegreePresheaf n) (finitePoint j)
        (AddCommGrpCat.of (LocalInvariantCoefficients n j))
        (normalizedNeighborhoodEvaluation n j)) := by
  apply TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap_isIso_of_cofinal
  intro U hxU
  obtain ⟨r, hrpos, hrsmall, hrU⟩ := exists_finiteCoordinateDisc_subset j U hxU
  refine ⟨finiteCoordinateDisc j r, hrU,
    finitePoint_mem_finiteCoordinateDisc j hrpos, ?_⟩
  rw [normalizedNeighborhoodEvaluation_app_coordinateDisc n j r hrpos hrsmall.le]
  exact radiusSectionEvaluation_bijective n j hrpos hrsmall.le
    (normalizedRadiusBase j r hrpos hrsmall.le)
    (normalizedRadiusComponentStabilizer j r hrpos hrsmall.le)

end W4W1.CenterPuncturedRadiusSections

namespace W4W1.CenterHigherNearbyRegularRadiusBridge

open TopCat.Sheaf.OpenRestriction
open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterHigherNearbyCompatibility
open W4W1.CenterHigherNearbyCompatibilityZero
open W4W1.CenterHigherNearbyRemainder
open W4W1.CenterPuncturedRadiusSections
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherComparisonActual
open W4W1.CenterRegularHigherNearbyModels
open W4W1.CenterRegularHigherLocalSystem

/-- The first five, purely regular/topological fields of the degree-two radius output. -/
structure DegreeTwoRadiusEvaluationCore (j : Elliptic.Kind) where
  evaluation : TopCat.Presheaf.CompatibleNeighborhoodEvaluation
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      regularGeometricH2LocalSystem).obj
    (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j))
  evaluation_stalkMap_isIso : IsIso
    (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
      ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
        regularGeometricH2LocalSystem).obj
      (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 2 j)) evaluation)
  base : ∀ (r : ℝ) (_hrpos : 0 < r)
    (_hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    RadiusLiftedOpen j r
  stabilizer : ∀ (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    RadiusComponentStabilizer j r (base r hrpos hradius)
  evaluation_app : ∀ (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    evaluation.app ⟨finiteCoordinateDisc j r,
        finitePoint_mem_finiteCoordinateDisc j hrpos⟩ =
      AddCommGrpCat.ofHom (radiusH2PushforwardEvaluation j hrpos hradius
        (base r hrpos hradius) (stabilizer r hrpos hradius))

/-- The sole native-coordinate field needed to complete a degree-two core. -/
abbrev DegreeTwoRadiusNative (j : Elliptic.Kind)
    (core : DegreeTwoRadiusEvaluationCore j) : Prop :=
  ∀ (r : ℝ) (hrpos : 0 < r)
      (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
      (a : CategoryTheory.Sheaf.H'.{0}
        (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0)
          W4W1.CenterHigherCohomologySpecialization.A) 2
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
          (finiteCoordinateDisc j r))),
    localInvariantTwoToNearby j
        (radiusH2PushforwardEvaluation j hrpos hradius
          (core.base r hrpos hradius) (core.stabilizer r hrpos hradius)
          (comparedCoordinateSection 1 j r
            (coordinateHigherDirectImageSection 0 1 j r a))) =
      coordinateNativeToNearby 0 1 j r hrpos
        (coordinateIntrinsicOpenClass 0 1 j r a)

/-- Add center's independent native field to the degree-two regular/topological core. -/
def degreeTwoRadiusOutputOfCore (j : Elliptic.Kind)
    (core : DegreeTwoRadiusEvaluationCore j)
    (native : DegreeTwoRadiusNative j core) : RequiredDegreeTwoRadiusOutput j where
  evaluation := core.evaluation
  evaluation_stalkMap_isIso := core.evaluation_stalkMap_isIso
  base := core.base
  stabilizer := core.stabilizer
  evaluation_app := core.evaluation_app
  native := native

/-- The first five, purely regular/topological fields of the degree-three radius output. -/
structure DegreeThreeRadiusEvaluationCore (j : Elliptic.Kind) where
  evaluation : TopCat.Presheaf.CompatibleNeighborhoodEvaluation
    ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
      regularGeometricH3LocalSystem).obj
    (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j))
  evaluation_stalkMap_isIso : IsIso
    (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
      ((TopCat.Sheaf.pushforward AddCommGrpCat (inclusion regularOpen)).obj
        regularGeometricH3LocalSystem).obj
      (finitePoint j) (AddCommGrpCat.of (LocalInvariantCoefficients 3 j)) evaluation)
  base : ∀ (r : ℝ) (_hrpos : 0 < r)
    (_hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    RadiusLiftedOpen j r
  stabilizer : ∀ (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    RadiusComponentStabilizer j r (base r hrpos hradius)
  evaluation_app : ∀ (r : ℝ) (hrpos : 0 < r)
    (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
    evaluation.app ⟨finiteCoordinateDisc j r,
        finitePoint_mem_finiteCoordinateDisc j hrpos⟩ =
      AddCommGrpCat.ofHom (radiusH3PushforwardEvaluation j hrpos hradius
        (base r hrpos hradius) (stabilizer r hrpos hradius))

/-- The sole native-coordinate field needed to complete a degree-three core. -/
abbrev DegreeThreeRadiusNative (j : Elliptic.Kind)
    (core : DegreeThreeRadiusEvaluationCore j) : Prop :=
  ∀ (r : ℝ) (hrpos : 0 < r)
      (hradius : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
      (a : CategoryTheory.Sheaf.H'.{0}
        (TopCat.ConstantSheaf.sheaf (W4W1.CenterFamily.CenterSpace 0)
          W4W1.CenterHigherCohomologySpecialization.A) 3
        ((Opens.map (CenterPageEntrance.centerProjection 0)).obj
          (finiteCoordinateDisc j r))),
    localInvariantThreeToNearby j
        (radiusH3PushforwardEvaluation j hrpos hradius
          (core.base r hrpos hradius) (core.stabilizer r hrpos hradius)
          (comparedCoordinateSection 2 j r
            (coordinateHigherDirectImageSection 0 2 j r a))) =
      coordinateNativeToNearby 0 2 j r hrpos
        (coordinateIntrinsicOpenClass 0 2 j r a)

/-- Add center's independent native field to the degree-three regular/topological core. -/
def degreeThreeRadiusOutputOfCore (j : Elliptic.Kind)
    (core : DegreeThreeRadiusEvaluationCore j)
    (native : DegreeThreeRadiusNative j core) : RequiredDegreeThreeRadiusOutput j where
  evaluation := core.evaluation
  evaluation_stalkMap_isIso := core.evaluation_stalkMap_isIso
  base := core.base
  stabilizer := core.stabilizer
  evaluation_app := core.evaluation_app
  native := native

/-- Unconditional degree-two core from normalized puncture monodromy. -/
def normalizedDegreeTwoRadiusEvaluationCore (j : Elliptic.Kind) :
    DegreeTwoRadiusEvaluationCore j where
  evaluation := normalizedNeighborhoodEvaluation 2 j
  evaluation_stalkMap_isIso := normalizedNeighborhoodEvaluation_stalkMap_isIso 2 j
  base := normalizedRadiusBase j
  stabilizer := normalizedRadiusComponentStabilizer j
  evaluation_app := normalizedNeighborhoodEvaluation_app_coordinateDisc 2 j

/-- Unconditional degree-three core from normalized puncture monodromy. -/
def normalizedDegreeThreeRadiusEvaluationCore (j : Elliptic.Kind) :
    DegreeThreeRadiusEvaluationCore j where
  evaluation := normalizedNeighborhoodEvaluation 3 j
  evaluation_stalkMap_isIso := normalizedNeighborhoodEvaluation_stalkMap_isIso 3 j
  base := normalizedRadiusBase j
  stabilizer := normalizedRadiusComponentStabilizer j
  evaluation_app := normalizedNeighborhoodEvaluation_app_coordinateDisc 3 j

/-- The all-degree construction also supplies the regular q=0/H¹ nearby evaluation.  This is
only the geometric-local-system consumer; it makes no finite-fibre/native H¹ comparison. -/
abbrev normalizedDegreeOneNeighborhoodEvaluation (j : Elliptic.Kind) :=
  normalizedNeighborhoodEvaluation 1 j

theorem normalizedDegreeOneNeighborhoodEvaluation_stalkMap_isIso
    (j : Elliptic.Kind) :
    IsIso
      (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap
        (regularNearbyDegreePresheaf 1) (finitePoint j)
        (AddCommGrpCat.of (LocalInvariantCoefficients 1 j))
        (normalizedDegreeOneNeighborhoodEvaluation j)) :=
  normalizedNeighborhoodEvaluation_stalkMap_isIso 1 j

end W4W1.CenterHigherNearbyRegularRadiusBridge
