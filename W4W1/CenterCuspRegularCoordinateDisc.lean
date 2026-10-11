/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Topology.Sheaves.OpenRestriction
import W4W1.CenterCuspRadiusPreimage

/-!
# Regular punctured coordinate discs at the actual center cusp

A positive coordinate disc about the cusp becomes a punctured complex disc after intersection
with the regular locus. This CHARGED topology owner records the exact homeomorphism, path
connectedness, and radius inclusions needed by a future cusp-side local-system evaluation.

It constructs no covering-space stabilizer, section evaluation, higher-direct-image comparison,
open-restriction compatibility, whole-base section, Leray-page coordinate, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open Set TopologicalSpace Topology


namespace W4W1.CenterCuspRegularCoordinateDisc

open W4W1.CenterCuspRadiusPreimage

attribute [local instance]
  SpecialPeriods.triangleCompactifiedChartedSpace

abbrev Base := SpecialPeriods.TriangleCompactifiedOrbitSpace

abbrev regularOpen : Opens (TopCat.of Base) :=
  SpecialPeriods.Threefold.regularPatch

/-- The part of an ambient cusp coordinate disc lying in the regular locus. -/
abbrev regularCuspCoordinateDisc (r : ℝ) :
    Opens SpecialPeriods.Threefold.regularPatch :=
  TopCat.Sheaf.OpenRestriction.preimageOpen
    regularOpen (cuspCoordinateDisc r)

/-- Interchange the two nested subtypes expressing membership in the regular locus and in the
cusp coordinate disc. -/
def regularCuspCoordinateDiscSwap (r : ℝ) :
    regularCuspCoordinateDisc r ≃ₜ
      {x : cuspCoordinateDisc r //
        x.1 ∈ SpecialPeriods.Threefold.regularPatch} where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- On a sufficiently small cusp coordinate disc, regularity is exactly nonvanishing of the
chart coordinate. -/
def cuspCoordinateDiscRegularHomeomorphPuncturedBall {r : ℝ}
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    {x : cuspCoordinateDisc r //
        x.1 ∈ SpecialPeriods.Threefold.regularPatch} ≃ₜ
      {z : SpecialPeriods.Threefold.coordinateBall r // (z.1 : ℂ) ≠ 0} := by
  let chart := SpecialPeriods.Threefold.punctureChart none
  have hball : Metric.ball (0 : ℂ) r ⊆ chart.target :=
    (Metric.ball_subset_ball hr).trans
      (SpecialPeriods.Threefold.specialBaseCover.coordinateBall_subset_target none)
  let e :=
    (SpecialPeriods.Threefold.coordinateDiscBiholomorph
      (SpecialPeriods.Threefold.puncturePartial none) r hball).toHomeomorph
  apply e.subtype
  intro x
  change
    x.1 ∈ SpecialPeriods.Threefold.regularPatch ↔
      SpecialPeriods.Threefold.punctureChart none x.1 ≠ 0
  exact
    SpecialPeriods.Threefold.specialBaseCover.fillingPatch_regular_iff_coordinate_ne_zero
      none (cuspCoordinateDisc_subset_cuspPatch hr x.2)

/-- The regular part of a sufficiently small cusp coordinate disc is homeomorphic to the
corresponding punctured complex ball. -/
def regularCuspCoordinateDiscHomeomorphPuncturedBall {r : ℝ}
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    regularCuspCoordinateDisc r ≃ₜ
      {z : SpecialPeriods.Threefold.coordinateBall r // (z.1 : ℂ) ≠ 0} :=
  (regularCuspCoordinateDiscSwap r).trans
    (cuspCoordinateDiscRegularHomeomorphPuncturedBall hr)

/-- Interchange the nested coordinate-ball subtype with the literal punctured-ball subtype. -/
def cuspPuncturedCoordinateBallSwap (r : ℝ) :
    {z : SpecialPeriods.Threefold.coordinateBall r // (z.1 : ℂ) ≠ 0} ≃ₜ
      {z : ℂ // z ∈ Metric.ball (0 : ℂ) r \ {0}} where
  toFun z := ⟨z.1.1, z.1.2, z.2⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A positive punctured cusp-coordinate ball is path connected. -/
theorem cuspPuncturedCoordinateBall_pathConnectedSpace {r : ℝ} (hr : 0 < r) :
    PathConnectedSpace
      {z : SpecialPeriods.Threefold.coordinateBall r // (z.1 : ℂ) ≠ 0} := by
  let _ : PathConnectedSpace {z : ℂ // z ∈ Metric.ball (0 : ℂ) r \ {0}} :=
    isPathConnected_iff_pathConnectedSpace.mp
      (SpecialPeriods.Threefold.punctured_complex_ball_isPathConnected hr)
  exact
    (cuspPuncturedCoordinateBallSwap r).symm.surjective.pathConnectedSpace
      (cuspPuncturedCoordinateBallSwap r).symm.continuous

/-- Every sufficiently small positive cusp coordinate disc becomes path connected after removing
the cusp. -/
theorem regularCuspCoordinateDisc_pathConnectedSpace {r : ℝ} (hrpos : 0 < r)
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    PathConnectedSpace (regularCuspCoordinateDisc r) := by
  let _ := cuspPuncturedCoordinateBall_pathConnectedSpace hrpos
  exact
    (regularCuspCoordinateDiscHomeomorphPuncturedBall hr).symm.surjective.pathConnectedSpace
      (regularCuspCoordinateDiscHomeomorphPuncturedBall hr).symm.continuous

/-- Shrinking the cusp coordinate radius gives literal inclusion of the corresponding regular
opens. -/
theorem regularCuspCoordinateDisc_mono {r' r : ℝ} (hrr : r' ≤ r) :
    regularCuspCoordinateDisc r' ≤ regularCuspCoordinateDisc r := by
  intro x hx
  exact ⟨hx.1, Metric.ball_subset_ball hrr hx.2⟩

/-- Regular cusp coordinate discs form a cofinal family among restrictions of ambient
neighborhoods of the cusp. -/
theorem exists_regularCuspCoordinateDisc_subset
    (U : Opens Base) (hcU : cuspPoint ∈ U) :
    ∃ r : ℝ,
      0 < r ∧
      r < SpecialPeriods.Threefold.specialBaseCover.radius none ∧
      regularCuspCoordinateDisc r ≤
        TopCat.Sheaf.OpenRestriction.preimageOpen regularOpen U := by
  obtain ⟨r, hrpos, hrradius, hrU⟩ := exists_cuspCoordinateDisc_subset U hcU
  refine ⟨r, hrpos, hrradius, ?_⟩
  intro x hx
  exact hrU hx

end W4W1.CenterCuspRegularCoordinateDisc
