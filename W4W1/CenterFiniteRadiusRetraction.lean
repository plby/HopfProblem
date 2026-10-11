/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Hopf.Proof.LCP.BoundaryTopology

/-!
# Radius-local elliptic filling retractions

The radial deformation of an elliptic filling decreases the norm of the base parameter.  Hence
it restricts to every smaller coordinate-radius neighborhood of the finite point, not only to
the full filling patch.  This is the geometric neighborhood-basis input for proving the
finite-point higher-direct-image stalk comparison by a local lift/kill argument.

This file contains no sheaf-cohomology or higher-direct-image claim.  It only packages the
literal radius-local homotopy equivalence which such a comparison consumes.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace W4W1.CenterFiniteRadiusRetraction


open SpecialPeriods.Threefold.EllipticGeometry

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.Threefold.specialEllipticPieceChartedSpace
  SpecialPeriods.EllipticFilling.specialFullFillingChartedSpace
  SpecialPeriods.Threefold.chartedSpace

/-- The part of the actual local elliptic filling lying over the parameter disc of radius `r`. -/
abbrev RadiusPiece (j : Elliptic.Kind) (r : ℝ) :=
  {x : LocalSpace j // ‖parameter j x‖ < r}

/-- The central surface lies in every positive-radius filling neighborhood. -/
def centralIntoRadiusPiece (j : Elliptic.Kind) {r : ℝ} (hr : 0 < r) :
    C(SpecialPeriods.EllipticFilling.SpecialCentralSurface j, RadiusPiece j r) where
  toFun x := ⟨pieceCentralInclusion j x, by simp [parameter_pieceCentralInclusion, hr]⟩
  continuous_toFun := (pieceCentralInclusion_continuous j).subtype_mk _

/-- Retraction of a radius-local filling neighborhood onto its central surface. -/
def radiusPieceRetraction (j : Elliptic.Kind) (r : ℝ) :
    C(RadiusPiece j r, SpecialPeriods.EllipticFilling.SpecialCentralSurface j) :=
  (pieceSurfaceRetraction j).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- The existing filling deformation never increases the base-parameter norm. -/
theorem pieceStrongDeformationRetraction_parameter_norm_le
    (j : Elliptic.Kind) (t : unitInterval) (x : LocalSpace j) :
    ‖parameter j (pieceStrongDeformationRetraction j (t, x))‖ ≤ ‖parameter j x‖ := by
  exact Elliptic.fillingRadial_projection_norm_le j j.twist
    (Elliptic.mainTwist_admissible j) t x.val

/-- The central-surface retraction is a left inverse on every positive-radius neighborhood. -/
@[simp]
theorem radiusPieceRetraction_comp_centralIntoRadiusPiece
    (j : Elliptic.Kind) {r : ℝ} (hr : 0 < r) :
    (radiusPieceRetraction j r).comp (centralIntoRadiusPiece j hr) = ContinuousMap.id _ := by
  ext x
  exact congrArg (fun f : C(_, _) => f x) (pieceSurfaceRetraction_comp_inclusion j)

/-- The strong deformation retraction of the full local piece restricts to every smaller
positive-radius neighborhood. -/
def radiusPieceStrongDeformationRetraction
    (j : Elliptic.Kind) {r : ℝ} (hr : 0 < r) :
    (ContinuousMap.id (RadiusPiece j r)).HomotopyRel
      ((centralIntoRadiusPiece j hr).comp (radiusPieceRetraction j r))
      (Set.range (centralIntoRadiusPiece j hr)) :=
  restrictedRetractionHomotopy
    (centralSurfaceIntoPiece j) (pieceSurfaceRetraction j)
    (pieceStrongDeformationRetraction j)
    {x : LocalSpace j | ‖parameter j x‖ < r}
    (by
      rintro _ ⟨x, rfl⟩
      change ‖parameter j (pieceCentralInclusion j x)‖ < r
      rw [parameter_pieceCentralInclusion]
      simpa using hr)
    (by
      intro t x hx
      exact (pieceStrongDeformationRetraction_parameter_norm_le j t x).trans_lt hx)

/-- Every positive-radius finite filling neighborhood has the homotopy type of the literal
central surface. -/
def radiusPieceSurfaceHomotopyEquiv
    (j : Elliptic.Kind) {r : ℝ} (hr : 0 < r) :
    SpecialPeriods.EllipticFilling.SpecialCentralSurface j ≃ₕ RadiusPiece j r :=
  retractionHomotopyEquiv (centralIntoRadiusPiece j hr) (radiusPieceRetraction j r)
    (radiusPieceRetraction_comp_centralIntoRadiusPiece j hr)
    (radiusPieceStrongDeformationRetraction j hr)

end W4W1.CenterFiniteRadiusRetraction
