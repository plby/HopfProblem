/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterFinitePatchBridge
import W4W1.CenterFiniteRadiusRetraction

/-!
# Coordinate-radius neighborhoods of an actual charged center fibre

This CHARGED owner joins the arbitrary-framing finite-patch chart to the radius-local elliptic
filling deformation. It remains purely topological: no sheaf-cohomology comparison is asserted.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace W4W1.CenterFiniteRadiusPreimage

open W4W1.CenterFamily
open W4W1.CenterFinitePatchBridge
open W4W1.CenterFiniteRadiusRetraction
open SpecialPeriods.Threefold.EllipticGeometry

abbrev finiteCoordinateDisc (j : Elliptic.Kind) (r : ℝ) :
    TopologicalSpace.Opens Base :=
  SpecialPeriods.Threefold.coordinateDisc
    (SpecialPeriods.Threefold.punctureChart (Option.some j)) r

theorem punctureChart_specialEllipticPieceProjectionToBase
    (j : Elliptic.Kind) (x : LocalSpace j) :
    SpecialPeriods.Threefold.punctureChart (Option.some j)
        (SpecialPeriods.Threefold.specialEllipticPieceProjectionToBase j x) =
      parameter j x := by
  exact SpecialPeriods.Threefold.specialBaseCover.punctureChart_fillingEmbedding
    (Option.some j)
    (SpecialPeriods.EllipticFilling.pieceCoordinate SpecialPeriods.specialPeriodMap
      SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂
      SpecialPeriods.Threefold.specialBaseCover j x)

theorem specialEllipticPieceProjection_mem_coordinateDisc_iff
    (j : Elliptic.Kind) (r : ℝ) (x : LocalSpace j) :
    SpecialPeriods.Threefold.specialEllipticPieceProjectionToBase j x ∈
        finiteCoordinateDisc j r ↔
      ‖parameter j x‖ < r := by
  rw [SpecialPeriods.Threefold.mem_coordinateDisc]
  constructor
  · intro hx
    simpa only [Metric.mem_ball, dist_zero_right,
      punctureChart_specialEllipticPieceProjectionToBase] using hx.2
  · intro hx
    refine ⟨?_, ?_⟩
    · exact SpecialPeriods.Threefold.specialBaseCover.fillingPatch_subset_chart
        (Option.some j) (SpecialPeriods.Threefold.specialEllipticPieceProjection j x).property
    · simpa only [Metric.mem_ball, dist_zero_right,
        punctureChart_specialEllipticPieceProjectionToBase] using hx

theorem specialEllipticPieceProjection_eq_finitePoint_iff
    (j : Elliptic.Kind) (x : LocalSpace j) :
    SpecialPeriods.Threefold.specialEllipticPieceProjectionToBase j x =
        SpecialPeriods.Threefold.puncturePoint (Option.some j) ↔
      parameter j x = 0 := by
  rw [← SpecialPeriods.Threefold.EllipticGeometry.projection_inclusion j x]
  exact SpecialPeriods.Threefold.EllipticGeometry.projection_inclusion_eq_point_iff j x

theorem finiteCoordinateDisc_subset_ellipticPatch
    (j : Elliptic.Kind) {r : ℝ}
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    finiteCoordinateDisc j r ≤ ellipticPatch j := by
  intro x hx
  change x ∈ SpecialPeriods.Threefold.coordinateDisc
    (SpecialPeriods.Threefold.punctureChart (Option.some j)) r at hx
  change x ∈ SpecialPeriods.Threefold.coordinateDisc
    (SpecialPeriods.Threefold.punctureChart (Option.some j))
      (SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
  exact ⟨hx.1, Metric.ball_subset_ball hr hx.2⟩

/-- The actual charged center preimage of a coordinate disc, displayed inside the finite patch.
The outer subtype records membership in the full finite-patch preimage; the inner predicate cuts
out the smaller coordinate disc. -/
abbrev finiteCoordinatePreimageInPatch (ell : ℤ) (j : Elliptic.Kind) (r : ℝ) :=
  {x : ellipticPreimage ell j // projection ell x.1 ∈ finiteCoordinateDisc j r}

/-- The literal actual-center preimage of the coordinate disc. -/
abbrev finiteCoordinatePreimage (ell : ℤ) (j : Elliptic.Kind) (r : ℝ) :=
  projection ell ⁻¹' (finiteCoordinateDisc j r : Set Base)

/-- Forgetting the redundant full-patch membership identifies the nested patch preimage with the
literal inverse image of the smaller coordinate disc. -/
def finiteCoordinatePreimageInPatchHomeomorph
    (ell : ℤ) (j : Elliptic.Kind) {r : ℝ}
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    finiteCoordinatePreimageInPatch ell j r ≃ₜ finiteCoordinatePreimage ell j r where
  toFun x := ⟨x.1.1, x.property⟩
  invFun x :=
    ⟨⟨x.1, finiteCoordinateDisc_subset_ellipticPatch j hr x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The local radius piece is the actual charged coordinate-disc preimage in the finite patch. -/
def radiusPiecePreimageHomeomorph (ell : ℤ) (j : Elliptic.Kind) (r : ℝ) :
    RadiusPiece j r ≃ₜ finiteCoordinatePreimageInPatch ell j r :=
  (ellipticPatchPreimageHomeomorph ell j).subtype
    (p := fun x => ‖parameter j x‖ < r)
    (q := fun x => projection ell x.1 ∈ finiteCoordinateDisc j r)
    (fun x => by
      rw [ellipticPatchPreimageHomeomorph_projection]
      exact (specialEllipticPieceProjection_mem_coordinateDisc_iff j r x).symm)

/-- The radius-local filling model is the literal charged inverse image of the corresponding
base coordinate disc. -/
def radiusPieceActualPreimageHomeomorph
    (ell : ℤ) (j : Elliptic.Kind) {r : ℝ}
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    RadiusPiece j r ≃ₜ finiteCoordinatePreimage ell j r :=
  (radiusPiecePreimageHomeomorph ell j r).trans
    (finiteCoordinatePreimageInPatchHomeomorph ell j hr)

/-- Every sufficiently small positive coordinate-disc preimage in every charged center has the
homotopy type of the local central surface. -/
def centralSurfaceActualPreimageHomotopyEquiv
    (ell : ℤ) (j : Elliptic.Kind) {r : ℝ} (hrpos : 0 < r)
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    SpecialPeriods.EllipticFilling.SpecialCentralSurface j ≃ₕ
      finiteCoordinatePreimage ell j r :=
  (radiusPieceSurfaceHomotopyEquiv j hrpos).trans
    (radiusPieceActualPreimageHomeomorph ell j hr).toHomotopyEquiv

/-! ## The literal finite fibre -/

abbrev finiteFibre (ell : ℤ) (j : Elliptic.Kind) :=
  projection ell ⁻¹' {SpecialPeriods.Threefold.puncturePoint (Option.some j)}

abbrev pieceZeroFibre (j : Elliptic.Kind) :=
  {x : LocalSpace j // parameter j x = 0}

/-- The local central surface is the zero-parameter fibre inside the elliptic filling piece. -/
def centralSurfacePieceZeroHomeomorph (j : Elliptic.Kind) :
    SpecialPeriods.EllipticFilling.SpecialCentralSurface j ≃ₜ pieceZeroFibre j where
  toFun x := ⟨pieceCentralInclusion j x, parameter_pieceCentralInclusion j x⟩
  invFun x := pieceSurfaceRetraction j x.1
  left_inv x := by
    have h := congrArg (fun f : C(_, _) => f x)
      (pieceSurfaceRetraction_comp_inclusion j)
    exact h
  right_inv x := by
    apply Subtype.ext
    change pieceCentralInclusion j (pieceSurfaceRetraction j x.1) = x.1
    have hx : x.1 ∈ Set.range (pieceCentralInclusion j) := by
      rw [pieceCentralInclusion_range]
      exact x.property
    obtain ⟨a, ha⟩ := hx
    rw [← ha]
    have h := congrArg (fun f : C(_, _) => f a)
      (pieceSurfaceRetraction_comp_inclusion j)
    change pieceSurfaceRetraction j (pieceCentralInclusion j a) = a at h
    rw [h]
  continuous_toFun := (pieceCentralInclusion_continuous j).subtype_mk _
  continuous_invFun := (pieceSurfaceRetraction j).continuous.comp continuous_subtype_val

abbrev finiteFibreInPatch (ell : ℤ) (j : Elliptic.Kind) :=
  {x : ellipticPreimage ell j //
    projection ell x.1 = SpecialPeriods.Threefold.puncturePoint (Option.some j)}

/-- The patch chart identifies its zero-parameter local fibre with the charged finite fibre
inside the patch. -/
def pieceZeroFiniteFibreInPatchHomeomorph (ell : ℤ) (j : Elliptic.Kind) :
    pieceZeroFibre j ≃ₜ finiteFibreInPatch ell j :=
  (ellipticPatchPreimageHomeomorph ell j).subtype
    (p := fun x => parameter j x = 0)
    (q := fun x =>
      projection ell x.1 = SpecialPeriods.Threefold.puncturePoint (Option.some j))
    (fun x => by
      rw [ellipticPatchPreimageHomeomorph_projection]
      exact (specialEllipticPieceProjection_eq_finitePoint_iff j x).symm)

/-- The finite point is in its full elliptic patch, so the nested fibre subtype is the literal
actual-center fibre. -/
def finiteFibreInPatchHomeomorph (ell : ℤ) (j : Elliptic.Kind) :
    finiteFibreInPatch ell j ≃ₜ finiteFibre ell j where
  toFun x := ⟨x.1.1, x.property⟩
  invFun x :=
    ⟨⟨x.1, by
      change projection ell x.1 ∈ ellipticPatch j
      rw [x.property]
      exact SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch (Option.some j)⟩,
      x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The local central surface is homeomorphic to the literal finite fibre of every charged
center projection. -/
def centralSurfaceFiniteFibreHomeomorph (ell : ℤ) (j : Elliptic.Kind) :
    SpecialPeriods.EllipticFilling.SpecialCentralSurface j ≃ₜ finiteFibre ell j :=
  (centralSurfacePieceZeroHomeomorph j).trans
    ((pieceZeroFiniteFibreInPatchHomeomorph ell j).trans
      (finiteFibreInPatchHomeomorph ell j))

/-- Every base neighborhood of a finite point contains a positive coordinate disc lying inside
the fixed elliptic patch. -/
theorem exists_finiteCoordinateDisc_subset
    (j : Elliptic.Kind) (U : TopologicalSpace.Opens Base)
    (hjU : SpecialPeriods.Threefold.puncturePoint (Option.some j) ∈ U) :
    ∃ r : ℝ,
      0 < r ∧
      r < SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j) ∧
      finiteCoordinateDisc j r ≤ U := by
  obtain ⟨r, hrpos, hr, _hball, hrU⟩ :=
    SpecialPeriods.Threefold.exists_coordinateDisc_subset
      (SpecialPeriods.Threefold.punctureChart (Option.some j))
      (SpecialPeriods.Threefold.puncturePoint_mem_source (Option.some j))
      (SpecialPeriods.Threefold.punctureChart_point (Option.some j)) U hjU
      (SpecialPeriods.Threefold.specialBaseCover.radius_pos (Option.some j))
  exact ⟨r, hrpos, hr, hrU⟩

theorem finitePoint_mem_finiteCoordinateDisc
    (j : Elliptic.Kind) {r : ℝ} (hr : 0 < r) :
    SpecialPeriods.Threefold.puncturePoint (Option.some j) ∈ finiteCoordinateDisc j r :=
  SpecialPeriods.Threefold.center_mem_coordinateDisc
    (SpecialPeriods.Threefold.punctureChart (Option.some j))
    (SpecialPeriods.Threefold.puncturePoint_mem_source (Option.some j))
    (SpecialPeriods.Threefold.punctureChart_point (Option.some j)) hr

/-- Literal inclusion of the finite fibre into a positive coordinate-disc preimage. -/
def finiteFibreIntoCoordinatePreimage
    (ell : ℤ) (j : Elliptic.Kind) {r : ℝ} (hr : 0 < r) :
    C(finiteFibre ell j, finiteCoordinatePreimage ell j r) where
  toFun x := ⟨x.1, by
    change projection ell x.1 ∈ finiteCoordinateDisc j r
    rw [x.property]
    exact finitePoint_mem_finiteCoordinateDisc j hr⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- For every charge, the literal finite fibre is homotopy equivalent to every sufficiently
small coordinate-disc preimage. -/
def finiteFibreCoordinatePreimageHomotopyEquiv
    (ell : ℤ) (j : Elliptic.Kind) {r : ℝ} (hrpos : 0 < r)
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    finiteFibre ell j ≃ₕ finiteCoordinatePreimage ell j r :=
  (centralSurfaceFiniteFibreHomeomorph ell j).symm.toHomotopyEquiv.trans
    (centralSurfaceActualPreimageHomotopyEquiv ell j hrpos hr)

/-- The forward map of the preceding homotopy equivalence is the literal fibre inclusion. -/
theorem finiteFibreCoordinatePreimageHomotopyEquiv_toFun
    (ell : ℤ) (j : Elliptic.Kind) {r : ℝ} (hrpos : 0 < r)
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    (finiteFibreCoordinatePreimageHomotopyEquiv ell j hrpos hr).toFun =
      finiteFibreIntoCoordinatePreimage ell j hrpos := by
  ext x
  change
    (centralSurfaceFiniteFibreHomeomorph ell j
      ((centralSurfaceFiniteFibreHomeomorph ell j).symm x)).1 = x.1
  exact congrArg Subtype.val
    ((centralSurfaceFiniteFibreHomeomorph ell j).apply_symm_apply x)

/-- Cofinal geometric endpoint: inside every finite-point neighborhood there is a coordinate
disc whose actual charged preimage deformation retracts (up to the displayed homotopy
equivalence) onto the literal fibre, and whose forward map is the literal inclusion. -/
theorem exists_finiteCoordinatePreimage_homotopyEquiv
    (ell : ℤ) (j : Elliptic.Kind) (U : TopologicalSpace.Opens Base)
    (hjU : SpecialPeriods.Threefold.puncturePoint (Option.some j) ∈ U) :
    ∃ (r : ℝ) (hrpos : 0 < r)
      (_hr : r < SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)),
      finiteCoordinateDisc j r ≤ U ∧
      ∃ e : finiteFibre ell j ≃ₕ finiteCoordinatePreimage ell j r,
        e.toFun = finiteFibreIntoCoordinatePreimage ell j hrpos := by
  obtain ⟨r, hrpos, hr, hrU⟩ := exists_finiteCoordinateDisc_subset j U hjU
  exact ⟨r, hrpos, hr, hrU,
    finiteFibreCoordinatePreimageHomotopyEquiv ell j hrpos hr.le,
    finiteFibreCoordinatePreimageHomotopyEquiv_toFun ell j hrpos hr.le⟩

end W4W1.CenterFiniteRadiusPreimage
