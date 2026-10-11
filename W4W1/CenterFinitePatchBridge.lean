/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterProjectionFibres
import Hopf.Proof.LCP.BoundaryTopology

/-!
# Finite-patch charts for the center family

This CHARGED owner identifies the preimage of each elliptic base patch in every framed center
with the corresponding local filling piece, and proves that the chart intertwines the literal
center projection with the unchanged local elliptic projection.

It is a point-set chart for the actual center family. It makes no cohomology, base-change,
higher-direct-image, nearby-cycle, or Leray-page claim.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section



namespace W4W1.CenterFinitePatchBridge

open W4W1.CenterFamily

abbrev Base := SpecialPeriods.TriangleCompactifiedOrbitSpace

abbrev ellipticIndex (j : Elliptic.Kind) : SpecialPeriods.Threefold.Index :=
  Option.some (Option.some j)

abbrev ellipticPatch (j : Elliptic.Kind) : TopologicalSpace.Opens Base :=
  SpecialPeriods.Threefold.specialBaseCover.fillingPatch (Option.some j)

abbrev ellipticPreimage (ell : ℤ) (j : Elliptic.Kind) :=
  projection ell ⁻¹' (ellipticPatch j : Set Base)

/-- The native carrier identification; the nonzero argument is retained for existing clients. -/
def centerToTwistedHomeomorph (ell : ℤ) (_h : ell ≠ 0) :
    CenterSpace ell ≃ₜ TwistedSpace ell :=
  Homeomorph.refl _

theorem centerToTwistedHomeomorph_projection (ell : ℤ) (h : ell ≠ 0)
    (x : CenterSpace ell) :
    projection ell x =
      (twistedStar ell).toData.projection (centerToTwistedHomeomorph ell h x) := rfl

private theorem twistedPreimage_iff_centerPreimage (ell : ℤ) (h : ell ≠ 0)
    (j : Elliptic.Kind) (y : TwistedSpace ell) :
    (twistedStar ell).toData.projection y ∈ (ellipticPatch j : Set Base) ↔
      projection ell ((centerToTwistedHomeomorph ell h).symm y) ∈
        (ellipticPatch j : Set Base) := by
  rw [centerToTwistedHomeomorph_projection ell h,
    (centerToTwistedHomeomorph ell h).apply_symm_apply]

/-- The nonzero interface of the finite-patch bridge, retained for existing clients. -/
def ellipticPatchPreimageHomeomorphOfNe (ell : ℤ) (h : ell ≠ 0)
    (j : Elliptic.Kind) :
    SpecialPeriods.Threefold.SpecialEllipticPiece j ≃ₜ ellipticPreimage ell j :=
  ((twistedStar ell).toData.patchHomeomorph (ellipticIndex j)).trans
    ((centerToTwistedHomeomorph ell h).symm.subtype
      (twistedPreimage_iff_centerPreimage ell h j))

theorem centerToTwistedHomeomorph_ellipticPatchPreimageHomeomorphOfNe
    (ell : ℤ) (h : ell ≠ 0) (j : Elliptic.Kind)
    (x : SpecialPeriods.Threefold.SpecialEllipticPiece j) :
    centerToTwistedHomeomorph ell h
        (ellipticPatchPreimageHomeomorphOfNe ell h j x).1 =
      ((twistedStar ell).toData.patchHomeomorph (ellipticIndex j) x).1 := by
  exact (centerToTwistedHomeomorph ell h).apply_symm_apply _

/-- Every framing uses the same elliptic local piece, and the quotient patch chart identifies
it with the literal preimage of the finite base patch. -/
def ellipticPatchPreimageHomeomorph (ell : ℤ) (j : Elliptic.Kind) :
    SpecialPeriods.Threefold.SpecialEllipticPiece j ≃ₜ ellipticPreimage ell j :=
  (twistedStar ell).toData.patchHomeomorph (ellipticIndex j)

/-- The actual centre projection through the finite patch chart is the unchanged local
elliptic projection, for every framing. -/
theorem ellipticPatchPreimageHomeomorph_projection (ell : ℤ) (j : Elliptic.Kind)
    (x : SpecialPeriods.Threefold.SpecialEllipticPiece j) :
    projection ell (ellipticPatchPreimageHomeomorph ell j x).1 =
      SpecialPeriods.Threefold.specialEllipticPieceProjectionToBase j x :=
  (twistedStar ell).toData.projection_inclusion (ellipticIndex j) x

end W4W1.CenterFinitePatchBridge
