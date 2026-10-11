/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CenterFamily
import Lib.Geometry.Manifold.RestrictScalars
import Lib.Geometry.Manifold.Gluing.OverBase

/-!
# Global topology of the center family

The primitive-gamma shear changes only one overlap map.  The local pieces, their projections to the
compact base, and every projection fibre are unchanged.  Consequently the standard proper-gluing
arguments apply to every `CenterSpace ell`: the carrier is compact, Hausdorff, second countable,
connected, and its projection is proper.

This is a charged routing module.  The reusable gluing theorems already belong to
`ThreefoldGluing.Data`; this file supplies only the center family's concrete local-projection
receipts. At framing zero it also proves real smooth compatibility of the existing native
atlas from shared local geometry and on-source transition agreement. It makes no nonzero
smoothness, complex-realization, cohomology, Leray, or sphere-recognition claim.
-/

open Set Function Topology
open scoped ContDiff Manifold

noncomputable section

namespace W4W1.CenterFamily



attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.Threefold.localPiece_nonempty
  SpecialPeriods.Threefold.localPiece_t2Space
  SpecialPeriods.Threefold.localPiece_secondCountable

/-- Shearing the overlap does not change any local projection. -/
theorem twistedLocalProjection_eq (ell : ℤ) (i : (twistedStar ell).toData.J) :
    (twistedStar ell).toData.localProjection i =
      SpecialPeriods.Threefold.gluingData.localProjection i :=
  rfl

/-- Every local projection in the sheared star remains proper. -/
theorem twistedLocalProjection_proper (ell : ℤ) (i : (twistedStar ell).toData.J) :
    IsProperMap ((twistedStar ell).toData.localProjection i) := by
  rw [twistedLocalProjection_eq]
  exact SpecialPeriods.Threefold.gluingData_localProjection_proper i

/-- Every local projection fibre in the sheared star remains connected. -/
theorem twistedLocalProjection_fibre_isConnected (ell : ℤ)
    (i : (twistedStar ell).toData.J) (b : (twistedStar ell).toData.patch i) :
    IsConnected ((twistedStar ell).toData.localProjection i ⁻¹' {b}) := by
  rw [twistedLocalProjection_eq]
  exact SpecialPeriods.Threefold.gluingData_localProjection_fibre_isConnected i b

/-- The projection of the sheared quotient is proper. -/
theorem twistedProjection_proper (ell : ℤ) :
    IsProperMap ((twistedStar ell).toData.projection) :=
  (twistedStar ell).toData.projection_proper (twistedLocalProjection_proper ell)

instance instTwistedSpaceCompact (ell : ℤ) : CompactSpace (TwistedSpace ell) :=
  (twistedStar ell).toData.compactSpace (twistedLocalProjection_proper ell)

instance instTwistedSpaceT2 (ell : ℤ) : T2Space (TwistedSpace ell) := by
  let : ∀ i : (twistedStar ell).toData.J,
      T2Space ((twistedStar ell).toData.piece i) := fun i => by
    change T2Space (SpecialPeriods.Threefold.localPiece i)
    exact SpecialPeriods.Threefold.localPiece_t2Space i
  exact (twistedStar ell).toData.spaceT2

instance instTwistedSpaceSecondCountable (ell : ℤ) :
    SecondCountableTopology (TwistedSpace ell) := by
  let : ∀ i : (twistedStar ell).toData.J,
      SecondCountableTopology ((twistedStar ell).toData.piece i) := fun i => by
    change SecondCountableTopology (SpecialPeriods.Threefold.localPiece i)
    exact SpecialPeriods.Threefold.localPiece_secondCountable i
  exact (twistedStar ell).toData.secondCountableSpace_of_compactBase

instance instTwistedSpaceConnected (ell : ℤ) : ConnectedSpace (TwistedSpace ell) :=
  (twistedStar ell).toData.connectedSpace (twistedLocalProjection_proper ell)
    (twistedLocalProjection_fibre_isConnected ell)

instance instCenterSpaceCompact (ell : ℤ) : CompactSpace (CenterSpace ell) :=
  instTwistedSpaceCompact ell

instance instCenterSpaceT2 (ell : ℤ) : T2Space (CenterSpace ell) :=
  instTwistedSpaceT2 ell

instance instCenterSpaceSecondCountable (ell : ℤ) :
    SecondCountableTopology (CenterSpace ell) :=
  instTwistedSpaceSecondCountable ell

instance instCenterSpaceConnected (ell : ℤ) : ConnectedSpace (CenterSpace ell) :=
  instTwistedSpaceConnected ell

/-- The actual center-family projection is proper for every framing. -/
theorem projection_proper (ell : ℤ) : IsProperMap (projection ell) :=
  (projection_continuous ell).isProperMap

section ZeroSmooth

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.Threefold.localPieceChartedSpace

/-- The existing native zero-framing atlas is real smooth.

Restrict the shared local pieces' analytic geometry to real scalars, keeping their charts.
The original local transitions are likewise real smooth. Every native zero transition has
the same source and agrees there with its original local transition, so it is smooth on
exactly the needed domain; no off-source agreement is required. A change between two native
glued charts is the piece chart composed with that transition and the inverse piece chart.
The generic smooth-gluing theorem therefore proves compatibility of the existing native
atlas. No completed original global atlas is transported, and no nonzero-framing or
complex-realization conclusion is asserted. -/
theorem centerSpace_zero_isSmoothRealManifold :
    letI := CenterFamily.chartedSpace 0
    IsManifold 𝓘(ℝ, ℂ × ComplexPlane₂) ∞ (CenterFamily.CenterSpace 0) := by
  letI : ∀ i : (twistedStar 0).toData.J,
      IsManifold 𝓘(ℝ, ℂ × ComplexPlane₂) ∞ ((twistedStar 0).toData.piece i) := fun i => by
    change IsManifold 𝓘(ℝ, ℂ × ComplexPlane₂) ∞ (SpecialPeriods.Threefold.localPiece i)
    letI := SpecialPeriods.Threefold.localPiece_isManifold i
    letI : IsManifold 𝓘(ℝ, ℂ × ComplexPlane₂) ω (SpecialPeriods.Threefold.localPiece i) :=
      IsManifold.restrictScalars ℝ (𝕜' := ℂ) ω
    exact IsManifold.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have htr : ∀ i j : (twistedStar 0).toData.J,
      ContMDiffOn 𝓘(ℝ, ℂ × ComplexPlane₂) 𝓘(ℝ, ℂ × ComplexPlane₂) ∞
        ((twistedStar 0).toData.transition i j)
        ((twistedStar 0).toData.transition i j).source := by
    intro i j
    have h : ContMDiffOn 𝓘(ℝ, ℂ × ComplexPlane₂) 𝓘(ℝ, ℂ × ComplexPlane₂) ∞
        (SpecialPeriods.Threefold.gluingData.transition i j)
        (SpecialPeriods.Threefold.gluingData.transition i j).source :=
      (SpecialPeriods.Threefold.gluingData_transition_holomorphic i j).restrictScalars.of_le
        (show (∞ : ℕ∞ω) ≤ ω from le_top)
    have he := zeroTransition_eqOnSource i j
    rw [← he.1] at h
    exact (contMDiffOn_congr he.2).mpr h
  exact (twistedStar 0).toData.isManifold_of_contMDiffOn_transition htr

end ZeroSmooth

end W4W1.CenterFamily
