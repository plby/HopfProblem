/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CenterTopology

/-!
# Connected fibres of the actual center projection

This CHARGED adapter records the topological input needed before the degree-zero higher direct
image can be identified with the integral constant sheaf.  It applies the existing general gluing
theorems to the literal center projection for every integer framing.

No sheaf-cohomology, rank-one, transgression, or world-arrow claim is made here.
-/

open Set Function Topology CategoryTheory

noncomputable section

namespace W4W1.CenterFamily



attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.Threefold.chartedSpace

/-- Every fibre of the actual center projection is connected, for every framing. -/
theorem centerProjection_fibre_isConnected (ell : ℤ)
    (b : SpecialPeriods.TriangleCompactifiedOrbitSpace) :
    IsConnected (projection ell ⁻¹' {b}) :=
  (twistedStar ell).toData.projection_fibre_isConnected
    (twistedLocalProjection_fibre_isConnected ell) b

/-- The actual center projection is onto for every framing. -/
theorem centerProjection_surjective (ell : ℤ) : Function.Surjective (projection ell) := by
  intro b
  obtain ⟨x, hx⟩ := (centerProjection_fibre_isConnected ell b).nonempty
  exact ⟨x, hx⟩

/-- Properness plus surjectivity makes every actual center projection a quotient map. -/
theorem centerProjection_isQuotientMap (ell : ℤ) :
    IsQuotientMap (projection ell) :=
  (projection_proper ell).isClosedMap.isQuotientMap (projection_continuous ell)
    (centerProjection_surjective ell)

/-- The inverse image of every connected base set under the actual center projection is
connected.  This is the form needed to compare locally constant sections on a connected basis. -/
theorem centerProjection_preimage_isConnected (ell : ℤ)
    {s : Set SpecialPeriods.TriangleCompactifiedOrbitSpace} (hs : IsConnected s) :
    IsConnected (projection ell ⁻¹' s) :=
  FibreTopology.isConnected_preimage_of_proper_of_connected_fibres
    (projection_proper ell) (centerProjection_fibre_isConnected ell) hs

/-- On open connected base sets, the corresponding actual center preimage is path connected. -/
theorem centerProjection_preimage_isPathConnected (ell : ℤ)
    {s : Set SpecialPeriods.TriangleCompactifiedOrbitSpace} (hsopen : IsOpen s)
    (hs : IsConnected s) : IsPathConnected (projection ell ⁻¹' s) := by
  let : ChartedSpace (ℂ × ComplexPlane₂) (CenterSpace ell) := chartedSpace ell
  let : LocallyPathConnectedSpace (CenterSpace ell) :=
    ChartedSpace.locallyPathConnectedSpace (ℂ × ComplexPlane₂) (CenterSpace ell)
  exact FibreTopology.isPathConnected_preimage_of_proper_of_connected_fibres
    (projection_proper ell) (centerProjection_fibre_isConnected ell) hsopen hs

/-- Every member of the literal four-patch base cover has path-connected center preimage. -/
theorem centerProjection_patch_preimage_isPathConnected (ell : ℤ)
    (i : SpecialPeriods.Threefold.Index) :
    IsPathConnected
      (projection ell ⁻¹'
        (SpecialPeriods.Threefold.specialBaseCover.patch i :
          Set SpecialPeriods.TriangleCompactifiedOrbitSpace)) :=
  centerProjection_preimage_isPathConnected ell
    (SpecialPeriods.Threefold.specialBaseCover.patch i).isOpen
    (SpecialPeriods.Threefold.specialBaseCover.patch_isPathConnected i).isConnected

end W4W1.CenterFamily
