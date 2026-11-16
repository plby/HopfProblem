/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.Gluing
import Center.Native.Complex.OpenCenter
import Center.Native.Complex.ToricCap
import Center.Native.ClosedCenterData

/-!
# The native closed center as a holomorphic gluing

Given complex structures on the open center `X°` and on the toric cusp cap `N₀`, the literal
zero member `X₀ = X° ∪_{φ₀} N₀` of the closed toric family carries the glued complex structure
(`closedAtlas`); when both pieces are complex manifolds and the identification of the two images
of the cusp end is biholomorphic, `X₀` is a complex manifold (`closed_isManifold`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace Center.Native.Complex

section N21
open _root_.Center.Native
local notation "E₃" => EuclideanSpace ℂ (Fin 3)

/-- The complex structure of the literal zero gluing `X° ∪_{φ₀} N₀`: the glued structure of
complex structures on the two pieces. -/
@[instance_reducible]
def closedAtlas (cO : ChartedSpace E₃ OpenCenter)
    (cN : ChartedSpace E₃ toricCuspCap.Cap) : ChartedSpace E₃ (ToricClosed 0) :=
  letI := cO
  letI := cN
  ComplexManifold.glueAtlas (E := E₃) toricCuspCap.cuspEnd_isOpenEmbedding
    (toricCuspCap.shearedCollar_isOpenEmbedding 0)

/-- The zero gluing is a complex manifold when both pieces are and the overlap identification
is biholomorphic. -/
theorem closed_isManifold (cO : ChartedSpace E₃ OpenCenter)
    (cN : ChartedSpace E₃ toricCuspCap.Cap)
    (hO : letI := cO; IsManifold 𝓘(ℂ, E₃) 1 OpenCenter)
    (hN : letI := cN; IsManifold 𝓘(ℂ, E₃) 1 toricCuspCap.Cap)
    (hhol : letI := cO; letI := cN
      ComplexManifold.overlapHolomorphic (E := E₃) toricCuspCap.cuspEnd_isOpenEmbedding
        (toricCuspCap.shearedCollar_isOpenEmbedding 0)) :
    letI := closedAtlas cO cN
    IsManifold 𝓘(ℂ, E₃) 1 (ToricClosed 0) := by
  let _ := cO
  let _ := cN
  have _ : IsManifold 𝓘(ℂ, E₃) 1 OpenCenter := hO
  have _ : IsManifold 𝓘(ℂ, E₃) 1 toricCuspCap.Cap := hN
  exact (ComplexManifold.holomorphic_gluing toricCuspCap.cuspEnd_isOpenEmbedding
    (toricCuspCap.shearedCollar_isOpenEmbedding 0) hhol).1
end N21

section N22
open _root_.Center.Native
local notation "E₃" => EuclideanSpace ℂ (Fin 3)

/-- The exact native analytic realization: the glued complex structure on the literal zero
member `closedCenter.Space 0 = X° ∪_{φ₀} N₀`, packaged as the analytic realization of the
native closed center. -/
def analyticRealization (cO : ChartedSpace E₃ OpenCenter)
    (cN : ChartedSpace E₃ toricCuspCap.Cap)
    (hO : letI := cO; IsManifold 𝓘(ℂ, E₃) 1 OpenCenter)
    (hN : letI := cN; IsManifold 𝓘(ℂ, E₃) 1 toricCuspCap.Cap)
    (hhol : letI := cO; letI := cN
      ComplexManifold.overlapHolomorphic (E := E₃) toricCuspCap.cuspEnd_isOpenEmbedding
        (toricCuspCap.shearedCollar_isOpenEmbedding 0)) :
    AnalyticRealization closedCenter where
  chartedSpace := closedAtlas cO cN
  isManifold := closed_isManifold cO cN hO hN hhol

/-- The charted space of the native analytic realization is the glued structure. -/
@[simp]
theorem analyticRealization_chartedSpace (cO : ChartedSpace E₃ OpenCenter)
    (cN : ChartedSpace E₃ toricCuspCap.Cap)
    (hO : letI := cO; IsManifold 𝓘(ℂ, E₃) 1 OpenCenter)
    (hN : letI := cN; IsManifold 𝓘(ℂ, E₃) 1 toricCuspCap.Cap)
    (hhol : letI := cO; letI := cN
      ComplexManifold.overlapHolomorphic (E := E₃) toricCuspCap.cuspEnd_isOpenEmbedding
        (toricCuspCap.shearedCollar_isOpenEmbedding 0)) :
    (analyticRealization cO cN hO hN hhol).chartedSpace = closedAtlas cO cN := rfl
end N22

section N23
open _root_.Center.Native
local notation "E₃" => EuclideanSpace ℂ (Fin 3)

/-- The projection `X₀ → ℍ/Γ ∪ {cusp}` of the zero member is holomorphic for the glued
structure when its two restrictions — the base projection on `X°` and the cap projection on
`N₀` — are holomorphic and agree on the cusp end. -/
theorem projection_holomorphic (cO : ChartedSpace E₃ OpenCenter)
    (cN : ChartedSpace E₃ toricCuspCap.Cap) (cB : ChartedSpace ℂ CompactBase)
    (hO : letI := cO; IsManifold 𝓘(ℂ, E₃) 1 OpenCenter)
    (hN : letI := cN; IsManifold 𝓘(ℂ, E₃) 1 toricCuspCap.Cap)
    (hB : letI := cB; IsManifold 𝓘(ℂ, ℂ) 1 CompactBase)
    (hhol : letI := cO; letI := cN
      ComplexManifold.overlapHolomorphic (E := E₃) toricCuspCap.cuspEnd_isOpenEmbedding
        (toricCuspCap.shearedCollar_isOpenEmbedding 0))
    (hpO : letI := cO; letI := cB
      ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, ℂ) 1 (fun x : OpenCenter => (baseProjection x : CompactBase)))
    (hpN : letI := cN; letI := cB
      ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, ℂ) 1 toricCuspCap.capProjection)
    (heq : ∀ a, (baseProjection (toricCuspCap.cuspEnd a) : CompactBase) =
      toricCuspCap.capProjection (toricCuspCap.shearedCollar 0 a)) :
    letI := closedAtlas cO cN
    letI := cB
    ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, ℂ) 1 (toricProjection 0) := by
  let _ := cO
  let _ := cN
  let _ := cB
  have _ : IsManifold 𝓘(ℂ, E₃) 1 OpenCenter := hO
  have _ : IsManifold 𝓘(ℂ, E₃) 1 toricCuspCap.Cap := hN
  have _ : IsManifold 𝓘(ℂ, ℂ) 1 CompactBase := hB
  let _ := closedAtlas cO cN
  have hlift := ComplexManifold.holomorphic_glue_lift toricCuspCap.cuspEnd_isOpenEmbedding
    (toricCuspCap.shearedCollar_isOpenEmbedding 0) hhol
    (fun x : OpenCenter => (baseProjection x : CompactBase)) toricCuspCap.capProjection heq
    hpO hpN
  refine hlift.congr fun z => ?_
  rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
  · exact toricCuspCap.projection_inclusion 0 x
  · exact toricCuspCap.projection_capInclusion 0 y
end N23

end Center.Native.Complex

end
