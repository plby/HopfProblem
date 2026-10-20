/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.NativeCircuit
import W4W1.CenterNativeComplexAtlas

/-!
# The old complex atlas as an analytic realization of the native zero center

The native zero center `X₀ = P.closed.Space 0` and the old analytic threefold at zero framing
`CenterFamily.CenterSpace 0` are both homeomorphic to the six-sphere (`native_w1_zero` and
`CenterNativeComplexAtlas.homeomorph`).  Composing the two homeomorphisms transports the complex
atlas of the old threefold (`centerSpace_zero_isComplexManifold`, modelled on `ℂ × ComplexPlane₂`)
to `X₀`; the model change `modelEquiv` rewrites it on `EuclideanSpace ℂ (Fin 3)`.  The result is
an `AnalyticRealization P.closed`, the hypothesis of `mathoverflow_1973_of_native`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace W4W1.LegacyAnalyticRealization

open Center.Native

/-- A homeomorphism from the old zero threefold to the native zero center, through the
six-sphere. -/
def homeomorph (P : Placeholders) : CenterFamily.CenterSpace 0 ≃ₜ P.closed.Space 0 :=
  CenterNativeComplexAtlas.homeomorph.trans (Classical.choice (native_w1_zero P)).symm

/-- The complex atlas of the old threefold transported to the native zero center. -/
def legacyAnalyticRealization (P : Placeholders) : AnalyticRealization P.closed :=
  letI := CenterFamily.chartedSpace 0
  letI := CenterNativeComplexAtlas.centerSpace_zero_isComplexManifold
  letI := ManifoldAtlasTransport.chartedSpace (H := ℂ × ComplexPlane₂) (homeomorph P)
  letI := ManifoldAtlasTransport.isManifold 𝓘(ℂ, ℂ × ComplexPlane₂) ω (homeomorph P)
  letI := SpecialPeriods.Threefold.ModelChange.chartedSpace CenterNativeComplexAtlas.modelEquiv
    (P.closed.Space 0)
  letI := SpecialPeriods.Threefold.ModelChange.isManifold CenterNativeComplexAtlas.modelEquiv
    (P.closed.Space 0) ω
  { chartedSpace := inferInstance, isManifold := inferInstance }

/-- The statement of `Challenge.lean` from the native circuit and the old complex atlas. -/
theorem mathoverflow_1973_of_legacyRealization (P : Placeholders) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
  mathoverflow_1973_of_native P (legacyAnalyticRealization P)

end W4W1.LegacyAnalyticRealization

end
