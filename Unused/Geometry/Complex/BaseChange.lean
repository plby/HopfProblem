/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.BaseChange

/-!
# Unused source text of `Lib.Geometry.Complex.BaseChange`

The pullback of a period family composed the old local injective frames with the base map; it
now composes the local quotient matrices. The old field definition of `pullbackFamily` is kept
verbatim below as text.
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

end ComplexGeometry

end

/-
The old `localFrame` field of `ComplexGeometry.pullbackFamily`:

  localFrame b := by
    obtain ⟨U, hbU, M, hM, hMr⟩ := P.localFrame (f b)
    refine ⟨⟨f ⁻¹' U, U.isOpen.preimage (hol_continuous a'.charts a.charts hf)⟩, hbU, M ∘ f, ?_,
      fun z hz => hMr (f z) hz⟩
    letI := a.charts
    letI := a'.charts
    have hM' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] W) 1 M U := hM
    have hf' : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) 1 f := hf
    exact hM'.comp hf'.contMDiffOn fun z hz => hz
-/
