/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.BaseChange

/-!
# Unused source text of `Lib.Geometry.Complex.BaseChange`

The name `torus_base_change` first denoted the existence of a biholomorphism between the torus
family of the pullback and the fibre product; that statement is now
`pullbackTorus_biholomorphic`, and `torus_base_change` asserts the holomorphy of the base change
map of torus families. The old statement and proof are kept verbatim below as text.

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

/-
The old `ComplexGeometry.torus_base_change` (section with `[T2Space B] [SecondCountableTopology B]`, `[T2Space B'] [SecondCountableTopology B']` and `[IsZLattice ℝ Λ]`):

/-- The torus family of the pullback is the fibre product. -/
theorem torus_base_change :
    ∃ e : (B' × (V ⧸ Λ)) ≃ₜ PullbackTorus f Λ,
      Bihol (torusAtlas (pullbackFamily P a' f hf) Λ).charts (pullbackTotalAtlas P a' f hf Λ).charts e ∧
      ∀ b x, (e (b,x)).val = (b,(f b,x)) := by
  let _t := (torusAtlas (pullbackFamily P a' f hf) Λ).charts
  have _j := (torusAtlas (pullbackFamily P a' f hf) Λ).manifold
  let h := pullbackTorusHomeomorph f Λ (hol_continuous a'.charts a.charts hf)
  let _n := ManifoldAtlasTransport.chartedSpace (H := E' × F) h
  obtain ⟨D, hD⟩ := ComplexManifold.transport_biholomorph (E := E' × F) h
  refine ⟨h, ⟨?_, ?_⟩, fun b x => rfl⟩
  · have hfun : (h : _ → _) = D := by
      funext x
      rw [← Diffeomorph.coe_toHomeomorph, hD]
    show ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h
    rw [hfun]
    exact D.contMDiff
  · have hfun : (h.symm : _ → _) = D.symm := by
      funext x
      rw [← Diffeomorph.coe_toHomeomorph_symm, hD]
    show ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h.symm
    rw [hfun]
    exact D.symm.contMDiff
-/
