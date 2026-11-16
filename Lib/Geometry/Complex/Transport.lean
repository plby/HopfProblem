/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.PeriodBasics
import Lib.Geometry.Manifold.ChartedSpace.Transport

/-!
# Pulling a complex structure back along a homeomorphism

A homeomorphism `H : X ≃ₜ Y` onto a complex manifold carries the complex atlas of `Y` back to the
given topology of `X`; `H` is then a biholomorphism, a holomorphic map out of `Y` stays
holomorphic after composing with `H`, and the transition maps of the pulled-back charts are those
of `Y`.
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff

namespace ComplexGeometry.CuspFilling

universe u v w z t

/-- The complex atlas pulled back along a homeomorphism. -/
def pullbackAtlas {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    (a : Atlas E Y) (H : X ≃ₜ Y) : Atlas E X where
  charts := by letI := a.charts; exact ManifoldAtlasTransport.chartedSpace (H := E) H.symm
  manifold := by
    let _ := a.charts
    have := a.manifold
    exact ManifoldAtlasTransport.isManifold 𝓘(ℂ, E) 1 H.symm

/-- The pulled-back structure is separated and second countable, `H` is biholomorphic, and
holomorphic maps out of `Y` pull back to holomorphic maps. -/
theorem pullback_projection {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type t} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {S : Type z} [TopologicalSpace S] [T2Space Y] [SecondCountableTopology Y]
    (a : Atlas E Y) (b : Atlas F S) (H : X ≃ₜ Y) (p : Y → S)
    (hp : Hol a.charts b.charts p) :
    T2Space X ∧ SecondCountableTopology X ∧
    Bihol (pullbackAtlas a H).charts a.charts H ∧
    Hol (pullbackAtlas a H).charts b.charts (p ∘ H) := by
  let _ := a.charts
  have := a.manifold
  let _ := b.charts
  have hH : Bihol (pullbackAtlas a H).charts a.charts H := by
    change Bihol (ManifoldAtlasTransport.chartedSpace (H := E) H.symm) a.charts H
    let _ := ManifoldAtlasTransport.chartedSpace (H := E) H.symm
    obtain ⟨e,he⟩ := ComplexManifold.transport_biholomorph (E := E) H.symm
    exact ⟨by simpa only [Hol,← Diffeomorph.coe_toHomeomorph_symm,he,Homeomorph.symm_symm]
        using e.symm.contMDiff,
      by simpa only [Hol,← Diffeomorph.coe_toHomeomorph,he] using e.contMDiff⟩
  let _ := (pullbackAtlas a H).charts
  have h1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 H := hH.1
  have h2 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 p := hp
  exact ⟨H.isEmbedding.t2Space,H.isEmbedding.secondCountableTopology,hH,h2.comp h1⟩

/-- The transitions of the pulled-back charts are the transitions of the original charts. -/
theorem pullback_transition {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    (H : X ≃ₜ Y) (e e' : OpenPartialHomeomorph Y E) :
    (e.lift_openEmbedding H.symm.isOpenEmbedding).symm.trans
      (e'.lift_openEmbedding H.symm.isOpenEmbedding)=e.symm.trans e' := by
  exact ManifoldAtlasTransport.transition_eq H.symm e e'

end ComplexGeometry.CuspFilling
end
