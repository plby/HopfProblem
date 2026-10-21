/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Analysis.Calculus.ContDiff.ComplexBasic
import Lib.Geometry.Manifold.ChartedSpace.Transport

/-!
# Complex atlases: maximal completion, equality, restriction, transport and covers

A complex structure on a topological space is a `ChartedSpace E M` with `IsManifold 𝓘(ℂ, E) 1 M`.
This file compares such structures through their maximal atlases
(`ComplexManifold.maxAtlas`): two structures have the same maximal atlas exactly when their charts
are mutually holomorphic (`maxAtlas_eq_iff`), equivalently when the identity is a structomorphism
(`identity_structomorph_iff`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace ComplexManifold

/-! ## Maximal completion and equality -/

section N02
variable {H : Type u} [TopologicalSpace H] {M : Type v} [TopologicalSpace M]

/-- The maximal `G`-atlas of a charted-space structure `c` on `M`. -/
def maxAtlas (G : StructureGroupoid H) (c : ChartedSpace H M) :
    Set (OpenPartialHomeomorph M H) := letI := c; G.maximalAtlas M

/-- Two charted-space structures are cross-compatible when every chart of the first and every
chart of the second have transition maps in `G`, in both directions. -/
def crossCompatible (G : StructureGroupoid H) (c₁ c₂ : ChartedSpace H M) : Prop :=
  ∀ e ∈ (letI := c₁; atlas H M), ∀ e' ∈ (letI := c₂; atlas H M),
    e.symm.trans e' ∈ G ∧ e'.symm.trans e ∈ G

theorem mem_maxAtlas_iff (G : StructureGroupoid H) (c : ChartedSpace H M)
    {e : OpenPartialHomeomorph M H} :
    e ∈ maxAtlas G c ↔ ∀ e' ∈ (letI := c; atlas H M), e.symm.trans e' ∈ G ∧ e'.symm.trans e ∈ G :=
  Iff.rfl

theorem atlas_subset_maxAtlas (G : StructureGroupoid H) (c : ChartedSpace H M)
    (hc : letI := c; HasGroupoid M G) : (letI := c; atlas H M) ⊆ maxAtlas G c :=
  letI := c
  haveI : HasGroupoid M G := hc
  G.subset_maximalAtlas

theorem compatible_of_mem_maxAtlas (G : StructureGroupoid H) (c : ChartedSpace H M)
    (hc : letI := c; HasGroupoid M G) {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ maxAtlas G c) (he' : e' ∈ maxAtlas G c) : e.symm.trans e' ∈ G :=
  letI := c
  haveI : HasGroupoid M G := hc
  G.compatible_of_mem_maximalAtlas he he'

/-- Two `G`-structures have the same maximal atlas exactly when they are cross-compatible. -/
theorem maxAtlas_eq_iff (G : StructureGroupoid H) (c₁ c₂ : ChartedSpace H M)
    (h₁ : letI := c₁; HasGroupoid M G) (h₂ : letI := c₂; HasGroupoid M G) :
    maxAtlas G c₁ = maxAtlas G c₂ ↔ crossCompatible G c₁ c₂ := by
  constructor
  · intro h e he e' he'
    have h1 : e ∈ maxAtlas G c₁ := atlas_subset_maxAtlas G c₁ h₁ he
    have h2 : e' ∈ maxAtlas G c₁ := h ▸ atlas_subset_maxAtlas G c₂ h₂ he'
    exact ⟨compatible_of_mem_maxAtlas G c₁ h₁ h1 h2, compatible_of_mem_maxAtlas G c₁ h₁ h2 h1⟩
  · intro h
    have A : ∀ e' ∈ (letI := c₂; atlas H M), e' ∈ maxAtlas G c₁ :=
      fun e' he' e he => ⟨(h e he e' he').2, (h e he e' he').1⟩
    have B : ∀ e ∈ (letI := c₁; atlas H M), e ∈ maxAtlas G c₂ :=
      fun e he e' he' => h e he e' he'
    ext f
    constructor
    · intro hf e' he'
      exact ⟨compatible_of_mem_maxAtlas G c₁ h₁ hf (A e' he'),
        compatible_of_mem_maxAtlas G c₁ h₁ (A e' he') hf⟩
    · intro hf e he
      exact ⟨compatible_of_mem_maxAtlas G c₂ h₂ hf (B e he),
        compatible_of_mem_maxAtlas G c₂ h₂ (B e he) hf⟩

/-- Two `G`-structures have the same maximal atlas exactly when the identity of `M` is a
`G`-structomorphism between them. -/
theorem identity_structomorph_iff (G : StructureGroupoid H)
    (c₁ c₂ : ChartedSpace H M)
    (h₁ : letI := c₁; HasGroupoid M G) (h₂ : letI := c₂; HasGroupoid M G) :
    maxAtlas G c₁ = maxAtlas G c₂ ↔
    ∃ e : @Structomorph H _ G M M _ _ c₁ c₂,
      @Structomorph.toHomeomorph H _ G M M _ _ c₁ c₂ e = Homeomorph.refl M := by
  rw [maxAtlas_eq_iff G c₁ c₂ h₁ h₂]
  constructor
  · intro h
    refine ⟨@Structomorph.mk H _ G M M _ _ c₁ c₂ (Homeomorph.refl M) fun c c' hc hc' => ?_, rfl⟩
    change c.symm.trans ((OpenPartialHomeomorph.refl M).trans c') ∈ G
    rw [OpenPartialHomeomorph.refl_trans]
    exact (h c hc c' hc').1
  · rintro ⟨e, he⟩ c hc c' hc'
    have h1 := @Structomorph.mem_groupoid H _ G M M _ _ c₁ c₂ e c c' hc hc'
    rw [he] at h1
    change c.symm.trans ((OpenPartialHomeomorph.refl M).trans c') ∈ G at h1
    rw [OpenPartialHomeomorph.refl_trans] at h1
    refine ⟨h1, ?_⟩
    have h2 := G.symm h1
    rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
      at h2

end N02

end ComplexManifold

end
