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
(`identity_structomorph_iff`), or when the identity is holomorphic in both directions
(`maxAtlas_eq_of_contMDiff_id`). Open subsets carry the restricted structure, for which the
inclusion is a holomorphic local diffeomorphism (`open_inclusion`), maps into them are
holomorphic exactly when their composites with the inclusion are (`holomorphic_into_open_iff`),
and the restricted structure is the only one for which the inclusion is a holomorphic local
diffeomorphism (`open_restriction_maxAtlas_eq`).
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

/-! ## Chart representations of holomorphic maps -/

section ChartRepresentation
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type a} [TopologicalSpace N] [ChartedSpace F N]
  {n : ℕ∞ω}

/-- Membership in the `C^n` groupoid of the model space `E` with the trivial model: both the map
and its inverse are `C^n` on their domains. -/
theorem mem_contDiffGroupoid_iff {e : OpenPartialHomeomorph E E} :
    e ∈ contDiffGroupoid n 𝓘(ℂ, E) ↔
      ContDiffOn ℂ n e e.source ∧ ContDiffOn ℂ n e.symm e.target := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp [contDiffPregroupoid]

/-- The representation of a `C^n` map in two maximal-atlas charts is `C^n` on the set where it
is defined. -/
theorem contDiffOn_chartRep [IsManifold 𝓘(ℂ, E) n M] [IsManifold 𝓘(ℂ, F) n N] {f : M → N}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) n f) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) n M) {e' : OpenPartialHomeomorph N F}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) n N) :
    ContDiffOn ℂ n (e' ∘ f ∘ e.symm) (e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)) := by
  intro z hz
  have hx : e.symm z ∈ e.source := e.map_target hz.1
  have hy : f (e.symm z) ∈ e'.source := hz.2
  have h := (contMDiffAt_iff_of_mem_maximalAtlas he he' hx hy).1 (hf (e.symm z))
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq] at h
  rw [e.right_inv hz.1] at h
  exact h.2.contDiffWithinAt

/-- A map which is continuous at `x` and whose representation in the preferred charts is `C^n`
at the image of `x` is `C^n` at `x`. -/
theorem contMDiffAt_of_chartRep {f : M → N} {x : M} (hc : ContinuousAt f x)
    (h : ContDiffAt ℂ n (chartAt F (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x)) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) n f x := by
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

/-- A map into the source of a local diffeomorphism is `C^n` at a point as soon as its
composite with the local diffeomorphism is. -/
theorem contMDiffAt_of_isLocalDiffeomorphAt_comp {D : Type b} [NormedAddCommGroup D]
    [NormedSpace ℂ D] {X : Type c} [TopologicalSpace X] [ChartedSpace D X]
    {φ : M → N} {g : X → M} {x : X}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) n φ (g x)) (hg : ContinuousAt g x)
    (h : ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, F) n (φ ∘ g) x) :
    ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, E) n g x := by
  obtain ⟨Φ, hx, heq⟩ := hφ
  have h1 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) n Φ.invFun (φ (g x)) := by
    have : Φ (g x) ∈ Φ.target := Φ.map_source hx
    rw [heq hx]
    exact Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds this)
  refine (h1.comp x h).congr_of_eventuallyEq ?_
  have : ∀ᶠ y in 𝓝 x, g y ∈ Φ.source := hg.preimage_mem_nhds (Φ.open_source.mem_nhds hx)
  filter_upwards [this] with y hy
  show g y = Φ.invFun (φ (g y))
  rw [heq hy]
  exact (Φ.left_inv hy).symm

/-- A map into the source of a local diffeomorphism is `C^n` as soon as its composite with the
local diffeomorphism is. -/
theorem contMDiff_of_isLocalDiffeomorph_comp {D : Type b} [NormedAddCommGroup D]
    [NormedSpace ℂ D] {X : Type c} [TopologicalSpace X] [ChartedSpace D X]
    {φ : M → N} {g : X → M}
    (hφ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) n φ) (hg : Continuous g)
    (h : ContMDiff 𝓘(ℂ, D) 𝓘(ℂ, F) n (φ ∘ g)) :
    ContMDiff 𝓘(ℂ, D) 𝓘(ℂ, E) n g :=
  fun x => contMDiffAt_of_isLocalDiffeomorphAt_comp (hφ (g x)) hg.continuousAt (h x)

end ChartRepresentation

/-! ## Equal maximal atlases from holomorphic identities -/

section IdentityComparison
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] {n : ℕ∞ω}

/-- Two complex structures on `M` have the same maximal atlas when the identity is `C^n` in both
directions. -/
theorem maxAtlas_eq_of_contMDiff_id (c₁ c₂ : ChartedSpace E M)
    (h₁ : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ, E) n M _ c₁)
    (h₂ : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ, E) n M _ c₂)
    (h₁₂ : @ContMDiff ℂ _ E _ _ E _ 𝓘(ℂ, E) M _ c₁ E _ _ E _ 𝓘(ℂ, E) M _ c₂ n id)
    (h₂₁ : @ContMDiff ℂ _ E _ _ E _ 𝓘(ℂ, E) M _ c₂ E _ _ E _ 𝓘(ℂ, E) M _ c₁ n id) :
    maxAtlas (contDiffGroupoid n 𝓘(ℂ, E)) c₁ = maxAtlas (contDiffGroupoid n 𝓘(ℂ, E)) c₂ := by
  rw [maxAtlas_eq_iff _ _ _ h₁.toHasGroupoid h₂.toHasGroupoid]
  intro e he e' he'
  have hm₁ : e ∈ maxAtlas (contDiffGroupoid n 𝓘(ℂ, E)) c₁ :=
    atlas_subset_maxAtlas _ c₁ h₁.toHasGroupoid he
  have hm₂ : e' ∈ maxAtlas (contDiffGroupoid n 𝓘(ℂ, E)) c₂ :=
    atlas_subset_maxAtlas _ c₂ h₂.toHasGroupoid he'
  have A := @contDiffOn_chartRep E _ _ E _ _ M _ c₁ M _ c₂ n h₁ h₂ id h₁₂ e hm₁ e' hm₂
  have B := @contDiffOn_chartRep E _ _ E _ _ M _ c₂ M _ c₁ n h₂ h₁ id h₂₁ e' hm₂ e hm₁
  constructor
  · rw [mem_contDiffGroupoid_iff]
    refine ⟨?_, ?_⟩
    · simpa [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source] using A
    · simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.trans_target] using B
  · rw [mem_contDiffGroupoid_iff]
    refine ⟨?_, ?_⟩
    · simpa [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source] using B
    · simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.trans_target] using A

end IdentityComparison


/-! ## Open restriction -/

section N03
set_option linter.unusedSectionVars false
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {N : Type a} [TopologicalSpace N] [ChartedSpace F N]

/-- The inclusion of an open subset, with its inherited complex structure, is a holomorphic
local diffeomorphism. -/
theorem open_inclusion (U : TopologicalSpace.Opens M) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Subtype.val : U → M) := by
  intro x
  have : Nonempty U := ⟨x⟩
  set g : M → U := Function.invFun (Subtype.val : U → M) with hg
  have hgval : ∀ z ∈ (U : Set M), (g z : M) = z := fun z hz =>
    Function.invFun_eq ⟨⟨z, hz⟩, rfl⟩
  refine ⟨{ toFun := Subtype.val
            invFun := g
            source := univ
            target := (U : Set M)
            map_source' := fun y _ => y.2
            map_target' := fun _ _ => trivial
            left_inv' := fun y _ => Function.leftInverse_invFun Subtype.val_injective y
            right_inv' := fun y hy => hgval y hy
            open_source := isOpen_univ
            open_target := U.isOpen
            contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
            contMDiffOn_invFun := ?_ }, trivial, fun _ _ => rfl⟩
  intro y hy
  have hgy : g y = ⟨y, hy⟩ := Subtype.ext (hgval y hy)
  have hval : ∀ᶠ z in 𝓝 y, (g z : M) = z := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact hgval z hz
  refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_of_chartRep ?_ ?_)
  · rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    exact continuousAt_id.congr (hval.mono fun z hz => hz.symm)
  · rw [hgy]
    have h1 : ContinuousAt (chartAt E y).symm (chartAt E y y) :=
      (chartAt E y).continuousAt_symm (mem_chart_target E y)
    have h2 : (chartAt E y).symm (chartAt E y y) ∈ (U : Set M) := by
      rw [(chartAt E y).left_inv (mem_chart_source E y)]; exact hy
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E y).open_target.mem_nhds (mem_chart_target E y),
      h1.preimage_mem_nhds (U.isOpen.mem_nhds h2)] with z hz1 hz2
    show chartAt E y (g ((chartAt E y).symm z) : M) = z
    rw [hgval _ hz2, (chartAt E y).right_inv hz1]

/-- A map into an open subset is holomorphic exactly when its composite with the inclusion is. -/
theorem holomorphic_into_open_iff (U : TopologicalSpace.Opens M) (f : N → U) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) 1 f ↔
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) 1 (Subtype.val ∘ f) := by
  constructor
  · intro hf
    exact contMDiff_subtype_val.comp hf
  · intro hf
    exact contMDiff_of_isLocalDiffeomorph_comp (open_inclusion U)
      (Topology.IsInducing.subtypeVal.continuous_iff.2 hf.continuous) hf

/-- A map is holomorphic on an open subset exactly when its restriction to that subset is
holomorphic. -/
theorem holomorphic_on_open_iff (U : TopologicalSpace.Opens M) (f : M → N) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f U ↔
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (fun x : U => f x) := by
  constructor
  · intro hf x
    exact contMDiffAt_subtype_iff.2 (hf.contMDiffAt (U.isOpen.mem_nhds x.2))
  · intro hf y hy
    exact (contMDiffAt_subtype_iff.1 (hf ⟨y, hy⟩)).contMDiffWithinAt

/-- A complex structure on an open subset for which the inclusion is a holomorphic local
diffeomorphism has the maximal atlas of the inherited structure. -/
theorem open_restriction_maxAtlas_eq (U : TopologicalSpace.Opens M)
    (c : ChartedSpace E U) (hc : letI := c; IsManifold 𝓘(ℂ, E) 1 U)
    (hi : letI := c; IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Subtype.val : U → M)) :
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E)) c =
      maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E)) (TopologicalSpace.Opens.instChartedSpace U) := by
  refine maxAtlas_eq_of_contMDiff_id c (TopologicalSpace.Opens.instChartedSpace U) hc
    inferInstance ?_ ?_
  · exact @contMDiff_of_isLocalDiffeomorph_comp E _ _ E _ _ U _
      (TopologicalSpace.Opens.instChartedSpace U) M _ _ 1 E _ _ U _ c Subtype.val id
      (open_inclusion U) continuous_id (IsLocalDiffeomorph.contMDiff hi)
  · exact @contMDiff_of_isLocalDiffeomorph_comp E _ _ E _ _ U _ c M _ _ 1 E _ _ U _
      (TopologicalSpace.Opens.instChartedSpace U) Subtype.val id hi continuous_id
      contMDiff_subtype_val

end N03

section N03Transitive
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]

/-- Restricting twice is restricting once: for `V ≤ U` the open subset `V` of `M` is
biholomorphic, by the identity on points, to the open subset `V` of `U`. -/
theorem open_restriction_trans (U V : TopologicalSpace.Opens M) (hVU : V ≤ U) :
    let W : TopologicalSpace.Opens U :=
      ⟨Subtype.val ⁻¹' (V : Set M), V.isOpen.preimage continuous_subtype_val⟩
    ∃ d : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) V W 1, ∀ x : V, ((d x : U) : M) = x := by
  intro W
  let d : V ≃ W :=
    { toFun := fun x => ⟨⟨x.1, hVU x.2⟩, x.2⟩
      invFun := fun w => ⟨w.1.1, w.2⟩
      left_inv := fun x => rfl
      right_inv := fun w => rfl }
  refine ⟨{ d with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, fun x => rfl⟩
  · rw [holomorphic_into_open_iff]
    exact contMDiff_inclusion hVU
  · rw [holomorphic_into_open_iff]
    show ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun w : W => ((w : U) : M))
    exact contMDiff_subtype_val.comp contMDiff_subtype_val

end N03Transitive


end ComplexManifold

end
