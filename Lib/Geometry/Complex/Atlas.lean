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
diffeomorphism (`open_restriction_maxAtlas_eq`). A homeomorphism transports a complex structure
and is then a biholomorphism (`transport_biholomorph`); transport is functorial
(`transport_comp`, `transport_refl`), unique (`transport_unique`) and compatible with open
restriction (`transport_open`); a continuous linear equivalence of models changes the model
(`modelChange`) without changing the complex structure (`modelChange_identity`).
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

section ChartRepId
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type a} [TopologicalSpace N] [ChartedSpace E N] {n : ℕ∞ω}

/-- The chart lifted along a homeomorphism, evaluated at a point. -/
theorem lift_homeomorph_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [Nonempty Z] (e : OpenPartialHomeomorph X Z) (h : X ≃ₜ Y) (y : Y) :
    e.lift_openEmbedding h.isOpenEmbedding y = e (h.symm y) := by
  conv_lhs => rw [← h.apply_symm_apply y]
  exact OpenPartialHomeomorph.lift_openEmbedding_apply e h.isOpenEmbedding

/-- A continuous map whose representation in the preferred charts is, near the image of every
point, the identity of the model space is `C^n`. -/
theorem contMDiff_of_chartRep_eventuallyEq_id {f : M → N} (hf : Continuous f)
    (h : ∀ x, (chartAt E (f x) ∘ f ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)] id) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) n f :=
  fun x => contMDiffAt_of_chartRep hf.continuousAt (contDiffAt_id.congr_of_eventuallyEq (h x))

end ChartRepId

/-! ## Transport and model change -/

section N04
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type a} [TopologicalSpace N]

/-- A homeomorphism onto a space carrying the transported complex structure is a
biholomorphism. -/
theorem transport_biholomorph [IsManifold 𝓘(ℂ, E) 1 M] (h : M ≃ₜ N) :
    letI := ManifoldAtlasTransport.chartedSpace (H := E) h
    ∃ e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) M N 1, e.toHomeomorph = h := by
  let _i := ManifoldAtlasTransport.chartedSpace (H := E) h
  refine ⟨{ h.toEquiv with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, rfl⟩
  · refine contMDiff_of_chartRep_eventuallyEq_id h.continuous fun x => ?_
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    show (chartAt E (h.symm (h x))).lift_openEmbedding h.isOpenEmbedding
      (h ((chartAt E x).symm z)) = z
    rw [lift_homeomorph_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
      (chartAt E x).right_inv hz]
  · refine contMDiff_of_chartRep_eventuallyEq_id h.symm.continuous fun y => ?_
    have hpt : chartAt E y y = chartAt E (h.symm y) (h.symm y) :=
      lift_homeomorph_apply (chartAt E (h.symm y)) h y
    rw [hpt]
    filter_upwards [(chartAt E (h.symm y)).open_target.mem_nhds
      (mem_chart_target E (h.symm y))] with z hz
    show chartAt E (h.symm y) (h.symm (h ((chartAt E (h.symm y)).symm z))) = z
    rw [Homeomorph.symm_apply_apply, (chartAt E (h.symm y)).right_inv hz]

/-- Transporting twice is transporting along the composite. -/
theorem transport_comp {P : Type b} [TopologicalSpace P]
    [IsManifold 𝓘(ℂ, E) 1 M] (h : M ≃ₜ N) (k : N ≃ₜ P) :
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E))
      (letI := ManifoldAtlasTransport.chartedSpace (H := E) h
       ManifoldAtlasTransport.chartedSpace (H := E) k) =
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E))
      (ManifoldAtlasTransport.chartedSpace (H := E) (h.trans k)) := by
  let cN := ManifoldAtlasTransport.chartedSpace (H := E) h
  have : IsManifold 𝓘(ℂ, E) 1 N := ManifoldAtlasTransport.isManifold 𝓘(ℂ, E) 1 h
  let c₁ := ManifoldAtlasTransport.chartedSpace (H := E) k
  let c₂ := ManifoldAtlasTransport.chartedSpace (H := E) (h.trans k)
  -- the preferred charts of both structures at `y`, evaluated at `y`
  have hpt₁ : ∀ y : P, @chartAt E _ P _ c₁ y y = chartAt E (h.symm (k.symm y)) (h.symm (k.symm y)) := by
    intro y
    show ((chartAt E (h.symm (k.symm y))).lift_openEmbedding h.isOpenEmbedding).lift_openEmbedding
      k.isOpenEmbedding y = _
    rw [lift_homeomorph_apply, lift_homeomorph_apply]
  have hpt₂ : ∀ y : P, @chartAt E _ P _ c₂ y y = chartAt E (h.symm (k.symm y)) (h.symm (k.symm y)) := by
    intro y
    show (chartAt E ((h.trans k).symm y)).lift_openEmbedding (h.trans k).isOpenEmbedding y = _
    rw [lift_homeomorph_apply]
    rfl
  refine maxAtlas_eq_of_contMDiff_id c₁ c₂ (ManifoldAtlasTransport.isManifold 𝓘(ℂ, E) 1 k)
    (ManifoldAtlasTransport.isManifold 𝓘(ℂ, E) 1 (h.trans k)) ?_ ?_
  · refine @contMDiff_of_chartRep_eventuallyEq_id E _ _ P _ c₁ P _ c₂ 1 id continuous_id
      fun y => ?_
    rw [hpt₁]
    filter_upwards [(chartAt E (h.symm (k.symm y))).open_target.mem_nhds
      (mem_chart_target E (h.symm (k.symm y)))] with z hz
    show (chartAt E ((h.trans k).symm y)).lift_openEmbedding (h.trans k).isOpenEmbedding
      (k (h ((chartAt E (h.symm (k.symm y))).symm z))) = z
    rw [lift_homeomorph_apply]
    show chartAt E (h.symm (k.symm y)) (h.symm (k.symm (k (h ((chartAt E (h.symm (k.symm y))).symm z))))) = z
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
      (chartAt E (h.symm (k.symm y))).right_inv hz]
  · refine @contMDiff_of_chartRep_eventuallyEq_id E _ _ P _ c₂ P _ c₁ 1 id continuous_id
      fun y => ?_
    rw [hpt₂]
    filter_upwards [(chartAt E (h.symm (k.symm y))).open_target.mem_nhds
      (mem_chart_target E (h.symm (k.symm y)))] with z hz
    show ((chartAt E (h.symm (k.symm y))).lift_openEmbedding h.isOpenEmbedding).lift_openEmbedding
      k.isOpenEmbedding ((h.trans k) ((chartAt E ((h.trans k).symm y)).symm z)) = z
    rw [lift_homeomorph_apply, lift_homeomorph_apply]
    show chartAt E (h.symm (k.symm y))
      (h.symm (k.symm (k (h ((chartAt E (h.symm (k.symm y))).symm z))))) = z
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
      (chartAt E (h.symm (k.symm y))).right_inv hz]

/-- The complex structure obtained by changing the model along a continuous linear
equivalence `L : E ≃L[ℂ] F`: every chart is composed with `L`. -/
@[instance_reducible]
def modelChange (L : E ≃L[ℂ] F) : ChartedSpace F M where
  atlas := (fun e : OpenPartialHomeomorph M E => e.trans L.toHomeomorph.toOpenPartialHomeomorph) ''
    atlas E M
  chartAt x := (chartAt E x).trans L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simp [mem_chart_source]
  chart_mem_atlas x := ⟨chartAt E x, chart_mem_atlas E x, rfl⟩

/-- Changing the model preserves the manifold property. -/
theorem modelChange_isManifold [IsManifold 𝓘(ℂ, E) 1 M] (L : E ≃L[ℂ] F) :
    letI := modelChange (M := M) L
    IsManifold 𝓘(ℂ, F) 1 M := by
  let _i := modelChange (M := M) L
  refine isManifold_of_contDiffOn 𝓘(ℂ, F) 1 M ?_
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have hc : ContDiffOn ℂ 1 (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) := by
    have := (mem_contDiffGroupoid_iff.1 ((contDiffGroupoid 1 𝓘(ℂ, E)).compatible he he')).1
    simpa [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source] using this
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id, preimage_id, inter_univ]
  have key : ContDiffOn ℂ 1 (L ∘ (e' ∘ e.symm) ∘ L.symm)
      (L.symm ⁻¹' (e.target ∩ e.symm ⁻¹' e'.source)) :=
    L.contDiff.comp_contDiffOn (hc.comp L.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  refine key.congr_mono (fun z _ => rfl) ?_
  intro z hz
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage,
    Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_target,
    mem_univ, true_and, and_true, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.coe_trans, Function.comp_apply] at hz
  exact hz

/-- Changing the model is a biholomorphism on points. -/
theorem modelChange_identity [IsManifold 𝓘(ℂ, E) 1 M] (L : E ≃L[ℂ] F) :
    letI := modelChange (M := M) L
    ∃ e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) M M 1, e.toHomeomorph = Homeomorph.refl M := by
  let c := modelChange (M := M) L
  refine ⟨{ Equiv.refl M with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, rfl⟩
  · refine fun x => @contMDiffAt_of_chartRep E _ _ F _ _ M _ _ M _ c 1 id x continuousAt_id ?_
    refine L.contDiff.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    show L (chartAt E x ((chartAt E x).symm z)) = L z
    rw [(chartAt E x).right_inv hz]
  · refine fun x => @contMDiffAt_of_chartRep F _ _ E _ _ M _ c M _ _ 1 id x continuousAt_id ?_
    refine L.symm.contDiff.contDiffAt.congr_of_eventuallyEq ?_
    have h1 : ContinuousAt L.symm (L (chartAt E x x)) := L.symm.continuous.continuousAt
    have h2 : L.symm (L (chartAt E x x)) ∈ (chartAt E x).target := by
      rw [L.symm_apply_apply]; exact mem_chart_target E x
    filter_upwards [h1.preimage_mem_nhds ((chartAt E x).open_target.mem_nhds h2)] with z hz
    show chartAt E x ((chartAt E x).symm (L.symm z)) = L.symm z
    exact (chartAt E x).right_inv hz

/-- The atlas of the model change. -/
@[simp]
theorem modelChange_atlas (L : E ≃L[ℂ] F) :
    (modelChange (M := M) L).atlas =
    (fun e : OpenPartialHomeomorph M E => e.trans L.toHomeomorph.toOpenPartialHomeomorph) ''
      atlas E M := rfl
end N04

section IdentityFromDiffeomorphs
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type w} [TopologicalSpace N] {n : ℕ∞ω}

/-- If two complex structures on `N` receive diffeomorphisms from the same manifold `M` with the
same underlying map, the identity of `N` is `C^n` from the first structure to the second. -/
theorem contMDiff_id_of_diffeomorphs (c₁ c₂ : ChartedSpace E N)
    (d₁ : @Diffeomorph ℂ _ E _ _ E _ _ E _ E _ 𝓘(ℂ, E) 𝓘(ℂ, E) M _ _ N _ c₁ n)
    (d₂ : @Diffeomorph ℂ _ E _ _ E _ _ E _ E _ 𝓘(ℂ, E) 𝓘(ℂ, E) M _ _ N _ c₂ n)
    (hd : ∀ x, d₁ x = d₂ x) :
    @ContMDiff ℂ _ E _ _ E _ 𝓘(ℂ, E) N _ c₁ E _ _ E _ 𝓘(ℂ, E) N _ c₂ n id := by
  have h₁ : @ContMDiff ℂ _ E _ _ E _ 𝓘(ℂ, E) N _ c₁ E _ _ E _ 𝓘(ℂ, E) M _ _ n
      (@Diffeomorph.symm ℂ _ E _ _ E _ _ E _ E _ 𝓘(ℂ, E) 𝓘(ℂ, E) M _ _ N _ c₁ n d₁) := by
    let _i := c₁
    exact d₁.symm.contMDiff
  have h₂ : @ContMDiff ℂ _ E _ _ E _ 𝓘(ℂ, E) M _ _ E _ _ E _ 𝓘(ℂ, E) N _ c₂ n d₂ := d₂.contMDiff
  have h₃ := @ContMDiff.comp ℂ _ E _ _ E _ 𝓘(ℂ, E) N _ E _ _ E _ 𝓘(ℂ, E) M _ E _ _ E _ 𝓘(ℂ, E) N _
    c₁ _ c₂ _ n _ h₂ h₁
  refine @ContMDiff.congr ℂ _ E _ _ E _ 𝓘(ℂ, E) N _ c₁ E _ _ E _ 𝓘(ℂ, E) N _ c₂ _ id n h₃
    fun y => ?_
  let _i := c₁
  show y = d₂ (d₁.symm y)
  rw [← hd]
  exact (d₁.apply_symm_apply y).symm

end IdentityFromDiffeomorphs

section N04Coherence
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {N : Type w} [TopologicalSpace N]

/-- A complex structure on `N` for which a homeomorphism `h : M ≃ₜ N` is a biholomorphism has
the maximal atlas of the structure transported along `h`. -/
theorem transport_unique (h : M ≃ₜ N) (c : ChartedSpace E N)
    (hc : letI := c; IsManifold 𝓘(ℂ, E) 1 N)
    (hd : letI := c; ∃ d : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) M N 1, d.toHomeomorph = h) :
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E)) c =
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E)) (ManifoldAtlasTransport.chartedSpace (H := E) h) := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨e, he⟩ := transport_biholomorph (E := E) h
  have hde : ∀ x, d x = e x := fun x => congrArg (fun φ : M ≃ₜ N => φ x) (hd.trans he.symm)
  exact maxAtlas_eq_of_contMDiff_id c _ hc (ManifoldAtlasTransport.isManifold 𝓘(ℂ, E) 1 h)
    (contMDiff_id_of_diffeomorphs c _ d e hde)
    (contMDiff_id_of_diffeomorphs _ c e d fun x => (hde x).symm)

/-- Transport along the identity gives back the original structure. -/
theorem transport_refl :
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E))
      (ManifoldAtlasTransport.chartedSpace (H := E) (Homeomorph.refl M)) =
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E)) (inferInstance : ChartedSpace E M) := by
  obtain ⟨e, he⟩ := transport_biholomorph (E := E) (Homeomorph.refl M)
  have hex : ∀ x, e x = Diffeomorph.refl 𝓘(ℂ, E) M 1 x := fun x =>
    congrArg (fun φ : M ≃ₜ M => φ x) he
  exact maxAtlas_eq_of_contMDiff_id _ _ (ManifoldAtlasTransport.isManifold 𝓘(ℂ, E) 1 _)
    inferInstance (contMDiff_id_of_diffeomorphs _ _ e (Diffeomorph.refl 𝓘(ℂ, E) M 1) hex)
    (contMDiff_id_of_diffeomorphs _ _ (Diffeomorph.refl 𝓘(ℂ, E) M 1) e fun x => (hex x).symm)

/-- Transport commutes with open restriction. -/
theorem transport_open (h : M ≃ₜ N) (V : TopologicalSpace.Opens N) :
    let U : TopologicalSpace.Opens M := ⟨h ⁻¹' (V : Set N), V.isOpen.preimage h.continuous⟩
    let hU : U ≃ₜ V := h.subtype (fun _ => Iff.rfl)
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E))
      (ManifoldAtlasTransport.chartedSpace (H := E) hU) =
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E))
      (letI := ManifoldAtlasTransport.chartedSpace (H := E) h
       inferInstance : ChartedSpace E V) := by
  intro U hU
  let cN := ManifoldAtlasTransport.chartedSpace (H := E) h
  have : IsManifold 𝓘(ℂ, E) 1 N := ManifoldAtlasTransport.isManifold 𝓘(ℂ, E) 1 h
  obtain ⟨eN, heN⟩ := transport_biholomorph (E := E) h
  have heN : ∀ x, eN x = h x := fun x => congrArg (fun φ : M ≃ₜ N => φ x) heN
  -- `hU` as a biholomorphism onto the open subset `V` of `N`
  let dV : @Diffeomorph ℂ _ E _ _ E _ _ E _ E _ 𝓘(ℂ, E) 𝓘(ℂ, E) U _ _ V _
      (TopologicalSpace.Opens.instChartedSpace V) 1 :=
    { hU.toEquiv with
      contMDiff_toFun := by
        rw [holomorphic_into_open_iff]
        refine (eN.contMDiff.comp contMDiff_subtype_val).congr fun u => ?_
        show ((hU u : V) : N) = eN (u : M)
        rw [heN]
        rfl
      contMDiff_invFun := by
        rw [holomorphic_into_open_iff]
        refine (eN.symm.contMDiff.comp contMDiff_subtype_val).congr fun v => ?_
        show ((hU.symm v : U) : M) = eN.symm (v : N)
        rw [show eN.symm (v : N) = h.symm v from
          congrArg (fun φ : M ≃ₜ N => φ.symm v) ‹eN.toHomeomorph = h›]
        rfl }
  let cV := ManifoldAtlasTransport.chartedSpace (H := E) hU
  obtain ⟨eV, heV⟩ := transport_biholomorph (E := E) hU
  have hev : ∀ u, eV u = dV u := fun u => congrArg (fun φ : U ≃ₜ V => φ u) heV
  exact maxAtlas_eq_of_contMDiff_id cV (TopologicalSpace.Opens.instChartedSpace V)
    (ManifoldAtlasTransport.isManifold 𝓘(ℂ, E) 1 hU) inferInstance
    (contMDiff_id_of_diffeomorphs cV _ eV dV hev)
    (contMDiff_id_of_diffeomorphs _ cV dV eV fun u => (hev u).symm)
end N04Coherence

section N04ChartEquation
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type w} [TopologicalSpace M] [ChartedSpace E M]

/-- The preferred chart of the model change. -/
@[simp]
theorem modelChange_chartAt (L : E ≃L[ℂ] F) (x : M) :
    (modelChange (M := M) L).chartAt x =
      (chartAt E x).trans L.toHomeomorph.toOpenPartialHomeomorph := rfl
end N04ChartEquation



end ComplexManifold

end
