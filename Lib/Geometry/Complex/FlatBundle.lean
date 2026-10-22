/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.BaseChange

/-!
# Flat and affine bundles

A space `X → B` covered by trivializations `p⁻¹ U_i ≅ U_i × (V ⧸ Λ)` over a holomorphic period
family on each `U_i`, whose transitions are fibrewise affine `[v] ↦ [A v + t]` with `A`
lattice-preserving and covariant for the planes and `t` with holomorphic frame coordinates
(`MarkedAffineTorusBundle`), carries a complex structure for which the projection is a proper
holomorphic submersion and every trivialization is biholomorphic onto the torus family
(`affine_bundle_complex`). The same holds for flat vector bundles with linear covariant
transitions (`flat_vector_bundle_complex`).

The complex structure is glued from the pieces (`glue_pieces`): transitions between the pieces
are holomorphic because over a small open set they are the affine maps of the restricted
families, read through the restriction biholomorphisms of the torus and vector families.
Submersions are preserved under composition with local diffeomorphisms
(`isSubmersionAt_comp_partialDiffeomorph`, `isSubmersionAt_partialDiffeomorph_comp`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

/-! ### Submersions and local diffeomorphisms -/

section Submersion
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {E' : Type uV} [NormedAddCommGroup E'] [NormedSpace ℂ E']
variable {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace E M₁] [IsManifold 𝓘(ℂ, E) 1 M₁]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') 1 N]

/-- Precomposing a submersion with a partial diffeomorphism gives a submersion. -/
theorem isSubmersionAt_comp_partialDiffeomorph
    (Φ : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) M₁ M 1) {f : M → N} {x : M₁} (hx : x ∈ Φ.source)
    (hf : IsSubmersionAt 𝓘(ℂ, E) 𝓘(ℂ, E') 1 f (Φ x)) :
    IsSubmersionAt 𝓘(ℂ, E) 𝓘(ℂ, E') 1 (f ∘ Φ) x := by
  have hφ₁ := hf.domChart_mem_maximalAtlas
  let φ₂ := Φ.toOpenPartialHomeomorph.trans hf.domChart
  have hφ₂ : φ₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 M₁ := by
    refine mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hφ₁).comp
        (Φ.contMDiffOn_toFun.mono inter_subset_left) fun y hy => hy.2
    · exact Φ.contMDiffOn_invFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ₁).mono inter_subset_left) fun y hy => hy.2
  refine IsSubmersionAt.mk_of_continuousAt
    (hf.contMDiffAt.continuousAt.comp (Φ.toOpenPartialHomeomorph.continuousAt hx)) hf.equiv φ₂
    hf.codChart ⟨hx, hf.mem_domChart_source⟩ hf.mem_codChart_source hφ₂
    hf.codChart_mem_maximalAtlas ?_
  intro z hz
  simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
    modelWithCornersSelf_coe, preimage_id, range_id, inter_univ] at hz
  have hz' : z ∈ hf.domChart.target ∧ hf.domChart.symm z ∈ Φ.target := hz
  have hmem : z ∈ (hf.domChart.extend 𝓘(ℂ, E)).target := by
    rw [OpenPartialHomeomorph.extend_target]
    simpa using hz'.1
  have hw := hf.writtenInCharts hmem
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Function.comp_apply] at hw ⊢
  have he : Φ (φ₂.symm z) = hf.domChart.symm z := Φ.right_inv' hz'.2
  rw [he]
  exact hw

/-- Postcomposing a submersion with a partial diffeomorphism gives a submersion. -/
theorem isSubmersionAt_partialDiffeomorph_comp {N' : Type uB} [TopologicalSpace N']
    [ChartedSpace E' N'] [IsManifold 𝓘(ℂ, E') 1 N']
    (Ψ : PartialDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E') N' N 1) {f : M → N'} {x : M}
    (hfx : f x ∈ Ψ.source) (hf : IsSubmersionAt 𝓘(ℂ, E) 𝓘(ℂ, E') 1 f x) :
    IsSubmersionAt 𝓘(ℂ, E) 𝓘(ℂ, E') 1 (Ψ ∘ f) x := by
  let S := hf.domChart.source ∩ f ⁻¹' Ψ.source
  have hS : IsOpen S := hf.contMDiffOn.continuousOn.isOpen_inter_preimage
    hf.domChart.open_source Ψ.open_source
  have hSsrc : (hf.domChart.restr S).source = S := by
    rw [OpenPartialHomeomorph.restr_source, hS.interior_eq]
    exact inter_eq_right.2 inter_subset_left
  have hφ₂ : hf.domChart.restr S ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 M :=
    restr_mem_maximalAtlas _ hf.domChart_mem_maximalAtlas hS
  let ψ₂ := Ψ.symm.toOpenPartialHomeomorph.trans hf.codChart
  have hψ₁ := hf.codChart_mem_maximalAtlas
  have hψ₂ : ψ₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E') 1 N := by
    refine mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hψ₁).comp
        (Ψ.contMDiffOn_invFun.mono inter_subset_left) fun y hy => hy.2
    · exact Ψ.contMDiffOn_toFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hψ₁).mono inter_subset_left) fun y hy => hy.2
  have hxS : x ∈ S := ⟨hf.mem_domChart_source, hfx⟩
  refine IsSubmersionAt.mk_of_continuousAt
    ((Ψ.toOpenPartialHomeomorph.continuousAt hfx).comp hf.contMDiffAt.continuousAt) hf.equiv
    (hf.domChart.restr S) ψ₂ (by rw [hSsrc]; exact hxS) ?_ hφ₂ hψ₂ ?_
  · refine ⟨Ψ.map_source' hfx, ?_⟩
    have e1 : Ψ.symm (Ψ (f x)) = f x := Ψ.left_inv' hfx
    show Ψ.symm (Ψ (f x)) ∈ hf.codChart.source
    rw [e1]
    exact hf.mem_codChart_source
  · intro z hz
    simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
      modelWithCornersSelf_coe, preimage_id, range_id, inter_univ] at hz
    rw [OpenPartialHomeomorph.restr_target, hS.interior_eq] at hz
    have hmem' : z ∈ (hf.domChart.extend 𝓘(ℂ, E)).target := by
      rw [OpenPartialHomeomorph.extend_target]
      simpa using hz.1
    have hw := hf.writtenInCharts hmem'
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Function.comp_apply] at hw ⊢
    have hmem : f (hf.domChart.symm z) ∈ Ψ.source := hz.2.2
    have e2 : Ψ.symm (Ψ (f ((hf.domChart.restr S).symm z))) = f (hf.domChart.symm z) :=
      Ψ.left_inv' hmem
    show hf.codChart (Ψ.symm (Ψ (f ((hf.domChart.restr S).symm z)))) = _
    rw [e2]
    exact hw

end Submersion

/-! ### Choosing a fixed complement -/

section Complement
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {E'' : Type uV} [NormedAddCommGroup E''] [NormedSpace ℂ E''] [FiniteDimensional ℂ E'']
variable {F₀ : Type uE} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace E'' N]

/-- In finite dimensions every complement of a submersion can be replaced by a fixed space of
the right dimension. -/
theorem isSubmersionAtOfComplement_of_isSubmersionAt
    (hdim : Module.finrank ℂ E = Module.finrank ℂ E'' + Module.finrank ℂ F₀)
    {f : M → N} {x : M} (h : IsSubmersionAt 𝓘(ℂ, E) 𝓘(ℂ, E'') 1 f x) :
    IsSubmersionAtOfComplement F₀ 𝓘(ℂ, E) 𝓘(ℂ, E'') 1 f x := by
  obtain ⟨K, _, _, hK⟩ := h
  let L := hK.equiv
  have hinj : Function.Injective ((L.symm : E'' × K →L[ℂ] E).comp
      (ContinuousLinearMap.inr ℂ E'' K)) := by
    intro k k' hk
    have := L.symm.injective hk
    exact congrArg Prod.snd this
  haveI : FiniteDimensional ℂ K :=
    Module.Finite.of_injective (((L.symm : E'' × K →L[ℂ] E).comp
      (ContinuousLinearMap.inr ℂ E'' K)) : K →ₗ[ℂ] E) hinj
  have hK' : Module.finrank ℂ K = Module.finrank ℂ F₀ := by
    have h1 := L.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod] at h1
    omega
  exact hK.trans_F (ContinuousLinearEquiv.ofFinrankEq hK')

end Complement

/-! ### Gluing complex structures along trivializations -/

section Gluing
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {X : Type u} [TopologicalSpace X] {ι : Type w}

/-- The representation of a holomorphic map in two maximal-atlas charts is holomorphic at the
image of a point of the source. -/
theorem contDiffAt_chartRep_of_mem {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) 1 M] {N : Type uB} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℂ, E) 1 N] {g : M → N} {m : M} (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1 g m)
    {e : OpenPartialHomeomorph M E} {e' : OpenPartialHomeomorph N E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 N) (hm : m ∈ e.source)
    (hgm : g m ∈ e'.source) : ContDiffAt ℂ 1 (e' ∘ g ∘ e.symm) (e m) := by
  have h := (contMDiffAt_iff_of_mem_maximalAtlas he he' hm hgm).1 hg
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq] at h
  exact h.2

/-- A space covered by open sets homeomorphic to complex manifolds, with holomorphic transitions,
is a complex manifold for which the pieces are biholomorphic to the open sets. -/
theorem glue_pieces (M : ι → Type v) [∀ i, TopologicalSpace (M i)] (atl : ∀ i, Atlas E (M i))
    (W : ι → TopologicalSpace.Opens X) (chart : ∀ i, W i ≃ₜ M i) (hcov : ∀ x, ∃ i, x ∈ W i)
    (htr : ∀ i j (m : M i) (n : M j), ((chart i).symm m : X) = (chart j).symm n →
      ∃ g : M i → M j, (∀ m' n', ((chart i).symm m' : X) = (chart j).symm n' → g m' = n') ∧
        (letI := (atl i).charts; letI := (atl j).charts
         ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1 g m)) :
    ∃ c : Atlas E X,
      (∀ i, letI := c.charts; letI := (atl i).charts
        IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun m : M i => ((chart i).symm m : X))) ∧
      ∀ i, Bihol (restrictedAtlas c (W i)).charts (atl i).charts (chart i) := by
  classical
  letI : ∀ i, ChartedSpace E (M i) := fun i => (atl i).charts
  haveI : ∀ i, IsManifold 𝓘(ℂ, E) 1 (M i) := fun i => (atl i).manifold
  let e : ∀ i, M i → X := fun i m => ((chart i).symm m : X)
  have he : ∀ i, IsOpenEmbedding (e i) := fun i =>
    (W i).isOpen.isOpenEmbedding_subtypeVal.comp (chart i).symm.isOpenEmbedding
  have hcov' : ∀ x, ∃ i p, e i p = x := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, chart i ⟨x, hi⟩, by simp [e]⟩
  have ht : ∀ (p q : Sigma M),
      let φ := (chartAt E p.2).lift_openEmbedding (he p.1)
      let ψ := (chartAt E q.2).lift_openEmbedding (he q.1)
      ContDiffOn ℂ 1 (φ.symm.trans ψ) (φ.symm.trans ψ).source := by
    rintro ⟨i, m₀⟩ ⟨j, n₀⟩
    intro φ ψ z hz
    have hz₁ : z ∈ (chartAt E m₀).target := hz.1
    obtain ⟨n, hn, hmn⟩ : e i ((chartAt E m₀).symm z) ∈ e j '' (chartAt E n₀).source := hz.2
    obtain ⟨g, hg, hgm⟩ := htr i j ((chartAt E m₀).symm z) n hmn.symm
    have heq : ∀ z' ∈ (φ.symm.trans ψ).source,
        (φ.symm.trans ψ) z' = (chartAt E n₀ ∘ g ∘ (chartAt E m₀).symm) z' := by
      intro z' hz'
      obtain ⟨n', hn', hmn'⟩ : e i ((chartAt E m₀).symm z') ∈ e j '' (chartAt E n₀).source :=
        hz'.2
      show ψ (e i ((chartAt E m₀).symm z')) = chartAt E n₀ (g ((chartAt E m₀).symm z'))
      rw [← hmn', hg _ _ hmn'.symm]
      exact OpenPartialHomeomorph.lift_openEmbedding_apply _ _
    have hm : (chartAt E m₀).symm z ∈ (chartAt E m₀).source := (chartAt E m₀).map_target hz₁
    have hgn : g ((chartAt E m₀).symm z) = n := hg _ _ hmn.symm
    have hd := contDiffAt_chartRep_of_mem hgm (StructureGroupoid.chart_mem_maximalAtlas _ m₀)
      (StructureGroupoid.chart_mem_maximalAtlas _ n₀) hm (by rw [hgn]; exact hn)
    rw [(chartAt E m₀).right_inv hz₁] at hd
    refine (hd.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(φ.symm.trans ψ).open_source.mem_nhds hz] with z' hz'
    exact heq z' hz'
  obtain ⟨hman, hloc⟩ := ComplexManifold.openEmbeddingCover_isManifold (E := E) e he hcov' ht
  let c : Atlas E X := ⟨ComplexManifold.openEmbeddingCoverAtlas (E := E) e he hcov', hman⟩
  refine ⟨c, hloc, fun i => ⟨?_, ?_⟩⟩
  · let _c := c.charts
    have _cj := c.manifold
    intro w
    have hcomp : e i ∘ chart i = Subtype.val := funext fun w => by simp [e]
    refine ComplexManifold.contMDiffAt_of_isLocalDiffeomorphAt_comp (hloc i (chart i w))
      (chart i).continuous.continuousAt ?_
    rw [hcomp]
    exact contMDiff_subtype_val w
  · refine (hol_restricted_iff c (W i) (atl i) _).2 ?_
    let _c := c.charts
    exact (hloc i).contMDiff

end Gluing

/-! ### Projections of glued bundles -/

section Projection
variable {E₀ : Type uE} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [FiniteDimensional ℂ E₀]
variable {E : Type uV} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {F₀ : Type uV} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
variable {X : Type u} [TopologicalSpace X] {ι : Type w} {B : Type uB} [TopologicalSpace B]

/-- A map which on the pieces of a glued manifold is a holomorphic submersion onto open subsets
of the base is a holomorphic submersion. -/
theorem bundle_projection
    (hdim : Module.finrank ℂ E = Module.finrank ℂ E₀ + Module.finrank ℂ F₀)
    (a : Atlas E₀ B) (c : Atlas E X) (p : X → B)
    (M : ι → Type v) [∀ i, TopologicalSpace (M i)] (atl : ∀ i, Atlas E (M i))
    (D : ι → TopologicalSpace.Opens B) (e : ∀ i, M i → X)
    (he : ∀ i, letI := c.charts; letI := (atl i).charts
      IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (e i))
    (hsurj : ∀ x, ∃ i m, e i m = x) (π : ∀ i, M i → D i)
    (hπ : ∀ i, Hol (atl i).charts (restrictedAtlas a (D i)).charts (π i) ∧
      Submersive (atl i).charts (restrictedAtlas a (D i)).charts (π i))
    (hpe : ∀ i m, p (e i m) = π i m) :
    Hol c.charts a.charts p ∧ Submersive c.charts a.charts p := by
  let _a := a.charts
  have _aj := a.manifold
  let _c := c.charts
  have _cj := c.manifold
  have key : ∀ i (m : M i), letI := (atl i).charts
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E₀) 1 (Subtype.val ∘ π i) m ∧
      ((∀ m', p (e i m') = (Subtype.val ∘ π i) m') ∧
        IsSubmersionAt 𝓘(ℂ, E) 𝓘(ℂ, E₀) 1 (Subtype.val ∘ π i) m) := by
    intro i m
    let _i := (atl i).charts
    have _ij := (atl i).manifold
    have hπ1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E₀) 1 (π i) := (hπ i).1
    have hπ2 : IsSubmersion 𝓘(ℂ, E) 𝓘(ℂ, E₀) 1 (π i) := (hπ i).2
    refine ⟨(contMDiff_subtype_val.comp hπ1) m, fun m' => hpe i m', ?_⟩
    obtain ⟨Ψ, hΨ, hΨeq⟩ := ComplexManifold.open_inclusion (E := E₀) (D i) (π i m)
    have hs := isSubmersionAt_partialDiffeomorph_comp Ψ hΨ (hπ2.isSubmersionAt m)
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [hπ1.continuous.continuousAt.preimage_mem_nhds
      (Ψ.open_source.mem_nhds hΨ)] with m' hm'
    exact (hΨeq hm').symm
  refine ⟨fun x => ?_, ⟨F₀, inferInstance, inferInstance, fun x => ?_⟩⟩
  · obtain ⟨i, m, rfl⟩ := hsurj x
    let _i := (atl i).charts
    have _ij := (atl i).manifold
    obtain ⟨h1, h2, -⟩ := key i m
    refine ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (he i m) ?_
    have : p ∘ e i = Subtype.val ∘ π i := funext h2
    rw [this]
    exact h1
  · obtain ⟨i, m, rfl⟩ := hsurj x
    let _i := (atl i).charts
    have _ij := (atl i).manifold
    obtain ⟨-, h2, h3⟩ := key i m
    obtain ⟨Φ, hΦ, hΦeq⟩ := he i m
    have hx : e i m ∈ Φ.symm.source := by
      rw [hΦeq hΦ]
      exact Φ.map_source' hΦ
    have hΦm : Φ.symm (e i m) = m := by
      rw [hΦeq hΦ]
      exact Φ.left_inv' hΦ
    have hs := isSubmersionAt_comp_partialDiffeomorph Φ.symm hx (by rw [hΦm]; exact h3)
    refine isSubmersionAtOfComplement_of_isSubmersionAt hdim (hs.congr_of_eventuallyEq ?_)
    filter_upwards [Φ.symm.open_source.mem_nhds hx] with y hy
    show (Subtype.val ∘ π i) (Φ.symm y) = p y
    have hy' : Φ.symm y ∈ Φ.source := Φ.map_target' hy
    rw [← h2, hΦeq hy']
    exact congrArg p (Φ.right_inv' hy)

end Projection

/-! ### Nested open subsets -/

section Nested
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Type uB} [TopologicalSpace B]

/-- The open subset `D ∩ O` of `D`. -/
def subOpens (D O : TopologicalSpace.Opens B) : TopologicalSpace.Opens D :=
  ⟨Subtype.val ⁻¹' (O : Set B), O.isOpen.preimage continuous_subtype_val⟩

/-- The inclusion of `D ∩ O` into the ambient manifold is holomorphic. -/
theorem nested_val_hol (a : Atlas E B) (D O : TopologicalSpace.Opens B) :
    Hol (restrictedAtlas (restrictedAtlas a D) (subOpens D O)).charts a.charts
      (fun z : subOpens D O => (z.val.val : B)) := by
  have h1 := restriction_holomorphic (restrictedAtlas a D) (subOpens D O)
  have h2 := restriction_holomorphic a D
  let _1 := (restrictedAtlas (restrictedAtlas a D) (subOpens D O)).charts
  let _2 := (restrictedAtlas a D).charts
  let _3 := a.charts
  have h1' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Subtype.val : subOpens D O → D) := h1
  have h2' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Subtype.val : D → B) := h2
  exact h2'.comp h1'

/-- The identification of `D ∩ O` with an open subset of `O` is holomorphic. -/
theorem nested_to_hol (a : Atlas E B) (D O : TopologicalSpace.Opens B) :
    Hol (restrictedAtlas (restrictedAtlas a D) (subOpens D O)).charts (restrictedAtlas a O).charts
      (fun z : subOpens D O => (⟨z.val.val, z.prop⟩ : O)) :=
  (hol_restricted_iff a O _ _).2 (nested_val_hol a D O)

/-- For `O ≤ D₂` the identification of `D₁ ∩ O` with `D₂ ∩ O` is holomorphic. -/
theorem nested_change_hol (a : Atlas E B) (D₁ D₂ O : TopologicalSpace.Opens B) (hO : O ≤ D₂) :
    Hol (restrictedAtlas (restrictedAtlas a D₁) (subOpens D₁ O)).charts
      (restrictedAtlas (restrictedAtlas a D₂) (subOpens D₂ O)).charts
      (fun z : subOpens D₁ O => (⟨⟨z.val.val, hO z.prop⟩, z.prop⟩ : subOpens D₂ O)) :=
  (hol_restricted_iff (restrictedAtlas a D₂) (subOpens D₂ O) _ _).2
    ((hol_restricted_iff a D₂ _ _).2 (nested_val_hol a D₁ O))

end Nested

/-! ### Frame coordinates over open subsets and restriction of vector families -/

section Frames
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

/-- A map whose coordinates in the frames of a family are holomorphic has holomorphic
coordinates in every frame of the restricted family. -/
theorem pullback_frame_coord_hol (U : TopologicalSpace.Opens B) (s : U → V)
    (hs : ∀ Q : QuotientFrame P, HolOn (restrictedAtlas a U).charts
      (inferInstance : ChartedSpace F F) (fun z => Q.matrix z.val (R.embed (s z)))
      {z | z.val ∈ Q.domain})
    (Q' : QuotientFrame (pullbackFamily P (restrictedAtlas a U) Subtype.val
      (restriction_holomorphic a U))) :
    HolOn (restrictedAtlas a U).charts (inferInstance : ChartedSpace F F)
      (fun z => Q'.matrix z (R.embed (s z))) Q'.domain := by
  let PU := pullbackFamily P (restrictedAtlas a U) Subtype.val (restriction_holomorphic a U)
  let _u := (restrictedAtlas a U).charts
  have _uj := (restrictedAtlas a U).manifold
  show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 _ _
  refine contMDiffOn_of_locally_contMDiffOn fun z₀ hz₀ => ?_
  let Q₀ := frameAt P z₀.val
  let Qr := restrictFrame P U Q₀
  obtain ⟨C, hC, hCeq⟩ := frameChange_holomorphic PU Qr Q'
  refine ⟨(Qr.domain : Set U) ∩ Q'.domain, Qr.domain.isOpen.inter Q'.domain.isOpen,
    ⟨mem_frameAt_domain P z₀.val, hz₀⟩, ?_⟩
  have hC' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1 C ((Qr.domain : Set U) ∩ Q'.domain) := hC
  have hs' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (fun z => Q₀.matrix z.val (R.embed (s z)))
      {z | z.val ∈ Q₀.domain} := hs Q₀
  refine ((hC'.mono inter_subset_right).clm_apply (hs'.mono fun z hz => hz.2.1)).congr
    fun z hz => ?_
  rw [hCeq z hz.2]
  exact (frameChange_apply PU Qr Q' z hz.2 (R.embed (s z))).symm

/-- The vector family of the restriction to an open subset is the open part of the vector
family. -/
theorem vector_restriction (U : TopologicalSpace.Opens B) :
    ∃ e : (U × V) ≃ₜ {q : B × V // q.1 ∈ U},
      Bihol (vectorAtlas (pullbackFamily P (restrictedAtlas a U) Subtype.val
        (restriction_holomorphic a U))).charts
        (restrictedAtlas (vectorAtlas P) ⟨{q : B × V | q.1 ∈ U},
          U.isOpen.preimage continuous_fst⟩).charts e ∧
      ∀ q, (e q).val = (q.1.val, q.2) := by
  let PU := pullbackFamily P (restrictedAtlas a U) Subtype.val (restriction_holomorphic a U)
  let O : TopologicalSpace.Opens (B × V) := ⟨{q : B × V | q.1 ∈ U}, U.isOpen.preimage continuous_fst⟩
  let e : (U × V) ≃ₜ {q : B × V // q.1 ∈ U} :=
    { toFun := fun q => ⟨((q.1 : B), q.2), q.1.2⟩
      invFun := fun q => (⟨(Subtype.val q).1, Subtype.property q⟩, (Subtype.val q).2)
      left_inv := fun q => rfl
      right_inv := fun q => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val) }
  refine ⟨e, ⟨?_, ?_⟩, fun q => rfl⟩
  · exact (hol_restricted_iff (vectorAtlas P) O (vectorAtlas PU) _).2
      (vector_base_change P (restrictedAtlas a U) Subtype.val (restriction_holomorphic a U))
  · classical
    let _2 := (restrictedAtlas (vectorAtlas P) O).charts
    have _2m := (restrictedAtlas (vectorAtlas P) O).manifold
    let _3 := (vectorAtlas P).charts
    have _3m := (vectorAtlas P).manifold
    let _4 := (vectorAtlas PU).charts
    have _4m := (vectorAtlas PU).manifold
    show ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (fun s : O => e.symm s)
    intro s
    have hb₀ : (Subtype.val s).1 ∈ U := Subtype.property s
    let ret : B → U := fun b => if h : b ∈ U then ⟨b, h⟩ else ⟨_, hb₀⟩
    let g : B × V → U × V := fun y => (ret y.1, y.2)
    have hg : ∀ y : B × V, y.1 ∈ U → ((g y).1 : B) = y.1 ∧ (g y).2 = y.2 := by
      intro y hy
      refine ⟨?_, rfl⟩
      simp only [g, ret, dif_pos hy]
    have hgc : ContinuousAt g (Subtype.val s) := by
      refine ContinuousAt.prodMk ?_ continuousAt_snd
      refine ContinuousAt.comp (f := Prod.fst) (g := ret) ?_ continuousAt_fst
      refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
      refine continuousAt_id.congr ?_
      filter_upwards [U.isOpen.mem_nhds hb₀] with b hb
      have hb' : b ∈ U := hb
      simp only [ret, Function.comp_apply, id_eq, dif_pos hb']
    have h1 : ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (Subtype.val : O → B × V) s :=
      restriction_holomorphic (vectorAtlas P) O s
    have h3 : ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 g (Subtype.val s) :=
      restrict_vector_hol P U (Subtype.val s) hb₀ g hg hgc
    refine (h3.comp s h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' => ?_)
    have hU' : (Subtype.val s').1 ∈ U := Subtype.property s'
    show (⟨(Subtype.val s').1, Subtype.property s'⟩, (Subtype.val s').2) = g (Subtype.val s')
    exact Prod.ext (Subtype.ext (hg _ hU').1.symm) rfl

end Frames

/-! ### Transitions between restricted families -/

section Transition
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W}
include fdE fdV fdW fdF

/-- Over an open set `O ⊆ D₁ ∩ D₂`, a map between torus families over `D₁` and `D₂` which over
`O` is `(z, [v]) ↦ (z, [A v + t z])`, with `A` lattice-preserving and covariant and `t` with
holomorphic frame coordinates, is holomorphic at points over `O`. -/
theorem torus_transition_hol (D₁ D₂ O : TopologicalSpace.Opens B)
    (P₁ : HolomorphicPeriodFamily F (restrictedAtlas a D₁) R)
    (P₂ : HolomorphicPeriodFamily F (restrictedAtlas a D₂) R)
    (hO₁ : O ≤ D₁) (hO₂ : O ≤ D₂) (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (A : V ≃L[ℝ] V) (hAΛ : ∀ x, x ∈ Λ ↔ A x ∈ Λ)
    (hcov : ∀ z : O, (P₁.plane ⟨z.val, hO₁ z.property⟩).map
      (complexify R R A.toContinuousLinearMap).toLinearMap ≤ P₂.plane ⟨z.val, hO₂ z.property⟩)
    (t : O → V)
    (hhol : ∀ Q : QuotientFrame P₂, HolOn (restrictedAtlas a O).charts
      (inferInstance : ChartedSpace F F)
      (fun z : O => Q.matrix ⟨z.val, hO₂ z.property⟩ (R.embed (t z)))
      {z : O | (⟨z.val, hO₂ z.property⟩ : D₂) ∈ Q.domain})
    (g : D₁ × (V ⧸ Λ) → D₂ × (V ⧸ Λ))
    (hg : ∀ q : D₁ × (V ⧸ Λ), ∀ hq : (q.1 : B) ∈ O,
      g q = (⟨q.1.val, hO₂ hq⟩, latticeLinearMap Λ A.toContinuousLinearMap
        (fun x hx => (hAΛ x).1 hx) q.2 + Λ.mkQ (t ⟨q.1.val, hq⟩)))
    (m : D₁ × (V ⧸ Λ)) (hm : (m.1 : B) ∈ O) :
    letI := (torusAtlas P₁ Λ).charts
    letI := (torusAtlas P₂ Λ).charts
    ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 g m := by
  let O₁ := subOpens D₁ O
  let O₂ := subOpens D₂ O
  let a₁ := restrictedAtlas a D₁
  let a₂ := restrictedAtlas a D₂
  let P₁' := pullbackFamily P₁ (restrictedAtlas a₁ O₁) Subtype.val (restriction_holomorphic a₁ O₁)
  let P₂' := pullbackFamily P₂ (restrictedAtlas a₂ O₂) Subtype.val (restriction_holomorphic a₂ O₂)
  let hmap : O₁ → O₂ := fun z => ⟨⟨z.val.val, hO₂ z.prop⟩, z.prop⟩
  have hhmap : Hol (restrictedAtlas a₁ O₁).charts (restrictedAtlas a₂ O₂).charts hmap :=
    nested_change_hol a D₁ D₂ O hO₂
  let k₁ : O₁ → O := fun z => ⟨z.val.val, z.prop⟩
  let k₂ : O₂ → O := fun z => ⟨z.val.val, z.prop⟩
  have hk₂ : Hol (restrictedAtlas a₂ O₂).charts (restrictedAtlas a O).charts k₂ :=
    nested_to_hol a D₂ O
  let s : O₂ → V := fun w => t (k₂ w)
  have hs : ∀ Q : QuotientFrame P₂, HolOn (restrictedAtlas a₂ O₂).charts
      (inferInstance : ChartedSpace F F) (fun w => Q.matrix w.val (R.embed (s w)))
      {w | w.val ∈ Q.domain} := by
    intro Q
    let _o := (restrictedAtlas a O).charts
    let _o₂ := (restrictedAtlas a₂ O₂).charts
    have h1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1
        (fun z : O => Q.matrix ⟨z.val, hO₂ z.property⟩ (R.embed (t z)))
        {z : O | (⟨z.val, hO₂ z.property⟩ : D₂) ∈ Q.domain} := hhol Q
    have h2 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 k₂ := hk₂
    exact h1.comp h2.contMDiffOn fun w hw => hw
  have ht' : ∀ Q' : QuotientFrame P₂', HolOn (restrictedAtlas a₁ O₁).charts
      (inferInstance : ChartedSpace F F)
      (fun z => Q'.matrix (hmap z) (R.embed ((fun z => t (k₁ z)) z)))
      (univ ∩ hmap ⁻¹' Q'.domain) := by
    intro Q'
    have h1 := pullback_frame_coord_hol P₂ O₂ s hs Q'
    let _o₁ := (restrictedAtlas a₁ O₁).charts
    let _o₂ := (restrictedAtlas a₂ O₂).charts
    have h1' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (fun w => Q'.matrix w (R.embed (s w)))
        Q'.domain := h1
    have h2 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 hmap := hhmap
    exact h1'.comp h2.contMDiffOn fun z hz => hz.2
  have hA' : Covariant P₁' P₂' hmap A.toContinuousLinearMap := fun z => hcov (k₁ z)
  let Ā := latticeLinearMap Λ A.toContinuousLinearMap (fun x hx => (hAΛ x).1 hx)
  let τ : O₁ × (V ⧸ Λ) → O₂ × (V ⧸ Λ) := fun q => (hmap q.1, Ā q.2 + Λ.mkQ (t (k₁ q.1)))
  have hτ : Hol (torusAtlas P₁' Λ).charts (torusAtlas P₂' Λ).charts τ := by
    letI := fibreTranslation (B := O₁) Λ.toAddSubgroup
    refine (quotient_hol_iff (vectorAtlas P₁') (lattice_isQuotientCoveringMap Λ)
      (fun g => (constant_translation P₁' _).1) _ _).2 ?_
    have hc := torus_cover_holomorphic P₂' Λ
    let _1 := (vectorAtlas P₁').charts
    let _2 := (vectorAtlas P₂').charts
    let _3 := (torusAtlas P₂' Λ).charts
    have hc' : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (fun q : O₂ × V => (q.1, Λ.mkQ q.2)) := hc
    have haff : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1
        (fun q : O₁ × V => (hmap q.1, A.toContinuousLinearMap q.2 + t (k₁ q.1))) :=
      fun q => affine_contMDiffAt P₁' P₂' hmap hhmap A.toContinuousLinearMap hA'
        (fun z => t (k₁ z)) univ isOpen_univ ht' q trivial
    have heq : τ ∘ (fun q : O₁ × V => (q.1, Λ.mkQ q.2)) =
        (fun q : O₂ × V => (q.1, Λ.mkQ q.2)) ∘
          (fun q : O₁ × V => (hmap q.1, A.toContinuousLinearMap q.2 + t (k₁ q.1))) := by
      funext q
      refine Prod.ext rfl ?_
      show Ā (Λ.mkQ q.2) + Λ.mkQ (t (k₁ q.1)) =
        Λ.mkQ (A.toContinuousLinearMap q.2 + t (k₁ q.1))
      rw [map_add]
      rfl
    show ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (τ ∘ fun q : O₁ × V => (q.1, Λ.mkQ q.2))
    rw [heq]
    exact hc'.comp haff
  obtain ⟨e₁, he₁, he₁f⟩ := torus_restriction P₁ Λ O₁
  obtain ⟨e₂, he₂, he₂f⟩ := torus_restriction P₂ Λ O₂
  let S₁ : TopologicalSpace.Opens (D₁ × (V ⧸ Λ)) :=
    ⟨{q : D₁ × (V ⧸ Λ) | q.1 ∈ O₁}, O₁.isOpen.preimage continuous_fst⟩
  let S₂ : TopologicalSpace.Opens (D₂ × (V ⧸ Λ)) :=
    ⟨{q : D₂ × (V ⧸ Λ) | q.1 ∈ O₂}, O₂.isOpen.preimage continuous_fst⟩
  let _t₁ := (torusAtlas P₁ Λ).charts
  have _t₁m := (torusAtlas P₁ Λ).manifold
  let _t₂ := (torusAtlas P₂ Λ).charts
  have _t₂m := (torusAtlas P₂ Λ).manifold
  let _s₁ := (restrictedAtlas (torusAtlas P₁ Λ) S₁).charts
  let _s₂ := (restrictedAtlas (torusAtlas P₂ Λ) S₂).charts
  let _q₁ := (torusAtlas P₁' Λ).charts
  let _q₂ := (torusAtlas P₂' Λ).charts
  refine (contMDiffAt_subtype_iff (U := S₁) (x := (⟨m, hm⟩ : S₁))).1 ?_
  let v₂ : S₂ → D₂ × (V ⧸ Λ) := Subtype.val
  let e₂' : O₂ × (V ⧸ Λ) → S₂ := fun q => e₂ q
  let e₁' : S₁ → O₁ × (V ⧸ Λ) := fun s => e₁.symm s
  have hfun : (fun s : S₁ => g s) = v₂ ∘ e₂' ∘ τ ∘ e₁' := by
    funext s
    have hs : ((Subtype.val s).1 : B) ∈ O := Subtype.property s
    have h1 : e₁.symm s = (⟨(Subtype.val s).1, Subtype.property s⟩, (Subtype.val s).2) := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (by rw [he₁f])
    show g (Subtype.val s) = Subtype.val (e₂ (τ (e₁.symm s)))
    rw [h1, he₂f, hg _ hs]
  rw [hfun]
  have hv₂ : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 v₂ :=
    restriction_holomorphic (torusAtlas P₂ Λ) S₂
  have he₂' : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 e₂' := he₂.1
  have hτ' : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 τ := hτ
  have he₁' : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 e₁' := he₁.2
  exact (hv₂.comp (he₂'.comp (hτ'.comp he₁'))) _

/-- Over an open set `O ⊆ D₁ ∩ D₂`, a map between vector families over `D₁` and `D₂` which over
`O` is `(z, v) ↦ (z, A v)` with `A` covariant is holomorphic at points over `O`. -/
theorem vector_transition_hol (D₁ D₂ O : TopologicalSpace.Opens B)
    (P₁ : HolomorphicPeriodFamily F (restrictedAtlas a D₁) R)
    (P₂ : HolomorphicPeriodFamily F (restrictedAtlas a D₂) R)
    (hO₁ : O ≤ D₁) (hO₂ : O ≤ D₂) (A : V ≃L[ℝ] V)
    (hcov : ∀ z : O, (P₁.plane ⟨z.val, hO₁ z.property⟩).map
      (complexify R R A.toContinuousLinearMap).toLinearMap ≤ P₂.plane ⟨z.val, hO₂ z.property⟩)
    (g : D₁ × V → D₂ × V)
    (hg : ∀ q : D₁ × V, ∀ hq : (q.1 : B) ∈ O, g q = (⟨q.1.val, hO₂ hq⟩, A q.2))
    (m : D₁ × V) (hm : (m.1 : B) ∈ O) :
    letI := (vectorAtlas P₁).charts
    letI := (vectorAtlas P₂).charts
    ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 g m := by
  let O₁ := subOpens D₁ O
  let O₂ := subOpens D₂ O
  let a₁ := restrictedAtlas a D₁
  let a₂ := restrictedAtlas a D₂
  let P₁' := pullbackFamily P₁ (restrictedAtlas a₁ O₁) Subtype.val (restriction_holomorphic a₁ O₁)
  let P₂' := pullbackFamily P₂ (restrictedAtlas a₂ O₂) Subtype.val (restriction_holomorphic a₂ O₂)
  let hmap : O₁ → O₂ := fun z => ⟨⟨z.val.val, hO₂ z.prop⟩, z.prop⟩
  have hhmap : Hol (restrictedAtlas a₁ O₁).charts (restrictedAtlas a₂ O₂).charts hmap :=
    nested_change_hol a D₁ D₂ O hO₂
  let k₁ : O₁ → O := fun z => ⟨z.val.val, z.prop⟩
  have hA' : Covariant P₁' P₂' hmap A.toContinuousLinearMap := fun z => hcov (k₁ z)
  have ht' : ∀ Q' : QuotientFrame P₂', HolOn (restrictedAtlas a₁ O₁).charts
      (inferInstance : ChartedSpace F F)
      (fun z => Q'.matrix (hmap z) (R.embed ((0 : O₁ → V) z))) (univ ∩ hmap ⁻¹' Q'.domain) := by
    intro Q'
    have h0 : (fun z => Q'.matrix (hmap z) (R.embed ((0 : O₁ → V) z))) = fun _ => (0 : F) := by
      funext z
      simp
    rw [h0]
    let _o₁ := (restrictedAtlas a₁ O₁).charts
    exact contMDiffOn_const
  let τ : O₁ × V → O₂ × V := fun q => (hmap q.1, A q.2)
  have hτ : Hol (vectorAtlas P₁').charts (vectorAtlas P₂').charts τ := by
    let _1 := (vectorAtlas P₁').charts
    let _2 := (vectorAtlas P₂').charts
    intro q
    have h := affine_contMDiffAt P₁' P₂' hmap hhmap A.toContinuousLinearMap hA' 0 univ
      isOpen_univ ht' q trivial
    have heq : (fun q : O₁ × V => (hmap q.1, A.toContinuousLinearMap q.2 + (0 : O₁ → V) q.1)) =
        τ := by
      funext q
      simp [τ]
    rw [heq] at h
    exact h
  obtain ⟨e₁, he₁, he₁f⟩ := vector_restriction P₁ O₁
  obtain ⟨e₂, he₂, he₂f⟩ := vector_restriction P₂ O₂
  let S₁ : TopologicalSpace.Opens (D₁ × V) :=
    ⟨{q : D₁ × V | q.1 ∈ O₁}, O₁.isOpen.preimage continuous_fst⟩
  let S₂ : TopologicalSpace.Opens (D₂ × V) :=
    ⟨{q : D₂ × V | q.1 ∈ O₂}, O₂.isOpen.preimage continuous_fst⟩
  let _t₁ := (vectorAtlas P₁).charts
  have _t₁m := (vectorAtlas P₁).manifold
  let _t₂ := (vectorAtlas P₂).charts
  have _t₂m := (vectorAtlas P₂).manifold
  let _s₁ := (restrictedAtlas (vectorAtlas P₁) S₁).charts
  let _s₂ := (restrictedAtlas (vectorAtlas P₂) S₂).charts
  let _q₁ := (vectorAtlas P₁').charts
  let _q₂ := (vectorAtlas P₂').charts
  refine (contMDiffAt_subtype_iff (U := S₁) (x := (⟨m, hm⟩ : S₁))).1 ?_
  let v₂ : S₂ → D₂ × V := Subtype.val
  let e₂' : O₂ × V → S₂ := fun q => e₂ q
  let e₁' : S₁ → O₁ × V := fun s => e₁.symm s
  have hfun : (fun s : S₁ => g s) = v₂ ∘ e₂' ∘ τ ∘ e₁' := by
    funext s
    have hs : ((Subtype.val s).1 : B) ∈ O := Subtype.property s
    have h1 : e₁.symm s = (⟨(Subtype.val s).1, Subtype.property s⟩, (Subtype.val s).2) := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (by rw [he₁f])
    show g (Subtype.val s) = Subtype.val (e₂ (τ (e₁.symm s)))
    rw [h1, he₂f, hg _ hs]
  rw [hfun]
  have hv₂ : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 v₂ :=
    restriction_holomorphic (vectorAtlas P₂) S₂
  have he₂' : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 e₂' := he₂.1
  have hτ' : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 τ := hτ
  have he₁' : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 e₁' := he₁.2
  exact (hv₂.comp (he₂'.comp (hτ'.comp he₁'))) _

end Transition

/-! ### Proper projections -/

section Proper

/-- A projection which is locally a product with a compact fibre is proper. -/
theorem bundle_isProperMap {X : Type u} [TopologicalSpace X] {B : Type uB} [TopologicalSpace B]
    {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] {ι : Type w} (p : X → B)
    (hp : Continuous p) (D : ι → TopologicalSpace.Opens B) (hcov : ∀ b, ∃ i, b ∈ D i)
    (chart : ∀ i, (p ⁻¹' (D i : Set B)) ≃ₜ ((D i) × Y))
    (chart_base : ∀ i x, ((chart i x).1 : B) = p x.val) : IsProperMap p := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hp, ?_, fun b => ?_⟩
  · have hU : TopologicalSpace.IsOpenCover D := by
      refine eq_top_iff.2 fun b _ => ?_
      obtain ⟨i, hi⟩ := hcov b
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
    refine hU.isClosedMap_iff_restrictPreimage.2 fun i => ?_
    have heq : (D i).1.restrictPreimage p = Prod.fst ∘ chart i := by
      funext x
      exact Subtype.ext (chart_base i x).symm
    rw [heq]
    exact isClosedMap_fst_of_compactSpace.comp (chart i).isClosedMap
  · obtain ⟨i, hi⟩ := hcov b
    have hK : IsCompact (({⟨b, hi⟩} : Set (D i)) ×ˢ (univ : Set Y)) :=
      isCompact_singleton.prod isCompact_univ
    have hc := hK.image (continuous_subtype_val.comp (chart i).symm.continuous)
    convert hc using 1
    ext x
    constructor
    · intro hx
      have hx' : p x = b := hx
      have hxD : x ∈ p ⁻¹' (D i : Set B) := by
        show p x ∈ (D i : Set B)
        rw [hx']
        exact hi
      refine ⟨chart i ⟨x, hxD⟩, ⟨Subtype.ext ((chart_base i _).trans hx'), trivial⟩, ?_⟩
      simp
    · rintro ⟨q, ⟨hq1, -⟩, rfl⟩
      show p ((chart i).symm q).val = b
      rw [← chart_base i, Homeomorph.apply_symm_apply, mem_singleton_iff.1 hq1]

end Proper

/-! ### Marked bundles -/

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable (a : Atlas E B) (R : RealForm V W) (Λ : Submodule ℤ V)
variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable (p : X → B) (hp : Continuous p)
include fdE fdV fdW fdF

/-- A torus bundle over `B` with marked trivializations over holomorphic period families whose
transitions are fibrewise affine, lattice-preserving and covariant. -/
structure MarkedAffineTorusBundle where
  Index : Type w
  domain : Index → TopologicalSpace.Opens B
  cover : ∀ b, ∃ i, b ∈ domain i
  periods : ∀ i, HolomorphicPeriodFamily F (restrictedAtlas a (domain i)) R
  chart : ∀ i, (p ⁻¹' (domain i : Set B)) ≃ₜ ((domain i) × (V ⧸ Λ))
  chart_base : ∀ i x, ((chart i x).1 : B) = p x.val
  transition : ∀ i j (b : B) (hi : b ∈ domain i) (hj : b ∈ domain j),
    ∃ O : TopologicalSpace.Opens B, b ∈ O ∧
      ∃ (hOi : O ≤ domain i) (hOj : O ≤ domain j) (A : V ≃L[ℝ] V),
        (∀ x, x ∈ Λ ↔ A x ∈ Λ) ∧ ∃ t : O → V,
        (∀ z : O, ((periods i).plane ⟨z.val,hOi z.property⟩).map
          (complexify R R A.toContinuousLinearMap).toLinearMap ≤
            (periods j).plane ⟨z.val,hOj z.property⟩) ∧
        (∀ Q : QuotientFrame (periods j),
          HolOn (restrictedAtlas a O).charts (inferInstance : ChartedSpace F F)
            (fun z : O => Q.matrix ⟨z.val,hOj z.property⟩ (R.embed (t z)))
            {z : O | (⟨z.val,hOj z.property⟩ : domain j) ∈ Q.domain}) ∧
        ∀ x : X, ∀ hx : p x ∈ O, ∀ v : V,
          (chart i ⟨x,hOi hx⟩).2 = Λ.mkQ v →
          (chart j ⟨x,hOj hx⟩).2 = Λ.mkQ (A v + t ⟨p x,hx⟩)

/-- A marked affine torus bundle is a complex manifold over which the projection is a proper
holomorphic submersion and the trivializations are biholomorphic onto the torus families. -/
theorem affine_bundle_complex [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (D : MarkedAffineTorusBundle (F := F) a R Λ p) :
    ∃ c : Atlas (E × F) X,
      Hol c.charts a.charts p ∧ Submersive c.charts a.charts p ∧ IsProperMap p ∧
      ∀ i, Bihol (restrictedAtlas c ⟨p ⁻¹' (D.domain i : Set B), (D.domain i).isOpen.preimage hp⟩).charts
        (torusAtlas (D.periods i) Λ).charts (D.chart i) := by
  classical
  let W' : D.Index → TopologicalSpace.Opens X :=
    fun i => ⟨p ⁻¹' (D.domain i : Set B), (D.domain i).isOpen.preimage hp⟩
  let M : D.Index → Type (max uB uV) := fun i => (D.domain i) × (V ⧸ Λ)
  let atl : ∀ i, Atlas (E × F) (M i) := fun i => torusAtlas (D.periods i) Λ
  have hcovX : ∀ x, ∃ i, x ∈ W' i := fun x => D.cover (p x)
  have hbase : ∀ i (m : M i), p ((D.chart i).symm m : X) = (m.1 : B) := by
    intro i m
    have h := D.chart_base i ((D.chart i).symm m)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  have htr : ∀ i j (m : M i) (n : M j), ((D.chart i).symm m : X) = (D.chart j).symm n →
      ∃ g : M i → M j, (∀ m' n', ((D.chart i).symm m' : X) = (D.chart j).symm n' → g m' = n') ∧
        (letI := (atl i).charts; letI := (atl j).charts
         ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 g m) := by
    intro i j m n hmn
    let g : M i → M j := fun m' =>
      if h : ((D.chart i).symm m' : X) ∈ p ⁻¹' (D.domain j : Set B) then D.chart j ⟨_, h⟩ else n
    have hgspec : ∀ m' n', ((D.chart i).symm m' : X) = (D.chart j).symm n' → g m' = n' := by
      intro m' n' h
      have h' : ((D.chart i).symm m' : X) ∈ p ⁻¹' (D.domain j : Set B) := by
        rw [h]
        exact ((D.chart j).symm n').2
      simp only [g, dif_pos h']
      rw [show (⟨_, h'⟩ : p ⁻¹' (D.domain j : Set B)) = (D.chart j).symm n' from Subtype.ext h,
        Homeomorph.apply_symm_apply]
    refine ⟨g, hgspec, ?_⟩
    have hbj : (m.1 : B) ∈ D.domain j := by
      rw [← hbase i m, hmn]
      exact ((D.chart j).symm n).2
    obtain ⟨O, hbO, hOi, hOj, A, hAΛ, t, hcovA, hhol, htrans⟩ :=
      D.transition i j m.1 m.1.2 hbj
    refine torus_transition_hol (D.domain i) (D.domain j) O (D.periods i) (D.periods j) hOi hOj
      Λ A hAΛ hcovA t hhol g ?_ m hbO
    intro q hq
    have hy'i : p ((D.chart i).symm q : X) = (q.1 : B) := hbase i q
    have hy'O : p ((D.chart i).symm q : X) ∈ O := by rw [hy'i]; exact hq
    have hy'j : ((D.chart i).symm q : X) ∈ p ⁻¹' (D.domain j : Set B) := hOj hy'O
    have hgq : g q = D.chart j ⟨_, hy'j⟩ := dif_pos hy'j
    obtain ⟨v, hv⟩ := Λ.mkQ_surjective q.2
    have hci : D.chart i ⟨_, hOi hy'O⟩ = q := by
      rw [show (⟨_, hOi hy'O⟩ : p ⁻¹' (D.domain i : Set B)) = (D.chart i).symm q from rfl,
        Homeomorph.apply_symm_apply]
    have h2 := htrans _ hy'O v (by rw [hci]; exact hv.symm)
    rw [hgq]
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact (D.chart_base j _).trans hy'i
    · have ht : t ⟨p ((D.chart i).symm q : X), hy'O⟩ = t ⟨q.1.val, hq⟩ :=
        congrArg t (Subtype.ext hy'i)
      show (D.chart j ⟨_, hOj hy'O⟩).2 = _
      rw [h2, map_add, ht, ← hv]
      rfl
  obtain ⟨c, hloc, hbihol⟩ := glue_pieces M atl W' (fun i => D.chart i) hcovX htr
  have : FiniteDimensional ℂ (ULift.{uE} F) :=
    (ContinuousLinearEquiv.ulift (R₁ := ℂ) (M₁ := F)).symm.toLinearEquiv.finiteDimensional
  have hdim : Module.finrank ℂ (E × F) =
      Module.finrank ℂ E + Module.finrank ℂ (ULift.{uE} F) := by
    rw [Module.finrank_prod, finrank_ulift]
  have hsurj : ∀ x, ∃ i, ∃ m : M i, ((D.chart i).symm m : X) = x := by
    intro x
    obtain ⟨i, hi⟩ := D.cover (p x)
    exact ⟨i, D.chart i ⟨x, hi⟩, by simp⟩
  obtain ⟨hpH, hpS⟩ := bundle_projection (F₀ := ULift.{uE} F) hdim a c p M atl D.domain
    (fun i m => ((D.chart i).symm m : X)) hloc hsurj (fun i => Prod.fst)
    (fun i => ⟨(torus_projection (D.periods i) Λ).1, (torus_projection (D.periods i) Λ).2.1⟩)
    hbase
  have _ := lattice_compactSpace Λ
  exact ⟨c, hpH, hpS, bundle_isProperMap p hp D.domain D.cover D.chart D.chart_base,
    fun i => hbihol i⟩

/-- A vector bundle over `B` with marked trivializations over holomorphic period families whose
transitions are fibrewise linear and covariant. -/
structure MarkedFlatVectorBundle where
  Index : Type w
  domain : Index → TopologicalSpace.Opens B
  cover : ∀ b, ∃ i, b ∈ domain i
  periods : ∀ i, HolomorphicPeriodFamily F (restrictedAtlas a (domain i)) R
  chart : ∀ i, (p ⁻¹' (domain i : Set B)) ≃ₜ ((domain i) × V)
  chart_base : ∀ i x, ((chart i x).1 : B) = p x.val
  transition : ∀ i j (b : B) (hi : b ∈ domain i) (hj : b ∈ domain j),
    ∃ O : TopologicalSpace.Opens B, b ∈ O ∧
      ∃ (hOi : O ≤ domain i) (hOj : O ≤ domain j) (A : V ≃L[ℝ] V),
        (∀ z : O, ((periods i).plane ⟨z.val,hOi z.property⟩).map
          (complexify R R A.toContinuousLinearMap).toLinearMap ≤
            (periods j).plane ⟨z.val,hOj z.property⟩) ∧
        ∀ x : X, ∀ hx : p x ∈ O,
          (chart j ⟨x,hOj hx⟩).2 = A ((chart i ⟨x,hOi hx⟩).2)

/-- A marked flat vector bundle is a complex manifold over which the projection is a
holomorphic submersion and the trivializations are biholomorphic onto the vector families. -/
theorem flat_vector_bundle_complex (D : MarkedFlatVectorBundle (F := F) a R p) :
    ∃ c : Atlas (E × F) X,
      Hol c.charts a.charts p ∧ Submersive c.charts a.charts p ∧
      ∀ i, Bihol (restrictedAtlas c ⟨p ⁻¹' (D.domain i : Set B), (D.domain i).isOpen.preimage hp⟩).charts
        (vectorAtlas (D.periods i)).charts (D.chart i) := by
  classical
  let W' : D.Index → TopologicalSpace.Opens X :=
    fun i => ⟨p ⁻¹' (D.domain i : Set B), (D.domain i).isOpen.preimage hp⟩
  let M : D.Index → Type (max uB uV) := fun i => (D.domain i) × V
  let atl : ∀ i, Atlas (E × F) (M i) := fun i => vectorAtlas (D.periods i)
  have hcovX : ∀ x, ∃ i, x ∈ W' i := fun x => D.cover (p x)
  have hbase : ∀ i (m : M i), p ((D.chart i).symm m : X) = (m.1 : B) := by
    intro i m
    have h := D.chart_base i ((D.chart i).symm m)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  have htr : ∀ i j (m : M i) (n : M j), ((D.chart i).symm m : X) = (D.chart j).symm n →
      ∃ g : M i → M j, (∀ m' n', ((D.chart i).symm m' : X) = (D.chart j).symm n' → g m' = n') ∧
        (letI := (atl i).charts; letI := (atl j).charts
         ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 g m) := by
    intro i j m n hmn
    let g : M i → M j := fun m' =>
      if h : ((D.chart i).symm m' : X) ∈ p ⁻¹' (D.domain j : Set B) then D.chart j ⟨_, h⟩ else n
    have hgspec : ∀ m' n', ((D.chart i).symm m' : X) = (D.chart j).symm n' → g m' = n' := by
      intro m' n' h
      have h' : ((D.chart i).symm m' : X) ∈ p ⁻¹' (D.domain j : Set B) := by
        rw [h]
        exact ((D.chart j).symm n').2
      simp only [g, dif_pos h']
      rw [show (⟨_, h'⟩ : p ⁻¹' (D.domain j : Set B)) = (D.chart j).symm n' from Subtype.ext h,
        Homeomorph.apply_symm_apply]
    refine ⟨g, hgspec, ?_⟩
    have hbj : (m.1 : B) ∈ D.domain j := by
      rw [← hbase i m, hmn]
      exact ((D.chart j).symm n).2
    obtain ⟨O, hbO, hOi, hOj, A, hcovA, htrans⟩ := D.transition i j m.1 m.1.2 hbj
    refine vector_transition_hol (D.domain i) (D.domain j) O (D.periods i) (D.periods j) hOi hOj
      A hcovA g ?_ m hbO
    intro q hq
    have hy'i : p ((D.chart i).symm q : X) = (q.1 : B) := hbase i q
    have hy'O : p ((D.chart i).symm q : X) ∈ O := by rw [hy'i]; exact hq
    have hy'j : ((D.chart i).symm q : X) ∈ p ⁻¹' (D.domain j : Set B) := hOj hy'O
    have hgq : g q = D.chart j ⟨_, hy'j⟩ := dif_pos hy'j
    have hci : D.chart i ⟨_, hOi hy'O⟩ = q := by
      rw [show (⟨_, hOi hy'O⟩ : p ⁻¹' (D.domain i : Set B)) = (D.chart i).symm q from rfl,
        Homeomorph.apply_symm_apply]
    have h2 := htrans _ hy'O
    rw [hgq]
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact (D.chart_base j _).trans hy'i
    · show (D.chart j ⟨_, hOj hy'O⟩).2 = _
      rw [h2, hci]
  obtain ⟨c, hloc, hbihol⟩ := glue_pieces M atl W' (fun i => D.chart i) hcovX htr
  have : FiniteDimensional ℂ (ULift.{uE} F) :=
    (ContinuousLinearEquiv.ulift (R₁ := ℂ) (M₁ := F)).symm.toLinearEquiv.finiteDimensional
  have hdim : Module.finrank ℂ (E × F) =
      Module.finrank ℂ E + Module.finrank ℂ (ULift.{uE} F) := by
    rw [Module.finrank_prod, finrank_ulift]
  have hsurj : ∀ x, ∃ i, ∃ m : M i, ((D.chart i).symm m : X) = x := by
    intro x
    obtain ⟨i, hi⟩ := D.cover (p x)
    exact ⟨i, D.chart i ⟨x, hi⟩, by simp⟩
  obtain ⟨hpH, hpS⟩ := bundle_projection (F₀ := ULift.{uE} F) hdim a c p M atl D.domain
    (fun i m => ((D.chart i).symm m : X)) hloc hsurj (fun i => Prod.fst)
    (fun i => ⟨(vector_projection (D.periods i)).1, (vector_projection (D.periods i)).2⟩)
    hbase
  exact ⟨c, hpH, hpS, fun i => hbihol i⟩

end

end ComplexGeometry

end
