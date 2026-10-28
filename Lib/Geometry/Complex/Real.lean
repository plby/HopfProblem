import Lib.Geometry.Complex.Quotient
import Lib.Geometry.Complex.Gluing

/-!
# Real smooth structures underlying complex structures

A complex structure determines a real `C^∞` structure with the same charts
(`induced_real_isManifold`). The quotient and gluing constructions commute with passing to the
induced real structures: when a complex structure and a real smooth structure on the covering
manifold have the same maximal real atlas, so do the two quotient structures
(`real_quotient_comparison`), and likewise for the two glued structures of two pieces
(`real_gluing_comparison`). A transported complex structure has the maximal real atlas of a
prescribed real structure exactly when the transporting homeomorphism is a real diffeomorphism
onto it (`real_transport_iff`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace ComplexManifold

/-! ## Chart representations of real smooth maps -/

section RealChartRepresentation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
  {n : ℕ∞ω}

/-- Membership in the real `C^n` groupoid of the model space `E`: both the map and its inverse
are `C^n` on their domains. -/
theorem real_mem_contDiffGroupoid_iff {e : OpenPartialHomeomorph E E} :
    e ∈ contDiffGroupoid n 𝓘(ℝ, E) ↔
      ContDiffOn ℝ n e e.source ∧ ContDiffOn ℝ n e.symm e.target := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp [contDiffPregroupoid]

/-- The representation of a real `C^n` map in two maximal-atlas charts is `C^n` on the set
where it is defined. -/
theorem real_contDiffOn_chartRep [IsManifold 𝓘(ℝ, E) n M] [IsManifold 𝓘(ℝ, F) n N] {f : M → N}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n f) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {e' : OpenPartialHomeomorph N F}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) n N) :
    ContDiffOn ℝ n (e' ∘ f ∘ e.symm) (e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)) := by
  intro z hz
  have hx : e.symm z ∈ e.source := e.map_target hz.1
  have hy : f (e.symm z) ∈ e'.source := hz.2
  have h := (contMDiffAt_iff_of_mem_maximalAtlas he he' hx hy).1 (hf (e.symm z))
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq] at h
  rw [e.right_inv hz.1] at h
  exact h.2.contDiffWithinAt

/-- A map which is continuous at `x` and whose representation in the preferred charts is real
`C^n` at the image of `x` is real `C^n` at `x`. -/
theorem real_contMDiffAt_of_chartRep {f : M → N} {x : M} (hc : ContinuousAt f x)
    (h : ContDiffAt ℝ n (chartAt F (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x)) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n f x := by
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

end RealChartRepresentation

section RealChartRepId
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] {n : ℕ∞ω}

/-- A continuous map whose representation in the preferred charts is, near the image of every
point, the identity of the model space is real `C^n`. -/
theorem real_contMDiff_of_chartRep_eventuallyEq_id {f : M → N} (hf : Continuous f)
    (h : ∀ x, (chartAt E (f x) ∘ f ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)] id) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n f :=
  fun x => real_contMDiffAt_of_chartRep hf.continuousAt (contDiffAt_id.congr_of_eventuallyEq (h x))

/-- A homeomorphism onto a space carrying the transported real structure is a real
diffeomorphism. -/
theorem real_transport_diffeomorph {P : Type*} [TopologicalSpace P] (h : M ≃ₜ P) :
    let _ := ManifoldAtlasTransport.chartedSpace (H := E) h
    ∃ d : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M P n, d.toHomeomorph = h := by
  let _i := ManifoldAtlasTransport.chartedSpace (H := E) h
  refine ⟨{ h.toEquiv with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, rfl⟩
  · refine real_contMDiff_of_chartRep_eventuallyEq_id h.continuous fun x => ?_
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    show (chartAt E (h.symm (h x))).lift_openEmbedding h.isOpenEmbedding
      (h ((chartAt E x).symm z)) = z
    rw [lift_homeomorph_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
      (chartAt E x).right_inv hz]
  · refine real_contMDiff_of_chartRep_eventuallyEq_id h.symm.continuous fun y => ?_
    have hpt : chartAt E y y = chartAt E (h.symm y) (h.symm y) :=
      lift_homeomorph_apply (chartAt E (h.symm y)) h y
    rw [hpt]
    filter_upwards [(chartAt E (h.symm y)).open_target.mem_nhds
      (mem_chart_target E (h.symm y))] with z hz
    show chartAt E (h.symm y) (h.symm (h ((chartAt E (h.symm y)).symm z))) = z
    rw [Homeomorph.symm_apply_apply, (chartAt E (h.symm y)).right_inv hz]

end RealChartRepId

/-! ## Composition and change of structure with explicit structures -/

section RealComposition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]
  {P : Type*} [TopologicalSpace P] {n : ℕ∞ω}

/-- Composition of real `C^n` maps, for explicitly named structures. -/
theorem real_contMDiff_comp (cM : ChartedSpace E M) (cN : ChartedSpace F N)
    (cP : ChartedSpace D P) {g : N → P} {f : M → N}
    (hg : @ContMDiff ℝ _ F _ _ F _ 𝓘(ℝ, F) N _ cN D _ _ D _ 𝓘(ℝ, D) P _ cP n g)
    (hf : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ cM F _ _ F _ 𝓘(ℝ, F) N _ cN n f) :
    @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ cM D _ _ D _ 𝓘(ℝ, D) P _ cP n (g ∘ f) := by
  let _ := cM; let _ := cN; let _ := cP
  exact hg.comp hf

/-- Composition of real `C^n` maps at a point, for explicitly named structures. -/
theorem real_contMDiffAt_comp (cM : ChartedSpace E M) (cN : ChartedSpace F N)
    (cP : ChartedSpace D P) {g : N → P} {f : M → N} {x : M}
    (hg : @ContMDiffAt ℝ _ F _ _ F _ 𝓘(ℝ, F) N _ cN D _ _ D _ 𝓘(ℝ, D) P _ cP n g (f x))
    (hf : @ContMDiffAt ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ cM F _ _ F _ 𝓘(ℝ, F) N _ cN n f x) :
    @ContMDiffAt ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ cM D _ _ D _ 𝓘(ℝ, D) P _ cP n (g ∘ f) x := by
  let _ := cM; let _ := cN; let _ := cP
  exact hg.comp x hf

/-- A real `C^n` map stays `C^n` after changing the structures on source and target by
`C^n` identities. -/
theorem real_contMDiff_change (cM cM' : ChartedSpace E M) (cN cN' : ChartedSpace F N)
    (hM : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ cM' E _ _ E _ 𝓘(ℝ, E) M _ cM n id)
    (hN : @ContMDiff ℝ _ F _ _ F _ 𝓘(ℝ, F) N _ cN F _ _ F _ 𝓘(ℝ, F) N _ cN' n id)
    {f : M → N} (hf : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ cM F _ _ F _ 𝓘(ℝ, F) N _ cN n f) :
    @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ cM' F _ _ F _ 𝓘(ℝ, F) N _ cN' n f := by
  have := real_contMDiff_comp cM' cN cN' hN (real_contMDiff_comp cM' cM cN hf hM)
  simpa only [Function.comp_id, Function.id_comp] using this

/-- The pointwise version of `real_contMDiff_change`. -/
theorem real_contMDiffAt_change (cM cM' : ChartedSpace E M) (cN cN' : ChartedSpace F N)
    (hM : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ cM' E _ _ E _ 𝓘(ℝ, E) M _ cM n id)
    (hN : @ContMDiff ℝ _ F _ _ F _ 𝓘(ℝ, F) N _ cN F _ _ F _ 𝓘(ℝ, F) N _ cN' n id)
    {f : M → N} {x : M}
    (hf : @ContMDiffAt ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ cM F _ _ F _ 𝓘(ℝ, F) N _ cN n f x) :
    @ContMDiffAt ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ cM' F _ _ F _ 𝓘(ℝ, F) N _ cN' n f x := by
  have := real_contMDiffAt_comp cM' cN cN' (hN (f x)) (real_contMDiffAt_comp cM' cM cN hf (hM x))
  simpa only [Function.comp_id, Function.id_comp] using this

end RealComposition

/-! ## Equal maximal real atlases and smooth identities -/

section RealIdentity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {n : ℕ∞ω}

/-- Two real structures on `M` have the same maximal atlas when the identity is `C^n` in both
directions. -/
theorem real_maxAtlas_eq_of_contMDiff_id (c₁ c₂ : ChartedSpace E M)
    (h₁ : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) n M _ c₁)
    (h₂ : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) n M _ c₂)
    (h₁₂ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ c₁ E _ _ E _ 𝓘(ℝ, E) M _ c₂ n id)
    (h₂₁ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ c₂ E _ _ E _ 𝓘(ℝ, E) M _ c₁ n id) :
    maxAtlas (contDiffGroupoid n 𝓘(ℝ, E)) c₁ = maxAtlas (contDiffGroupoid n 𝓘(ℝ, E)) c₂ := by
  rw [maxAtlas_eq_iff _ _ _ h₁.toHasGroupoid h₂.toHasGroupoid]
  intro e he e' he'
  have hm₁ : e ∈ maxAtlas (contDiffGroupoid n 𝓘(ℝ, E)) c₁ :=
    atlas_subset_maxAtlas _ c₁ h₁.toHasGroupoid he
  have hm₂ : e' ∈ maxAtlas (contDiffGroupoid n 𝓘(ℝ, E)) c₂ :=
    atlas_subset_maxAtlas _ c₂ h₂.toHasGroupoid he'
  have A := @real_contDiffOn_chartRep E _ _ E _ _ M _ c₁ M _ c₂ n h₁ h₂ id h₁₂ e hm₁ e' hm₂
  have B := @real_contDiffOn_chartRep E _ _ E _ _ M _ c₂ M _ c₁ n h₂ h₁ id h₂₁ e' hm₂ e hm₁
  constructor
  · rw [real_mem_contDiffGroupoid_iff]
    refine ⟨?_, ?_⟩
    · simpa [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source] using A
    · simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.trans_target] using B
  · rw [real_mem_contDiffGroupoid_iff]
    refine ⟨?_, ?_⟩
    · simpa [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source] using B
    · simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.trans_target] using A

/-- For two structures with the same maximal real atlas, the transition from the chart of the
first structure at a point to the chart of the second at the same point is `C^n` at the image
of the point. -/
theorem real_contDiffAt_chartAt_of_maxAtlas_eq (c₁ c₂ : ChartedSpace E M)
    (h₁ : let _ := c₁; HasGroupoid M (contDiffGroupoid n 𝓘(ℝ, E)))
    (h₂ : let _ := c₂; HasGroupoid M (contDiffGroupoid n 𝓘(ℝ, E)))
    (heq : maxAtlas (contDiffGroupoid n 𝓘(ℝ, E)) c₁ = maxAtlas (contDiffGroupoid n 𝓘(ℝ, E)) c₂)
    (x : M) :
    ContDiffAt ℝ n (@chartAt E _ M _ c₂ x ∘ (@chartAt E _ M _ c₁ x).symm)
      (@chartAt E _ M _ c₁ x x) := by
  have hcross := (maxAtlas_eq_iff _ c₁ c₂ h₁ h₂).1 heq
  have hmem : (@chartAt E _ M _ c₁ x).symm.trans (@chartAt E _ M _ c₂ x) ∈
      contDiffGroupoid n 𝓘(ℝ, E) :=
    (hcross _ (by let _ := c₁; exact chart_mem_atlas E x) _
      (by let _ := c₂; exact chart_mem_atlas E x)).1
  have h := (real_mem_contDiffGroupoid_iff.1 hmem).1
  have hpt : @chartAt E _ M _ c₁ x x ∈
      ((@chartAt E _ M _ c₁ x).symm.trans (@chartAt E _ M _ c₂ x)).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨by let _ := c₁; exact mem_chart_target E x, ?_⟩
    show (@chartAt E _ M _ c₁ x).symm (@chartAt E _ M _ c₁ x x) ∈ (@chartAt E _ M _ c₂ x).source
    rw [(@chartAt E _ M _ c₁ x).left_inv (by let _ := c₁; exact mem_chart_source E x)]
    let _ := c₂; exact mem_chart_source E x
  have h' := h.contDiffAt (OpenPartialHomeomorph.open_source _ |>.mem_nhds hpt)
  rwa [OpenPartialHomeomorph.coe_trans] at h'

/-- The identity between two structures is `C^n` at a point when its representation in the two
charts at that point is `C^n`. -/
theorem real_contMDiffAt_id_of_chartAt (c₁ c₂ : ChartedSpace E M) {x : M}
    (h : ContDiffAt ℝ n (@chartAt E _ M _ c₂ x ∘ (@chartAt E _ M _ c₁ x).symm)
      (@chartAt E _ M _ c₁ x x)) :
    @ContMDiffAt ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ c₁ E _ _ E _ 𝓘(ℝ, E) M _ c₂ n id x :=
  @real_contMDiffAt_of_chartRep E _ _ E _ _ M _ c₁ M _ c₂ n id x continuousAt_id h

/-- Two real structures with the same maximal atlas have a `C^n` identity. -/
theorem real_contMDiff_id_of_maxAtlas_eq (c₁ c₂ : ChartedSpace E M)
    (h₁ : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) n M _ c₁)
    (h₂ : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) n M _ c₂)
    (heq : maxAtlas (contDiffGroupoid n 𝓘(ℝ, E)) c₁ = maxAtlas (contDiffGroupoid n 𝓘(ℝ, E)) c₂) :
    @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ c₁ E _ _ E _ 𝓘(ℝ, E) M _ c₂ n id :=
  fun x => real_contMDiffAt_id_of_chartAt c₁ c₂
    (real_contDiffAt_chartAt_of_maxAtlas_eq c₁ c₂ h₁.toHasGroupoid h₂.toHasGroupoid heq x)

end RealIdentity

/-! ## From holomorphic to real smooth -/

section Transfer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) 1 N]

omit [IsManifold 𝓘(ℂ, E) 1 M] [IsManifold 𝓘(ℂ, F) 1 N] in
/-- A holomorphic map is real `C^∞` at every point: its chart representation is `C^1` over `ℂ`
on a neighbourhood, hence `C^∞` over `ℂ` and over `ℝ`. -/
theorem contMDiffAt_real_of_holomorphic {f : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  have h1 : ContDiffAt ℂ 1 (chartAt F (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) := by
    have := (contMDiffAt_iff.1 hf).2
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
      contDiffWithinAt_univ, Function.comp_apply, id_eq] using this
  obtain ⟨u, hu, hu'⟩ := h1.contDiffOn le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  have h2 : ContDiffOn ℂ ∞ (chartAt F (f x) ∘ f ∘ (chartAt E x).symm) v :=
    contDiffOn_infty_of_one hv (hu'.mono hvu)
  exact real_contMDiffAt_of_chartRep hf.continuousAt
    ((h2.restrict_scalars ℝ).contDiffAt (hv.mem_nhds hxv))

/-- A holomorphic map is real `C^∞`. -/
theorem contMDiff_real_of_holomorphic {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f :=
  fun x => contMDiffAt_real_of_holomorphic (hf x)

end Transfer

/-! ## Real smooth compatibility -/

section N18
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {M : Type v} [TopologicalSpace M]

/-- A complex manifold is a real `C^∞` manifold for the same charts. -/
theorem induced_real_isManifold [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) 1 M] : IsManifold 𝓘(ℝ, E) ∞ M := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ M fun e e' he he' => ?_
  have h := (mem_contDiffGroupoid_iff.1 ((contDiffGroupoid 1 𝓘(ℂ, E)).compatible he he')).1
  have h' := (contDiffOn_infty_of_one (e.symm.trans e').open_source h).restrict_scalars ℝ
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id, preimage_id, inter_univ] using h'

/-- When a complex structure and a real smooth structure on the covering manifold have the same
maximal real atlas, so do the two quotient structures. -/
theorem real_quotient_comparison
    (c₁ c₂ : ChartedSpace E M)
    (hc₁ : let _ := c₁; IsManifold 𝓘(ℂ, E) 1 M)
    (hc₂ : let _ := c₂; IsManifold 𝓘(ℝ, E) ∞ M)
    (heq : maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) c₁ =
      maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) c₂)
    {Q : Type w} [TopologicalSpace Q] {G : Type a} [Group G] [MulAction G M]
    {q : M → Q} (hq : IsQuotientCoveringMap q G)
    (hG : let _ := c₁; ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x)) :
    maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E))
      (let _ := c₁; CoveringQuotient.chartedSpace (E := E) hq) =
    maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E))
      (let _ := c₂; CoveringQuotient.chartedSpace (E := E) hq) := by
  -- the real structures upstairs and the identities between them
  have hr₁ : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ M _ c₁ := by
    let _ := c₁; have := hc₁; exact induced_real_isManifold
  have hid₁₂ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ c₁ E _ _ E _ 𝓘(ℝ, E) M _ c₂ ∞ id :=
    real_contMDiff_id_of_maxAtlas_eq c₁ c₂ hr₁ hc₂ heq
  have hid₂₁ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ c₂ E _ _ E _ 𝓘(ℝ, E) M _ c₁ ∞ id :=
    real_contMDiff_id_of_maxAtlas_eq c₂ c₁ hc₂ hr₁ heq.symm
  -- the action is real smooth for both structures
  have hG₁ : ∀ g : G, @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ c₁ E _ _ E _ 𝓘(ℝ, E) M _ c₁ ∞
      (fun x : M => g • x) := by
    intro g; let _ := c₁; have := hc₁; exact contMDiff_real_of_holomorphic (hG g)
  have hG₂ : ∀ g : G, @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ c₂ E _ _ E _ 𝓘(ℝ, E) M _ c₂ ∞
      (fun x : M => g • x) :=
    fun g => real_contMDiff_change c₁ c₂ c₁ c₂ hid₂₁ hid₁₂ (hG₁ g)
  -- the two quotient structures are real manifolds with real smooth projections
  let q₁ : ChartedSpace E Q := by letI := c₁; exact CoveringQuotient.chartedSpace (E := E) hq
  let q₂ : ChartedSpace E Q := by letI := c₂; exact CoveringQuotient.chartedSpace (E := E) hq
  have hq₁ : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ Q _ q₁ := by
    let _ := c₁; have := hr₁; exact CoveringQuotient.isManifold hq ∞ hG₁
  have hq₂ : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ Q _ q₂ := by
    let _ := c₂; have := hc₂; exact CoveringQuotient.isManifold hq ∞ hG₂
  have hp₁ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ c₁ E _ _ E _ 𝓘(ℝ, E) Q _ q₁ ∞ q := by
    let _ := c₁; have := hr₁; exact CoveringQuotient.contMDiff_project hq ∞ hG₁
  have hp₂ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ c₂ E _ _ E _ 𝓘(ℝ, E) Q _ q₂ ∞ q := by
    let _ := c₂; have := hc₂; exact CoveringQuotient.contMDiff_project hq ∞ hG₂
  -- the identity of the quotient is real smooth both ways, by its lift
  have h₁₂ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) Q _ q₁ E _ _ E _ 𝓘(ℝ, E) Q _ q₂ ∞ id := by
    have hcomp := real_contMDiff_comp c₁ c₂ q₂ hp₂ hid₁₂
    rw [Function.comp_id] at hcomp
    let _ := c₁; have := hr₁; let _ := q₂
    exact CoveringQuotient.contMDiff_of_comp hq 𝓘(ℝ, E) ∞ (f := id)
      (by rw [Function.id_comp]; exact hcomp)
  have h₂₁ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) Q _ q₂ E _ _ E _ 𝓘(ℝ, E) Q _ q₁ ∞ id := by
    have hcomp := real_contMDiff_comp c₂ c₁ q₁ hp₁ hid₂₁
    rw [Function.comp_id] at hcomp
    let _ := c₂; have := hc₂; let _ := q₁
    exact CoveringQuotient.contMDiff_of_comp hq 𝓘(ℝ, E) ∞ (f := id)
      (by rw [Function.id_comp]; exact hcomp)
  exact real_maxAtlas_eq_of_contMDiff_id q₁ q₂ hq₁ hq₂ h₁₂ h₂₁
end N18

section N18Gluing
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {A : Type v} [TopologicalSpace A] {X : Type w} [TopologicalSpace X]
  {Y : Type a} [TopologicalSpace Y] {e : A → X} {f : A → Y}

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] in
/-- The chart of the glued structure at a point of the first piece is the chart of that
piece. -/
theorem glue_chartAt_inl [Nonempty A] [Nonempty X] [Nonempty Y]
    [ChartedSpace E X] [ChartedSpace E Y]
    (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f) (x : X) :
    @chartAt E _ (Glue e f) _ (Glue.chartedSpace (E := E) he hf) (Glue.inl e f x) =
      Glue.chartL (E := E) he hf x := by
  classical
  have hc : ∃ x', Glue.inl e f x' = Glue.inl e f x := ⟨x, rfl⟩
  show (if h : ∃ x', Glue.inl e f x' = Glue.inl e f x then Glue.chartL (E := E) he hf h.choose
    else Glue.chartR (E := E) he hf ((Glue.exists_rep _).resolve_left h).choose) = _
  rw [dif_pos hc]
  congr 1
  exact Glue.inl_injective he.injective hf.injective hc.choose_spec

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] in
/-- The chart of the glued structure at a point of the second piece outside the overlap is the
chart of that piece. -/
theorem glue_chartAt_inr [Nonempty A] [Nonempty X] [Nonempty Y]
    [ChartedSpace E X] [ChartedSpace E Y]
    (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f) (y : Y) (hy : y ∉ Set.range f) :
    @chartAt E _ (Glue e f) _ (Glue.chartedSpace (E := E) he hf) (Glue.inr e f y) =
      Glue.chartR (E := E) he hf y := by
  classical
  have hc : ¬ ∃ x', Glue.inl e f x' = Glue.inr e f y := by
    rintro ⟨x', hx'⟩
    exact hy ((Glue.inr_mem_range_inl_iff he hf y).1 ⟨x', hx'⟩)
  show (if h : ∃ x', Glue.inl e f x' = Glue.inr e f y then Glue.chartL (E := E) he hf h.choose
    else Glue.chartR (E := E) he hf ((Glue.exists_rep _).resolve_left h).choose) = _
  rw [dif_neg hc]
  congr 1
  exact Glue.inr_injective he.injective hf.injective
    ((Glue.exists_rep _).resolve_left hc).choose_spec.2

/-- When the complex structures of the two pieces and prescribed real smooth structures on them
have the same maximal real atlases, so do the two glued structures. -/
theorem real_gluing_comparison
    (cX rX : ChartedSpace E X) (cY rY : ChartedSpace E Y)
    (hX : letI := cX; IsManifold 𝓘(ℂ, E) 1 X)
    (hY : letI := cY; IsManifold 𝓘(ℂ, E) 1 Y)
    (hrX : letI := rX; IsManifold 𝓘(ℝ, E) ∞ X)
    (hrY : letI := rY; IsManifold 𝓘(ℝ, E) ∞ Y)
    (hEqX : maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) cX =
      maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) rX)
    (hEqY : maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) cY =
      maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) rY)
    (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)
    (hhol : letI := cX; letI := cY; overlapHolomorphic (E := E) he hf) :
    maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E))
      (letI := cX; letI := cY; glueAtlas (E := E) he hf) =
    maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E))
      (letI := rX; letI := rY; glueAtlas (E := E) he hf) := by
  classical
  let g₁ : ChartedSpace E (Glue e f) := by letI := cX; letI := cY; exact glueAtlas (E := E) he hf
  let g₂ : ChartedSpace E (Glue e f) := by letI := rX; letI := rY; exact glueAtlas (E := E) he hf
  -- the real structures of the pieces and the identities between them
  have hcX : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ X _ cX := by
    let _ := cX; have := hX; exact induced_real_isManifold
  have hcY : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ Y _ cY := by
    let _ := cY; have := hY; exact induced_real_isManifold
  have hXid : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) X _ cX E _ _ E _ 𝓘(ℝ, E) X _ rX ∞ id :=
    real_contMDiff_id_of_maxAtlas_eq cX rX hcX hrX hEqX
  have hXid' : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) X _ rX E _ _ E _ 𝓘(ℝ, E) X _ cX ∞ id :=
    real_contMDiff_id_of_maxAtlas_eq rX cX hrX hcX hEqX.symm
  have hYid : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) Y _ cY E _ _ E _ 𝓘(ℝ, E) Y _ rY ∞ id :=
    real_contMDiff_id_of_maxAtlas_eq cY rY hcY hrY hEqY
  have hYid' : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) Y _ rY E _ _ E _ 𝓘(ℝ, E) Y _ cY ∞ id :=
    real_contMDiff_id_of_maxAtlas_eq rY cY hrY hcY hEqY.symm
  -- the complex gluing is a complex, hence a real, manifold
  have hg₁c : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ, E) 1 (Glue e f) _ g₁ := by
    let _ := cX; let _ := cY; have := hX; have := hY
    exact (holomorphic_gluing he hf hhol).1
  have hg₁ : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ (Glue e f) _ g₁ := by
    let _ := g₁; have := hg₁c; exact induced_real_isManifold
  show maxAtlas _ g₁ = maxAtlas _ g₂
  by_cases hA : Nonempty A
  · have := hA
    have hXne : Nonempty X := hA.map e
    have hYne : Nonempty Y := hA.map f
    -- both glued structures have the charts of the two pieces
    let s₁ : ChartedSpace E (Glue e f) := by
      letI := cX; letI := cY; exact Glue.chartedSpace (E := E) he hf
    let s₂ : ChartedSpace E (Glue e f) := by
      letI := rX; letI := rY; exact Glue.chartedSpace (E := E) he hf
    have e₁ : g₁ = s₁ := by let _ := cX; let _ := cY; exact glueAtlas_nonempty he hf
    have e₂ : g₂ = s₂ := by let _ := rX; let _ := rY; exact glueAtlas_nonempty he hf
    rw [e₁, e₂]
    rw [e₁] at hg₁
    -- the transitions are real smooth for the prescribed structures
    have hLR : @ContMDiffOn ℂ _ E _ _ E _ 𝓘(ℂ, E) X _ cX E _ _ E _ 𝓘(ℂ, E) Y _ cY 1
        (Glue.transitionLR he f) (Set.range e) := by
      let _ := cX; let _ := cY; have := hX; have := hY
      exact ((overlapHolomorphic_iff he hf).1 hhol).1
    have hRL : @ContMDiffOn ℂ _ E _ _ E _ 𝓘(ℂ, E) Y _ cY E _ _ E _ 𝓘(ℂ, E) X _ cX 1
        (Glue.transitionRL hf e) (Set.range f) := by
      let _ := cX; let _ := cY; have := hX; have := hY
      exact ((overlapHolomorphic_iff he hf).1 hhol).2
    have hLR' : @ContMDiffOn ℝ _ E _ _ E _ 𝓘(ℝ, E) X _ rX E _ _ E _ 𝓘(ℝ, E) Y _ rY ∞
        (Glue.transitionLR he f) (Set.range e) := by
      intro x hx
      have h1 : @ContMDiffAt ℝ _ E _ _ E _ 𝓘(ℝ, E) X _ cX E _ _ E _ 𝓘(ℝ, E) Y _ cY ∞
          (Glue.transitionLR he f) x := by
        let _ := cX; let _ := cY; have := hX; have := hY
        exact contMDiffAt_real_of_holomorphic (hLR.contMDiffAt (he.isOpen_range.mem_nhds hx))
      have h2 := real_contMDiffAt_change cX rX cY rY hXid' hYid h1
      let _ := rX; let _ := rY
      exact h2.contMDiffWithinAt
    have hRL' : @ContMDiffOn ℝ _ E _ _ E _ 𝓘(ℝ, E) Y _ rY E _ _ E _ 𝓘(ℝ, E) X _ rX ∞
        (Glue.transitionRL hf e) (Set.range f) := by
      intro y hy
      have h1 : @ContMDiffAt ℝ _ E _ _ E _ 𝓘(ℝ, E) Y _ cY E _ _ E _ 𝓘(ℝ, E) X _ cX ∞
          (Glue.transitionRL hf e) y := by
        let _ := cX; let _ := cY; have := hX; have := hY
        exact contMDiffAt_real_of_holomorphic (hRL.contMDiffAt (hf.isOpen_range.mem_nhds hy))
      have h2 := real_contMDiffAt_change cY rY cX rX hYid' hXid h1
      let _ := rX; let _ := rY
      exact h2.contMDiffWithinAt
    have hs₂ : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ (Glue e f) _ s₂ := by
      let _ := rX; let _ := rY; have := hrX; have := hrY
      exact Glue.isManifold he hf ∞ hLR' hRL'
    -- the identity is real smooth both ways: in the charts of the pieces it is a transition of
    -- the two structures of that piece
    have hLfun : ∀ (c c' : ChartedSpace E X) (x : X),
        ((letI := c'; Glue.chartL (E := E) he hf x) : Glue e f → E) ∘
          (letI := c; Glue.chartL (E := E) he hf x).symm =
        (@chartAt E _ X _ c' x) ∘ (@chartAt E _ X _ c x).symm := by
      intro c c' x
      funext w
      show @chartAt E _ X _ c' x ((Glue.inlHomeo he hf).symm
        (Glue.inl e f ((@chartAt E _ X _ c x).symm w))) = _
      rw [Glue.inlHomeo_symm_inl]
      rfl
    have hLpt : ∀ (c : ChartedSpace E X) (x : X),
        (letI := c; Glue.chartL (E := E) he hf x) (Glue.inl e f x) = @chartAt E _ X _ c x x := by
      intro c x
      show @chartAt E _ X _ c x ((Glue.inlHomeo he hf).symm (Glue.inl e f x)) = _
      rw [Glue.inlHomeo_symm_inl]
    have hRfun : ∀ (c c' : ChartedSpace E Y) (y : Y),
        ((letI := c'; Glue.chartR (E := E) he hf y) : Glue e f → E) ∘
          (letI := c; Glue.chartR (E := E) he hf y).symm =
        (@chartAt E _ Y _ c' y) ∘ (@chartAt E _ Y _ c y).symm := by
      intro c c' y
      funext w
      show @chartAt E _ Y _ c' y ((Glue.inrHomeo he hf).symm
        (Glue.inr e f ((@chartAt E _ Y _ c y).symm w))) = _
      rw [Glue.inrHomeo_symm_inr]
      rfl
    have hRpt : ∀ (c : ChartedSpace E Y) (y : Y),
        (letI := c; Glue.chartR (E := E) he hf y) (Glue.inr e f y) = @chartAt E _ Y _ c y y := by
      intro c y
      show @chartAt E _ Y _ c y ((Glue.inrHomeo he hf).symm (Glue.inr e f y)) = _
      rw [Glue.inrHomeo_symm_inr]
    have cL : ∀ (c : ChartedSpace E X) (c' : ChartedSpace E Y) (x : X),
        @chartAt E _ (Glue e f) _ (letI := c; letI := c'; Glue.chartedSpace (E := E) he hf)
          (Glue.inl e f x) = (letI := c; Glue.chartL (E := E) he hf x) := by
      intro c c' x; let _ := c; let _ := c'; exact glue_chartAt_inl he hf x
    have cR : ∀ (c : ChartedSpace E X) (c' : ChartedSpace E Y) (y : Y), y ∉ Set.range f →
        @chartAt E _ (Glue e f) _ (letI := c; letI := c'; Glue.chartedSpace (E := E) he hf)
          (Glue.inr e f y) = (letI := c'; Glue.chartR (E := E) he hf y) := by
      intro c c' y hy; let _ := c; let _ := c'; exact glue_chartAt_inr he hf y hy
    have h₁₂ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ s₁ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ s₂
        ∞ id := by
      intro z
      rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, hy, rfl⟩
      · refine real_contMDiffAt_id_of_chartAt s₁ s₂ ?_
        rw [cL cX cY x, cL rX rY x, hLfun, hLpt]
        exact real_contDiffAt_chartAt_of_maxAtlas_eq cX rX hcX.toHasGroupoid hrX.toHasGroupoid
          hEqX x
      · refine real_contMDiffAt_id_of_chartAt s₁ s₂ ?_
        rw [cR cX cY y hy, cR rX rY y hy, hRfun, hRpt]
        exact real_contDiffAt_chartAt_of_maxAtlas_eq cY rY hcY.toHasGroupoid hrY.toHasGroupoid
          hEqY y
    have h₂₁ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ s₂ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ s₁
        ∞ id := by
      intro z
      rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, hy, rfl⟩
      · refine real_contMDiffAt_id_of_chartAt s₂ s₁ ?_
        rw [cL cX cY x, cL rX rY x, hLfun, hLpt]
        exact real_contDiffAt_chartAt_of_maxAtlas_eq rX cX hrX.toHasGroupoid hcX.toHasGroupoid
          hEqX.symm x
      · refine real_contMDiffAt_id_of_chartAt s₂ s₁ ?_
        rw [cR cX cY y hy, cR rX rY y hy, hRfun, hRpt]
        exact real_contDiffAt_chartAt_of_maxAtlas_eq rY cY hrY.toHasGroupoid hcY.toHasGroupoid
          hEqY.symm y
    exact real_maxAtlas_eq_of_contMDiff_id s₁ s₂ hg₁ hs₂ h₁₂ h₂₁
  · -- empty overlap: both glued structures are transported from the disjoint union
    have hA' : IsEmpty A := not_nonempty_iff.mp hA
    let h : X ⊕ Y ≃ₜ Glue e f := (emptyGlueHomeomorph (e := e) (f := f)).symm
    let s₁ : ChartedSpace E (X ⊕ Y) := by letI := cX; letI := cY; exact ChartedSpace.sum
    let s₂ : ChartedSpace E (X ⊕ Y) := by letI := rX; letI := rY; exact ChartedSpace.sum
    let T₁ : ChartedSpace E (Glue e f) := by
      letI := s₁; exact ManifoldAtlasTransport.chartedSpace (H := E) h
    let T₂ : ChartedSpace E (Glue e f) := by
      letI := s₂; exact ManifoldAtlasTransport.chartedSpace (H := E) h
    have e₁ : g₁ = T₁ := by
      let _ := cX; let _ := cY
      show glueAtlas (E := E) he hf = _
      simp only [glueAtlas, dif_neg hA]
      rfl
    have e₂ : g₂ = T₂ := by
      let _ := rX; let _ := rY
      show glueAtlas (E := E) he hf = _
      simp only [glueAtlas, dif_neg hA]
      rfl
    rw [e₁, e₂]
    rw [e₁] at hg₁
    -- the transported structures receive the real transport diffeomorphisms
    obtain ⟨d₁, hd₁⟩ : (letI := s₁; letI := T₁;
        ∃ d : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (X ⊕ Y) (Glue e f) ∞, d.toHomeomorph = h) := by
      let _ := s₁; exact real_transport_diffeomorph (E := E) h
    obtain ⟨d₂, hd₂⟩ : (letI := s₂; letI := T₂;
        ∃ d : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (X ⊕ Y) (Glue e f) ∞, d.toHomeomorph = h) := by
      let _ := s₂; exact real_transport_diffeomorph (E := E) h
    have hd₁c : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₁ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ T₁ ∞
        d₁ := by let _ := s₁; let _ := T₁; exact d₁.contMDiff
    have hd₁s : (letI := s₁; letI := T₁;
        @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ T₁ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₁ ∞
          d₁.symm) := by let _ := s₁; let _ := T₁; exact d₁.symm.contMDiff
    have hd₂c : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₂ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ T₂ ∞
        d₂ := by let _ := s₂; let _ := T₂; exact d₂.contMDiff
    have hd₂s : (letI := s₂; letI := T₂;
        @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ T₂ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₂ ∞
          d₂.symm) := by let _ := s₂; let _ := T₂; exact d₂.symm.contMDiff
    have hd₁f : ∀ s, d₁ s = h s := fun s => congrArg (fun φ : X ⊕ Y ≃ₜ Glue e f => φ s) hd₁
    have hd₂f : ∀ s, d₂ s = h s := fun s => congrArg (fun φ : X ⊕ Y ≃ₜ Glue e f => φ s) hd₂
    have hd₁sf : (letI := s₁; letI := T₁; ∀ z, d₁.symm z = h.symm z) := by
      let _ := s₁; let _ := T₁
      intro z
      apply h.injective
      rw [← hd₁f, h.apply_symm_apply]
      exact d₁.apply_symm_apply z
    have hd₂sf : (letI := s₂; letI := T₂; ∀ z, d₂.symm z = h.symm z) := by
      let _ := s₂; let _ := T₂
      intro z
      apply h.injective
      rw [← hd₂f, h.apply_symm_apply]
      exact d₂.apply_symm_apply z
    -- the identity of the disjoint union is real smooth both ways
    have hsum : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₁ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₂ ∞
        id := by
      have hinl : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) X _ cX E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₂ ∞
          (Sum.inl ∘ id) := by
        have a : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) X _ rX E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₂ ∞
            Sum.inl := by let _ := rX; let _ := rY; let _ := s₂; exact ContMDiff.inl
        exact real_contMDiff_comp cX rX s₂ a hXid
      have hinr : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) Y _ cY E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₂ ∞
          (Sum.inr ∘ id) := by
        have a : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) Y _ rY E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₂ ∞
            Sum.inr := by let _ := rX; let _ := rY; let _ := s₂; exact ContMDiff.inr
        exact real_contMDiff_comp cY rY s₂ a hYid
      have hfun : (Sum.elim (Sum.inl ∘ id) (Sum.inr ∘ id) : X ⊕ Y → X ⊕ Y) = id := by
        funext z; cases z <;> rfl
      have := (by let _ := cX; let _ := cY; let _ := s₂; exact ContMDiff.sumElim hinl hinr :
        @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₁ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₂ ∞
          (Sum.elim (Sum.inl ∘ id) (Sum.inr ∘ id)))
      rwa [hfun] at this
    have hsum' : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₂ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₁ ∞
        id := by
      have hinl : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) X _ rX E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₁ ∞
          (Sum.inl ∘ id) := by
        have a : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) X _ cX E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₁ ∞
            Sum.inl := by let _ := cX; let _ := cY; let _ := s₁; exact ContMDiff.inl
        exact real_contMDiff_comp rX cX s₁ a hXid'
      have hinr : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) Y _ rY E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₁ ∞
          (Sum.inr ∘ id) := by
        have a : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) Y _ cY E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₁ ∞
            Sum.inr := by let _ := cX; let _ := cY; let _ := s₁; exact ContMDiff.inr
        exact real_contMDiff_comp rY cY s₁ a hYid'
      have hfun : (Sum.elim (Sum.inl ∘ id) (Sum.inr ∘ id) : X ⊕ Y → X ⊕ Y) = id := by
        funext z; cases z <;> rfl
      have := (by let _ := rX; let _ := rY; let _ := s₁; exact ContMDiff.sumElim hinl hinr :
        @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₂ E _ _ E _ 𝓘(ℝ, E) (X ⊕ Y) _ s₁ ∞
          (Sum.elim (Sum.inl ∘ id) (Sum.inr ∘ id)))
      rwa [hfun] at this
    -- hence the identity of the glued space is, through the transport diffeomorphisms
    have h₁₂ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ T₁ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ T₂
        ∞ id := by
      have := real_contMDiff_comp T₁ s₂ T₂ hd₂c (real_contMDiff_comp T₁ s₁ s₂ hsum hd₁s)
      have hfun : (letI := s₁; letI := T₁;
          (d₂ : X ⊕ Y → Glue e f) ∘ (id ∘ (d₁.symm : Glue e f → X ⊕ Y)) = id) := by
        let _ := s₁; let _ := T₁
        funext z
        show d₂ (d₁.symm z) = z
        rw [hd₂f, hd₁sf, h.apply_symm_apply]
      rwa [hfun] at this
    have h₂₁ : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ T₂ E _ _ E _ 𝓘(ℝ, E) (Glue e f) _ T₁
        ∞ id := by
      have := real_contMDiff_comp T₂ s₁ T₁ hd₁c (real_contMDiff_comp T₂ s₂ s₁ hsum' hd₂s)
      have hfun : (letI := s₂; letI := T₂;
          (d₁ : X ⊕ Y → Glue e f) ∘ (id ∘ (d₂.symm : Glue e f → X ⊕ Y)) = id) := by
        let _ := s₂; let _ := T₂
        funext z
        show d₁ (d₂.symm z) = z
        rw [hd₁f, hd₂sf, h.apply_symm_apply]
      rwa [hfun] at this
    -- the transported real gluing is a real manifold
    have hs₂ : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ (X ⊕ Y) _ s₂ := by
      let _ := rX; let _ := rY; have := hrX; have := hrY; exact IsManifold.disjointUnion
    have hT₂ : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ (Glue e f) _ T₂ := by
      let _ := s₂; have := hs₂; exact ManifoldAtlasTransport.isManifold 𝓘(ℝ, E) ∞ h
    exact real_maxAtlas_eq_of_contMDiff_id T₁ T₂ hg₁ hT₂ h₁₂ h₂₁

/-- A transported complex structure has the maximal real atlas of a prescribed real structure
exactly when the transporting homeomorphism is a real diffeomorphism onto that structure. -/
theorem real_transport_iff [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X]
    (rY : ChartedSpace E Y) (hrY : letI := rY; IsManifold 𝓘(ℝ, E) ∞ Y) (h : X ≃ₜ Y) :
    maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E))
      (ManifoldAtlasTransport.chartedSpace (H := E) h) =
      maxAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) rY ↔
    (letI := rY; ∃ d : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) X Y ∞, d.toHomeomorph = h) := by
  have hX : IsManifold 𝓘(ℝ, E) ∞ X := induced_real_isManifold
  let T : ChartedSpace E Y := ManifoldAtlasTransport.chartedSpace (H := E) h
  have hT : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ Y _ T :=
    ManifoldAtlasTransport.isManifold 𝓘(ℝ, E) ∞ h
  obtain ⟨d₀, hd₀⟩ : (letI := T; ∃ d : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) X Y ∞, d.toHomeomorph = h) :=
    real_transport_diffeomorph (E := E) h
  have hd₀c : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) X _ _ E _ _ E _ 𝓘(ℝ, E) Y _ T ∞ d₀ := by
    let _ := T; exact d₀.contMDiff
  have hd₀s : (letI := T;
      @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) Y _ T E _ _ E _ 𝓘(ℝ, E) X _ _ ∞ d₀.symm) := by
    let _ := T; exact d₀.symm.contMDiff
  have hd₀f : ∀ x, d₀ x = h x := fun x => congrArg (fun φ : X ≃ₜ Y => φ x) hd₀
  have hd₀sf : (letI := T; ∀ y, d₀.symm y = h.symm y) := by
    let _ := T
    intro y
    apply h.injective
    rw [← hd₀f, h.apply_symm_apply]
    exact d₀.apply_symm_apply y
  constructor
  · intro heq
    have h₁₂ := real_contMDiff_id_of_maxAtlas_eq T rY hT hrY heq
    have h₂₁ := real_contMDiff_id_of_maxAtlas_eq rY T hrY hT heq.symm
    have hto := real_contMDiff_comp _ T rY h₁₂ hd₀c
    have hinv := real_contMDiff_comp rY T _ hd₀s h₂₁
    have hfun : (id ∘ (d₀ : X → Y)) = h := by funext x; exact hd₀f x
    have hfun' : (letI := T; ((d₀.symm : Y → X) ∘ id) = h.symm) := by
      let _ := T; funext y; exact hd₀sf y
    rw [hfun] at hto
    rw [hfun'] at hinv
    let _ := rY
    exact ⟨{ h.toEquiv with contMDiff_toFun := hto, contMDiff_invFun := hinv }, rfl⟩
  · rintro ⟨d, hd⟩
    have hdc : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) X _ _ E _ _ E _ 𝓘(ℝ, E) Y _ rY ∞ d := by
      let _ := rY; exact d.contMDiff
    have hds : (letI := rY;
        @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) Y _ rY E _ _ E _ 𝓘(ℝ, E) X _ _ ∞ d.symm) := by
      let _ := rY; exact d.symm.contMDiff
    have hdf : ∀ x, d x = h x := fun x => congrArg (fun φ : X ≃ₜ Y => φ x) hd
    have hdsf : (letI := rY; ∀ y, d.symm y = h.symm y) := by
      let _ := rY
      intro y
      apply h.injective
      rw [← hdf, h.apply_symm_apply]
      exact d.apply_symm_apply y
    have h₁ := real_contMDiff_comp T _ rY hdc hd₀s
    have h₂ := real_contMDiff_comp rY _ T hd₀c hds
    have e₁ : (letI := T; (d : X → Y) ∘ (d₀.symm : Y → X) = id) := by
      let _ := T
      funext y; show d (d₀.symm y) = y; rw [hdf, hd₀sf, h.apply_symm_apply]
    have e₂ : (letI := rY; (d₀ : X → Y) ∘ (d.symm : Y → X) = id) := by
      let _ := rY
      funext y; show d₀ (d.symm y) = y; rw [hd₀f, hdsf, h.apply_symm_apply]
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact real_maxAtlas_eq_of_contMDiff_id T rY hT hrY h₁ h₂
end N18Gluing

/-! ## Smooth comparison on two parameterizations -/

section LocalDiffeoTarget
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] {H₃ : Type*} [TopologicalSpace H₃]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {I₂ : ModelWithCorners 𝕜 E₂ H₂} {I₃ : ModelWithCorners 𝕜 E₃ H₃}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H₃ X] {n : WithTop ℕ∞}

/-- A map out of the target of a local diffeomorphism is `C^n` at the image point as soon as its
composite with the local diffeomorphism is `C^n` at the point. -/
private theorem contMDiffAt_of_comp_localDiffeo {φ : M → N} {g : N → X} {x : M}
    (hφ : IsLocalDiffeomorphAt I₁ I₂ n φ x) (h : ContMDiffAt I₁ I₃ n (g ∘ φ) x) :
    ContMDiffAt I₂ I₃ n g (φ x) := by
  obtain ⟨Φ, hx, heq⟩ := hφ
  have hφx : φ x = Φ x := heq hx
  have hmem : Φ x ∈ Φ.target := Φ.map_source hx
  have h1 : ContMDiffAt I₂ I₁ n Φ.invFun (φ x) := by
    rw [hφx]
    exact Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hmem)
  have hinv : Φ.invFun (φ x) = x := by rw [hφx]; exact Φ.left_inv hx
  have h2 : ContMDiffAt I₁ I₃ n (g ∘ φ) (Φ.invFun (φ x)) := by rw [hinv]; exact h
  refine (h2.comp (φ x) h1).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y in 𝓝 (φ x), y ∈ Φ.target := by
    rw [hφx]; exact Φ.open_target.mem_nhds hmem
  filter_upwards [hev] with y hy
  show g y = g (φ (Φ.invFun y))
  have h3 : φ (Φ.invFun y) = y := (heq (Φ.map_target hy)).trans (Φ.right_inv hy)
  rw [h3]

end LocalDiffeoTarget

section SmoothCover
universe z
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Type w} [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ,E) ∞ P]
  {Q : Type z} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ,E) ∞ Q]
  {X : Type*} [TopologicalSpace X]

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- For two real smooth structures on `X` and two covering local diffeomorphisms for the first,
the identity is a diffeomorphism between the two structures exactly when both maps are local
diffeomorphisms for the second. -/
theorem smooth_identity_iff_on_two_parameterizations (c : ChartedSpace E X) (d : ChartedSpace F X)
    (hc : letI := c; IsManifold 𝓘(ℝ,E) ∞ X) (hd : letI := d; IsManifold 𝓘(ℝ,F) ∞ X)
    (a : P → X) (b : Q → X) (hcover : range a ∪ range b=univ)
    (ha : letI := c; IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ a)
    (hb : letI := c; IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ b) :
    (@ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ,E) X _ c F _ _ F _ 𝓘(ℝ,F) X _ d ∞ id ∧
     @ContMDiff ℝ _ F _ _ F _ 𝓘(ℝ,F) X _ d E _ _ E _ 𝓘(ℝ,E) X _ c ∞ id) ↔
    (letI := d; IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ a ∧
      IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ b) := by
  let _ := c
  let _ := d
  constructor
  · rintro ⟨h1, h2⟩
    let Φ : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) X X ∞ :=
      { toEquiv := Equiv.refl X, contMDiff_toFun := h1, contMDiff_invFun := h2 }
    have hΦ : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (id : X → X) := Φ.isLocalDiffeomorph
    exact ⟨fun p => (ha p).comp (hg := hΦ (a p)), fun q => (hb q).comp (hg := hΦ (b q))⟩
  · rintro ⟨had, hbd⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rcases eq_univ_iff_forall.mp hcover x with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · exact contMDiffAt_of_comp_localDiffeo (ha p) (had p).contMDiffAt
      · exact contMDiffAt_of_comp_localDiffeo (hb q) (hbd q).contMDiffAt
    · rcases eq_univ_iff_forall.mp hcover x with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · exact contMDiffAt_of_comp_localDiffeo (had p) (ha p).contMDiffAt
      · exact contMDiffAt_of_comp_localDiffeo (hbd q) (hb q).contMDiffAt

end SmoothCover

end ComplexManifold

end
