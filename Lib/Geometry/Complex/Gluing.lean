import Lib.Geometry.Complex.Atlas
import Lib.Geometry.Manifold.Gluing.OpenEmbedding

/-!
# Holomorphic binary gluing

Two complex manifolds glued along a biholomorphic identification of open subsets form a complex
manifold, with the charts of both pieces when the overlap is nonempty and with the structure of the
disjoint union transported along the empty gluing when it is empty. Both inclusions are
holomorphic local diffeomorphisms, and the overlap condition is the holomorphy of the two
transition maps on the images of the overlap.
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace ComplexManifold

/-! ## Holomorphic binary gluing -/

section N12
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A : Type v} [TopologicalSpace A]
  {X : Type w} [TopologicalSpace X] [ChartedSpace E X]
  {Y : Type a} [TopologicalSpace Y] [ChartedSpace E Y]
  {e : A → X} {f : A → Y}

/-- The complex structure of the glued space: the charts of both pieces when the overlap is
nonempty, and the transported structure of the disjoint union when it is empty. -/
@[instance_reducible]
def glueAtlas (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f) :
    ChartedSpace E (Glue e f) := by
  classical
  exact if h : Nonempty A then
    letI := h
    letI : Nonempty X := h.map e
    letI : Nonempty Y := h.map f
    Glue.chartedSpace (E := E) he hf
  else
    letI : IsEmpty A := not_nonempty_iff.mp h
    ManifoldAtlasTransport.chartedSpace (H := E)
      (emptyGlueHomeomorph (e := e) (f := f)).symm

/-- The overlap condition of a holomorphic gluing: the identification of the two images of the
overlap is a biholomorphism. -/
def overlapHolomorphic (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f) : Prop :=
  let U : TopologicalSpace.Opens X := ⟨Set.range e, he.isOpen_range⟩
  let V : TopologicalSpace.Opens Y := ⟨Set.range f, hf.isOpen_range⟩
  letI : ChartedSpace E (Set.range e) := inferInstanceAs (ChartedSpace E U)
  letI : ChartedSpace E (Set.range f) := inferInstanceAs (ChartedSpace E V)
  let θ := he.toIsEmbedding.toHomeomorph.symm.trans hf.toIsEmbedding.toHomeomorph
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (θ : U → V) ∧
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (θ.symm : V → U)

/-- The glued structure for a nonempty overlap is the structure with the charts of both
pieces. -/
theorem glueAtlas_nonempty [Nonempty A] [Nonempty X] [Nonempty Y]
    (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f) :
    glueAtlas (E := E) he hf = Glue.chartedSpace (E := E) he hf := by
  simp only [glueAtlas, dif_pos (inferInstance : Nonempty A)]

/-- The overlap condition is the holomorphy of the two transition maps on the images of the
overlap. -/
theorem overlapHolomorphic_iff [Nonempty A] [Nonempty X] [Nonempty Y]
    [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y]
    (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f) :
    overlapHolomorphic (E := E) he hf ↔
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.transitionLR he f) (Set.range e) ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.transitionRL hf e) (Set.range f) := by
  let U : TopologicalSpace.Opens X := ⟨Set.range e, he.isOpen_range⟩
  let V : TopologicalSpace.Opens Y := ⟨Set.range f, hf.isOpen_range⟩
  let θ : U ≃ₜ V := he.toIsEmbedding.toHomeomorph.symm.trans hf.toIsEmbedding.toHomeomorph
  -- the two coordinate descriptions of `θ` and of its inverse
  have hθ : ∀ u : U, ((θ u : V) : Y) = Glue.transitionLR he f (u : X) := by
    rintro ⟨_, a, rfl⟩
    have h1 : he.toIsEmbedding.toHomeomorph.symm ⟨e a, a, rfl⟩ = a :=
      he.toIsEmbedding.toHomeomorph_symm_apply a
    show (hf.toIsEmbedding.toHomeomorph (he.toIsEmbedding.toHomeomorph.symm ⟨e a, a, rfl⟩) : Y) =
      Glue.transitionLR he f (e a)
    rw [h1, Glue.transitionLR_apply]
    rfl
  have hθ' : ∀ v : V, ((θ.symm v : U) : X) = Glue.transitionRL hf e (v : Y) := by
    rintro ⟨_, a, rfl⟩
    have h1 : hf.toIsEmbedding.toHomeomorph.symm ⟨f a, a, rfl⟩ = a :=
      hf.toIsEmbedding.toHomeomorph_symm_apply a
    show (he.toIsEmbedding.toHomeomorph (hf.toIsEmbedding.toHomeomorph.symm ⟨f a, a, rfl⟩) : X) =
      Glue.transitionRL hf e (f a)
    rw [h1, Glue.transitionRL_apply]
    rfl
  show (ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (θ : U → V) ∧ ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (θ.symm : V → U)) ↔ _
  rw [holomorphic_into_open_iff, holomorphic_into_open_iff,
    show (Set.range e) = (U : Set X) from rfl, show (Set.range f) = (V : Set Y) from rfl,
    holomorphic_on_open_iff, holomorphic_on_open_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.congr fun u => (hθ u).symm, h2.congr fun v => (hθ' v).symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.congr fun u => hθ u, h2.congr fun v => hθ' v⟩

/-- The holomorphy of the inclusion of a piece and of its local inverse, for the structure with
the charts of both pieces. -/
theorem glue_inl_isLocalDiffeomorph [Nonempty A] [Nonempty X] [Nonempty Y]
    [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y]
    (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)
    (hLR : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.transitionLR he f) (Set.range e))
    (hRL : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.transitionRL hf e) (Set.range f)) :
    letI := Glue.chartedSpace (E := E) he hf
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.inl e f) := by
  let _i := Glue.chartedSpace (E := E) he hf
  have hman : IsManifold 𝓘(ℂ, E) 1 (Glue e f) := Glue.isManifold he hf 1 hLR hRL
  intro x
  have hL : ∀ x : X, Glue.chartL (E := E) he hf x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 (Glue e f) :=
    fun x => IsManifold.subset_maximalAtlas (Or.inl ⟨x, rfl⟩)
  -- `inl` is holomorphic
  have hsm : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.inl e f) := by
    intro x
    rw [contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (hL x)
      (mem_chart_source E x) ((Glue.inl_mem_chartL_source_iff he hf x x).2 (mem_chart_source E x))]
    refine ⟨(Glue.continuous_inl e f).continuousAt, ?_⟩
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq]
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    show chartAt E x ((Glue.inlHomeo he hf).symm (Glue.inl e f ((chartAt E x).symm z))) = z
    rw [Glue.inlHomeo_symm_inl, (chartAt E x).right_inv hz]
  -- its local inverse is holomorphic on the image
  have hinv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.inlHomeo he hf).symm
      (Glue.inlHomeo he hf).target := by
    intro y hy
    have hy' : y ∈ range (Glue.inl e f) := by
      rwa [Glue.inlHomeo, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hy
    obtain ⟨x, rfl⟩ := hy'
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff_of_mem_maximalAtlas (hL x) (IsManifold.chart_mem_maximalAtlas x)
      ((Glue.inl_mem_chartL_source_iff he hf x x).2 (mem_chart_source E x))
      (by rw [Glue.inlHomeo_symm_inl]; exact mem_chart_source E x)]
    refine ⟨(Glue.inlHomeo he hf).continuousAt_symm hy, ?_⟩
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq]
    have hpt : Glue.chartL (E := E) he hf x (Glue.inl e f x) = chartAt E x x := by
      rw [Glue.chartL_apply, Glue.inlHomeo_symm_inl]
    rw [hpt]
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    show chartAt E x ((Glue.inlHomeo he hf).symm ((Glue.chartL (E := E) he hf x).symm z)) = z
    rw [Glue.chartL_symm_apply, Glue.inlHomeo_symm_inl, (chartAt E x).right_inv hz]
  refine ⟨{ toPartialEquiv := (Glue.inlHomeo he hf).toPartialEquiv
            open_source := (Glue.inlHomeo he hf).open_source
            open_target := (Glue.inlHomeo he hf).open_target
            contMDiffOn_toFun := hsm.contMDiffOn
            contMDiffOn_invFun := hinv }, by simp [Glue.inlHomeo], fun _ _ => rfl⟩

/-- The symmetric statement for the second piece. -/
theorem glue_inr_isLocalDiffeomorph [Nonempty A] [Nonempty X] [Nonempty Y]
    [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y]
    (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)
    (hLR : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.transitionLR he f) (Set.range e))
    (hRL : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.transitionRL hf e) (Set.range f)) :
    letI := Glue.chartedSpace (E := E) he hf
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.inr e f) := by
  let _i := Glue.chartedSpace (E := E) he hf
  have hman : IsManifold 𝓘(ℂ, E) 1 (Glue e f) := Glue.isManifold he hf 1 hLR hRL
  intro y
  have hR : ∀ y : Y, Glue.chartR (E := E) he hf y ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 (Glue e f) :=
    fun y => IsManifold.subset_maximalAtlas (Or.inr ⟨y, rfl⟩)
  have hsm : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.inr e f) := by
    intro y
    rw [contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) (hR y)
      (mem_chart_source E y) ((Glue.inr_mem_chartR_source_iff he hf y y).2 (mem_chart_source E y))]
    refine ⟨(Glue.continuous_inr e f).continuousAt, ?_⟩
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq]
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E y).open_target.mem_nhds (mem_chart_target E y)] with z hz
    show chartAt E y ((Glue.inrHomeo he hf).symm (Glue.inr e f ((chartAt E y).symm z))) = z
    rw [Glue.inrHomeo_symm_inr, (chartAt E y).right_inv hz]
  have hinv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.inrHomeo he hf).symm
      (Glue.inrHomeo he hf).target := by
    intro z hz
    have hz' : z ∈ range (Glue.inr e f) := by
      rwa [Glue.inrHomeo, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hz
    obtain ⟨y, rfl⟩ := hz'
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff_of_mem_maximalAtlas (hR y) (IsManifold.chart_mem_maximalAtlas y)
      ((Glue.inr_mem_chartR_source_iff he hf y y).2 (mem_chart_source E y))
      (by rw [Glue.inrHomeo_symm_inr]; exact mem_chart_source E y)]
    refine ⟨(Glue.inrHomeo he hf).continuousAt_symm hz, ?_⟩
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq]
    have hpt : Glue.chartR (E := E) he hf y (Glue.inr e f y) = chartAt E y y := by
      rw [Glue.chartR_apply, Glue.inrHomeo_symm_inr]
    rw [hpt]
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E y).open_target.mem_nhds (mem_chart_target E y)] with w hw
    show chartAt E y ((Glue.inrHomeo he hf).symm ((Glue.chartR (E := E) he hf y).symm w)) = w
    rw [Glue.chartR_symm_apply, Glue.inrHomeo_symm_inr, (chartAt E y).right_inv hw]
  refine ⟨{ toPartialEquiv := (Glue.inrHomeo he hf).toPartialEquiv
            open_source := (Glue.inrHomeo he hf).open_source
            open_target := (Glue.inrHomeo he hf).open_target
            contMDiffOn_toFun := hsm.contMDiffOn
            contMDiffOn_invFun := hinv }, by simp [Glue.inrHomeo], fun _ _ => rfl⟩

/-- The sum injection is a holomorphic local diffeomorphism for the disjoint-union structure. -/
theorem sum_inl_isLocalDiffeomorph [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Sum.inl : X → X ⊕ Y) := by
  intro x
  refine ⟨{ toFun := Sum.inl
            invFun := Sum.elim id fun _ => x
            source := univ
            target := range Sum.inl
            map_source' := fun y _ => ⟨y, rfl⟩
            map_target' := fun _ _ => trivial
            left_inv' := fun y _ => rfl
            right_inv' := fun z hz => by obtain ⟨y, rfl⟩ := hz; rfl
            open_source := isOpen_univ
            open_target := isOpen_range_inl
            contMDiffOn_toFun := ContMDiff.inl.contMDiffOn
            contMDiffOn_invFun := (contMDiff_id.sumElim contMDiff_const).contMDiffOn }, trivial,
    fun _ _ => rfl⟩

/-- The second sum injection is a holomorphic local diffeomorphism. -/
theorem sum_inr_isLocalDiffeomorph [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Sum.inr : Y → X ⊕ Y) := by
  intro y
  refine ⟨{ toFun := Sum.inr
            invFun := Sum.elim (fun _ => y) id
            source := univ
            target := range Sum.inr
            map_source' := fun z _ => ⟨z, rfl⟩
            map_target' := fun _ _ => trivial
            left_inv' := fun z _ => rfl
            right_inv' := fun z hz => by obtain ⟨w, rfl⟩ := hz; rfl
            open_source := isOpen_univ
            open_target := isOpen_range_inr
            contMDiffOn_toFun := ContMDiff.inr.contMDiffOn
            contMDiffOn_invFun := (contMDiff_const.sumElim contMDiff_id).contMDiffOn }, trivial,
    fun _ _ => rfl⟩

/-- Two complex manifolds glued along a biholomorphic identification of open subsets form a
complex manifold, on which both inclusions are holomorphic local diffeomorphisms. -/
theorem holomorphic_gluing
    [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y]
    (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)
    (hhol : overlapHolomorphic (E := E) he hf) :
    letI := glueAtlas (E := E) he hf
    IsManifold 𝓘(ℂ, E) 1 (Glue e f) ∧
      IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.inl e f) ∧
      IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Glue.inr e f) := by
  classical
  by_cases h : Nonempty A
  · have hX : Nonempty X := h.map e
    have hY : Nonempty Y := h.map f
    have heq : glueAtlas (E := E) he hf = Glue.chartedSpace (E := E) he hf :=
      glueAtlas_nonempty he hf
    rw [heq]
    obtain ⟨hLR, hRL⟩ := (overlapHolomorphic_iff he hf).1 hhol
    exact ⟨Glue.isManifold he hf 1 hLR hRL, glue_inl_isLocalDiffeomorph he hf hLR hRL,
      glue_inr_isLocalDiffeomorph he hf hLR hRL⟩
  · have hA : IsEmpty A := not_nonempty_iff.mp h
    have heq : glueAtlas (E := E) he hf = ManifoldAtlasTransport.chartedSpace (H := E)
        (emptyGlueHomeomorph (e := e) (f := f)).symm := by
      simp only [glueAtlas, dif_neg h]
    rw [heq]
    let _i := ManifoldAtlasTransport.chartedSpace (H := E)
      (emptyGlueHomeomorph (e := e) (f := f)).symm
    obtain ⟨d, hd⟩ := transport_biholomorph (E := E) (emptyGlueHomeomorph (e := e) (f := f)).symm
    have hdx : ∀ s : X ⊕ Y, d s = (emptyGlueHomeomorph (e := e) (f := f)).symm s := fun s =>
      congrArg (fun φ : X ⊕ Y ≃ₜ Glue e f => φ s) hd
    have hinl : Glue.inl e f = d ∘ Sum.inl := by
      funext x
      rw [Function.comp_apply, hdx, eq_comm, Homeomorph.symm_apply_eq, emptyGlueHomeomorph_inl]
    have hinr : Glue.inr e f = d ∘ Sum.inr := by
      funext y
      rw [Function.comp_apply, hdx, eq_comm, Homeomorph.symm_apply_eq, emptyGlueHomeomorph_inr]
    refine ⟨ManifoldAtlasTransport.isManifold 𝓘(ℂ, E) 1 _, ?_, ?_⟩
    · rw [hinl]
      intro x
      exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ, E)) (P := Glue e f)
        (sum_inl_isLocalDiffeomorph x) (d.isLocalDiffeomorph _)
    · rw [hinr]
      intro y
      exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ, E)) (P := Glue e f)
        (sum_inr_isLocalDiffeomorph y) (d.isLocalDiffeomorph _)
end N12

end ComplexManifold

end
