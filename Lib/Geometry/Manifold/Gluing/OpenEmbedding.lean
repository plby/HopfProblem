/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib
import Lib.Topology.Gluing.OpenEmbedding
import Lib.Topology.Gluing.DiagramComparison

/-!
# The smooth structure of a space glued along open embeddings

`Glue e f = X ∪_{f ∘ e⁻¹} Y` of `Lib/Topology/Gluing/OpenEmbedding.lean` carries a charted structure when
`X` and `Y` do (the charts of either side, read through the open embeddings `inl`, `inr`;
`Glue.chartedSpace`), and it is a `C^n` manifold when `X` and `Y` are and the two transition
maps `f ∘ e⁻¹ : range e → Y` and `e ∘ f⁻¹ : range f → X` are `C^n` (`Glue.isManifold`).

An isomorphism of gluing diagrams by diffeomorphisms of the pieces induces a diffeomorphism of the
glued spaces (`RealizationFunctor.Glue.diagramHomeomorph_smooth`).

(Promoted verbatim from `Center/Native/Smooth/Gluing.lean`, 2026-10-14; the namespace
`Center.Native` was dropped: `Glue.*`, `contDiffOn_chart_trans`, `contDiffAt_chart_of_contMDiffAt`.)
-/

open Set Function Manifold Topology

open scoped ContDiff

noncomputable section

namespace Glue

variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  [Nonempty A] [Nonempty X] [Nonempty Y]
  {e : A → X} {f : A → Y} (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)

include he hf

/-! ## The inclusions as open partial homeomorphisms -/

/-- The inclusion of `X` as an open partial homeomorphism. -/
def inlHomeo : OpenPartialHomeomorph X (Glue e f) :=
  (isOpenEmbedding_inl he hf).toOpenPartialHomeomorph (inl e f)

/-- The inclusion of `Y` as an open partial homeomorphism. -/
def inrHomeo : OpenPartialHomeomorph Y (Glue e f) :=
  (isOpenEmbedding_inr he hf).toOpenPartialHomeomorph (inr e f)

@[simp] theorem inlHomeo_apply (x : X) : inlHomeo he hf x = inl e f x := rfl

@[simp] theorem inrHomeo_apply (y : Y) : inrHomeo he hf y = inr e f y := rfl

@[simp] theorem inlHomeo_symm_inl (x : X) : (inlHomeo he hf).symm (inl e f x) = x :=
  (isOpenEmbedding_inl he hf).toOpenPartialHomeomorph_left_inv

@[simp] theorem inrHomeo_symm_inr (y : Y) : (inrHomeo he hf).symm (inr e f y) = y :=
  (isOpenEmbedding_inr he hf).toOpenPartialHomeomorph_left_inv

@[simp] theorem inlHomeo_source : (inlHomeo he hf).source = univ :=
  (isOpenEmbedding_inl he hf).toOpenPartialHomeomorph_source

@[simp] theorem inrHomeo_source : (inrHomeo he hf).source = univ :=
  (isOpenEmbedding_inr he hf).toOpenPartialHomeomorph_source

@[simp] theorem inlHomeo_target : (inlHomeo he hf).target = range (inl e f) :=
  (isOpenEmbedding_inl he hf).toOpenPartialHomeomorph_target

@[simp] theorem inrHomeo_target : (inrHomeo he hf).target = range (inr e f) :=
  (isOpenEmbedding_inr he hf).toOpenPartialHomeomorph_target

/-- A point of `X` lies in the image of `Y` exactly when it lies in the overlap. -/
theorem inl_mem_range_inr_iff (x : X) : inl e f x ∈ range (inr e f) ↔ x ∈ range e := by
  constructor
  · rintro ⟨y, hy⟩
    rcases (mk_eq_mk_iff he.injective hf.injective).mp hy with h | ⟨q, h, _⟩ | ⟨q, h, _⟩
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inr_ne_inl
    · exact ⟨q, (Sum.inl_injective h).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨f q, (inl_eq_inr e f q).symm⟩

theorem inr_mem_range_inl_iff (y : Y) : inr e f y ∈ range (inl e f) ↔ y ∈ range f := by
  constructor
  · rintro ⟨x, hx⟩
    rcases (mk_eq_mk_iff he.injective hf.injective).mp hx with h | ⟨q, _, h⟩ | ⟨q, h, _⟩
    · exact absurd h Sum.inl_ne_inr
    · exact ⟨q, (Sum.inr_injective h).symm⟩
    · exact absurd h Sum.inr_ne_inl
  · rintro ⟨q, rfl⟩
    exact ⟨e q, inl_eq_inr e f q⟩

/-! ## The transitions -/

omit he hf in
/-- The transition `f ∘ e⁻¹ : X → Y`, meaningful on `range e`. -/
def transitionLR (he : IsOpenEmbedding e) (f : A → Y) : X → Y :=
  fun x => f ((he.toOpenPartialHomeomorph e).symm x)

omit he hf in
/-- The transition `e ∘ f⁻¹ : Y → X`, meaningful on `range f`. -/
def transitionRL (hf : IsOpenEmbedding f) (e : A → X) : Y → X :=
  fun y => e ((hf.toOpenPartialHomeomorph f).symm y)

omit hf in
@[simp] theorem transitionLR_apply (q : A) : transitionLR he f (e q) = f q := by
  simp [transitionLR, he.toOpenPartialHomeomorph_left_inv]

omit he in
@[simp] theorem transitionRL_apply (q : A) : transitionRL hf e (f q) = e q := by
  simp [transitionRL, hf.toOpenPartialHomeomorph_left_inv]

theorem inrHomeo_symm_inl {x : X} (hx : x ∈ range e) :
    (inrHomeo he hf).symm (inl e f x) = transitionLR he f x := by
  obtain ⟨q, rfl⟩ := hx
  rw [inl_eq_inr, inrHomeo_symm_inr he hf, transitionLR_apply he]

theorem inlHomeo_symm_inr {y : Y} (hy : y ∈ range f) :
    (inlHomeo he hf).symm (inr e f y) = transitionRL hf e y := by
  obtain ⟨q, rfl⟩ := hy
  rw [← inl_eq_inr, inlHomeo_symm_inl he hf, transitionRL_apply hf]

/-! ## The charts -/

section Charts

variable {E : Type*} [TopologicalSpace E] [ChartedSpace E X] [ChartedSpace E Y]

/-- The chart of the glued space at a point of `X`. -/
def chartL (x : X) : OpenPartialHomeomorph (Glue e f) E :=
  (inlHomeo he hf).symm.trans (chartAt E x)

/-- The chart of the glued space at a point of `Y`. -/
def chartR (y : Y) : OpenPartialHomeomorph (Glue e f) E :=
  (inrHomeo he hf).symm.trans (chartAt E y)

theorem chartL_apply (x : X) (z : Glue e f) :
    chartL (E := E) he hf x z = chartAt E x ((inlHomeo he hf).symm z) := rfl

theorem chartR_apply (y : Y) (z : Glue e f) :
    chartR (E := E) he hf y z = chartAt E y ((inrHomeo he hf).symm z) := rfl

theorem chartL_symm_apply (x : X) (z : E) :
    (chartL (E := E) he hf x).symm z = inl e f ((chartAt E x).symm z) := rfl

theorem chartR_symm_apply (y : Y) (z : E) :
    (chartR (E := E) he hf y).symm z = inr e f ((chartAt E y).symm z) := rfl

theorem mem_chartL_source_iff (x : X) (z : Glue e f) :
    z ∈ (chartL (E := E) he hf x).source ↔
      z ∈ range (inl e f) ∧ (inlHomeo he hf).symm z ∈ (chartAt E x).source := by
  simp [chartL, OpenPartialHomeomorph.trans_source]

theorem mem_chartR_source_iff (y : Y) (z : Glue e f) :
    z ∈ (chartR (E := E) he hf y).source ↔
      z ∈ range (inr e f) ∧ (inrHomeo he hf).symm z ∈ (chartAt E y).source := by
  simp [chartR, OpenPartialHomeomorph.trans_source]

theorem inl_mem_chartL_source_iff (x x' : X) :
    inl e f x' ∈ (chartL (E := E) he hf x).source ↔ x' ∈ (chartAt E x).source := by
  rw [mem_chartL_source_iff]
  simp

theorem inr_mem_chartR_source_iff (y y' : Y) :
    inr e f y' ∈ (chartR (E := E) he hf y).source ↔ y' ∈ (chartAt E y).source := by
  rw [mem_chartR_source_iff]
  simp

theorem chartL_target (x : X) : (chartL (E := E) he hf x).target = (chartAt E x).target := by
  simp [chartL, OpenPartialHomeomorph.trans_target]

theorem chartR_target (y : Y) : (chartR (E := E) he hf y).target = (chartAt E y).target := by
  simp [chartR, OpenPartialHomeomorph.trans_target]

open scoped Classical in
/-- The charted structure of the glued space: the charts of both sides. -/
@[instance_reducible]
def chartedSpace : ChartedSpace E (Glue e f) where
  atlas := range (chartL (E := E) he hf) ∪ range (chartR (E := E) he hf)
  chartAt z :=
    if h : ∃ x, inl e f x = z then chartL (E := E) he hf h.choose
    else chartR (E := E) he hf ((exists_rep z).resolve_left h).choose
  mem_chart_source z := by
    by_cases h : ∃ x, inl e f x = z
    · simp only [h, dite_true]
      have hz := h.choose_spec
      generalize h.choose = x₀ at hz ⊢
      rw [← hz, inl_mem_chartL_source_iff]
      exact mem_chart_source E _
    · simp only [h, dite_false]
      have hz := ((exists_rep z).resolve_left h).choose_spec.2
      generalize ((exists_rep z).resolve_left h).choose = y₀ at hz ⊢
      rw [← hz, inr_mem_chartR_source_iff]
      exact mem_chart_source E _
  chart_mem_atlas z := by
    by_cases h : ∃ x, inl e f x = z
    · simp only [h, dite_true]
      exact Or.inl (mem_range_self _)
    · simp only [h, dite_false]
      exact Or.inr (mem_range_self _)


open scoped Classical in
private theorem chartAt_inl_eq (x : X) :
    letI := chartedSpace (E := E) he hf
    chartAt E (inl e f x) = chartL (E := E) he hf x := by
  letI := chartedSpace (E := E) he hf
  change (if h : ∃ x', inl e f x' = inl e f x then chartL (E := E) he hf h.choose
    else chartR (E := E) he hf ((exists_rep (inl e f x)).resolve_left h).choose) = _
  have h : ∃ x', inl e f x' = inl e f x := ⟨x, rfl⟩
  rw [dif_pos h]
  congr 1
  exact inl_injective he.injective hf.injective h.choose_spec

open scoped Classical in
private theorem chartAt_inr_eq_of_not_mem {y : Y} (hy : y ∉ range f) :
    letI := chartedSpace (E := E) he hf
    chartAt E (inr e f y) = chartR (E := E) he hf y := by
  letI := chartedSpace (E := E) he hf
  have h : ¬ ∃ x', inl e f x' = inr e f y := by
    rintro ⟨x', hx'⟩
    exact hy ((inr_mem_range_inl_iff he hf y).mp ⟨x', hx'⟩)
  change (if h : ∃ x', inl e f x' = inr e f y then chartL (E := E) he hf h.choose
    else chartR (E := E) he hf ((exists_rep (inr e f y)).resolve_left h).choose) = _
  rw [dif_neg h]
  congr 1
  exact inr_injective he.injective hf.injective
    ((exists_rep (inr e f y)).resolve_left h).choose_spec.2

private theorem chartAt_inr_eq_of_mem (q : A) :
    letI := chartedSpace (E := E) he hf
    chartAt E (inr e f (f q)) = chartL (E := E) he hf (e q) := by
  rw [← inl_eq_inr]
  exact chartAt_inl_eq he hf (e q)

end Charts

/-! ## The manifold structure -/

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [ChartedSpace E X] [ChartedSpace E Y] (n : ℕ∞ω)
  [IsManifold (modelWithCornersSelf 𝕜 E) n X] [IsManifold (modelWithCornersSelf 𝕜 E) n Y]

omit he hf in
/-- Compatibility of two charts of a manifold modelled on `E` itself, as `ContDiffOn`. -/
theorem _root_.contDiffOn_chart_trans {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (modelWithCornersSelf 𝕜 E) n M] (x x' : M) :
    ContDiffOn 𝕜 n ((chartAt E x).symm ≫ₕ chartAt E x')
      ((chartAt E x).symm ≫ₕ chartAt E x').source := by
  have h := (contDiffGroupoid n (modelWithCornersSelf 𝕜 E)).compatible (chart_mem_atlas E x)
    (chart_mem_atlas E x')
  simpa only [contDiffGroupoid, contDiffPregroupoid, mfld_simps] using h.1

omit he hf in
/-- The chart representation of a `C^n` map at a point, for manifolds modelled on `E` itself. -/
theorem _root_.contDiffAt_chart_of_contMDiffAt {M N : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (modelWithCornersSelf 𝕜 E) n M] [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold (modelWithCornersSelf 𝕜 E) n N] {g : M → N} {w : M}
    (hg : ContMDiffAt (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n g w) (x : M)
    (y : N) (hw : w ∈ (chartAt E x).source) (hgw : g w ∈ (chartAt E y).source) :
    ContDiffAt 𝕜 n (chartAt E y ∘ g ∘ (chartAt E x).symm) (chartAt E x w) := by
  have h := ((contMDiffAt_iff_of_mem_source hw hgw).mp hg).2
  simpa [extChartAt, OpenPartialHomeomorph.extend, contDiffWithinAt_univ] using h

theorem contDiffOn_transition_LL (x x' : X) :
    ContDiffOn 𝕜 n ((chartL (E := E) he hf x).symm ≫ₕ chartL (E := E) he hf x')
      ((chartL (E := E) he hf x).symm ≫ₕ chartL (E := E) he hf x').source := by
  have hfun : ⇑((chartL (E := E) he hf x).symm ≫ₕ chartL (E := E) he hf x') =
      ⇑((chartAt E x).symm ≫ₕ chartAt E x') := by
    funext z
    simp [chartL_apply, chartL_symm_apply]
  have hsrc : ((chartL (E := E) he hf x).symm ≫ₕ chartL (E := E) he hf x').source =
      ((chartAt E x).symm ≫ₕ chartAt E x').source := by
    ext z
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, chartL_target,
      mem_inter_iff, mem_preimage, chartL_symm_apply, inl_mem_chartL_source_iff]
  rw [hfun, hsrc]
  exact contDiffOn_chart_trans n x x'

theorem contDiffOn_transition_RR (y y' : Y) :
    ContDiffOn 𝕜 n ((chartR (E := E) he hf y).symm ≫ₕ chartR (E := E) he hf y')
      ((chartR (E := E) he hf y).symm ≫ₕ chartR (E := E) he hf y').source := by
  have hfun : ⇑((chartR (E := E) he hf y).symm ≫ₕ chartR (E := E) he hf y') =
      ⇑((chartAt E y).symm ≫ₕ chartAt E y') := by
    funext z
    simp [chartR_apply, chartR_symm_apply]
  have hsrc : ((chartR (E := E) he hf y).symm ≫ₕ chartR (E := E) he hf y').source =
      ((chartAt E y).symm ≫ₕ chartAt E y').source := by
    ext z
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, chartR_target,
      mem_inter_iff, mem_preimage, chartR_symm_apply, inr_mem_chartR_source_iff]
  rw [hfun, hsrc]
  exact contDiffOn_chart_trans n y y'

theorem contDiffOn_transition_LR
    (hLR : ContMDiffOn (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n
      (transitionLR he f) (range e)) (x : X) (y : Y) :
    ContDiffOn 𝕜 n ((chartL (E := E) he hf x).symm ≫ₕ chartR (E := E) he hf y)
      ((chartL (E := E) he hf x).symm ≫ₕ chartR (E := E) he hf y).source := by
  intro z hz
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, chartL_target,
    mem_inter_iff, mem_preimage, chartL_symm_apply, mem_chartR_source_iff,
    inl_mem_range_inr_iff he hf] at hz
  obtain ⟨hzt, hw, hwy⟩ := hz
  rw [inrHomeo_symm_inl he hf hw] at hwy
  have hws : (chartAt E x).symm z ∈ (chartAt E x).source := (chartAt E x).map_target hzt
  have hc := contDiffAt_chart_of_contMDiffAt n
    (hLR.contMDiffAt (he.isOpen_range.mem_nhds hw)) x y hws hwy
  rw [(chartAt E x).right_inv hzt] at hc
  refine hc.contDiffWithinAt.congr ?_ ?_
  · intro z' hz'
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      chartL_target, mem_inter_iff, mem_preimage, chartL_symm_apply, mem_chartR_source_iff,
      inl_mem_range_inr_iff he hf] at hz'
    simp only [OpenPartialHomeomorph.trans_apply, chartL_symm_apply, chartR_apply,
      Function.comp_apply, inrHomeo_symm_inl he hf hz'.2.1]
  · simp only [OpenPartialHomeomorph.trans_apply, chartL_symm_apply, chartR_apply,
      Function.comp_apply, inrHomeo_symm_inl he hf hw]

theorem contDiffOn_transition_RL
    (hRL : ContMDiffOn (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n
      (transitionRL hf e) (range f)) (y : Y) (x : X) :
    ContDiffOn 𝕜 n ((chartR (E := E) he hf y).symm ≫ₕ chartL (E := E) he hf x)
      ((chartR (E := E) he hf y).symm ≫ₕ chartL (E := E) he hf x).source := by
  intro z hz
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, chartR_target,
    mem_inter_iff, mem_preimage, chartR_symm_apply, mem_chartL_source_iff,
    inr_mem_range_inl_iff he hf] at hz
  obtain ⟨hzt, hw, hwx⟩ := hz
  rw [inlHomeo_symm_inr he hf hw] at hwx
  have hws : (chartAt E y).symm z ∈ (chartAt E y).source := (chartAt E y).map_target hzt
  have hc := contDiffAt_chart_of_contMDiffAt n
    (hRL.contMDiffAt (hf.isOpen_range.mem_nhds hw)) y x hws hwx
  rw [(chartAt E y).right_inv hzt] at hc
  refine hc.contDiffWithinAt.congr ?_ ?_
  · intro z' hz'
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      chartR_target, mem_inter_iff, mem_preimage, chartR_symm_apply, mem_chartL_source_iff,
      inr_mem_range_inl_iff he hf] at hz'
    simp only [OpenPartialHomeomorph.trans_apply, chartR_symm_apply, chartL_apply,
      Function.comp_apply, inlHomeo_symm_inr he hf hz'.2.1]
  · simp only [OpenPartialHomeomorph.trans_apply, chartR_symm_apply, chartL_apply,
      Function.comp_apply, inlHomeo_symm_inr he hf hw]

/-- **The glued space is a `C^n` manifold** when both sides are and the two transitions are
`C^n`. -/
theorem isManifold
    (hLR : ContMDiffOn (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n
      (transitionLR he f) (range e))
    (hRL : ContMDiffOn (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n
      (transitionRL hf e) (range f)) :
    letI := chartedSpace he hf (E := E)
    IsManifold (modelWithCornersSelf 𝕜 E) n (Glue e f) := by
  let := chartedSpace he hf (E := E)
  apply isManifold_of_contDiffOn (modelWithCornersSelf 𝕜 E) n (Glue e f)
  rintro c c' (⟨x, rfl⟩ | ⟨y, rfl⟩) (⟨x', rfl⟩ | ⟨y', rfl⟩)
  · simpa using contDiffOn_transition_LL he hf n x x'
  · simpa using contDiffOn_transition_LR he hf n hLR x y'
  · simpa using contDiffOn_transition_RL he hf n hRL y x'
  · simpa using contDiffOn_transition_RR he hf n y y'

end Manifold

end Glue

end

/-! ### Smooth maps of gluings -/

noncomputable section

universe u v w

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace Glue

section LocalDiffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H N]

/-- An open embedding which is smooth at every point in the extended charts, with an inverse
smooth at every image point in the extended charts, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_openEmbedding [Nonempty M] (φ : M → N) (hφ : IsOpenEmbedding φ)
    (h1 : ∀ x, ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I (φ x) ∘ φ) x)
    (h2 : ∀ x, ContMDiffAt I 𝓘(ℝ, E) ∞
      (extChartAt I x ∘ (hφ.toOpenPartialHomeomorph φ).symm) (φ x)) :
    IsLocalDiffeomorph I I ∞ φ := by
  set P := hφ.toOpenPartialHomeomorph φ
  intro x
  let Φ : PartialDiffeomorph I I M N ∞ :=
    { toPartialEquiv := P.toPartialEquiv
      open_source := P.open_source
      open_target := P.open_target
      contMDiffOn_toFun := by
        intro x' _
        exact (contMDiffAt_iff_target.mpr ⟨hφ.continuous.continuousAt, h1 x'⟩).contMDiffWithinAt
      contMDiffOn_invFun := by
        rintro z hz
        have hz' : z ∈ Set.range φ := by
          rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target] at hz
        obtain ⟨x', rfl⟩ := hz'
        have hx' : P.symm (φ x') = x' := hφ.toOpenPartialHomeomorph_left_inv
        have := h2 x'
        have e1 : extChartAt I (P.symm (φ x')) = extChartAt I x' := by rw [hx']
        rw [← e1] at this
        apply ContMDiffAt.contMDiffWithinAt
        exact contMDiffAt_iff_target.mpr ⟨P.continuousAt_symm hz, this⟩ }
  refine ⟨Φ, by simp [Φ, P], fun _ _ => rfl⟩

/-- A map whose extended chart at the image point agrees near a point with the extended chart
at that point is smooth there in the target chart. -/
theorem contMDiffAt_extChartAt_comp_of_eventuallyEq {g : M → N} {x : M}
    (h : extChartAt I (g x) ∘ g =ᶠ[𝓝 x] extChartAt I x) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I (g x) ∘ g) x :=
  contMDiffAt_extChartAt.congr_of_eventuallyEq h

end LocalDiffeo

/-- A map whose composition with a local diffeomorphism is smooth is smooth at the image
points. -/
private theorem contMDiffAt_of_comp_localDiffeo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {P Q X : Type*} [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace Q]
    [ChartedSpace H Q] [TopologicalSpace X] [ChartedSpace H X] (ι : P → Q)
    (hι : IsLocalDiffeomorph I I ∞ ι) (h : Q → X) (hh : ContMDiff I I ∞ (h ∘ ι)) (p : P) :
    ContMDiffAt I I ∞ h (ι p) := by
  have hloc := hι p
  apply ((hh _).comp _ hloc.localInverse_contMDiffAt).congr_of_eventuallyEq
  filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with w hw
  exact congrArg h (hloc.localInverse_right_inv hw).symm

/-- A map out of a gluing whose inclusions are local diffeomorphisms is smooth when it is smooth
on both pieces (pieces in arbitrary universes). -/
private theorem smooth_of_piecewise' {B O C X : Type*}
    [TopologicalSpace O] [TopologicalSpace C] [TopologicalSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H O] [ChartedSpace H C]
    [ChartedSpace H X] (I : ModelWithCorners ℝ E H)
    (f : B → O) (i : B → C) [ChartedSpace H (_root_.Glue f i)]
    (hl : IsLocalDiffeomorph I I ∞ (_root_.Glue.inl f i))
    (hr : IsLocalDiffeomorph I I ∞ (_root_.Glue.inr f i))
    (h : _root_.Glue f i → X)
    (hleft : ContMDiff I I ∞ (h ∘ _root_.Glue.inl f i))
    (hright : ContMDiff I I ∞ (h ∘ _root_.Glue.inr f i)) :
    ContMDiff I I ∞ h := by
  intro z
  obtain ⟨a, rfl⟩ := mk_surjective f i z
  rcases a with x | y
  · exact contMDiffAt_of_comp_localDiffeo (inl f i) hl h hleft x
  · exact contMDiffAt_of_comp_localDiffeo (inr f i) hr h hright y

/-- A map out of a gluing whose inclusions are local diffeomorphisms is smooth when it is smooth
on both pieces. -/
theorem smooth_of_piecewise {B : Type u} {O C : Type v} {X : Type w}
    [TopologicalSpace O] [TopologicalSpace C] [TopologicalSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H O] [ChartedSpace H C]
    [ChartedSpace H X] (I : ModelWithCorners ℝ E H)
    (f : B → O) (i : B → C) [ChartedSpace H (_root_.Glue f i)]
    (hl : IsLocalDiffeomorph I I ∞ (_root_.Glue.inl f i))
    (hr : IsLocalDiffeomorph I I ∞ (_root_.Glue.inr f i))
    (h : _root_.Glue f i → X)
    (hleft : ContMDiff I I ∞ (h ∘ _root_.Glue.inl f i))
    (hright : ContMDiff I I ∞ (h ∘ _root_.Glue.inr f i)) :
    ContMDiff I I ∞ h :=
  smooth_of_piecewise' I f i hl hr h hleft hright

/-- A charted structure on a gluing for which both inclusions are local diffeomorphisms. -/
structure SmoothCharts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {B O C : Type*} [TopologicalSpace O] [TopologicalSpace C]
    [ChartedSpace H O] [ChartedSpace H C] (f : B → O) (i : B → C) where
  /-- The charts of the gluing. -/
  charts : ChartedSpace H (_root_.Glue f i)
  /-- The first inclusion is a local diffeomorphism. -/
  left : letI := charts; IsLocalDiffeomorph I I ∞ (_root_.Glue.inl f i)
  /-- The second inclusion is a local diffeomorphism. -/
  right : letI := charts; IsLocalDiffeomorph I I ∞ (_root_.Glue.inr f i)

/-- The charts pushed forward along a homeomorphism agree near each point with the source charts
read through the inverse. -/
theorem homeomorph_chartAt_eventuallyEq {H M N : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace H M] (g : M ≃ₜ N) (z : N) :
    letI := g.chartedSpace (H := H)
    (chartAt H z : N → H) =ᶠ[𝓝 z] (chartAt H (g.symm z) : M → H) ∘ g.symm := by
  letI := g.chartedSpace (H := H)
  set hl := g.isLocalHomeomorph
  set r := g.surjective.hasRightInverse.choose
  have hr : g (r z) = z := g.surjective.hasRightInverse.choose_spec z
  have hrz : r z = g.symm z := by
    apply g.injective
    rw [hr, Homeomorph.apply_symm_apply]
  have hch : chartAt H z = (hl.localInverseAt (r z)).trans (chartAt H (r z)) := rfl
  have hsrc : z ∈ (hl.localInverseAt (r z)).source := by
    have := hl.apply_self_mem_localInverseAt_source (x := r z)
    rwa [hr] at this
  filter_upwards [(hl.localInverseAt (r z)).open_source.mem_nhds hsrc] with w hw
  have h1 : g (hl.localInverseAt (r z) w) = w := hl.apply_localInverseAt_of_mem hw
  have hLw : hl.localInverseAt (r z) w = g.symm w := by
    apply g.injective
    rw [h1, Homeomorph.apply_symm_apply]
  rw [hch, OpenPartialHomeomorph.coe_trans, Function.comp_apply, Function.comp_apply, hLw, hrz]

/-- The charted structure of a gluing along open embeddings: the charts of both sides, and of the
disjoint union when the overlap is empty. -/
def gluingCharts {H B O C : Type*} [TopologicalSpace H] [TopologicalSpace B]
    [TopologicalSpace O] [TopologicalSpace C] [ChartedSpace H O] [ChartedSpace H C]
    (f : B → O) (i : B → C) (hf : IsOpenEmbedding f) (hi : IsOpenEmbedding i) :
    ChartedSpace H (_root_.Glue f i) := by
  classical
  exact if h : Nonempty B then
    letI := h
    letI : Nonempty O := Nonempty.map f h
    letI : Nonempty C := Nonempty.map i h
    _root_.Glue.chartedSpace hf hi
  else
    letI : IsEmpty B := ⟨fun b => h ⟨b⟩⟩
    (emptyGlueHomeomorph f i).chartedSpace

section SmoothChartsProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B O C : Type*} [TopologicalSpace B] [TopologicalSpace O] [TopologicalSpace C]
  [ChartedSpace H B] [ChartedSpace H O] [ChartedSpace H C]

/-- The inverse of a smooth open embedding which is a local diffeomorphism is smooth on the
image. -/
private theorem contMDiffAt_openEmbedding_symm [Nonempty B] (i : B → C) (hi : IsOpenEmbedding i)
    (his : IsLocalDiffeomorph I I ∞ i) (b : B) :
    ContMDiffAt I I ∞ (hi.toOpenPartialHomeomorph i).symm (i b) := by
  have hloc := his b
  apply hloc.localInverse_contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with y hy
  have h1 : i (hloc.localInverse y) = y := hloc.localInverse_right_inv hy
  conv_lhs => rw [← h1]
  exact hi.toOpenPartialHomeomorph_left_inv


/-- For the gluing charts the first inclusion is a local diffeomorphism. -/
private theorem gluingCharts_left (f : B → O) (i : B → C) (hf : IsOpenEmbedding f)
    (hi : IsOpenEmbedding i) :
    letI := gluingCharts (H := H) f i hf hi
    IsLocalDiffeomorph I I ∞ (_root_.Glue.inl f i) := by
  classical
  rcases isEmpty_or_nonempty O with hO | hO
  · intro x; exact isEmptyElim x
  by_cases hB : Nonempty B
  · haveI := hB
    haveI : Nonempty C := Nonempty.map i hB
    have hcs : gluingCharts (H := H) f i hf hi = Glue.chartedSpace hf hi := by
      unfold gluingCharts; rw [dif_pos hB]
    rw [hcs]
    letI := Glue.chartedSpace (E := H) hf hi
    apply isLocalDiffeomorph_of_openEmbedding _ (isOpenEmbedding_inl hf hi)
    · intro x
      apply contMDiffAt_extChartAt_comp_of_eventuallyEq
      apply Filter.Eventually.of_forall
      intro x'
      simp only [Function.comp_apply, extChartAt_coe, chartAt_inl_eq hf hi x, chartL_apply,
        inlHomeo_symm_inl]
    · intro x
      apply (contMDiffAt_extChartAt (I := I) (x := inl f i x)).congr_of_eventuallyEq
      apply Filter.Eventually.of_forall
      intro z
      simp only [Function.comp_apply, extChartAt_coe, chartAt_inl_eq hf hi x, chartL_apply]
      rfl
  · haveI : IsEmpty B := ⟨fun b => hB ⟨b⟩⟩
    have hcs : gluingCharts (H := H) f i hf hi = (emptyGlueHomeomorph f i).chartedSpace := by
      unfold gluingCharts; rw [dif_neg hB]
    rw [hcs]
    letI := (emptyGlueHomeomorph f i).chartedSpace (H := H)
    apply isLocalDiffeomorph_of_openEmbedding _ (isOpenEmbedding_inl hf hi)
    · intro x
      apply contMDiffAt_extChartAt_comp_of_eventuallyEq
      have hev := homeomorph_chartAt_eventuallyEq (H := H) (emptyGlueHomeomorph f i) (inl f i x)
      filter_upwards [(continuous_inl f i).continuousAt hev] with x' hx'
      simp only [Function.comp_apply, extChartAt_coe] at hx' ⊢
      rw [hx']
      exact congrArg _ (sum_chartAt_inl_apply (H := H) (M' := C))
    · intro x
      apply (contMDiffAt_extChartAt (I := I) (x := inl f i x)).congr_of_eventuallyEq
      have hev := homeomorph_chartAt_eventuallyEq (H := H) (emptyGlueHomeomorph f i) (inl f i x)
      filter_upwards [hev, (isOpenEmbedding_inl hf hi).isOpen_range.mem_nhds
        (Set.mem_range_self x)] with z hz hzr
      obtain ⟨x', rfl⟩ := hzr
      simp only [Function.comp_apply, extChartAt_coe] at hz ⊢
      rw [hz, (isOpenEmbedding_inl hf hi).toOpenPartialHomeomorph_left_inv]
      exact congrArg _ (sum_chartAt_inl_apply (H := H) (M' := C)).symm


/-- For the gluing charts the second inclusion is a local diffeomorphism. -/
private theorem gluingCharts_right (f : B → O) (i : B → C) (hf : IsOpenEmbedding f)
    (hi : IsOpenEmbedding i) (hfs : IsLocalDiffeomorph I I ∞ f)
    (his : IsLocalDiffeomorph I I ∞ i) :
    letI := gluingCharts (H := H) f i hf hi
    IsLocalDiffeomorph I I ∞ (_root_.Glue.inr f i) := by
  classical
  rcases isEmpty_or_nonempty C with hC | hC
  · intro y; exact isEmptyElim y
  by_cases hB : Nonempty B
  · haveI := hB
    haveI : Nonempty O := Nonempty.map f hB
    have hcs : gluingCharts (H := H) f i hf hi = Glue.chartedSpace hf hi := by
      unfold gluingCharts; rw [dif_pos hB]
    rw [hcs]
    letI := Glue.chartedSpace (E := H) hf hi
    have hinlsymm : ∀ b : B, ContMDiffAt I I ∞ (inlHomeo hf hi).symm (inl f i (f b)) := by
      intro b
      have hp : (inlHomeo hf hi).symm (inl f i (f b)) = f b := inlHomeo_symm_inl hf hi (f b)
      apply contMDiffAt_iff_target.mpr
      refine ⟨(inlHomeo hf hi).continuousAt_symm (by simp), ?_⟩
      rw [hp]
      apply (contMDiffAt_extChartAt (I := I) (x := inl f i (f b))).congr_of_eventuallyEq
      apply Filter.Eventually.of_forall
      intro z
      simp only [Function.comp_apply, extChartAt_coe, chartAt_inl_eq hf hi (f b), chartL_apply]
    apply isLocalDiffeomorph_of_openEmbedding _ (isOpenEmbedding_inr hf hi)
    · intro y
      by_cases hy : y ∈ Set.range i
      · obtain ⟨b, rfl⟩ := hy
        have hT : ContMDiffAt I I ∞ (transitionRL hi f) (i b) :=
          (hfs.contMDiff.contMDiffAt).comp (i b) (contMDiffAt_openEmbedding_symm i hi his b)
        have hT2 := (contMDiffAt_iff_target.mp hT).2
        rw [transitionRL_apply] at hT2
        apply hT2.congr_of_eventuallyEq
        filter_upwards [hi.isOpen_range.mem_nhds (Set.mem_range_self b)] with y' hy'
        simp only [Function.comp_apply, extChartAt_coe, chartAt_inr_eq_of_mem hf hi b,
          chartL_apply, inlHomeo_symm_inr hf hi hy']
      · apply contMDiffAt_extChartAt_comp_of_eventuallyEq
        apply Filter.Eventually.of_forall
        intro y'
        simp only [Function.comp_apply, extChartAt_coe, chartAt_inr_eq_of_not_mem hf hi hy,
          chartR_apply, inrHomeo_symm_inr]
    · intro y
      by_cases hy : y ∈ Set.range i
      · obtain ⟨b, rfl⟩ := hy
        have hT' : ContMDiffAt I I ∞ (transitionLR hf i) (f b) :=
          (his.contMDiff.contMDiffAt).comp (f b) (contMDiffAt_openEmbedding_symm f hf hfs b)
        have hT'2 := (contMDiffAt_iff_target.mp hT').2
        rw [transitionLR_apply] at hT'2
        have hz : inr f i (i b) = inl f i (f b) := (inl_eq_inr f i b).symm
        have hcomp := hT'2.comp_of_eq (hinlsymm b) (inlHomeo_symm_inl hf hi (f b))
        rw [← hz] at hcomp
        apply hcomp.congr_of_eventuallyEq
        have hopen := (isOpenEmbedding_inl hf hi).isOpen_range.inter
          (isOpenEmbedding_inr hf hi).isOpen_range
        filter_upwards [hopen.mem_nhds ⟨⟨f b, hz.symm⟩, Set.mem_range_self _⟩] with z hz'
        obtain ⟨⟨x', rfl⟩, hz2⟩ := hz'
        have hx' : x' ∈ Set.range f := (inl_mem_range_inr_iff hf hi x').mp hz2
        simp only [Function.comp_apply]
        change extChartAt I (i b) ((inrHomeo hf hi).symm (inl f i x')) =
          extChartAt I (i b) (transitionLR hf i ((inlHomeo hf hi).symm (inl f i x')))
        rw [inrHomeo_symm_inl hf hi hx', inlHomeo_symm_inl]
      · apply (contMDiffAt_extChartAt (I := I) (x := inr f i y)).congr_of_eventuallyEq
        apply Filter.Eventually.of_forall
        intro z
        simp only [Function.comp_apply, extChartAt_coe, chartAt_inr_eq_of_not_mem hf hi hy,
          chartR_apply]
        rfl
  · haveI : IsEmpty B := ⟨fun b => hB ⟨b⟩⟩
    have hcs : gluingCharts (H := H) f i hf hi = (emptyGlueHomeomorph f i).chartedSpace := by
      unfold gluingCharts; rw [dif_neg hB]
    rw [hcs]
    letI := (emptyGlueHomeomorph f i).chartedSpace (H := H)
    apply isLocalDiffeomorph_of_openEmbedding _ (isOpenEmbedding_inr hf hi)
    · intro y
      apply contMDiffAt_extChartAt_comp_of_eventuallyEq
      have hev := homeomorph_chartAt_eventuallyEq (H := H) (emptyGlueHomeomorph f i) (inr f i y)
      filter_upwards [(continuous_inr f i).continuousAt hev] with y' hy'
      simp only [Function.comp_apply, extChartAt_coe] at hy' ⊢
      rw [hy']
      exact congrArg _ (sum_chartAt_inr_apply (H := H) (M := O))
    · intro y
      apply (contMDiffAt_extChartAt (I := I) (x := inr f i y)).congr_of_eventuallyEq
      have hev := homeomorph_chartAt_eventuallyEq (H := H) (emptyGlueHomeomorph f i) (inr f i y)
      filter_upwards [hev, (isOpenEmbedding_inr hf hi).isOpen_range.mem_nhds
        (Set.mem_range_self y)] with z hz hzr
      obtain ⟨y', rfl⟩ := hzr
      simp only [Function.comp_apply, extChartAt_coe] at hz ⊢
      rw [hz, (isOpenEmbedding_inr hf hi).toOpenPartialHomeomorph_left_inv]
      exact congrArg _ (sum_chartAt_inr_apply (H := H) (M := O)).symm

end SmoothChartsProof


/-- The gluing charts, for which both inclusions are local diffeomorphisms when the gluing maps
are smooth open embeddings. -/
def smoothCharts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {B O C : Type*} [TopologicalSpace B] [TopologicalSpace O] [TopologicalSpace C]
    [ChartedSpace H B] [ChartedSpace H O] [ChartedSpace H C]
    (f : B → O) (i : B → C) (hf : IsOpenEmbedding f) (hi : IsOpenEmbedding i)
    (hfs : IsLocalDiffeomorph I I ∞ f) (his : IsLocalDiffeomorph I I ∞ i) :
    SmoothCharts I f i :=
  ⟨gluingCharts f i hf hi, gluingCharts_left f i hf hi, gluingCharts_right f i hf hi hfs his⟩

theorem smoothCharts_charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {B O C : Type*} [TopologicalSpace B] [TopologicalSpace O] [TopologicalSpace C]
    [ChartedSpace H B] [ChartedSpace H O] [ChartedSpace H C]
    (f : B → O) (i : B → C) (hf : IsOpenEmbedding f) (hi : IsOpenEmbedding i)
    (hfs : IsLocalDiffeomorph I I ∞ f) (his : IsLocalDiffeomorph I I ∞ i) :
    (smoothCharts I f i hf hi hfs his).charts = gluingCharts f i hf hi :=
  rfl

/-- For smooth gluing charts, a diffeomorphism of the exterior compatible with the two
attachments induces a diffeomorphism of the gluings. -/
theorem compatible_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {B O C : Type*} [TopologicalSpace O] [TopologicalSpace C]
    [ChartedSpace H O] [ChartedSpace H C]
    (f₀ f₁ : B → O) (i : B → C) (K : O ≃ₜ O) (h : ∀ b, f₁ b = K (f₀ b))
    (S₀ : SmoothCharts I f₀ i) (S₁ : SmoothCharts I f₁ i)
    (hK : ContMDiff I I ∞ K) (hKi : ContMDiff I I ∞ K.symm) :
    letI := S₀.charts
    letI := S₁.charts
    ContMDiff I I ∞ (compatibleHomeomorph f₀ f₁ i K h) ∧
      ContMDiff I I ∞ (compatibleHomeomorph f₀ f₁ i K h).symm := by
  letI := S₀.charts
  letI := S₁.charts
  constructor
  · exact smooth_of_piecewise' I f₀ i S₀.left S₀.right _ (S₁.left.contMDiff.comp hK)
      S₁.right.contMDiff
  · exact smooth_of_piecewise' I f₁ i S₁.left S₁.right _ (S₀.left.contMDiff.comp hKi)
      S₀.right.contMDiff

/-- A homeomorphism onto a space with the pushed-forward charts is a local diffeomorphism with
smooth inverse. -/
theorem pushed_homeomorph_smooth {F H M N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] (g : M ≃ₜ N) :
    letI := g.chartedSpace (H := H)
    IsLocalDiffeomorph I I ∞ g ∧ ContMDiff I I ∞ g.symm := by
  letI := g.chartedSpace (H := H)
  have hev : ∀ y : N, (chartAt H y : N → H) =ᶠ[𝓝 y] (chartAt H (g.symm y) : M → H) ∘ g.symm :=
    fun y => Glue.homeomorph_chartAt_eventuallyEq g y
  have hsymm : ∀ y, ContMDiffAt I I ∞ g.symm y := by
    intro y
    apply contMDiffAt_iff_target.mpr ⟨g.symm.continuous.continuousAt, ?_⟩
    apply (contMDiffAt_extChartAt (I := I) (x := y)).congr_of_eventuallyEq
    filter_upwards [hev y] with y' hy'
    simp only [Function.comp_apply, extChartAt_coe] at hy' ⊢
    rw [hy']
  refine ⟨?_, hsymm⟩
  intro x
  rcases isEmpty_or_nonempty M with hM | hM
  · exact isEmptyElim x
  apply Glue.isLocalDiffeomorph_of_openEmbedding g g.isOpenEmbedding
  · intro x'
    apply Glue.contMDiffAt_extChartAt_comp_of_eventuallyEq
    filter_upwards [g.continuous.continuousAt (hev (g x'))] with x'' hx''
    simp only [Function.comp_apply, extChartAt_coe, Homeomorph.symm_apply_apply] at hx'' ⊢
    rw [hx'', Homeomorph.symm_apply_apply]
  · intro x'
    apply (contMDiffAt_extChartAt (I := I) (x := g x')).congr_of_eventuallyEq
    filter_upwards [hev (g x')] with y hy
    have hP : (g.isOpenEmbedding.toOpenPartialHomeomorph g).symm y = g.symm y := by
      conv_lhs => rw [← g.apply_symm_apply y]
      exact g.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
    simp only [Function.comp_apply, extChartAt_coe, Homeomorph.symm_apply_apply, hP] at hy ⊢
    rw [hy]

/-- The cap map is smooth when `e₀` and `K` are smooth, `i` is a local diffeomorphism and the
inclusions of the target gluing are local diffeomorphisms. -/
theorem contMDiff_capMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {A O C : Type*} [TopologicalSpace A] [TopologicalSpace O] [TopologicalSpace C]
    [ChartedSpace H A] [ChartedSpace H O] [ChartedSpace H C]
    (e₀ e₁ : A → O) (he₀ : ContMDiff I I ∞ e₀) (i : A → C) (hi : IsOpenEmbedding i)
    (his : IsLocalDiffeomorph I I ∞ i) (K : O ≃ₜ O) (hK : ContMDiff I I ∞ K) (C' : Set C)
    (hC' : IsOpen C') (hcover : C' ∪ Set.range i = Set.univ)
    (h : ∀ z, i z ∈ C' → e₁ z = K (e₀ z)) [ChartedSpace H (_root_.Glue e₁ i)]
    (hl : IsLocalDiffeomorph I I ∞ (_root_.Glue.inl e₁ i))
    (hr : IsLocalDiffeomorph I I ∞ (_root_.Glue.inr e₁ i)) :
    ContMDiff I I ∞ (capMap e₀ e₁ i K) := by
  intro c
  by_cases hc : c ∈ C'
  · refine (hr.contMDiff c).congr_of_eventuallyEq ?_
    filter_upwards [hC'.mem_nhds hc] with c' hc'
    exact capMap_of_mem e₀ e₁ i hi.injective K C' h hc'
  · have hr' : c ∈ Set.range i :=
      ((Set.mem_union _ _ _).mp (hcover ▸ Set.mem_univ c)).resolve_left hc
    obtain ⟨z, rfl⟩ := hr'
    have hloc := his z
    apply (((hl.contMDiff.comp (hK.comp he₀)) _).comp _
      hloc.localInverse_contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
      with w hw
    have h1 : i (hloc.localInverse w) = w := hloc.localInverse_right_inv hw
    simp only [Function.comp_apply]
    conv_lhs => rw [← h1]
    exact capMap_apply e₀ e₁ i hi.injective K _

section OpenSubsets

/-- An open embedding that is smooth with smooth inverse on its image is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_of_isOpenEmbedding {E H M E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace N] [ChartedSpace H' N] [Nonempty M] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {f : M → N} (hf : IsOpenEmbedding f)
    (hs : ContMDiff I J ∞ f) (hi : ContMDiffOn J I ∞ (hf.toOpenPartialHomeomorph f).symm
      (Set.range f)) : IsLocalDiffeomorph I J ∞ f := by
  set e := hf.toOpenPartialHomeomorph f with he
  let Φ : PartialDiffeomorph I J M N ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hs.contMDiffOn
      contMDiffOn_invFun := by
        change ContMDiffOn J I ∞ e.symm e.target
        rw [he, hf.toOpenPartialHomeomorph_target]
        exact hi }
  intro x
  refine ⟨Φ, ?_, fun _ _ => rfl⟩
  change x ∈ e.source
  rw [he, hf.toOpenPartialHomeomorph_source]
  trivial

/-- A diffeomorphism carrying an open subset onto an open subset restricts to a diffeomorphism of
the subsets. -/
def restrictDiffeo {E M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E M']
    (Φ : M ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M') (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens M') (h : ∀ x, Φ x ∈ V ↔ x ∈ U) :
    U ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ V where
  toFun x := ⟨Φ x, (h x).mpr x.2⟩
  invFun y := ⟨Φ.symm y, (h _).mp (by rw [Φ.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff V _).mp (Φ.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun :=
    (ContMDiff.subtypeVal_comp_iff U _).mp (Φ.symm.contMDiff.comp contMDiff_subtype_val)

theorem restrictDiffeo_val {E M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E M']
    (Φ : M ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M') (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens M') (h : ∀ x, Φ x ∈ V ↔ x ∈ U) (x : U) :
    (restrictDiffeo Φ U V h x : M') = Φ x := rfl

theorem restrictDiffeo_symm_val {E M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E M']
    (Φ : M ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M') (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens M') (h : ∀ x, Φ x ∈ V ↔ x ∈ U) (y : V) :
    ((restrictDiffeo Φ U V h).symm y : M) = Φ.symm y := rfl

/-- The inclusion of an open subset is a local diffeomorphism. -/
theorem isLocalDiffeomorph_subtypeVal {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (R : TopologicalSpace.Opens M) [Nonempty R] :
    IsLocalDiffeomorph (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (Subtype.val : R → M) := by
  have hRe : IsOpenEmbedding (Subtype.val : R → M) := R.isOpen.isOpenEmbedding_subtypeVal
  refine isLocalDiffeomorph_of_isOpenEmbedding hRe contMDiff_subtype_val ?_
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  apply (ContMDiffAt.subtypeVal_comp_iff R _ y).mp
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [hRe.isOpen_range.mem_nhds hy] with z hz
  obtain ⟨z', rfl⟩ := hz
  simp [hRe.toOpenPartialHomeomorph_left_inv]

end OpenSubsets

end Glue

end

set_option linter.style.haveILetI false

namespace RealizationFunctor

namespace Glue

open _root_.Glue

section DiagramSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a point of the second piece outside the overlap, a map out of the gluing is smooth exactly
when its restriction to the second piece is: the chart there is the chart of the piece. -/
private theorem contMDiffAt_comp_inr_iff {A O C Z : Type*} [TopologicalSpace A]
    [TopologicalSpace O] [TopologicalSpace C] [TopologicalSpace Z]
    [ChartedSpace E O] [ChartedSpace E C] [ChartedSpace E Z]
    [Nonempty A] [Nonempty O] [Nonempty C]
    {e : A → O} {j : A → C} (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    (g : _root_.Glue e j → Z) {y : C} (hy : y ∉ Set.range j) :
    letI := _root_.Glue.chartedSpace (E := E) he hj
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ g (inr e j y) ↔ ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (g ∘ inr e j) y := by
  letI := _root_.Glue.chartedSpace (E := E) he hj
  have hc := _root_.Glue.chartAt_inr_eq_of_not_mem (E := E) he hj hy
  rw [contMDiffAt_iff, contMDiffAt_iff]
  have hcont : ContinuousAt g (inr e j y) ↔ ContinuousAt (g ∘ inr e j) y :=
    ((isOpenEmbedding_inr he hj).continuousAt_iff).symm
  have hsymm : ((extChartAt 𝓘(ℝ,E) (inr e j y)).symm : E → _root_.Glue e j) =
      inr e j ∘ (extChartAt 𝓘(ℝ,E) y).symm := by
    funext w
    simp only [extChartAt_coe_symm, hc, Function.comp_apply, chartR_symm_apply,
      modelWithCornersSelf_coe_symm, id_eq]
  have hpt : extChartAt 𝓘(ℝ,E) (inr e j y) (inr e j y) = extChartAt 𝓘(ℝ,E) y y := by
    simp only [extChartAt_coe, hc, Function.comp_apply, chartR_apply, inrHomeo_symm_inr,
      modelWithCornersSelf_coe, id_eq]
  rw [hsymm, hpt, hcont]
  rfl

/-- An empty space carries a (vacuous) charted structure. -/
@[instance_reducible]
private def emptyCharts (H A : Type*) [TopologicalSpace H] [TopologicalSpace A] [IsEmpty A] :
    ChartedSpace H A where
  atlas := ∅
  chartAt a := isEmptyElim a
  mem_chart_source a := isEmptyElim a
  chart_mem_atlas a := isEmptyElim a

/-- The charts of a space pulled back along an open embedding. -/
@[instance_reducible]
private noncomputable def pullbackCharts {A O : Type*} [TopologicalSpace A] [TopologicalSpace O]
    [ChartedSpace E O] {e : A → O} (he : IsOpenEmbedding e) : ChartedSpace E A :=
  letI : ChartedSpace E (Set.range e) :=
    inferInstanceAs (ChartedSpace E (⟨Set.range e, he.isOpen_range⟩ : TopologicalSpace.Opens O))
  (he.toIsEmbedding.toHomeomorph.symm).chartedSpace (H := E)

/-- The comparison of gluings is smooth when both piece maps are. -/
private theorem diagram_forward
    {A A' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    {O O' C C' : Type*} [TopologicalSpace O] [TopologicalSpace O']
    [TopologicalSpace C] [TopologicalSpace C']
    [ChartedSpace E O] [ChartedSpace E O'] [ChartedSpace E C] [ChartedSpace E C']
    (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C')
    (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    (he' : IsOpenEmbedding e') (hj' : IsOpenEmbedding j')
    (bA : A ≃ A') (bO : O ≃ₜ O') (bC : C ≃ₜ C')
    (hsqe : ∀ a, bO (e a) = e' (bA a)) (hsqj : ∀ a, bC (j a) = j' (bA a))
    (ho : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ bO) (hc : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ bC) :
    letI := _root_.Glue.gluingCharts (H := E) e j he hj
    letI := _root_.Glue.gluingCharts (H := E) e' j' he' hj'
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (_root_.Glue.diagramHomeomorph e j e' j' bA bO bC hsqe hsqj) := by
  classical
  letI := pullbackCharts (E := E) he
  letI := pullbackCharts (E := E) he'
  have hl := _root_.Glue.gluingCharts_left (H := E) (I := 𝓘(ℝ,E)) e j he hj
  have hl' := _root_.Glue.gluingCharts_left (H := E) (I := 𝓘(ℝ,E)) e' j' he' hj'
  set Φ := _root_.Glue.diagramHomeomorph e j e' j' bA bO bC hsqe hsqj
  have hΦl : (Φ : _root_.Glue e j → _root_.Glue e' j') ∘ inl e j = inl e' j' ∘ bO := rfl
  have hΦr : (Φ : _root_.Glue e j → _root_.Glue e' j') ∘ inr e j = inr e' j' ∘ bC := rfl
  by_cases hA : Nonempty A
  · haveI := hA
    haveI : Nonempty A' := hA.map bA
    haveI : Nonempty O := hA.map e
    haveI : Nonempty C := hA.map j
    haveI : Nonempty O' := (hA.map bA).map e'
    haveI : Nonempty C' := (hA.map bA).map j'
    have hcs : _root_.Glue.gluingCharts (H := E) e j he hj = _root_.Glue.chartedSpace he hj := by
      unfold _root_.Glue.gluingCharts; rw [dif_pos hA]
    have hcs' : _root_.Glue.gluingCharts (H := E) e' j' he' hj' =
        _root_.Glue.chartedSpace he' hj' := by
      unfold _root_.Glue.gluingCharts; rw [dif_pos (hA.map bA)]
    rw [hcs] at hl ⊢
    rw [hcs'] at hl' ⊢
    letI := _root_.Glue.chartedSpace (E := E) he hj
    letI := _root_.Glue.chartedSpace (E := E) he' hj'
    intro z
    rcases _root_.Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, hy, rfl⟩
    · refine _root_.Glue.contMDiffAt_of_comp_localDiffeo (inl e j) hl _ ?_ x
      rw [hΦl]
      exact hl'.contMDiff.comp ho
    · rw [contMDiffAt_comp_inr_iff he hj _ hy, hΦr]
      have hy' : bC y ∉ Set.range j' := by
        rintro ⟨a', ha'⟩
        apply hy
        refine ⟨bA.symm a', bC.injective ?_⟩
        rw [hsqj, Equiv.apply_symm_apply, ha']
      have hinr : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (inr e' j') (bC y) :=
        (contMDiffAt_comp_inr_iff he' hj' id hy').mp contMDiffAt_id
      exact hinr.comp y (hc y)
  · haveI : IsEmpty A := ⟨fun a => hA ⟨a⟩⟩
    haveI : IsEmpty A' := ⟨fun a' => hA ⟨bA.symm a'⟩⟩
    have hr := _root_.Glue.gluingCharts_right (H := E) (I := 𝓘(ℝ,E)) e j he hj
      (fun a => isEmptyElim a) (fun a => isEmptyElim a)
    have hr' := _root_.Glue.gluingCharts_right (H := E) (I := 𝓘(ℝ,E)) e' j' he' hj'
      (fun a => isEmptyElim a) (fun a => isEmptyElim a)
    letI := _root_.Glue.gluingCharts (H := E) e j he hj
    letI := _root_.Glue.gluingCharts (H := E) e' j' he' hj'
    refine _root_.Glue.smooth_of_piecewise' 𝓘(ℝ,E) e j hl hr _ ?_ ?_
    · rw [hΦl]; exact hl'.contMDiff.comp ho
    · rw [hΦr]; exact hr'.contMDiff.comp hc

end DiagramSmooth

/-- An isomorphism of gluing diagrams by diffeomorphisms of the pieces induces a diffeomorphism of
the glued spaces. -/
theorem diagramHomeomorph_smooth
    {A A' : Type u} [TopologicalSpace A] [TopologicalSpace A']
    {O O' C C' : Type v} [TopologicalSpace O] [TopologicalSpace O']
    [TopologicalSpace C] [TopologicalSpace C']
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E O] [ChartedSpace E O'] [ChartedSpace E C] [ChartedSpace E C']
    (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C')
    (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    (he' : IsOpenEmbedding e') (hj' : IsOpenEmbedding j')
    (hsrc : letI := _root_.Glue.gluingCharts (H := E) e j he hj
      IsManifold 𝓘(ℝ,E) ∞ (_root_.Glue e j))
    (htgt : letI := _root_.Glue.gluingCharts (H := E) e' j' he' hj'
      IsManifold 𝓘(ℝ,E) ∞ (_root_.Glue e' j'))
    (bA : A ≃ A') (bO : O ≃ₜ O') (bC : C ≃ₜ C')
    (hsqe : ∀ a, bO (e a) = e' (bA a)) (hsqj : ∀ a, bC (j a) = j' (bA a))
    (ho : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ bO)
    (hoi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ bO.symm)
    (hc : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ bC)
    (hci : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ bC.symm) :
    letI := _root_.Glue.gluingCharts (H := E) e j he hj
    letI := _root_.Glue.gluingCharts (H := E) e' j' he' hj'
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (_root_.Glue.diagramHomeomorph e j e' j' bA bO bC hsqe hsqj) ∧
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (_root_.Glue.diagramHomeomorph e j e' j' bA bO bC hsqe hsqj).symm := by
  have hsqe' : ∀ a, bO.symm (e' a) = e (bA.symm a) := fun a => by
    rw [Homeomorph.symm_apply_eq, hsqe, Equiv.apply_symm_apply]
  have hsqj' : ∀ a, bC.symm (j' a) = j (bA.symm a) := fun a => by
    rw [Homeomorph.symm_apply_eq, hsqj, Equiv.apply_symm_apply]
  have hsymm : (_root_.Glue.diagramHomeomorph e j e' j' bA bO bC hsqe hsqj).symm =
      _root_.Glue.diagramHomeomorph e' j' e j bA.symm bO.symm bC.symm hsqe' hsqj' := by
    ext z
    induction z using Quot.ind with
    | mk z => rcases z with x | y <;> rfl
  refine ⟨diagram_forward e j e' j' he hj he' hj' bA bO bC hsqe hsqj ho hc, ?_⟩
  rw [hsymm]
  exact diagram_forward e' j' e j he' hj' he hj bA.symm bO.symm bC.symm hsqe' hsqj' hoi hci

end Glue

end RealizationFunctor
