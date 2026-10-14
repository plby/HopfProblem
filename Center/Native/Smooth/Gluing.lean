/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib
import Lib.Topology.Gluing.OpenEmbedding

/-!
# The smooth structure of a space glued along open embeddings

`Glue e f = X ∪_{f ∘ e⁻¹} Y` of `Lib/Topology/Gluing/OpenEmbedding.lean` carries a charted structure when
`X` and `Y` do (the charts of either side, read through the open embeddings `inl`, `inr`;
`Glue.chartedSpace`), and it is a `C^n` manifold when `X` and `Y` are and the two transition
maps `f ∘ e⁻¹ : range e → Y` and `e ∘ f⁻¹ : range f → X` are `C^n` (`Glue.isManifold`).

Generic (a `Lib` candidate); its consumer is the smooth structure of the closed center
`X_0 = X° ∪ N₀` (placeholder P4, `Center/Native/Smooth/ClosedCenter.lean`).
-/

open Set Function Manifold Topology

open scoped ContDiff

noncomputable section

namespace Center.Native.Glue

open _root_.Glue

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

end Charts

/-! ## The manifold structure -/

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [ChartedSpace E X] [ChartedSpace E Y] (n : ℕ∞ω)
  [IsManifold (modelWithCornersSelf 𝕜 E) n X] [IsManifold (modelWithCornersSelf 𝕜 E) n Y]

omit he hf in
/-- Compatibility of two charts of a manifold modelled on `E` itself, as `ContDiffOn`. -/
theorem _root_.Center.Native.contDiffOn_chart_trans {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (modelWithCornersSelf 𝕜 E) n M] (x x' : M) :
    ContDiffOn 𝕜 n ((chartAt E x).symm ≫ₕ chartAt E x')
      ((chartAt E x).symm ≫ₕ chartAt E x').source := by
  have h := (contDiffGroupoid n (modelWithCornersSelf 𝕜 E)).compatible (chart_mem_atlas E x)
    (chart_mem_atlas E x')
  simpa only [contDiffGroupoid, contDiffPregroupoid, mfld_simps] using h.1

omit he hf in
/-- The chart representation of a `C^n` map at a point, for manifolds modelled on `E` itself. -/
theorem _root_.Center.Native.contDiffAt_chart_of_contMDiffAt {M N : Type*} [TopologicalSpace M]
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

end Center.Native.Glue

end
