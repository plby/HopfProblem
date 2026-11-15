/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Manifold.Gluing.OpenEmbedding
import Unused.Lib.Topology.Gluing.OpenEmbedding

/-!
# Unused smoothness of the gluing along an open subcap

The smoothness of `Glue.shrinkHomeomorph` and of `Glue.compareShrunk`, from
`Lib.Geometry.Manifold.Gluing.OpenEmbedding`; nothing uses them.  Moved here verbatim, together
with verbatim copies of the two private lemmas of that file which their proofs use.  Also the
unused private charted structure `RealizationFunctor.Glue.emptyCharts` on an empty space, moved
verbatim from the same module.
-/

noncomputable section

universe u v w

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace Glue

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

/-- With smooth charts on both gluings, the identification of the gluing along an open subcap
with the full gluing is a diffeomorphism. -/
theorem shrink_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {C O : Type*} [TopologicalSpace C] [TopologicalSpace O] [ChartedSpace H C] [ChartedSpace H O]
    (B C' : Set C) (hB : IsOpen B) (hC' : IsOpen C') (hcover : C' ∪ B = Set.univ)
    [ChartedSpace H B] [ChartedSpace H C']
    (hincB : IsLocalDiffeomorph I I ∞ (Subtype.val : B → C))
    (hincC : IsLocalDiffeomorph I I ∞ (Subtype.val : C' → C))
    (f : B → O) (hf : IsOpenEmbedding f) (hfs : IsLocalDiffeomorph I I ∞ f)
    (Ssmall : SmoothCharts I (fun z : {y : B // (y : C) ∈ C'} => f z.1)
      (fun z : {y : B // (y : C) ∈ C'} => (⟨z.1.1, z.2⟩ : C')))
    (Sbig : SmoothCharts I f (Subtype.val : B → C)) :
    letI := Ssmall.charts
    letI := Sbig.charts
    ContMDiff I I ∞ (shrinkHomeomorph B C' hB hC' hcover f hf) ∧
      ContMDiff I I ∞ (shrinkHomeomorph B C' hB hC' hcover f hf).symm := by
  letI := Ssmall.charts
  letI := Sbig.charts
  constructor
  · exact smooth_of_piecewise' I _ _ Ssmall.left Ssmall.right _ Sbig.left.contMDiff
      (Sbig.right.contMDiff.comp hincC.contMDiff)
  · refine smooth_of_piecewise' I _ _ Sbig.left Sbig.right _ Ssmall.left.contMDiff ?_
    change ContMDiff I I ∞ (shrinkCap B C' hcover f)
    intro c
    by_cases h : c ∈ C'
    · have hloc := hincC ⟨c, h⟩
      apply ((Ssmall.right.contMDiff _).comp _ hloc.localInverse_contMDiffAt).congr_of_eventuallyEq
      filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
        with c' hc'
      have h1 : ((hloc.localInverse c' : C') : C) = c' := hloc.localInverse_right_inv hc'
      rw [Function.comp_apply, ← shrinkCap_of_mem B C' hcover f, h1]
    · have hb : c ∈ B := ((Set.mem_union _ _ _).mp (hcover ▸ Set.mem_univ c)).resolve_left h
      have hloc := hincB ⟨c, hb⟩
      apply (((Ssmall.left.contMDiff.comp hfs.contMDiff) _).comp _
        hloc.localInverse_contMDiffAt).congr_of_eventuallyEq
      filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
        with c' hc'
      have h1 : ((hloc.localInverse c' : B) : C) = c' := hloc.localInverse_right_inv hc'
      rw [Function.comp_apply, Function.comp_apply, ← shrinkCap_val B C' hcover f, h1]


/-- With smooth charts on the original gluings and a diffeomorphism `K` compatible on the
overlap of an open subcap, the comparison of the original gluings is a diffeomorphism. -/
theorem compareShrunk_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {C O : Type*} [TopologicalSpace C] [TopologicalSpace O] [ChartedSpace H C] [ChartedSpace H O]
    (B C' : Set C) (hB : IsOpen B) (hC' : IsOpen C') (hcover : C' ∪ B = Set.univ)
    [ChartedSpace H B] (hincB : IsLocalDiffeomorph I I ∞ (Subtype.val : B → C))
    (f₀ f₁ : B → O) (hf₀ : IsOpenEmbedding f₀) (hf₁ : IsOpenEmbedding f₁)
    (hfs₀ : IsLocalDiffeomorph I I ∞ f₀) (hfs₁ : IsLocalDiffeomorph I I ∞ f₁)
    (K : O ≃ₜ O) (h : ∀ y : B, (y : C) ∈ C' → f₁ y = K (f₀ y))
    (S₀ : SmoothCharts I f₀ (Subtype.val : B → C)) (S₁ : SmoothCharts I f₁ (Subtype.val : B → C))
    (hK : ContMDiff I I ∞ K) (hKi : ContMDiff I I ∞ K.symm) :
    letI := S₀.charts
    letI := S₁.charts
    ContMDiff I I ∞ (compareShrunk B C' hB hC' hcover f₀ f₁ hf₀ hf₁ K h) ∧
      ContMDiff I I ∞ (compareShrunk B C' hB hC' hcover f₀ f₁ hf₀ hf₁ K h).symm := by
  letI := S₀.charts
  letI := S₁.charts
  set Φ := compareShrunk B C' hB hC' hcover f₀ f₁ hf₀ hf₁ K h
  have hΦl : ∀ x, Φ (inl _ _ x) = inl _ _ (K x) := fun x =>
    compareShrunk_inl B C' hB hC' hcover f₀ f₁ hf₀ hf₁ K h x
  have hΦr : ∀ x : C', Φ (inr _ _ x.1) = inr _ _ x.1 := fun x =>
    compareShrunk_inr B C' hB hC' hcover f₀ f₁ hf₀ hf₁ K h x
  have hΦsl : ∀ x, Φ.symm (inl _ _ x) = inl _ _ (K.symm x) := fun x => by
    rw [Homeomorph.symm_apply_eq, hΦl, Homeomorph.apply_symm_apply]
  have hΦsr : ∀ x : C', Φ.symm (inr _ _ x.1) = inr _ _ x.1 := fun x => by
    rw [Homeomorph.symm_apply_eq, hΦr]
  -- smoothness on the cap, piece by piece
  have hcap : ∀ {Gb : Type _} [TopologicalSpace Gb] [ChartedSpace H Gb] (g : C → Gb)
      (gl : O → Gb) (gr : C → Gb), ContMDiff I I ∞ gl → ContMDiff I I ∞ gr →
      (∀ c : C', g c = gr c) → (∀ b : B, g b = gl (f₀ b)) → ContMDiff I I ∞ g := by
    intro Gb _ _ g gl gr hgl hgr hgC hgB c
    by_cases hc : c ∈ C'
    · have hopen : IsOpen C' := hC'
      apply (hgr c).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hc] with c' hc'
      exact hgC ⟨c', hc'⟩
    · have hb : c ∈ B := ((Set.mem_union _ _ _).mp (hcover ▸ Set.mem_univ c)).resolve_left hc
      have hloc := hincB ⟨c, hb⟩
      apply (((hgl.comp hfs₀.contMDiff) _).comp _ hloc.localInverse_contMDiffAt).congr_of_eventuallyEq
      filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
        with c' hc'
      have h1 : ((hloc.localInverse c' : B) : C) = c' := hloc.localInverse_right_inv hc'
      rw [Function.comp_apply, Function.comp_apply, ← hgB, h1]
  constructor
  · refine smooth_of_piecewise' I _ _ S₀.left S₀.right _ ?_ ?_
    · have : Φ ∘ inl f₀ Subtype.val = inl f₁ Subtype.val ∘ K := funext hΦl
      rw [this]
      exact S₁.left.contMDiff.comp hK
    · refine hcap _ (inl f₁ Subtype.val ∘ K) (inr f₁ Subtype.val)
        (S₁.left.contMDiff.comp hK) S₁.right.contMDiff (fun c => hΦr c) (fun b => ?_)
      change Φ (inr f₀ Subtype.val b) = _
      rw [← inl_eq_inr, hΦl]
      rfl
  · refine smooth_of_piecewise' I _ _ S₁.left S₁.right _ ?_ ?_
    · have : Φ.symm ∘ inl f₁ Subtype.val = inl f₀ Subtype.val ∘ K.symm := funext hΦsl
      rw [this]
      exact S₀.left.contMDiff.comp hKi
    · intro c
      by_cases hc : c ∈ C'
      · apply (S₀.right.contMDiff c).congr_of_eventuallyEq
        filter_upwards [hC'.mem_nhds hc] with c' hc'
        exact hΦsr ⟨c', hc'⟩
      · have hb : c ∈ B := ((Set.mem_union _ _ _).mp (hcover ▸ Set.mem_univ c)).resolve_left hc
        have hloc := hincB ⟨c, hb⟩
        apply ((((S₀.left.contMDiff.comp hKi).comp hfs₁.contMDiff) _).comp _
          hloc.localInverse_contMDiffAt).congr_of_eventuallyEq
        filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
          with c' hc'
        have h1 : ((hloc.localInverse c' : B) : C) = c' := hloc.localInverse_right_inv hc'
        simp only [Function.comp_apply]
        conv_lhs => rw [← h1]
        rw [← inl_eq_inr, hΦsl]

end Glue

namespace RealizationFunctor

namespace Glue

/-- An empty space carries a (vacuous) charted structure. -/
@[instance_reducible]
private def emptyCharts (H A : Type*) [TopologicalSpace H] [TopologicalSpace A] [IsEmpty A] :
    ChartedSpace H A where
  atlas := ∅
  chartAt a := isEmptyElim a
  mem_chart_source a := isEmptyElim a
  chart_mem_atlas a := isEmptyElim a

#print axioms emptyCharts

end Glue

end RealizationFunctor

end

#print axioms Glue.shrink_smooth
#print axioms Glue.compareShrunk_smooth
