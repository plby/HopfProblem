/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Manifold.Gluing.OpenEmbedding
import Center.Native.Algebra.NoetherComplement.Reconstruction
import Center.Native.Smooth.ClosedCenter

/-!
# The reconstruction is a diffeomorphism

The split open piece carries the charts of the open center transported along the split orbit
homeomorphism (`splitOpenCharts`), and the reconstructed zero member the gluing charts of its two
pieces (`reconstructedZeroCharts`). The reconstruction homeomorphism maps each chart of the
reconstructed center onto the corresponding chart of the closed center: on the open piece the
transported chart becomes the original chart, on the cap the charts agree. Hence it is smooth
with smooth inverse (`reconstructed_zero_smooth`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

open scoped Classical in
private theorem chartAt_glue_inl {A X Y E : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty A] [Nonempty X] [Nonempty Y] {e : A → X} {f : A → Y}
    (he : Topology.IsOpenEmbedding e) (hf : Topology.IsOpenEmbedding f) [TopologicalSpace E]
    [ChartedSpace E X] [ChartedSpace E Y] (x : X) :
    letI := Glue.chartedSpace (E := E) he hf
    chartAt E (Glue.inl e f x) = Glue.chartL (E := E) he hf x := by
  letI := Glue.chartedSpace (E := E) he hf
  change (if h : ∃ x', Glue.inl e f x' = Glue.inl e f x then Glue.chartL (E := E) he hf h.choose
    else Glue.chartR (E := E) he hf ((Glue.exists_rep (Glue.inl e f x)).resolve_left h).choose) = _
  have h : ∃ x', Glue.inl e f x' = Glue.inl e f x := ⟨x, rfl⟩
  rw [dif_pos h]
  congr 1
  exact Glue.inl_injective he.injective hf.injective h.choose_spec

open scoped Classical in
private theorem chartAt_glue_inr {A X Y E : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty A] [Nonempty X] [Nonempty Y] {e : A → X} {f : A → Y}
    (he : Topology.IsOpenEmbedding e) (hf : Topology.IsOpenEmbedding f) [TopologicalSpace E]
    [ChartedSpace E X] [ChartedSpace E Y] {y : Y} (hy : y ∉ Set.range f) :
    letI := Glue.chartedSpace (E := E) he hf
    chartAt E (Glue.inr e f y) = Glue.chartR (E := E) he hf y := by
  letI := Glue.chartedSpace (E := E) he hf
  have h : ¬ ∃ x', Glue.inl e f x' = Glue.inr e f y := by
    rintro ⟨x', hx'⟩
    exact hy ((Glue.inr_mem_range_inl_iff he hf y).mp ⟨x', hx'⟩)
  change (if h : ∃ x', Glue.inl e f x' = Glue.inr e f y then Glue.chartL (E := E) he hf h.choose
    else Glue.chartR (E := E) he hf ((Glue.exists_rep (Glue.inr e f y)).resolve_left h).choose) = _
  rw [dif_neg h]
  congr 1
  exact Glue.inr_injective he.injective hf.injective
    ((Glue.exists_rep (Glue.inr e f y)).resolve_left h).choose_spec.2

/-- A diagram homeomorphism which is a homeomorphism `Ψ` on the open pieces (with the charts of
the source transported along `Ψ`) and the identity on the caps maps charts to charts. -/
private theorem diagram_chart_compat {A A' X X' Y H : Type*} [TopologicalSpace A]
    [TopologicalSpace A'] [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    [TopologicalSpace H] [ChartedSpace H X'] [ChartedSpace H Y] [Nonempty A] [Nonempty A']
    [Nonempty X] [Nonempty X'] [Nonempty Y]
    {e : A → X} {f : A → Y} {e' : A' → X'} {f' : A' → Y}
    (he : Topology.IsOpenEmbedding e) (hf : Topology.IsOpenEmbedding f)
    (he' : Topology.IsOpenEmbedding e') (hf' : Topology.IsOpenEmbedding f')
    (bA : A ≃ A') (Ψ : X ≃ₜ X') (h1 : ∀ a, Ψ (e a) = e' (bA a)) (h2 : ∀ a, f a = f' (bA a)) :
    letI : ChartedSpace H X := Ψ.symm.chartedSpace
    letI := Glue.chartedSpace (E := H) he hf
    letI := Glue.chartedSpace (E := H) he' hf'
    (∀ z, (chartAt H (Glue.diagramHomeomorph e f e' f' bA Ψ (Homeomorph.refl Y) h1 h2 z) :
        Glue e' f' → H) ∘ Glue.diagramHomeomorph e f e' f' bA Ψ (Homeomorph.refl Y) h1 h2 =ᶠ[nhds z]
        chartAt H z) ∧
    (∀ z, (chartAt H ((Glue.diagramHomeomorph e f e' f' bA Ψ (Homeomorph.refl Y) h1 h2).symm z) :
        Glue e f → H) ∘ (Glue.diagramHomeomorph e f e' f' bA Ψ (Homeomorph.refl Y) h1 h2).symm
        =ᶠ[nhds z] chartAt H z) := by
  letI : ChartedSpace H X := Ψ.symm.chartedSpace
  letI := Glue.chartedSpace (E := H) he hf
  letI := Glue.chartedSpace (E := H) he' hf'
  have hrange : ∀ y, y ∈ Set.range f ↔ y ∈ Set.range f' := by
    intro y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨bA a, (h2 a).symm⟩
    · rintro ⟨a', rfl⟩
      exact ⟨bA.symm a', by rw [h2, Equiv.apply_symm_apply]⟩
  constructor
  · intro z
    rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, hy, rfl⟩
    · change (chartAt H (Glue.inl e' f' (Ψ x)) : Glue e' f' → H) ∘ _ =ᶠ[nhds (Glue.inl e f x)] _
      rw [chartAt_glue_inl he' hf', chartAt_glue_inl he hf,
        ← (Glue.isOpenEmbedding_inl he hf).map_nhds_eq x, Filter.EventuallyEq, Filter.eventually_map]
      have hev := Glue.homeomorph_chartAt_eventuallyEq (H := H) Ψ.symm x
      filter_upwards [hev] with x' hx'
      simp only [Function.comp_apply, Glue.chartL_apply]
      change chartAt H (Ψ x) ((Glue.inlHomeo he' hf').symm (Glue.inl e' f' (Ψ x'))) =
        chartAt H x ((Glue.inlHomeo he hf).symm (Glue.inl e f x'))
      rw [Glue.inlHomeo_symm_inl, Glue.inlHomeo_symm_inl, hx']
      rfl
    · change (chartAt H (Glue.inr e' f' y) : Glue e' f' → H) ∘ _ =ᶠ[nhds (Glue.inr e f y)] _
      rw [chartAt_glue_inr he' hf' (fun h => hy ((hrange y).mpr h)), chartAt_glue_inr he hf hy,
        ← (Glue.isOpenEmbedding_inr he hf).map_nhds_eq y, Filter.EventuallyEq, Filter.eventually_map]
      filter_upwards with y'
      simp only [Function.comp_apply, Glue.chartR_apply]
      change chartAt H y ((Glue.inrHomeo he' hf').symm (Glue.inr e' f' y')) =
        chartAt H y ((Glue.inrHomeo he hf).symm (Glue.inr e f y'))
      rw [Glue.inrHomeo_symm_inr, Glue.inrHomeo_symm_inr]
  · intro z
    rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, hy, rfl⟩
    · change (chartAt H (Glue.inl e f (Ψ.symm x)) : Glue e f → H) ∘ _ =ᶠ[nhds (Glue.inl e' f' x)] _
      rw [chartAt_glue_inl he' hf', chartAt_glue_inl he hf,
        ← (Glue.isOpenEmbedding_inl he' hf').map_nhds_eq x, Filter.EventuallyEq, Filter.eventually_map]
      have hev := Glue.homeomorph_chartAt_eventuallyEq (H := H) Ψ.symm (Ψ.symm x)
      have hev' := (Ψ.symm.continuous.tendsto x).eventually hev
      filter_upwards [hev'] with x' hx'
      simp only [Function.comp_apply, Glue.chartL_apply]
      change chartAt H (Ψ.symm x) ((Glue.inlHomeo he hf).symm (Glue.inl e f (Ψ.symm x'))) =
        chartAt H x ((Glue.inlHomeo he' hf').symm (Glue.inl e' f' x'))
      rw [Glue.inlHomeo_symm_inl, Glue.inlHomeo_symm_inl, hx']
      simp
    · change (chartAt H (Glue.inr e f y) : Glue e f → H) ∘ _ =ᶠ[nhds (Glue.inr e' f' y)] _
      rw [chartAt_glue_inr he hf (fun h => hy ((hrange y).mp h)), chartAt_glue_inr he' hf' hy,
        ← (Glue.isOpenEmbedding_inr he' hf').map_nhds_eq y, Filter.EventuallyEq, Filter.eventually_map]
      filter_upwards with y'
      simp only [Function.comp_apply, Glue.chartR_apply]
      change chartAt H y ((Glue.inrHomeo he hf).symm (Glue.inr e f y')) =
        chartAt H y ((Glue.inrHomeo he' hf').symm (Glue.inr e' f' y'))
      rw [Glue.inrHomeo_symm_inr, Glue.inrHomeo_symm_inr]

/-- The charts of the split open piece, transported from the open center. -/
def splitOpenCharts (s : Λ) (hs : γ s = 1) : ChartedSpace ModelSpace (SplitOpen s hs) :=
    (nativeSplitOrbitHomeomorph s hs).symm.chartedSpace

theorem splitEmbeddings (s : Λ) (hs : γ s = 1) :
    Topology.IsOpenEmbedding (splitEnd s hs) ∧
    Topology.IsOpenEmbedding (splitCollar s hs ∘ (splitShear s hs 0).symm) :=
  ⟨(nativeSplitOrbitHomeomorph s hs).symm.isOpenEmbedding.comp
      (toricCuspCap.cuspEnd_isOpenEmbedding.comp (overlapComparison s hs).isOpenEmbedding),
    (ToricCap.collar_isOpenEmbedding.comp (overlapComparison s hs).isOpenEmbedding).comp
      (splitShear s hs 0).symm.isOpenEmbedding⟩

/-- The gluing charts of the reconstructed zero member. -/
def reconstructedZeroCharts (s : Λ) (hs : γ s = 1) : ChartedSpace ModelSpace (Reconstructed s hs 0) :=
    letI := splitOpenCharts s hs
    Glue.gluingCharts (splitEnd s hs) (splitCollar s hs ∘ (splitShear s hs 0).symm)
      (splitEmbeddings s hs).1 (splitEmbeddings s hs).2

/-- The reconstruction is a diffeomorphism of the zero member. -/
theorem reconstructed_zero_smooth (s : Λ) (hs : γ s = 1) :
    letI := reconstructedZeroCharts s hs
    letI : ChartedSpace ModelSpace (ToricClosed 0) := ToricCap.gluedChartedSpace (1/2) le_rfl
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (reconstructionHomeomorph s hs 0) ∧
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (reconstructionHomeomorph s hs 0).symm := by
  have : Nonempty (SplitMappingTorus s hs × Collar) :=
    ⟨(overlapComparison s hs).symm (Classical.arbitrary _)⟩
  have : Nonempty (SplitOpen s hs) :=
    ⟨(nativeSplitOrbitHomeomorph s hs).symm (Classical.arbitrary _)⟩
  have hsrc : reconstructedZeroCharts s hs =
      (letI := splitOpenCharts s hs
       Glue.chartedSpace (E := ModelSpace) (splitEmbeddings s hs).1 (splitEmbeddings s hs).2) := by
    unfold reconstructedZeroCharts Glue.gluingCharts
    rw [dif_pos (inferInstance : Nonempty (SplitMappingTorus s hs × Collar))]
  rw [hsrc]
  let _ := splitOpenCharts s hs
  let _ := Glue.chartedSpace (E := ModelSpace) (splitEmbeddings s hs).1 (splitEmbeddings s hs).2
  let _ : ChartedSpace ModelSpace (ToricClosed 0) := ToricCap.gluedChartedSpace (1/2) le_rfl
  obtain ⟨hR, hR'⟩ := diagram_chart_compat (H := ModelSpace) (splitEmbeddings s hs).1
    (splitEmbeddings s hs).2 toricCuspCap.cuspEnd_isOpenEmbedding
    (toricCuspCap.shearedCollar_isOpenEmbedding 0) (overlapComparison s hs).toEquiv
    (nativeSplitOrbitHomeomorph s hs) (open_square s hs) (cap_square s hs 0)
  constructor
  · intro z
    refine contMDiffAt_iff_target.mpr ⟨(reconstructionHomeomorph s hs 0).continuous.continuousAt, ?_⟩
    apply Glue.contMDiffAt_extChartAt_comp_of_eventuallyEq
    filter_upwards [hR z] with w hw
    simp only [reconstructionHomeomorph, extChartAt_coe, Function.comp_apply,
      modelWithCornersSelf_coe, id_eq] at hw ⊢
    exact hw
  · intro z
    refine contMDiffAt_iff_target.mpr
      ⟨(reconstructionHomeomorph s hs 0).symm.continuous.continuousAt, ?_⟩
    apply Glue.contMDiffAt_extChartAt_comp_of_eventuallyEq
    filter_upwards [hR' z] with w hw
    simp only [reconstructionHomeomorph, extChartAt_coe, Function.comp_apply,
      modelWithCornersSelf_coe, id_eq, Set.mem_setOf_eq] at hw ⊢
    exact hw

end
end Center.Native.Algebra.NoetherComplement
