/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FixedCarrierTopology
import Lib.Topology.Gluing.OpenEmbedding

/-!
# The restricted native cover

For `0 < δ < 1` the fixed carrier `X₀` is still covered by the open center and the small cap
`{|t| < δ}` of the toric cap, without changing the space: the restriction of the cap inclusion to
the small cap is an open embedding, the two pieces meet exactly along the cusp end and the sheared
collar of `{r < δ}`, the sheared collar is onto the punctured small cap, the literal projection
restricts to the cap projection, and the central fibre lies in the small cap.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native

/-- The small cap `{|t| < δ}` of the toric cap. -/
def smallCap (δ : ℝ) : TopologicalSpace.Opens ToricCap.Cap :=
  ⟨{n | ‖ToricCap.capHeight n‖ < δ},
    isOpen_lt (continuous_norm.comp ToricCap.continuous_capHeight) continuous_const⟩

/-- The part `{r < δ}` of the cusp end. -/
def smallOverlap (δ : ℝ) : TopologicalSpace.Opens (Center.Native.MappingTorus × Collar) :=
  ⟨{q | (q.2 : ℝ) < δ}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩

/-- The cusp end on `{r < δ}`. -/
def smallEnd (δ : ℝ) : smallOverlap δ → OpenCenter :=
  fun q => toricCuspCap.cuspEnd q.val

/-- The sheared collar on `{r < δ}`, with values in the small cap. -/
def smallCollar (δ : ℝ) : smallOverlap δ → smallCap δ :=
  fun q => ⟨toricCuspCap.shearedCollar 0 q.val, by
    change ‖ToricCap.capHeight (toricCuspCap.shearedCollar 0 q.val)‖ < δ
    rw [native_topology_projection.2.2.2.2.2.2.2.2.2.2.2.2]
    exact q.property⟩

/-- The inclusion of the small cap into the fixed carrier. -/
def smallInclusion (δ : ℝ) : smallCap δ → closedCenter.Space 0 :=
  fun n => toricCuspCap.capInclusion 0 n.val

set_option linter.unusedVariables false in
/-- The open center and the small cap cover the fixed carrier, with the exact mixed equality,
punctured image and projection restriction. -/
theorem smallCover (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) :
    IsOpenEmbedding (smallEnd δ) ∧ IsOpenEmbedding (smallCollar δ) ∧
    IsOpenEmbedding (smallInclusion δ) ∧
    range (toricCuspCap.inclusion 0) ∪ range (smallInclusion δ)=univ ∧
    (∀ o n, toricCuspCap.inclusion 0 o=smallInclusion δ n ↔
      ∃ q, smallEnd δ q=o ∧ smallCollar δ q=n) ∧
    range (smallCollar δ)={n | ToricCap.capHeight n.val ≠ 0} ∧
    (∀ n, toricProjection 0 (smallInclusion δ n)=toricCuspCap.capProjection n.val) ∧
    ∀ n, ToricCap.capHeight n=0 → n ∈ smallCap δ := by
  obtain ⟨-, -, -, -, -, hinc, hcap, hcov, hmix, -, hproj, hrange, hnorm⟩ :=
    native_topology_projection
  have hcollar := toricCuspCap.shearedCollar_isOpenEmbedding 0
  have hout : toricCuspCap.capInclusion 0 '' ((smallCap δ : Set ToricCap.Cap))ᶜ ⊆
      range (toricCuspCap.inclusion 0) := by
    rintro _ ⟨n, hn, rfl⟩
    have hn0 : ToricCap.capHeight n ≠ 0 := by
      intro h
      apply hn
      change ‖ToricCap.capHeight n‖ < δ
      rw [h, norm_zero]
      exact hδ
    obtain ⟨q, rfl⟩ : n ∈ range (toricCuspCap.shearedCollar 0) := by rw [hrange]; exact hn0
    exact ⟨toricCuspCap.cuspEnd q, (hmix _ _).2 ⟨q, rfl, rfl⟩⟩
  obtain ⟨hres, hcov', -⟩ := Topology.restrict_openEmbedding_cover _ _ hinc hcap hcov
    (smallCap δ) hout
  refine ⟨toricCuspCap.cuspEnd_isOpenEmbedding.comp (smallOverlap δ).isOpen.isOpenEmbedding_subtypeVal,
    ?_, hres, hcov', ?_, ?_, fun n => hproj n.val, fun n hn => ?_⟩
  · refine (IsOpenEmbedding.of_comp_iff _ (smallCap δ).isOpen.isOpenEmbedding_subtypeVal).1 ?_
    exact hcollar.comp (smallOverlap δ).isOpen.isOpenEmbedding_subtypeVal
  · intro o n
    constructor
    · intro h
      obtain ⟨q, hq, hqn⟩ := (hmix o n.val).1 h
      have hqδ : (q.2 : ℝ) < δ := by
        rw [← hnorm q, hqn]
        exact n.property
      exact ⟨⟨q, hqδ⟩, hq, Subtype.ext hqn⟩
    · rintro ⟨q, rfl, rfl⟩
      exact (hmix _ _).2 ⟨q.val, rfl, rfl⟩
  · ext n
    constructor
    · rintro ⟨q, rfl⟩
      change ToricCap.capHeight (toricCuspCap.shearedCollar 0 q.val) ≠ 0
      have : toricCuspCap.shearedCollar 0 q.val ∈ range (toricCuspCap.shearedCollar 0) := ⟨q.val, rfl⟩
      rwa [hrange] at this
    · intro hn
      obtain ⟨q, hq⟩ : n.val ∈ range (toricCuspCap.shearedCollar 0) := by rw [hrange]; exact hn
      have hqδ : (q.2 : ℝ) < δ := by
        rw [← hnorm q, hq]
        exact n.property
      exact ⟨⟨q, hqδ⟩, Subtype.ext hq⟩
  · change ‖ToricCap.capHeight n‖ < δ
    rw [hn, norm_zero]
    exact hδ

end Center.Native.Complex.FixedCarrier

end
