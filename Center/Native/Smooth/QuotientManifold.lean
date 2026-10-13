/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.Quotient

/-!
# The quotient manifold of a smooth quotient covering, over any field

`Lib/Topology/Covering/Quotient.lean` gives the quotient `Q = M/G` of a manifold by a quotient
covering the charted structure `CoveringQuotient.chartedSpace` (field-free) and proves that it is
a manifold when the deck transformations are smooth — over `ℂ`.  The native center needs the
same statements over `ℝ` (the deck group of `ℍ × ℝ⁴` is real-affine, the toric cap's transitions
are used as real-smooth maps).  This module restates them over an arbitrary nontrivially normed
field; the proofs are those of `Lib` verbatim.  **`Lib` candidate**: generalise the field there
and delete this module.
-/

open Set Function Filter Manifold Topology

open scoped ContDiff

noncomputable section

namespace Center.Native.QuotientManifold

/-- A quotient map is smooth when every deck transformation is smooth. -/
theorem contMDiffOn_lift {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E M Q G : Type*}
    [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G]
    [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G) (n : ℕ∞ω)
    (hG :
      ∀ g : G,
        ContMDiff (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n (fun x : M => g • x))
    (a : M) :
    ContMDiffOn (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n (CoveringQuotient.localInverse hq a ∘ q)
      (q ⁻¹' (CoveringQuotient.localInverse hq a).source) := by
  intro x hx
  have hcont : ContinuousAt (CoveringQuotient.localInverse hq a ∘ q) x :=
    ((CoveringQuotient.localInverse hq a).continuousAt hx).comp hq.continuous.continuousAt
  obtain ⟨g, hg⟩ :=
    hq.apply_eq_iff_mem_orbit.mp (CoveringQuotient.project_localInverse hq a hx)
  have hsource : ∀ᶠ y in 𝓝 x, q y ∈ (CoveringQuotient.localInverse hq a).source :=
    hq.continuous.continuousAt ((CoveringQuotient.localInverse hq a).open_source.mem_nhds hx)
  have heq : (CoveringQuotient.localInverse hq a ∘ q) =ᶠ[𝓝 x] (fun y => g • y) := by
    apply
      eventuallyEq_of_localHomeomorph_comp_eq hq.isCoveringMap.isLocalHomeomorph hcont
        (hG g).continuous.continuousAt hg.symm
    exact hsource.mono fun y hy =>
      (CoveringQuotient.project_localInverse hq a hy).trans (hq.map_smul g).symm
  exact ((hG g).contMDiffAt.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- Quotient chart transitions are smooth when deck transformations are smooth. -/
theorem contDiffOn_transition {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E M Q G : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G]
    [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G) (n : ℕ∞ω)
    [IsManifold (modelWithCornersSelf 𝕜 E) n M]
    (hG :
      ∀ g : G,
        ContMDiff (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n (fun x : M => g • x))
    (x y : Q) :
    ContDiffOn 𝕜 n ((CoveringQuotient.chart (E := E) hq x).symm.trans (CoveringQuotient.chart (E := E) hq y))
      ((CoveringQuotient.chart (E := E) hq x).symm.trans (CoveringQuotient.chart (E := E) hq y)).source := by
  intro z hz
  have hza : z ∈ (chartAt E (CoveringQuotient.representative hq x)).target := hz.1.1
  have hy : q ((chartAt E (CoveringQuotient.representative hq x)).symm z) ∈ (CoveringQuotient.chart (E := E) hq y).source := by
    simpa only [OpenPartialHomeomorph.symm_symm, CoveringQuotient.chart_symm, Function.comp_apply,
      Set.mem_preimage] using hz.2
  have ha := (chartAt E (CoveringQuotient.representative hq x)).map_target hza
  have hb :
    CoveringQuotient.localInverse hq (CoveringQuotient.representative hq y) (q ((chartAt E (CoveringQuotient.representative hq x)).symm z)) ∈
      (chartAt E (CoveringQuotient.representative hq y)).source :=
    hy.2
  have hmid :=
    (contMDiffOn_lift hq n hG (CoveringQuotient.representative hq y)).contMDiffAt
      (((CoveringQuotient.localInverse hq (CoveringQuotient.representative hq y)).open_source.preimage hq.continuous).mem_nhds hy.1)
  have hc := ((contMDiffAt_iff_of_mem_source ha hb).mp hmid).2
  have hc' :
    ContDiffAt 𝕜 n
      (chartAt E (CoveringQuotient.representative hq y) ∘
        (CoveringQuotient.localInverse hq (CoveringQuotient.representative hq y) ∘ q) ∘ (chartAt E (CoveringQuotient.representative hq x)).symm)
      z := by
    simpa [extChartAt, OpenPartialHomeomorph.extend, contDiffWithinAt_univ,
      (chartAt E (CoveringQuotient.representative hq x)).right_inv hza] using hc
  rw [CoveringQuotient.transition_eq]
  exact hc'.contDiffWithinAt

/-- The quotient of a manifold by a smooth quotient covering is a manifold. -/
theorem isManifold {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E M Q G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G] [MulAction G M]
    {q : M → Q} (hq : IsQuotientCoveringMap q G) (n : ℕ∞ω)
    [IsManifold (modelWithCornersSelf 𝕜 E) n M]
    (hG :
      ∀ g : G,
        ContMDiff (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n (fun x : M => g • x)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    IsManifold (modelWithCornersSelf 𝕜 E) n Q := by
  let := CoveringQuotient.chartedSpace (E := E) hq
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x, rfl⟩ ⟨y, rfl⟩
  simpa using contDiffOn_transition hq n hG x y

/-- The covering projection is smooth for the quotient chart structure. -/
theorem contMDiff_project {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E M Q G : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G]
    [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G) (n : ℕ∞ω)
    [IsManifold (modelWithCornersSelf 𝕜 E) n M]
    (hG :
      ∀ g : G,
        ContMDiff (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n (fun x : M => g • x)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    ContMDiff (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n q := by
  let := CoveringQuotient.chartedSpace (E := E) hq
  let := isManifold hq n hG
  intro x
  have hy : q x ∈ (CoveringQuotient.chart (E := E) hq (q x)).source := mem_chart_source E (q x)
  have hmid :=
    (contMDiffOn_lift hq n hG (CoveringQuotient.representative hq (q x))).contMDiffAt
      (((CoveringQuotient.localInverse hq (CoveringQuotient.representative hq (q x))).open_source.preimage hq.continuous).mem_nhds
        hy.1)
  have hc :
    ContMDiffAt (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n
      (chartAt E (CoveringQuotient.representative hq (q x))) (CoveringQuotient.localInverse hq (CoveringQuotient.representative hq (q x)) (q x)) := by
    simpa [extChartAt, OpenPartialHomeomorph.extend] using
      (contMDiffAt_extChartAt' (I := modelWithCornersSelf 𝕜 E) (n := n) hy.2)
  apply
    (contMDiffAt_iff_target_of_mem_source (I := modelWithCornersSelf 𝕜 E) (I' :=
        modelWithCornersSelf 𝕜 E) (mem_chart_source E (q x))).mpr
  refine ⟨hq.continuous.continuousAt, ?_⟩
  have hchart : chartAt E (q x) = CoveringQuotient.chart (E := E) hq (q x) := rfl
  simpa [extChartAt, OpenPartialHomeomorph.extend, hchart, CoveringQuotient.chart, Function.comp_def] using
    hc.comp x hmid

/-- A map out of the quotient is smooth when its lift is. -/
theorem contMDiff_of_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E M Q G : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G]
    [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G) {F H N : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H] [TopologicalSpace N]
    [ChartedSpace H N] (I : ModelWithCorners 𝕜 F H) (n : ℕ∞ω)
    [IsManifold (modelWithCornersSelf 𝕜 E) n M] {f : Q → N}
    (hf : ContMDiff (modelWithCornersSelf 𝕜 E) I n (f ∘ q)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    ContMDiff (modelWithCornersSelf 𝕜 E) I n f := by
  let := CoveringQuotient.chartedSpace (E := E) hq
  intro x
  rw [contMDiffAt_iff_source]
  have hx : x ∈ (CoveringQuotient.chart (E := E) hq x).source := mem_chart_source E x
  have hsrc :=
    (contMDiffAt_iff_source_of_mem_source (I := modelWithCornersSelf 𝕜 E) (I' := I) hx.2).mp
      (hf.contMDiffAt (x := CoveringQuotient.localInverse hq (CoveringQuotient.representative hq x) x))
  have hchart : chartAt E x = CoveringQuotient.chart (E := E) hq x := rfl
  simpa [extChartAt, OpenPartialHomeomorph.extend, hchart, CoveringQuotient.chart, Function.comp_def] using hsrc

/-- A map out of the quotient is smooth on a set when its lift is. -/
theorem contMDiffOn_of_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E M Q G : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G]
    [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G) {F H N : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H] [TopologicalSpace N]
    [ChartedSpace H N] (I : ModelWithCorners 𝕜 F H) (n : ℕ∞ω)
    [IsManifold (modelWithCornersSelf 𝕜 E) n M] {f : Q → N} {U : Set Q} (hU : IsOpen U)
    (hf : ContMDiffOn (modelWithCornersSelf 𝕜 E) I n (f ∘ q) (q ⁻¹' U)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    ContMDiffOn (modelWithCornersSelf 𝕜 E) I n f U := by
  let := CoveringQuotient.chartedSpace (E := E) hq
  intro x hxU
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source]
  have hx : x ∈ (CoveringQuotient.chart (E := E) hq x).source := mem_chart_source E x
  have hpre : CoveringQuotient.localInverse hq (CoveringQuotient.representative hq x) x ∈ q ⁻¹' U := by
    change q (CoveringQuotient.localInverse hq (CoveringQuotient.representative hq x) x) ∈ U
    rw [CoveringQuotient.project_localInverse hq _ hx.1]
    exact hxU
  have hf' := hf.contMDiffAt ((hU.preimage hq.continuous).mem_nhds hpre)
  have hsrc :=
    (contMDiffAt_iff_source_of_mem_source (I := modelWithCornersSelf 𝕜 E) (I' := I) hx.2).mp hf'
  have hchart : chartAt E x = CoveringQuotient.chart (E := E) hq x := rfl
  simpa [extChartAt, OpenPartialHomeomorph.extend, hchart, CoveringQuotient.chart, Function.comp_def] using hsrc


/-- A map out of the quotient is smooth on an open set when its lift is smooth on a set of lifts
covering it, provided the deck transformations are smooth: the lift is smooth near every point
of the preimage after a deck transformation. -/
theorem contMDiffOn_of_comp_of_image {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E M Q G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace Q] [Group G] [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G)
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] (I : ModelWithCorners 𝕜 F H) (n : ℕ∞ω)
    [IsManifold (modelWithCornersSelf 𝕜 E) n M]
    (hG : ∀ g : G,
      ContMDiff (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n (fun x : M => g • x))
    {f : Q → N} {U : Set Q} (hU : IsOpen U) {S : Set M} (hS : IsOpen S) (hSU : q '' S = U)
    (hf : ContMDiffOn (modelWithCornersSelf 𝕜 E) I n (f ∘ q) S) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    ContMDiffOn (modelWithCornersSelf 𝕜 E) I n f U := by
  refine contMDiffOn_of_comp hq I n hU ?_
  intro x hx
  obtain ⟨x', hx', hxx'⟩ : q x ∈ q '' S := hSU ▸ hx
  obtain ⟨g, rfl⟩ := hq.apply_eq_iff_mem_orbit.mp hxx'.symm
  have h1 : ContMDiffAt (modelWithCornersSelf 𝕜 E) I n (f ∘ q) x' :=
    hf.contMDiffAt (hS.mem_nhds hx')
  have h2 : ContMDiffAt (modelWithCornersSelf 𝕜 E) I n ((f ∘ q) ∘ fun y => g⁻¹ • y) (g • x') := by
    have h1' : ContMDiffAt (modelWithCornersSelf 𝕜 E) I n (f ∘ q) (g⁻¹ • g • x') := by
      simpa using h1
    exact h1'.comp (g • x') (hG g⁻¹).contMDiffAt
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  exact Filter.Eventually.of_forall fun y => by
    simp [Function.comp, hq.map_smul]

end Center.Native.QuotientManifold

end
