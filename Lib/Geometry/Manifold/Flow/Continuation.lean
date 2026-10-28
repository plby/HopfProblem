/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.Analysis.ODE.SmoothFlow

/-!
# Smooth local flows and continuation inside a compact set

For a smooth vector field `V` on a Hausdorff manifold without boundary modelled on a
finite-dimensional real space, every point has a neighbourhood `U` and a time `ε > 0` with a local
flow `F : U × (-ε, ε) → M` which is jointly smooth, starts at the identity, consists of integral
curves, is the unique integral curve through each initial point, and is inverted by the backward
flow.  An integral curve on `[a, b)` which stays in a compact set extends to an integral curve on
`[a, b + ε)` for some `ε > 0` (Lee, *Introduction to Smooth Manifolds*, second edition,
Theorem 9.12 and Lemma 9.19).

Smoothness in the initial point and the time comes from the Picard fixed-point construction of
`Lib.Analysis.ODE.SmoothFlow`, read in one chart.
-/

universe u v w

@[expose] public noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace FlowConstruction

/-- A local solution of a smooth ordinary differential equation is jointly smooth on a box around
an initial point. -/
private theorem exists_box_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → E} {O : Set E} (hv : ContDiffOn ℝ ∞ v O) (hO : IsOpen O)
    {x : E} (hxO : x ∈ O) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) {H : E × ℝ → E}
    (hc : ContinuousAt H (x, 0)) (hinit : ∀ p ∈ Metric.ball x r, H (p, 0) = p)
    (hH : ∀ p ∈ Metric.ball x r, ∀ t ∈ Set.Ioo (-ε) ε,
      HasDerivAt (fun s : ℝ => H (p, s)) (v (H (p, t))) t) :
    ∃ δ > (0 : ℝ), ContDiffOn ℝ ∞ H (Metric.ball x δ ×ˢ Set.Ioo (-δ) δ) := by
  obtain ⟨w, hwM, heq⟩ := exists_smooth_extension_near_point hv.contMDiffOn hO hxO
  have hw : ContDiff ℝ ∞ w := contMDiff_iff_contDiff.mp hwM
  have hevent : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), w (H q) = v (H q) := by
    have heq' : w =ᶠ[𝓝 (H (x, 0))] v := by rwa [hinit x (Metric.mem_ball_self hr)]
    exact hc heq'
  have hdom : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), q ∈ Metric.ball x r ×ˢ Set.Ioo (-ε) ε :=
    prod_mem_nhds (Metric.ball_mem_nhds x hr) (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.eventually_nhds_iff.mp (hdom.and hevent)
  have hrect (p : E) (hp : p ∈ Metric.ball x δ₁) (t : ℝ) (ht : t ∈ Set.Ioo (-δ₁) δ₁) :
      (p, t) ∈ Metric.ball x r ×ˢ Set.Ioo (-ε) ε ∧ w (H (p, t)) = v (H (p, t)) := by
    apply hsub
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hp, by simpa only [dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr ht⟩
  let W : C(E, E) := ⟨w, hw.continuous⟩
  obtain ⟨U, u, g, hU, hxU, -, -, hg, -, hpaths⟩ := SmoothODE.exists_smooth_picard_endpoints W hw x
  let N : Set (E × ℝ) := U ∩ Metric.ball x δ₁ ×ˢ Set.Ioo (-(δ₁ / 2)) (δ₁ / 2)
  have hN : IsOpen N := hU.inter (Metric.isOpen_ball.prod isOpen_Ioo)
  have hxN : (x, (0 : ℝ)) ∈ N :=
    ⟨hxU, Metric.mem_ball_self hδ₁, neg_lt_zero.mpr (half_pos hδ₁), half_pos hδ₁⟩
  have hHg : ∀ q ∈ N, H q = g q := by
    intro q hq
    obtain ⟨hzero, hend, -, hcurve⟩ := hpaths q hq.1
    have h := SmoothODE.picard_endpoint_eq_local_solution W hw (ε := δ₁)
      (abs_lt.mpr hq.2.2) hzero hend hcurve (α := fun s => H (q.1, s))
      (hinit q.1 (hrect q.1 hq.2.1 0 ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩).1.1) (fun t ht => by
        have hh := hrect q.1 hq.2.1 t ht
        have hd := hH q.1 hh.1.1 t hh.1.2
        change HasDerivAt (fun s => H (q.1, s)) (w (H (q.1, t))) t
        rw [hh.2]
        exact hd)
    exact h.symm
  have hHN : ContDiffOn ℝ ∞ H N :=
    (hg.mono inter_subset_left).congr fun q hq => hHg q hq
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hN _ hxN
  refine ⟨δ, hδ, hHN.mono ?_⟩
  intro q hq
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨hq.1, by simpa only [dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr hq.2⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold (𝓘(ℝ,E)) ∞ M] [T2Space M]

omit [T2Space M] in
/-- The chart coordinate field of a smooth vector field is smooth on the chart target. -/
private theorem contDiffOn_coordinateField {V : (x : M) → TangentSpace (𝓘(ℝ,E)) x}
    (hV : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓘(ℝ,E)) M))) (p : M) :
    ContDiffOn ℝ ∞ (coordinateField V p) (chartAt E p).target := by
  let e := modelChartPartialDiffeomorph (I := 𝓘(ℝ, E)) p
  have htarget : e.target = (chartAt E p).target := by
    simp [e, modelChartPartialDiffeomorph]
  have hsymm : ∀ y, e.symm y = (chartAt E p).symm y := fun y => rfl
  have hcoe : ∀ x, e x = chartAt E p x := fun x => rfl
  have h := MorseCancellation.contDiffOn_coordinateField hV e
  rw [htarget] at h
  refine h.congr fun y hy => ?_
  have hx : (chartAt E p).symm y ∈ e.source := by
    simpa [e, modelChartPartialDiffeomorph] using (chartAt E p).map_target hy
  have hy' : e ((chartAt E p).symm y) = y := by
    rw [hcoe]; exact (chartAt E p).right_inv hy
  rw [coordinateField_eq_mfderiv V p hy]
  conv_rhs => rw [← hy']
  rw [MorseCancellation.coordinateField_chart e hx]
  rfl

/-- A smooth vector field has a jointly smooth local flow near every point; it consists of the
unique integral curves through the initial points and is inverted by the backward flow. -/
theorem exists_smooth_local_flow (V : (x : M) → TangentSpace (𝓘(ℝ,E)) x)
    (hV : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓘(ℝ,E)) M))) (p : M) :
  ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ e : ℝ, 0 < e ∧ ∃ F : M × ℝ → M,
    ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,E)) ∞ F (U ×ˢ Set.Ioo (-e) e) ∧
    (∀ x ∈ U, F (x,0) = x ∧ IsMIntegralCurveOn (fun t => F (x,t)) V (Set.Ioo (-e) e)) ∧
    (∀ x ∈ U, ∀ g : ℝ → M, g 0 = x → IsMIntegralCurveOn g V (Set.Ioo (-e) e) →
      Set.EqOn g (fun t => F (x,t)) (Set.Ioo (-e) e)) ∧
    (∀ x ∈ U, ∀ t ∈ Set.Ioo (-e) e, F (x,t) ∈ U → F (F (x,t),-t) = x) := by
  let c := chartAt E p
  have hcf := contDiffOn_coordinateField hV p
  have hp : c p ∈ c.target := c.map_source (mem_chart_source E p)
  obtain ⟨r, hr, ε, hε, α, hαc, hα⟩ :=
    exists_localFlow_in_open ((hcf.contDiffAt (c.open_target.mem_nhds hp)).of_le (by simp))
      c.open_target hp
  have hαcont : ContinuousAt α (c p, 0) :=
    hαc.continuousAt (prod_mem_nhds (Metric.ball_mem_nhds _ hr)
      (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε))
  obtain ⟨δ₀, hδ₀, hsm⟩ := exists_box_contDiffOn hcf c.open_target hp hr hε hαcont
    (fun x hx => (hα x hx).1) (fun x hx t ht => ((hα x hx).2 t ht).2)
  set δ := min δ₀ (min r ε) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hr hε)
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
  let U : Set M := c.source ∩ c ⁻¹' Metric.ball (c p) δ
  have hU : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hpU : p ∈ U := ⟨mem_chart_source E p, Metric.mem_ball_self hδ⟩
  let F : M × ℝ → M := fun q => c.symm (α (c q.1, q.2))
  have hball : ∀ x ∈ U, c x ∈ Metric.ball (c p) r := fun x hx =>
    Metric.ball_subset_ball hδr hx.2
  have htime : ∀ t ∈ Set.Ioo (-δ) δ, t ∈ Set.Ioo (-ε) ε := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hδε) ht.1, lt_of_lt_of_le ht.2 hδε⟩
  have hcurve : ∀ x ∈ U, F (x, 0) = x ∧ IsMIntegralCurveOn (fun t => F (x, t)) V (Set.Ioo (-δ) δ) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · change c.symm (α (c x, 0)) = x
      rw [(hα (c x) (hball x hx)).1, c.left_inv hx.1]
    · intro t ht
      have h := (hα (c x) (hball x hx)).2 t (htime t ht)
      exact (hasMFDerivAt_lift_coordinateCurve h.2 h.1).hasMFDerivWithinAt
  have hV1 : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent 1
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓘(ℝ,E)) M)) := hV.of_le (by simp)
  have huniq : ∀ x ∈ U, ∀ g : ℝ → M, g 0 = x → IsMIntegralCurveOn g V (Set.Ioo (-δ) δ) →
      Set.EqOn g (fun t => F (x, t)) (Set.Ioo (-δ) δ) := by
    intro x hx g hg0 hg
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      ⟨neg_lt_zero.mpr hδ, hδ⟩ hV1 hg (hcurve x hx).2 (by rw [hg0, (hcurve x hx).1])
  refine ⟨U, hU, hpU, δ, hδ, F, ?_, hcurve, huniq, ?_⟩
  · -- joint smoothness
    have hmaps : Set.MapsTo (fun q : M × ℝ => (c q.1, q.2)) (U ×ˢ Set.Ioo (-δ) δ)
        (Metric.ball (c p) δ₀ ×ˢ Set.Ioo (-δ₀) δ₀) := fun q hq =>
      ⟨Metric.ball_subset_ball hδδ₀ hq.1.2,
        lt_of_le_of_lt (neg_le_neg hδδ₀) hq.2.1, lt_of_lt_of_le hq.2.2 hδδ₀⟩
    have h1 : ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ, E × ℝ) ∞
        (fun q : M × ℝ => (c q.1, q.2)) (U ×ˢ Set.Ioo (-δ) δ) := by
      refine ContMDiffOn.prodMk_space ?_ contMDiffOn_snd
      exact (contMDiffOn_chart (I := 𝓘(ℝ,E))).comp contMDiffOn_fst (fun q hq => hq.1.1)
    have h2 : ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,E)) ∞
        (fun q : M × ℝ => α (c q.1, q.2)) (U ×ˢ Set.Ioo (-δ) δ) :=
      hsm.contMDiffOn.comp h1 hmaps
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ,E))).comp h2 fun q hq =>
      ((hα (c q.1) (hball q.1 hq.1)).2 q.2 (htime q.2 hq.2)).1
  · -- the backward flow inverts the flow
    intro x hx t ht hFt
    set y := F (x, t)
    have hshift : IsMIntegralCurveOn (fun s => F (x, s + t)) V
        (Set.Ioo (max (-δ) (-δ - t)) (min δ (δ - t))) := by
      have h := (hcurve x hx).2.comp_add t
      refine h.mono fun s hs => ?_
      show s + t ∈ Set.Ioo (-δ) δ
      simp only [Set.mem_Ioo] at hs ⊢
      constructor
      · have := hs.1; rw [max_lt_iff] at this; linarith [this.2]
      · have := hs.2; rw [lt_min_iff] at this; linarith [this.2]
    have hy : IsMIntegralCurveOn (fun s => F (y, s)) V
        (Set.Ioo (max (-δ) (-δ - t)) (min δ (δ - t))) :=
      (hcurve y hFt).2.mono (Set.Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _))
    have h0 : (0 : ℝ) ∈ Set.Ioo (max (-δ) (-δ - t)) (min δ (δ - t)) := by
      refine ⟨max_lt (neg_lt_zero.mpr hδ) ?_, lt_min hδ ?_⟩ <;> linarith [ht.1, ht.2]
    have hmt : -t ∈ Set.Ioo (max (-δ) (-δ - t)) (min δ (δ - t)) := by
      refine ⟨max_lt ?_ ?_, lt_min ?_ ?_⟩ <;> linarith [ht.1, ht.2, hδ]
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hV1 hy hshift
      (by simp only [zero_add]; exact (hcurve y hFt).1)
    have := heq hmt
    simp only [neg_add_cancel] at this
    rw [this, (hcurve x hx).1]

/-- An integral curve on `[a, b)` staying in a compact set extends to an integral curve on
`[a, b + ε)` for some `ε > 0`. -/
theorem compact_trajectory_continuation (V : (x : M) → TangentSpace (𝓘(ℝ,E)) x)
    (hV : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓘(ℝ,E)) M)))
    (a b : ℝ) (hab : a < b) (g : ℝ → M)
    (hg : IsMIntegralCurveOn g V (Set.Ico a b))
    (K : Set M) (hK : IsCompact K) (hgK : Set.MapsTo g (Set.Ico a b) K) :
  ∃ e : ℝ, 0 < e ∧ ∃ g' : ℝ → M,
    IsMIntegralCurveOn g' V (Set.Ico a (b+e)) ∧ Set.EqOn g' g (Set.Ico a b) := by
  classical
  have hV1 : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent 1
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓘(ℝ,E)) M)) := hV.of_le (by simp)
  choose U hU hpU ε hε F _hFs hF _huniq _hinv using fun p : M => exists_smooth_local_flow V hV p
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU (fun x _ => Set.mem_iUnion.mpr ⟨x, hpU x⟩)
  have hN : (⋂ p ∈ s, Set.Ioo (-(ε p)) (ε p)) ∈ 𝓝 (0 : ℝ) :=
    (Filter.biInter_finset_mem s).mpr fun p _ => Ioo_mem_nhds (neg_lt_zero.mpr (hε p)) (hε p)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hN
  have hsmall : ∀ p ∈ s, ∀ t ∈ Set.Ioo (-δ) δ, t ∈ Set.Ioo (-(ε p)) (ε p) := by
    intro p hp t ht
    apply Set.mem_iInter₂.mp (hδsub ?_) p hp
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr ht
  set t₁ := max (a + (b - a) / 2) (b - δ / 2) with ht₁def
  have ht₁a : a < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht₁b : t₁ < b := max_lt (by linarith) (by linarith)
  have ht₁δ : b - t₁ ≤ δ / 2 := by linarith [le_max_right (a + (b - a) / 2) (b - δ / 2)]
  set y := g t₁
  obtain ⟨p, hps, hyp⟩ := Set.mem_iUnion₂.mp (hs (hgK ⟨ht₁a.le, ht₁b⟩))
  let γ : ℝ → M := fun t => F p (y, t - t₁)
  have hγ : IsMIntegralCurveOn γ V (Set.Ioo (t₁ - δ) (t₁ + δ)) := by
    have h := (hF p y hyp).2.comp_add (-t₁)
    refine (h.mono fun t ht => ?_)
    show t + -t₁ ∈ Set.Ioo (-(ε p)) (ε p)
    apply hsmall p hps
    constructor <;> linarith [ht.1, ht.2]
  have hγ0 : γ t₁ = y := by simp only [γ, sub_self]; exact (hF p y hyp).1
  set lo := max a (t₁ - δ)
  have hlo : lo < t₁ := max_lt ht₁a (by linarith)
  have hgγ : Set.EqOn g γ (Set.Ioo lo b) := by
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ⟨hlo, ht₁b⟩ hV1
      (hg.mono fun t ht => ⟨(le_max_left _ _).trans ht.1.le, ht.2⟩)
      (hγ.mono fun t ht => ⟨lt_of_le_of_lt (le_max_right _ _) ht.1, by linarith [ht.2]⟩)
      hγ0.symm
  let g' : ℝ → M := fun t => if t < t₁ then g t else γ t
  have hg'γ : Set.EqOn g' γ (Set.Ioo lo (b + δ / 2)) := by
    intro t ht
    by_cases h : t < t₁
    · simp only [g', if_pos h]; exact hgγ ⟨ht.1, h.trans ht₁b⟩
    · simp only [g', if_neg h]
  refine ⟨δ / 2, half_pos hδ, g', ?_, ?_⟩
  · intro t ht
    by_cases h : t < t₁
    · have hval : g' t = g t := if_pos h
      have hd := (hg t ⟨ht.1, h.trans ht₁b⟩).mono
        (show Set.Ico a t₁ ⊆ Set.Ico a b from fun s hs => ⟨hs.1, hs.2.trans ht₁b⟩)
      have hd' : HasMFDerivWithinAt (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) g' (Set.Ico a t₁) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (g t))) :=
        hd.congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin
          fun s hs => if_pos hs.2) hval
      rw [hval]
      refine hd'.mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio t₁, isOpen_Iio, h, fun s hs => ⟨hs.2.1, hs.1⟩⟩
    · have htlo : t ∈ Set.Ioo lo (b + δ / 2) := ⟨lt_of_lt_of_le hlo (not_lt.mp h), ht.2⟩
      have htγ : t ∈ Set.Ioo (t₁ - δ) (t₁ + δ) := ⟨by linarith [not_lt.mp h], by linarith [ht.2]⟩
      have hd := (hγ t htγ).hasMFDerivAt (Ioo_mem_nhds htγ.1 htγ.2)
      have hval : g' t = γ t := hg'γ htlo
      rw [hval]
      exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioo_mem_nhds htlo.1 htlo.2) fun s hs => hg'γ hs)).hasMFDerivWithinAt
  · intro t ht
    by_cases h : t < t₁
    · exact if_pos h
    · exact (hg'γ ⟨lt_of_lt_of_le hlo (not_lt.mp h), by linarith [ht.2]⟩).trans
        (hgγ ⟨lt_of_lt_of_le hlo (not_lt.mp h), ht.2⟩).symm

end FlowConstruction
