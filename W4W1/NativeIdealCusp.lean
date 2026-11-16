/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.NativeCornerThree
noncomputable section
set_option autoImplicit false
open Complex Filter
open scoped Topology
namespace W4W1.NativeIdealCusp
open W4W1.NativeCornerThree

/-- The raw triangle width is positive. Dividing it by twice pi gives a
positive logarithmic scale, whose pi multiple is half the width and whose
right strip endpoint is exactly minus one half (P68–69; C1). -/
private theorem c1_scale_width :
  let c := width / (2 * Real.pi)
  0 < width ∧ 0 < c ∧ c * Real.pi = width / 2 ∧
    stripLeft + c * Real.pi = -1 / 2 := by
  dsimp only
  have hw : 0 < width := by
    unfold width
    linarith [Real.sqrt_nonneg 2]
  have hc : 0 < width / (2 * Real.pi) := div_pos hw (mul_pos (by norm_num) Real.pi_pos)
  have hpi : width / (2 * Real.pi) * Real.pi = width / 2 := by
    field_simp
  refine ⟨hw, hc, hpi, ?_⟩
  rw [hpi]
  unfold stripLeft
  ring

/-- Every point in the full high strip has the required strict strip bounds
and positive height. Its height is at most the norm of z+1, hence that norm
exceeds one and all four triangle inequalities hold (P84–89; C2). -/
private theorem c2_high_strip
    (hscale : stripLeft + (width / (2 * Real.pi)) * Real.pi = -1 / 2) :
  ∀ z : ℂ, stripLeft < z.re →
    z.re < stripLeft + (width / (2 * Real.pi)) * Real.pi → 1 < z.im →
    z.re < -1 / 2 ∧ 0 < z.im ∧ z.im ≤ ‖z + 1‖ ∧ 1 < ‖z + 1‖ ∧ z ∈ domain := by
  intro z hl hr hi
  have hr' : z.re < -1 / 2 := hscale ▸ hr
  have hi' : 0 < z.im := lt_trans (by norm_num) hi
  have hn : z.im ≤ ‖z + 1‖ := by simpa using Complex.im_le_norm (z + 1)
  have hc : 1 < ‖z + 1‖ := hi.trans_le hn
  exact ⟨hr', hi', hn, hc, hl, hr', hi', hc⟩

/-- The left and right entire edges are excluded by the triangle's strict
strip inequalities; no height hypothesis is needed (P89–91; C3). -/
private theorem c3_edges
    (hscale : stripLeft + (width / (2 * Real.pi)) * Real.pi = -1 / 2) :
  (∀ z : ℂ, z.re = stripLeft → z ∉ domain) ∧
  (∀ z : ℂ, z.re = stripLeft + (width / (2 * Real.pi)) * Real.pi → z ∉ domain) := by
  constructor
  · intro z hz hmem
    have hh := hmem.1
    rw [hz] at hh
    exact (lt_irrefl _) hh
  · intro z hz hmem
    have hh := hmem.2.1
    rw [hz, hscale] at hh
    exact (lt_irrefl _) hh

/-- The actual logarithmic parameter has exact components and radius exp(-1/c).
Log monotonicity gives height greater than one on the whole punctured ball;
upper arguments lie strictly between zero and pi, while the two real signs give
the two excluded edges. Slit analyticity and punctured closed-upper continuity
retain the principal branch, including the negative edge approached from above.
The positive sequence exp(-n/c) converges to zero and has parameter imaginary
part n. Thus any proposed finite punctured limit would give an eventual finite
upper bound contradicting this divergence. Any continuous local agreeing
extension would produce such a forbidden limit. Zero is never a finite chart
center here; this is local parameter geometry, not global analytic realization
(P68–107; G1–G5,C1–C4). -/
theorem parameter_geometry :
  let c := width / (2 * Real.pi)
  let R := Real.exp (-1 / c)
  let L := RiemannBoundary.logHalfStrip stripLeft c
  let qseq := fun n : ℕ => (Real.exp (-(n : ℝ) / c) : ℂ)
  0 < width ∧ 0 < c ∧ c * Real.pi = width / 2 ∧
  stripLeft + c * Real.pi = -1 / 2 ∧
  (∀ q : ℂ, q ≠ 0 → L q = (stripLeft : ℂ) - I * (c : ℂ) * Complex.log q ∧
    (L q).re = stripLeft + c * q.arg ∧ (L q).im = -c * Real.log ‖q‖) ∧
  0 < R ∧
  (∀ q : ℂ, q ∈ Metric.ball 0 R → q ≠ 0 → 1 < (L q).im) ∧
  (∀ q : ℂ, 0 < q.im → q ≠ 0 ∧ stripLeft < (L q).re ∧ (L q).re < -1 / 2) ∧
  (∀ q : ℂ, q ∈ Metric.ball 0 R → 0 < q.im → L q ∈ domain) ∧
  (∀ t : ℝ, 0 < t → (L (t : ℂ)).re = stripLeft ∧ L (t : ℂ) ∉ domain) ∧
  (∀ t : ℝ, t < 0 → (L (t : ℂ)).re = -1 / 2 ∧ L (t : ℂ) ∉ domain) ∧
  (∀ q : ℂ, q.im = 0 → q ≠ 0 → L q ∉ domain) ∧
  AnalyticOnNhd ℂ L Complex.slitPlane ∧
  AnalyticOnNhd ℂ L {q : ℂ | 0 < q.im} ∧
  ContinuousOn L {q : ℂ | 0 ≤ q.im ∧ q ≠ 0} ∧
  (∀ z : ℂ, stripLeft < z.re → z.re < stripLeft + c * Real.pi → 1 < z.im →
    z.re < -1 / 2 ∧ 0 < z.im ∧ z.im ≤ ‖z + 1‖ ∧ 1 < ‖z + 1‖ ∧ z ∈ domain) ∧
  (∀ z : ℂ, z.re = stripLeft → z ∉ domain) ∧
  (∀ z : ℂ, z.re = stripLeft + c * Real.pi → z ∉ domain) ∧
  (∀ n : ℕ, 0 < (qseq n).re ∧ qseq n ≠ 0 ∧ (L (qseq n)).im = (n : ℝ)) ∧
  Tendsto qseq atTop (𝓝 (0 : ℂ)) ∧
  Tendsto (fun n => (L (qseq n)).im) atTop atTop ∧
  (∀ b : ℂ, ¬ Tendsto L (𝓝[≠] (0 : ℂ)) (𝓝 b)) ∧
  (∀ J : ℂ → ℂ, ContinuousAt J 0 →
    (∀ᶠ q in 𝓝[≠] (0 : ℂ), J q = L q) → False) := by
  -- G1: actual components/definition, natural A,c, no construction hypotheses.
  have g1 (A c : ℝ) (q : ℂ) :
      RiemannBoundary.logHalfStrip A c q = (A : ℂ) - I * (c : ℂ) * Complex.log q ∧
      (RiemannBoundary.logHalfStrip A c q).re = A + c * q.arg ∧
      (RiemannBoundary.logHalfStrip A c q).im = -c * Real.log ‖q‖ :=
    ⟨rfl, RiemannBoundary.logHalfStrip_re A c q, RiemannBoundary.logHalfStrip_im A c q⟩
  -- G2: literal radius, log monotonicity and sign arithmetic on the entire punctured ball.
  have g2 (A c : ℝ) (hc : 0 < c) :
      0 < Real.exp (-1 / c) ∧
      ∀ q : ℂ, q ∈ Metric.ball 0 (Real.exp (-1 / c)) → q ≠ 0 →
        1 < (RiemannBoundary.logHalfStrip A c q).im := by
    refine ⟨Real.exp_pos _, ?_⟩
    intro q hq hne
    have hn : 0 < ‖q‖ := norm_pos_iff.mpr hne
    have hlt : ‖q‖ < Real.exp (-1 / c) := by simpa using hq
    have hl := Real.log_lt_log hn hlt
    rw [Real.log_exp] at hl
    have hm := mul_lt_mul_of_pos_left hl hc
    have hcancel : c * (-1 / c) = -1 := by field_simp
    rw [hcancel] at hm
    rw [RiemannBoundary.logHalfStrip_im]
    nlinarith
  -- G3: existing upper-strip and oriented principal-argument cases.
  have g3 (A c : ℝ) (hc : 0 < c) :
      (∀ q : ℂ, 0 < q.im → q ≠ 0 ∧
        A < (RiemannBoundary.logHalfStrip A c q).re ∧
        (RiemannBoundary.logHalfStrip A c q).re < A + c * Real.pi) ∧
      (∀ t : ℝ, 0 < t → (RiemannBoundary.logHalfStrip A c (t : ℂ)).re = A) ∧
      (∀ t : ℝ, t < 0 → (RiemannBoundary.logHalfStrip A c (t : ℂ)).re = A + c * Real.pi) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      refine ⟨?_, RiemannBoundary.logHalfStrip_re_mem_Ioo A hc hq⟩
      intro he
      simpa [he] using hq
    · intro t ht
      simp [RiemannBoundary.logHalfStrip_re, Complex.arg_ofReal_of_nonneg ht.le]
    · intro t ht
      simp [RiemannBoundary.logHalfStrip_re, Complex.arg_ofReal_of_neg ht]
  -- G4: no continuity-at-zero or across the lower branch cut.
  have g4 (A c : ℝ) :
      AnalyticOnNhd ℂ (RiemannBoundary.logHalfStrip A c) Complex.slitPlane ∧
      AnalyticOnNhd ℂ (RiemannBoundary.logHalfStrip A c) {q : ℂ | 0 < q.im} ∧
      ContinuousOn (RiemannBoundary.logHalfStrip A c) {q : ℂ | 0 ≤ q.im ∧ q ≠ 0} := by
    refine ⟨?_, RiemannBoundary.analyticOnNhd_logHalfStrip_upper A c, ?_⟩
    · intro q hq
      exact analyticAt_const.sub (analyticAt_const.mul (analyticAt_clog hq))
    · intro q hq
      exact (RiemannBoundary.continuousWithinAt_logHalfStrip_closedUpper A c hq.2).mono
        (fun _ hz => hz.1)
  -- G5: explicit positive real sequence; finite-limit contradiction is local at zero.
  have g5 (A c : ℝ) (hc : 0 < c) :
      let L := RiemannBoundary.logHalfStrip A c
      let qseq := fun n : ℕ => (Real.exp (-(n : ℝ) / c) : ℂ)
      (∀ n : ℕ, 0 < (qseq n).re ∧ qseq n ≠ 0 ∧ (L (qseq n)).im = (n : ℝ)) ∧
      Tendsto qseq atTop (𝓝 (0 : ℂ)) ∧
      Tendsto (fun n => (L (qseq n)).im) atTop atTop ∧
      (∀ b : ℂ, ¬ Tendsto L (𝓝[≠] (0 : ℂ)) (𝓝 b)) ∧
      (∀ J : ℂ → ℂ, ContinuousAt J 0 →
        (∀ᶠ q in 𝓝[≠] (0 : ℂ), J q = L q) → False) := by
    dsimp only
    let qseq := fun n : ℕ => (Real.exp (-(n : ℝ) / c) : ℂ)
    have hvals : ∀ n : ℕ, 0 < (qseq n).re ∧ qseq n ≠ 0 ∧
        (RiemannBoundary.logHalfStrip A c (qseq n)).im = (n : ℝ) := by
      intro n
      have hp := Real.exp_pos (-(n : ℝ) / c)
      refine ⟨hp, Complex.ofReal_ne_zero.mpr hp.ne', ?_⟩
      rw [RiemannBoundary.logHalfStrip_im]
      simp only [qseq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, Real.log_exp]
      field_simp
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun n : ℕ => (n : ℝ) / c) atTop atTop :=
      (tendsto_div_const_atTop_of_pos hc).mpr hnat
    have hneg : Tendsto (fun n : ℕ => -(n : ℝ) / c) atTop atBot := by
      simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hdiv
    have hzero : Tendsto qseq atTop (𝓝 (0 : ℂ)) :=
      (Real.tendsto_exp_atBot.comp hneg).ofReal
    have hpunct : Tendsto qseq atTop (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hzero, Eventually.of_forall (fun n => (hvals n).2.1)⟩
    have him : Tendsto (fun n => (RiemannBoundary.logHalfStrip A c (qseq n)).im)
        atTop atTop := by simpa only [(hvals _).2.2] using hnat
    have hfinite : ∀ b : ℂ, ¬ Tendsto (RiemannBoundary.logHalfStrip A c)
        (𝓝[≠] (0 : ℂ)) (𝓝 b) := by
      intro b hb
      have hbim := Complex.continuous_im.continuousAt.tendsto.comp (hb.comp hpunct)
      have hupper : ∀ᶠ n in atTop, (RiemannBoundary.logHalfStrip A c (qseq n)).im < |b.im| + 1 :=
        hbim.eventually (eventually_lt_nhds (by linarith [le_abs_self b.im]))
      have hlower := him.eventually_gt_atTop (|b.im| + 1)
      obtain ⟨n, hn, hn'⟩ := (hupper.and hlower).exists
      exact (lt_asymm hn hn')
    refine ⟨hvals, hzero, him, hfinite, ?_⟩
    intro J hJ hagree
    apply hfinite (J 0)
    exact (hJ.tendsto.mono_left inf_le_left).congr' hagree
  -- C1--C4: exact actual substitutions; no public self-supplier.
  dsimp only
  let c := width / (2 * Real.pi)
  let L := RiemannBoundary.logHalfStrip stripLeft c
  obtain ⟨hw, hc, hpi, hscale⟩ := c1_scale_width
  have hstrip := c2_high_strip hscale
  obtain ⟨hleft, hright⟩ := c3_edges hscale
  obtain ⟨hR, hheight⟩ := g2 stripLeft c hc
  obtain ⟨hu, hp, hn⟩ := g3 stripLeft c hc
  obtain ⟨hslit, han, hcont⟩ := g4 stripLeft c
  obtain ⟨hvals, hzero, hinf, hnolim, hnoext⟩ := g5 stripLeft c hc
  refine ⟨hw, hc, hpi, hscale, ?_, hR, hheight, ?_, ?_, ?_, ?_, ?_,
    hslit, han, hcont, hstrip, hleft, hright, hvals, hzero, hinf, hnolim, hnoext⟩
  · intro q _
    exact g1 stripLeft c q
  · intro q hq
    obtain ⟨hne, hlow, hhigh⟩ := hu q hq
    exact ⟨hne, hlow, hscale ▸ hhigh⟩
  · intro q hq hqu
    obtain ⟨hne, hlow, hhigh⟩ := hu q hqu
    exact (hstrip (L q) hlow hhigh (hheight q hq hne)).2.2.2.2
  · intro t ht
    exact ⟨hp t ht, hleft (L (t : ℂ)) (hp t ht)⟩
  · intro t ht
    exact ⟨(hn t ht).trans hscale, hright (L (t : ℂ)) (hn t ht)⟩
  · intro q hqi hqne
    have heq : (q.re : ℂ) = q := Complex.ext rfl (by simpa using hqi.symm)
    have hre : q.re ≠ 0 := by
      intro hr
      apply hqne
      rw [← heq, hr]
      rfl
    rcases lt_or_gt_of_ne hre with hnq | hpq
    · exact hright (L q) (heq ▸ hn q.re hnq)
    · exact hleft (L q) (heq ▸ hp q.re hpq)

/-- Apply ideal-vertex reflection to the full high strip and both excluded
edges supplied by the actual parameter geometry. The logarithmic parameter
has no finite center at zero; the general ideal theorem requires none
(P109–118; C5). The supplied disc map and representative are arbitrary. -/
private theorem ideal_reflection_application (e : domain ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : domain, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f domain) :
  let L := RiemannBoundary.logHalfStrip stripLeft (width / (2 * Real.pi))
  ∃ η > 0, ∃ H : ℂ → ℂ,
    AnalyticOnNhd ℂ H (Metric.ball 0 η) ∧
    Set.EqOn H (f ∘ L) (Metric.ball 0 η ∩ {q : ℂ | 0 < q.im}) ∧
    Set.EqOn H (fun q => ((starRingEnd ℂ) (f (L ((starRingEnd ℂ) q))))⁻¹)
      (Metric.ball 0 η ∩ {q : ℂ | q.im < 0}) ∧
    (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 η → ‖H (t : ℂ)‖ = 1) ∧
    HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
    ∀ᶠ q in 𝓝 (0 : ℂ), ‖H q‖ < 1 ↔ 0 < q.im := by
  obtain ⟨_, hc, _, _, _, _, _, _, _, _, _, _, _, _, _, hstrip, hedgeL, hedgeR, _⟩ :=
    W4W1.NativeIdealCusp.parameter_geometry
  exact RiemannBoundary.exists_conformal_extension_discHomeomorph_at_ideal_vertex
    e he hf stripLeft 1 hc
    (fun z hl hr hi => (hstrip z hl hr hi).2.2.2.2)
    (fun z _ hz => hz.elim (hedgeL z) (hedgeR z))

/-- Every supplied disc homeomorphism and holomorphic representative has a
single-radius ideal-cusp reflected germ. The logarithmic parameter retains its
punctured domains and all geometry, while the reflected function is analytic
and nonzero on the whole ball, including zero. Both reflected denominators
are nonzero only where asserted on the lower half-ball. This is a local
universal receipt, not a global analytic realization (P33–50,109–141; C6). -/
theorem exists_reflected_germ (e : domain ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : domain, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f domain) :
  let c := width / (2 * Real.pi)
  let R := Real.exp (-1 / c)
  let L := RiemannBoundary.logHalfStrip stripLeft c
  let qseq := fun n : ℕ => (Real.exp (-(n : ℝ) / c) : ℂ)
  ∃ ε > 0, ε ≤ R ∧ ∃ H : ℂ → ℂ,
  (0 < width ∧ 0 < c ∧ c * Real.pi = width / 2 ∧
  stripLeft + c * Real.pi = -1 / 2 ∧
  (∀ q : ℂ, q ≠ 0 → L q = (stripLeft : ℂ) - I * (c : ℂ) * Complex.log q ∧
    (L q).re = stripLeft + c * q.arg ∧ (L q).im = -c * Real.log ‖q‖) ∧
  0 < R ∧
  (∀ q : ℂ, q ∈ Metric.ball 0 ε → q ≠ 0 → 1 < (L q).im) ∧
  (∀ q : ℂ, 0 < q.im → q ≠ 0 ∧ stripLeft < (L q).re ∧ (L q).re < -1 / 2) ∧
  (∀ q : ℂ, q ∈ Metric.ball 0 ε → 0 < q.im → L q ∈ domain) ∧
  (∀ t : ℝ, 0 < t → (L (t : ℂ)).re = stripLeft ∧ L (t : ℂ) ∉ domain) ∧
  (∀ t : ℝ, t < 0 → (L (t : ℂ)).re = -1 / 2 ∧ L (t : ℂ) ∉ domain) ∧
  (∀ q : ℂ, q.im = 0 → q ≠ 0 → L q ∉ domain) ∧
  AnalyticOnNhd ℂ L Complex.slitPlane ∧
  AnalyticOnNhd ℂ L {q : ℂ | 0 < q.im} ∧
  ContinuousOn L {q : ℂ | 0 ≤ q.im ∧ q ≠ 0} ∧
  (∀ z : ℂ, stripLeft < z.re → z.re < stripLeft + c * Real.pi → 1 < z.im →
    z.re < -1 / 2 ∧ 0 < z.im ∧ z.im ≤ ‖z + 1‖ ∧ 1 < ‖z + 1‖ ∧ z ∈ domain) ∧
  (∀ z : ℂ, z.re = stripLeft → z ∉ domain) ∧
  (∀ z : ℂ, z.re = stripLeft + c * Real.pi → z ∉ domain) ∧
  (∀ n : ℕ, 0 < (qseq n).re ∧ qseq n ≠ 0 ∧ (L (qseq n)).im = (n : ℝ)) ∧
  Tendsto qseq atTop (𝓝 (0 : ℂ)) ∧
  Tendsto (fun n => (L (qseq n)).im) atTop atTop ∧
  (∀ b : ℂ, ¬ Tendsto L (𝓝[≠] (0 : ℂ)) (𝓝 b)) ∧
  (∀ J : ℂ → ℂ, ContinuousAt J 0 →
    (∀ᶠ q in 𝓝[≠] (0 : ℂ), J q = L q) → False)) ∧
    AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
    Set.EqOn H (f ∘ L) (Metric.ball 0 ε ∩ {q : ℂ | 0 < q.im}) ∧
    Set.EqOn H (fun q => ((starRingEnd ℂ) (f (L ((starRingEnd ℂ) q))))⁻¹)
      (Metric.ball 0 ε ∩ {q : ℂ | q.im < 0}) ∧
    (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) ∧
    HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
    (∀ q ∈ Metric.ball (0 : ℂ) ε, H q ≠ 0) ∧
    (∀ q ∈ Metric.ball (0 : ℂ) ε, q.im < 0 →
      f (L ((starRingEnd ℂ) q)) ≠ 0 ∧ (starRingEnd ℂ) (f (L ((starRingEnd ℂ) q))) ≠ 0) ∧
    (∀ q ∈ Metric.ball (0 : ℂ) ε, ‖H q‖ < 1 ↔ 0 < q.im) ∧
    (∀ q ∈ Metric.ball (0 : ℂ) ε, ‖H q‖ < 1 →
      0 < q.im ∧ L q ∈ domain ∧ H q = f (L q)) := by
  -- S1: an eventual side equivalence holds on a ball; intersect its radius with eta (P120–121).
  have side_radius (H : ℂ → ℂ) (η : ℝ) (hη : 0 < η)
      (hs : ∀ᶠ q in 𝓝 (0 : ℂ), ‖H q‖ < 1 ↔ 0 < q.im) :
      ∃ h > 0, (∀ q ∈ Metric.ball (0 : ℂ) h, ‖H q‖ < 1 ↔ 0 < q.im) ∧
        (let b := min h η
         0 < b ∧ b ≤ h ∧ b ≤ η ∧
         ∀ q ∈ Metric.ball (0 : ℂ) b, ‖H q‖ < 1 ↔ 0 < q.im) := by
    obtain ⟨h, hh, hside⟩ := Metric.eventually_nhds_iff_ball.mp hs
    exact ⟨h, hh, hside, lt_min hh hη, min_le_left _ _, min_le_right _ _,
      fun q hq => hside q (Metric.ball_subset_ball (min_le_left _ _) hq)⟩
  -- S2: difference continuity and the reverse triangle inequality give norm greater than one half (P122–125).
  have nonzero_radius (H : ℂ → ℂ) (η : ℝ) (hη : 0 < η)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 η))
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 η → ‖H (t : ℂ)‖ = 1) :
      ‖H 0‖ = 1 ∧ ∃ k₀ > 0,
        (∀ w ∈ Metric.ball (0 : ℂ) k₀, w ∈ Metric.ball (0 : ℂ) η →
          ‖H w - H 0‖ < (1 / 2 : ℝ)) ∧
        (let k := min k₀ η / 2
         0 < k ∧ k ≤ k₀ ∧ k ≤ η ∧
         ∀ w ∈ Metric.ball (0 : ℂ) k, (1 / 2 : ℝ) < ‖H w‖) := by
    have h0 : ‖H 0‖ = 1 := by
      simpa only [Complex.ofReal_zero] using
        hr 0 (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hη)
    have hc : ContinuousAt H 0 := (ha 0 (Metric.mem_ball_self hη)).continuousAt
    have hdiff : ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w - H 0‖ < (1 / 2 : ℝ) :=
      ((hc.sub continuousAt_const).norm).eventually
        (Iio_mem_nhds (by simp))
    obtain ⟨k₀, hk₀, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hdiff
    refine ⟨h0, k₀, hk₀, fun w hw _ => hbound w hw, ?_⟩
    dsimp only
    have hp : 0 < min k₀ η := lt_min hk₀ hη
    have hh : min k₀ η / 2 ≤ min k₀ η := by linarith
    have hk0 : min k₀ η / 2 ≤ k₀ := hh.trans (min_le_left _ _)
    have hkη : min k₀ η / 2 ≤ η := hh.trans (min_le_right _ _)
    refine ⟨by positivity, hk0, hkη, ?_⟩
    intro w hw
    have hb := hbound w (Metric.ball_subset_ball hk0 hw)
    have hrev := norm_sub_norm_le (H 0) (H 0 - H w)
    have he : H 0 - (H 0 - H w) = H w := by ring
    have hn : ‖H 0 - H w‖ = ‖H w - H 0‖ := norm_sub_rev _ _
    rw [he, hn, h0] at hrev
    linarith
  -- S3m: the exact positive four-way half-minimum lies below every input radius (P126).
  have shared_radius (ρ η q k : ℝ)
      (hρ : 0 < ρ) (hη : 0 < η) (hq : 0 < q) (hk : 0 < k) :
      let ε := min (min (min ρ η) q) k / 2
      0 < ε ∧ ε ≤ ρ ∧ ε ≤ η ∧ ε ≤ q ∧ ε ≤ k := by
    dsimp only
    have hp : 0 < min (min (min ρ η) q) k := lt_min (lt_min (lt_min hρ hη) hq) hk
    have hh : min (min (min ρ η) q) k / 2 ≤ min (min (min ρ η) q) k := by linarith
    exact ⟨by positivity,
      hh.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      hh.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      hh.trans ((min_le_left _ _).trans (min_le_right _ _)), hh.trans (min_le_right _ _)⟩
  -- S3g: restrict the same germ and its bounds on the full and half-balls (P128–133).
  have germ_restriction {H f ψ : ℂ → ℂ} {ε η q k : ℝ}
      (hη : ε ≤ η) (hq : ε ≤ q) (hk : ε ≤ k)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 η))
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 η ∩ {w : ℂ | 0 < w.im}))
      (hl : Set.EqOn H (fun w => ((starRingEnd ℂ) (f (ψ ((starRingEnd ℂ) w))))⁻¹)
        (Metric.ball 0 η ∩ {w : ℂ | w.im < 0}))
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 η → ‖H (t : ℂ)‖ = 1)
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) q, ‖H w‖ < 1 ↔ 0 < w.im)
      (hn : ∀ w ∈ Metric.ball (0 : ℂ) k, (1 / 2 : ℝ) < ‖H w‖) :
      AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
      Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}) ∧
      Set.EqOn H (fun w => ((starRingEnd ℂ) (f (ψ ((starRingEnd ℂ) w))))⁻¹)
        (Metric.ball 0 ε ∩ {w : ℂ | w.im < 0}) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, (1 / 2 : ℝ) < ‖H w‖ ∧ H w ≠ 0) := by
    refine ⟨ha.mono (Metric.ball_subset_ball hη),
      hu.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hη)),
      hl.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hη)),
      fun t ht => hr t (Metric.ball_subset_ball hη ht),
      fun w hw => hs w (Metric.ball_subset_ball hq hw), ?_⟩
    intro w hw
    have hb := hn w (Metric.ball_subset_ball hk hw)
    exact ⟨hb, norm_pos_iff.mp (lt_trans (by norm_num) hb)⟩
  -- S4: conjugation sends lower points to upper source points; both denominators are nonzero (P134–138).
  have lower_denominators {H f ψ : ℂ → ℂ} {ε : ℝ} {S : Set ℂ}
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hn : ∀ w ∈ Metric.ball (0 : ℂ) ε, H w ≠ 0)
      (hm : Set.MapsTo ψ {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} S)
      (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) (hi : w.im < 0) :
      (starRingEnd ℂ) w ∈ Metric.ball (0 : ℂ) ε ∧ 0 < ((starRingEnd ℂ) w).im ∧ ψ ((starRingEnd ℂ) w) ∈ S ∧
      H ((starRingEnd ℂ) w) = f (ψ ((starRingEnd ℂ) w)) ∧ f (ψ ((starRingEnd ℂ) w)) ≠ 0 ∧
      (starRingEnd ℂ) (f (ψ ((starRingEnd ℂ) w))) ≠ 0 := by
    have hc : (starRingEnd ℂ) w ∈ Metric.ball (0 : ℂ) ε := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hw
    have hci : 0 < ((starRingEnd ℂ) w).im := by simpa only [Complex.conj_im] using neg_pos.mpr hi
    have hcm := hm ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hc, hci⟩
    have heq : H ((starRingEnd ℂ) w) = f (ψ ((starRingEnd ℂ) w)) := hu ⟨hc, hci⟩
    have hfne : f (ψ ((starRingEnd ℂ) w)) ≠ 0 := heq ▸ hn ((starRingEnd ℂ) w) hc
    exact ⟨hc, hci, hcm, heq, hfne, by simpa only [map_ne_zero] using hfne⟩
  -- S5: the side equivalence and upper agreement give the complete source triple (P138–141).
  have source_triple {H f ψ : ℂ → ℂ} {ε : ℝ} {S : Set ℂ}
      (hs : ∀ w ∈ Metric.ball (0 : ℂ) ε, ‖H w‖ < 1 ↔ 0 < w.im)
      (hu : Set.EqOn H (f ∘ ψ) (Metric.ball 0 ε ∩ {w : ℂ | 0 < w.im}))
      (hm : Set.MapsTo ψ {w : ℂ | ‖w‖ < ε ∧ 0 < w.im} S)
      (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) (hv : ‖H w‖ < 1) :
      0 < w.im ∧ ψ w ∈ S ∧ H w = f (ψ w) := by
    have hi := (hs w hw).mp hv
    exact ⟨hi, hm ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hw, hi⟩, hu ⟨hw, hi⟩⟩
  -- S3p: retain every parameter field, restricting only the two ball clauses (P128–129).
  have restricted_parameter (ε : ℝ)
      (hε : ε ≤ Real.exp (-1 / (width / (2 * Real.pi)))) :
    let c := width / (2 * Real.pi)
    let R := Real.exp (-1 / c)
    let L := RiemannBoundary.logHalfStrip stripLeft c
    let qseq := fun n : ℕ => (Real.exp (-(n : ℝ) / c) : ℂ)
    0 < width ∧ 0 < c ∧ c * Real.pi = width / 2 ∧
    stripLeft + c * Real.pi = -1 / 2 ∧
    (∀ q : ℂ, q ≠ 0 → L q = (stripLeft : ℂ) - I * (c : ℂ) * Complex.log q ∧
      (L q).re = stripLeft + c * q.arg ∧ (L q).im = -c * Real.log ‖q‖) ∧
    0 < R ∧
    (∀ q : ℂ, q ∈ Metric.ball 0 ε → q ≠ 0 → 1 < (L q).im) ∧
    (∀ q : ℂ, 0 < q.im → q ≠ 0 ∧ stripLeft < (L q).re ∧ (L q).re < -1 / 2) ∧
    (∀ q : ℂ, q ∈ Metric.ball 0 ε → 0 < q.im → L q ∈ domain) ∧
    (∀ t : ℝ, 0 < t → (L (t : ℂ)).re = stripLeft ∧ L (t : ℂ) ∉ domain) ∧
    (∀ t : ℝ, t < 0 → (L (t : ℂ)).re = -1 / 2 ∧ L (t : ℂ) ∉ domain) ∧
    (∀ q : ℂ, q.im = 0 → q ≠ 0 → L q ∉ domain) ∧
    AnalyticOnNhd ℂ L Complex.slitPlane ∧
    AnalyticOnNhd ℂ L {q : ℂ | 0 < q.im} ∧
    ContinuousOn L {q : ℂ | 0 ≤ q.im ∧ q ≠ 0} ∧
    (∀ z : ℂ, stripLeft < z.re → z.re < stripLeft + c * Real.pi → 1 < z.im →
      z.re < -1 / 2 ∧ 0 < z.im ∧ z.im ≤ ‖z + 1‖ ∧ 1 < ‖z + 1‖ ∧ z ∈ domain) ∧
    (∀ z : ℂ, z.re = stripLeft → z ∉ domain) ∧
    (∀ z : ℂ, z.re = stripLeft + c * Real.pi → z ∉ domain) ∧
    (∀ n : ℕ, 0 < (qseq n).re ∧ qseq n ≠ 0 ∧ (L (qseq n)).im = (n : ℝ)) ∧
    Tendsto qseq atTop (𝓝 (0 : ℂ)) ∧
    Tendsto (fun n => (L (qseq n)).im) atTop atTop ∧
    (∀ b : ℂ, ¬ Tendsto L (𝓝[≠] (0 : ℂ)) (𝓝 b)) ∧
    (∀ J : ℂ → ℂ, ContinuousAt J 0 →
      (∀ᶠ q in 𝓝[≠] (0 : ℂ), J q = L q) → False) := by
    obtain ⟨hw, hc, hcp, hright, hcomp, hR, hheight, hupper, hmem, hpos, hneg,
      hreal, hslit, ha, hcont, hstrip, hedgeL, hedgeR, hseq, ht0, hti, hnlim, hnext⟩ :=
      W4W1.NativeIdealCusp.parameter_geometry
    exact ⟨hw, hc, hcp, hright, hcomp, hR,
      fun q hq hn => hheight q (Metric.ball_subset_ball hε hq) hn,
      hupper, fun q hq hi => hmem q (Metric.ball_subset_ball hε hq) hi,
      hpos, hneg, hreal, hslit, ha, hcont, hstrip, hedgeL, hedgeR,
      hseq, ht0, hti, hnlim, hnext⟩
  -- Assemble the actual parameter and one germ using the source's exact radii.
  let c := width / (2 * Real.pi)
  let R := Real.exp (-1 / c)
  let L := RiemannBoundary.logHalfStrip stripLeft c
  obtain ⟨_, _, _, _, _, hR, _, _, hmem, _⟩ :=
    W4W1.NativeIdealCusp.parameter_geometry
  obtain ⟨η, hη, H, ha, hu, hl, hr, hd, hdn, hs⟩ :=
    ideal_reflection_application e f he hf
  obtain ⟨h, hh, _, hb⟩ := side_radius H η hη hs
  let b := min h η
  obtain ⟨_, k₀, hk₀, _, hk⟩ := nonzero_radius H η hη ha hr
  let k := min k₀ η / 2
  let ε := min (min (min R η) b) k / 2
  have hE : 0 < ε ∧ ε ≤ R ∧ ε ≤ η ∧ ε ≤ b ∧ ε ≤ k :=
    shared_radius R η b k hR hη hb.1 hk.1
  obtain ⟨haε, huε, hlε, hrε, hsε, hnε⟩ :=
    germ_restriction hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2 ha hu hl hr hb.2.2.2 hk.2.2.2
  have hmε : Set.MapsTo L {q : ℂ | ‖q‖ < ε ∧ 0 < q.im} domain := by
    intro q hq
    exact hmem q (Metric.ball_subset_ball hE.2.1
      (by simpa only [Metric.mem_ball, dist_zero_right] using hq.1)) hq.2
  refine ⟨ε, hE.1, hE.2.1, H, restricted_parameter ε hE.2.1,
    haε, huε, hlε, hrε, hd, hdn, fun q hq => (hnε q hq).2, ?_, hsε, ?_⟩
  · intro q hq hi
    exact (lower_denominators huε (fun q hq => (hnε q hq).2) hmε q hq hi).2.2.2.2
  · intro q hq hv
    exact source_triple hsε huε hmε q hq hv


/-- At the ideal cusp, every supplied disc homeomorphism and holomorphic
representative have a common unit boundary value for the forward and inverse
limits. Both relative filter statements and their complete compact-escape
coordinates are retained. The reviewed proof (P10–55,59–146; G1–G7,A1–A8)
fixes one arbitrary admissible germ before choosing its center value.
The chart is continuous into the one-point compactification at zero, not
a finite logarithmic extension. This local receipt asserts no global realization. -/
theorem exists_boundary_limits (e : domain ≃ₜ Metric.ball (0 : ℂ) 1) (f : ℂ → ℂ)
    (he : ∀ z : domain, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f domain) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
    Tendsto f (comap ((↑) : ℂ → OnePoint ℂ)
      (𝓝[RiemannBoundary.onePointDomain domain] OnePoint.infty)) (𝓝 ζ) ∧
    Tendsto (fun y => ((RiemannBoundary.discHomeomorphInverse e y : ℂ) : OnePoint ℂ))
      (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 OnePoint.infty) ∧
    (∀ τ > 0, ∃ K : Set ℂ, IsCompact K ∧ ∀ z ∈ domain, z ∉ K → ‖f z - ζ‖ < τ) ∧
    (∀ K : Set ℂ, IsCompact K → ∃ ν > 0,
      ∀ y : Metric.ball (0 : ℂ) 1, ‖(y : ℂ) - ζ‖ < ν → (e.symm y : ℂ) ∉ K) := by
  let κ : ℝ := width / (2 * Real.pi)
  let L := RiemannBoundary.logHalfStrip stripLeft κ
  let Q := RiemannBoundary.halfStripExp stripLeft κ
  let Φ := RiemannBoundary.onePointLogHalfStrip stripLeft κ
  -- G1, P59–71: actual existing coordinate APIs and finite component algebra.
  have coordinate_packet (A c : ℝ) (hc : 0 < c) (z : ℂ)
      (hz : z.re ∈ Set.Ioo A (A + c * Real.pi)) :
      0 < (z.re - A) / c ∧ (z.re - A) / c < Real.pi ∧
      RiemannBoundary.halfStripExp A c z ≠ 0 ∧
      RiemannBoundary.halfStripExp A c z =
        (Real.exp (-z.im / c) : ℂ) *
          ((Real.cos ((z.re - A) / c) : ℂ) + (Real.sin ((z.re - A) / c) : ℂ) * I) ∧
      ‖RiemannBoundary.halfStripExp A c z‖ = Real.exp (-z.im / c) ∧
      0 < (RiemannBoundary.halfStripExp A c z).im ∧
      (RiemannBoundary.halfStripExp A c z).arg = (z.re - A) / c ∧
      Real.log ‖RiemannBoundary.halfStripExp A c z‖ = -z.im / c ∧
      Complex.log (RiemannBoundary.halfStripExp A c z) = I * (z - A) / c ∧
      RiemannBoundary.logHalfStrip A c (RiemannBoundary.halfStripExp A c z) = z := by
    have ht : 0 < (z.re - A) / c := div_pos (sub_pos.mpr hz.1) hc
    have hp : (z.re - A) / c < Real.pi := (div_lt_iff₀ hc).mpr (by linarith [hz.2])
    have hi : (I * (z - A) / c).im = (z.re - A) / c := by simp
    have hr : (I * (z - A) / c).re = -z.im / c := by simp
    have hlog : Complex.log (RiemannBoundary.halfStripExp A c z) = I * (z - A) / c :=
      Complex.log_exp (by rw [hi]; linarith [Real.pi_pos]) (by rw [hi]; exact hp.le)
    refine ⟨ht, hp, Complex.exp_ne_zero _, ?_, RiemannBoundary.norm_halfStripExp A c z,
      RiemannBoundary.halfStripExp_im_pos A hc hz, ?_, ?_, hlog,
      RiemannBoundary.logHalfStrip_halfStripExp A hc hz⟩
    · simpa only [RiemannBoundary.halfStripExp, hi, hr, Complex.ofReal_exp,
        Complex.ofReal_cos, Complex.ofReal_sin] using
        (Complex.exp_eq_exp_re_mul_sin_add_cos (x := I * (z - A) / c))
    · simpa only [Complex.log_im, hi] using congrArg Complex.im hlog
    · rw [RiemannBoundary.norm_halfStripExp, Real.log_exp]

  have exp_log_reverse (A c : ℝ) (hc : 0 < c) (q : ℂ) (hq : q ≠ 0) :
      RiemannBoundary.halfStripExp A c (RiemannBoundary.logHalfStrip A c q) = q := by
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    unfold RiemannBoundary.halfStripExp RiemannBoundary.logHalfStrip
    have he : I * ((A : ℂ) - I * c * Complex.log q - A) / c = Complex.log q := by
      field_simp
      ring_nf
      simp
    rw [he, Complex.exp_log hq]

  -- G2, P73–83: exact rectangles, both directions of height/escape.
  let rectangle (A B M : ℝ) : Set ℂ :=
    {z | A ≤ z.re ∧ z.re ≤ B ∧ 0 ≤ z.im ∧ z.im ≤ M}

  have rectangle_compact (A B M : ℝ) : IsCompact (rectangle A B M) := by
    convert (isCompact_Icc : IsCompact (Set.Icc A B)).reProdIm
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) M)) using 1
    ext z
    simp only [rectangle, Set.mem_setOf_eq, Complex.mem_reProdIm, Set.mem_Icc]
    tauto

  have strip_escape {S : Set ℂ} {A B M : ℝ}
      (hs : ∀ z ∈ S, A < z.re ∧ z.re < B ∧ 0 < z.im)
      (z : ℂ) (hz : z ∈ S) (hout : z ∉ rectangle A B M) : M < z.im := by
    have hh := hs z hz
    by_contra hn
    exact hout ⟨hh.1.le, hh.2.1.le, hh.2.2.le, le_of_not_gt hn⟩

  have compact_height (K : Set ℂ) (hK : IsCompact K) :
      ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ K, z.im ≤ M := by
    obtain ⟨m, hm⟩ := hK.bddAbove_image Complex.continuous_im.continuousOn
    exact ⟨max 1 m, le_max_left _ _, fun z hz =>
      (hm (Set.mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩

  have strip_height_limit {S : Set ℂ} {A B : ℝ}
      (hs : ∀ z ∈ S, A < z.re ∧ z.re < B ∧ 0 < z.im) :
      Tendsto Complex.im (cocompact ℂ ⊓ 𝓟 S) atTop := by
    apply tendsto_atTop.2
    intro t
    rw [eventually_inf_principal]
    filter_upwards [(rectangle_compact A B (max 1 t)).compl_mem_cocompact] with z hz hzS
    exact (le_max_right 1 t).trans (strip_escape hs z hzS hz).le

  have height_escape_limit {α : Type} {l : Filter α} {z : α → ℂ}
      (hz : Tendsto (fun x => (z x).im) l atTop) : Tendsto z l (cocompact ℂ) := by
    apply (hasBasis_cocompact.tendsto_right_iff).2
    intro K hK
    obtain ⟨M, _, hM⟩ := compact_height K hK
    filter_upwards [hz.eventually (eventually_gt_atTop M)] with x hx
    exact fun hmem => (not_lt_of_ge (hM _ hmem)) hx

  -- G3, P85–88: positive arbitrary target b; no b<1 condition.
  have height_entry {c b t : ℝ} (hc : 0 < c) (hb : 0 < b)
      (ht : max 1 (-c * Real.log b + 1) < t) :
      0 < max 1 (-c * Real.log b + 1) ∧ 0 < Real.exp (-t / c) ∧
      Real.exp (-t / c) < b := by
    have hh : -c * Real.log b < t :=
      lt_trans (by linarith : -c * Real.log b < -c * Real.log b + 1)
        ((le_max_right _ _).trans_lt ht)
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), Real.exp_pos _, ?_⟩
    rw [← Real.exp_log hb, Real.exp_lt_exp, div_lt_iff₀ hc]
    nlinarith

  -- G5, P98–108: all-direction quantitative compact escape, including empty K.
  have log_compact_radius {c : ℝ} (hc : 0 < c) (J : ℂ → ℂ)
      (hJ : ∀ q : ℂ, q ≠ 0 → (J q).im = -c * Real.log ‖q‖)
      (K : Set ℂ) (hK : IsCompact K) :
      ∃ M : ℝ, 1 ≤ M ∧ (∀ z ∈ K, z.im ≤ M) ∧
        0 < Real.exp (-(M + 1) / c) ∧
        ∀ q : ℂ, ‖q‖ < Real.exp (-(M + 1) / c) → q ≠ 0 →
          M + 1 < (J q).im ∧ M < (J q).im ∧ J q ∉ K := by
    obtain ⟨M, hM, hb⟩ := compact_height K hK
    refine ⟨M, hM, hb, Real.exp_pos _, ?_⟩
    intro q hq hne
    have hl : Real.log ‖q‖ < -(M + 1) / c := by
      simpa only [Real.log_exp] using Real.log_lt_log (norm_pos_iff.mpr hne) hq
    have hp : M + 1 < (J q).im := by
      rw [hJ q hne]
      have hh := (lt_div_iff₀ hc).mp hl
      nlinarith
    have hp' : M < (J q).im := by linarith
    exact ⟨hp, hp', fun hm => (not_lt_of_ge (hb _ hm)) hp'⟩

  have compactified_chart (A c : ℝ) (hc : 0 < c) :
      ContinuousAt (RiemannBoundary.onePointLogHalfStrip A c) 0 ∧
      RiemannBoundary.onePointLogHalfStrip A c 0 = (OnePoint.infty : OnePoint ℂ) ∧
      ∀ K : Set ℂ, IsCompact K → ∃ M : ℝ, 1 ≤ M ∧
        (∀ z ∈ K, z.im ≤ M) ∧ 0 < Real.exp (-(M + 1) / c) ∧
        ∀ q : ℂ, ‖q‖ < Real.exp (-(M + 1) / c) →
          RiemannBoundary.onePointLogHalfStrip A c q ∈
            ((↑) : ℂ → OnePoint ℂ) '' Kᶜ ∪ {OnePoint.infty} := by
    refine ⟨RiemannBoundary.continuousAt_onePointLogHalfStrip_zero A hc,
      RiemannBoundary.onePointLogHalfStrip_zero A c, ?_⟩
    intro K hK
    obtain ⟨M, hM, hb, hr, hq⟩ := log_compact_radius hc
      (RiemannBoundary.logHalfStrip A c) (fun q _ => RiemannBoundary.logHalfStrip_im A c q) K hK
    refine ⟨M, hM, hb, hr, ?_⟩
    intro q hnorm
    by_cases hzero : q = 0
    · simp [hzero]
    · rw [RiemannBoundary.onePointLogHalfStrip_of_ne_zero A c hzero]
      exact Or.inl ⟨_, (hq q hnorm hzero).2.2, rfl⟩

  -- G6 literal zero-outside representative; no global regularity assertion.
  let representative (S : Set ℂ) (f : ℂ → ℂ) : OnePoint ℂ → ℂ := by
    classical
    exact fun x => x.elim 0 (fun z => if z ∈ S then f z else 0)

  have representative_on {S : Set ℂ} (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ S) :
      representative S f (z : OnePoint ℂ) = f z := by simp [representative, hz]

  have representative_off {S : Set ℂ} (f : ℂ → ℂ) (x : OnePoint ℂ)
      (hx : x ∉ RiemannBoundary.onePointDomain S) : representative S f x = 0 := by
    classical
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => simpa [representative] using
        (if_neg (show z ∉ S from fun hz => hx (RiemannBoundary.coe_mem_onePointDomain.mpr hz)) :
          (if z ∈ S then f z else 0) = 0)

  have transported_maps {S : Set ℂ} (e : S ≃ₜ Metric.ball (0 : ℂ) 1)
      (f : ℂ → ℂ) (he : ∀ z : S, f z = (e z : ℂ)) :
      (∀ x : RiemannBoundary.onePointDomain S, representative S f x =
        (RiemannBoundary.onePointDomainDiscHomeomorph e x : ℂ)) ∧
      (∀ y : Metric.ball (0 : ℂ) 1,
        ((RiemannBoundary.onePointDomainDiscHomeomorph e).symm y : OnePoint ℂ) =
          ((e.symm y : ℂ) : OnePoint ℂ)) := by
    classical
    constructor
    · exact RiemannBoundary.onePointDomainDiscHomeomorph_representative e
        (f := fun z => if z ∈ S then f z else 0)
        (fun z => by simpa [z.property] using he z) 0
    · intro y
      rfl

  -- Canonical relative source filter is exactly compact escape restricted to S.
  have relative_source_filter (S : Set ℂ) :
      comap ((↑) : ℂ → OnePoint ℂ) (𝓝[RiemannBoundary.onePointDomain S] OnePoint.infty) =
        cocompact ℂ ⊓ 𝓟 S := by
    have hs : ((↑) : ℂ → OnePoint ℂ) ⁻¹' RiemannBoundary.onePointDomain S = S := by
      ext z
      exact RiemannBoundary.coe_mem_onePointDomain
    simp only [nhdsWithin, comap_inf, OnePoint.comap_coe_nhds_infty,
      Filter.coclosedCompact_eq_cocompact, comap_principal, hs]

  -- A1 actual scale and strip substitution, with every G1 coordinate retained.
  have full_coordinates (z : ℂ) (hz : z ∈ domain) :=
    coordinate_packet stripLeft κ W4W1.NativeIdealCusp.parameter_geometry.2.1 z
      ⟨hz.1, by simpa only [κ, W4W1.NativeIdealCusp.parameter_geometry.2.2.2.1] using hz.2.1⟩

  have actual_entry (b : ℝ) (hb : 0 < b) :
      0 < max 1 (-κ * Real.log b + 1) ∧
      IsCompact (rectangle stripLeft (-1 / 2) (max 1 (-κ * Real.log b + 1))) ∧
      ∀ z ∈ domain, z ∉ rectangle stripLeft (-1 / 2) (max 1 (-κ * Real.log b + 1)) →
        Q z ≠ 0 ∧ 0 < (Q z).im ∧ 0 < ‖Q z‖ ∧ ‖Q z‖ < b ∧ L (Q z) = z := by
    have hc := W4W1.NativeIdealCusp.parameter_geometry.2.1
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), rectangle_compact _ _ _, ?_⟩
    intro z hz hout
    have hs : z.re ∈ Set.Ioo stripLeft (stripLeft + κ * Real.pi) :=
      ⟨hz.1, by simpa only [κ, W4W1.NativeIdealCusp.parameter_geometry.2.2.2.1] using hz.2.1⟩
    have ht := strip_escape (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩) z hz hout
    have hentry := height_entry hc hb ht
    exact ⟨Complex.exp_ne_zero _, RiemannBoundary.halfStripExp_im_pos stripLeft hc hs,
      by simpa only [Q, κ, RiemannBoundary.norm_halfStripExp] using hentry.2.1,
      by simpa only [Q, κ, RiemannBoundary.norm_halfStripExp] using hentry.2.2,
      RiemannBoundary.logHalfStrip_halfStripExp stripLeft hc hs⟩

  -- A2/A3 explicit actual height and coordinate limits at the ideal point.
  have actual_height_limit : Tendsto Complex.im (cocompact ℂ ⊓ 𝓟 domain) atTop :=
    strip_height_limit (A := stripLeft) (B := -1 / 2)
      (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩)

  have actual_coordinate_limit :
      Tendsto Q (comap ((↑) : ℂ → OnePoint ℂ)
        (𝓝[RiemannBoundary.onePointDomain domain] OnePoint.infty)) (𝓝 (0 : ℂ)) := by
    rw [relative_source_filter, Metric.tendsto_nhds]
    intro b hb
    obtain ⟨_, hK, hz⟩ := actual_entry b hb
    rw [eventually_inf_principal]
    filter_upwards [hK.compl_mem_cocompact] with z hout hmem
    simpa only [dist_zero_right] using (hz z hmem hout).2.2.2.1

  -- A4 exact eta/b/M_b coordinate estimate for any admissible H.
  have forward_estimate (f H : ℂ → ℂ) {ε : ℝ} (hε : 0 < ε)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hu : Set.EqOn H (f ∘ L) (Metric.ball 0 ε ∩ {q : ℂ | 0 < q.im})) :
      ∀ τ > 0, ∃ η > 0,
        (∀ q : ℂ, ‖q‖ < η → ‖q‖ < ε → ‖H q - H 0‖ < τ) ∧
        0 < min ε η / 2 ∧
        IsCompact (rectangle stripLeft (-1 / 2) (max 1 (-κ * Real.log (min ε η / 2) + 1))) ∧
        ∀ z ∈ domain,
          z ∉ rectangle stripLeft (-1 / 2) (max 1 (-κ * Real.log (min ε η / 2) + 1)) →
          ‖Q z‖ < min ε η / 2 ∧ ‖Q z‖ < ε ∧ ‖Q z‖ < η ∧
          0 < (Q z).im ∧ L (Q z) = z ∧ H (Q z) = f z ∧ ‖f z - H 0‖ < τ := by
    intro τ hτ
    have hcont := (ha 0 (Metric.mem_ball_self hε)).continuousAt
    obtain ⟨η, hη, he⟩ := Metric.continuousAt_iff.mp hcont τ hτ
    have hηest : ∀ q : ℂ, ‖q‖ < η → ‖q‖ < ε → ‖H q - H 0‖ < τ := by
      intro q hq _
      simpa only [dist_eq_norm] using he (by simpa only [dist_zero_right] using hq)
    have hb : 0 < min ε η / 2 := half_pos (lt_min hε hη)
    obtain ⟨_, hK, hent⟩ := actual_entry (min ε η / 2) hb
    refine ⟨η, hη, hηest, hb, hK, ?_⟩
    intro z hz hout
    obtain ⟨_, hi, _, hn, hL⟩ := hent z hz hout
    have hbe : min ε η / 2 ≤ ε := (half_le_self (lt_min hε hη).le).trans (min_le_left _ _)
    have hbη : min ε η / 2 ≤ η := (half_le_self (lt_min hε hη).le).trans (min_le_right _ _)
    have hQε := hn.trans_le hbe
    have hQη := hn.trans_le hbη
    have heq : H (Q z) = f z := by
      simpa only [Function.comp_apply, hL] using hu
        ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hQε, hi⟩
    exact ⟨hn, hQε, hQη, hi, hL, heq, by rw [← heq]; exact hηest _ hQη hQε⟩

  have forward_limit (f H : ℂ → ℂ) {ε : ℝ} (hε : 0 < ε)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hu : Set.EqOn H (f ∘ L) (Metric.ball 0 ε ∩ {q : ℂ | 0 < q.im})) :
      (∀ τ > 0, ∃ K : Set ℂ, IsCompact K ∧ ∀ z ∈ domain, z ∉ K → ‖f z - H 0‖ < τ) ∧
      Tendsto f (comap ((↑) : ℂ → OnePoint ℂ)
        (𝓝[RiemannBoundary.onePointDomain domain] OnePoint.infty)) (𝓝 (H 0)) := by
    have he : ∀ τ > 0, ∃ K : Set ℂ, IsCompact K ∧ ∀ z ∈ domain, z ∉ K → ‖f z - H 0‖ < τ := by
      intro τ hτ
      obtain ⟨η, _, _, _, hK, hz⟩ := forward_estimate f H hε ha hu τ hτ
      exact ⟨_, hK, fun z hmem hout => (hz z hmem hout).2.2.2.2.2.2⟩
    refine ⟨he, ?_⟩
    rw [relative_source_filter, Metric.tendsto_nhds]
    intro τ hτ
    obtain ⟨K, hK, hb⟩ := he τ hτ
    rw [eventually_inf_principal]
    filter_upwards [hK.compl_mem_cocompact] with z hz hmem
    simpa only [dist_eq_norm] using hb z hmem hz

  -- A7 source transport uses nonzero BEFORE rewriting the compactified chart.
  have inverse_limit (e : domain ≃ₜ Metric.ball (0 : ℂ) 1) (f H : ℂ → ℂ)
      (he : ∀ z : domain, f z = (e z : ℂ)) {ε : ℝ} (hε : 0 < ε)
      (hd : HasStrictDerivAt H (deriv H 0) 0) (hdn : deriv H 0 ≠ 0)
      (hs : ∀ q ∈ Metric.ball (0 : ℂ) ε, ‖H q‖ < 1 →
        0 < q.im ∧ L q ∈ domain ∧ H q = f (L q)) :
      Tendsto (fun y => ((RiemannBoundary.discHomeomorphInverse e y : ℂ) : OnePoint ℂ))
        (𝓝[Metric.ball (0 : ℂ) 1] (H 0)) (𝓝 OnePoint.infty) := by
    have hsource : ∀ᶠ q in 𝓝 (0 : ℂ), ‖H q‖ < 1 →
        Φ q ∈ RiemannBoundary.onePointDomain domain ∧
        representative domain f (Φ q) = H q := by
      apply Metric.eventually_nhds_iff_ball.mpr
      refine ⟨ε, hε, ?_⟩
      intro q hq hv
      obtain ⟨hi, hm, heq⟩ := hs q hq hv
      have hne : q ≠ 0 := by intro hz; simpa [hz] using hi
      dsimp only [Φ]
      rw [RiemannBoundary.onePointLogHalfStrip_of_ne_zero stripLeft κ hne]
      exact ⟨RiemannBoundary.coe_mem_onePointDomain.mpr hm, (representative_on f hm).trans heq.symm⟩
    have ht := RiemannBoundary.tendsto_discHomeomorphInverse_of_boundary_chart
      (RiemannBoundary.onePointDomainDiscHomeomorph e) (transported_maps e f he).1
      (compactified_chart stripLeft κ W4W1.NativeIdealCusp.parameter_geometry.2.1).1 hd hdn hsource
    rw [RiemannBoundary.onePointLogHalfStrip_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [RiemannBoundary.discHomeomorphInverse_of_mem _ hy,
      RiemannBoundary.discHomeomorphInverse_of_mem _ hy]
    exact (transported_maps e f he).2 ⟨y, hy⟩

  have inverse_estimate (e : domain ≃ₜ Metric.ball (0 : ℂ) 1) (ζ : ℂ)
      (ht : Tendsto (fun y => ((RiemannBoundary.discHomeomorphInverse e y : ℂ) : OnePoint ℂ))
        (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 OnePoint.infty)) :
      ∀ K : Set ℂ, IsCompact K → ∃ ν > 0,
        ∀ y : Metric.ball (0 : ℂ) 1, ‖(y : ℂ) - ζ‖ < ν → (e.symm y : ℂ) ∉ K := by
    intro K hK
    have hev := ht.eventually (OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hK.isClosed, hK⟩)
    obtain ⟨ν, hν, hb⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hev)
    refine ⟨ν, hν, ?_⟩
    intro y hy
    have hm := hb y (by simpa only [Metric.mem_ball, dist_eq_norm] using hy) y.property
    rw [RiemannBoundary.discHomeomorphInverse_of_mem _ y.property] at hm
    rcases hm with ⟨z, hz, heq⟩ | hinf
    · have hez : z = (e.symm y : ℂ) := OnePoint.coe_injective heq
      exact hez ▸ hz
    · exact False.elim (OnePoint.coe_ne_infty _ hinf)

  have paired_from_germ (e : domain ≃ₜ Metric.ball (0 : ℂ) 1) (f H : ℂ → ℂ)
      (he : ∀ z : domain, f z = (e z : ℂ)) {ε : ℝ} (hε : 0 < ε)
      (ha : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
      (hu : Set.EqOn H (f ∘ L) (Metric.ball 0 ε ∩ {q : ℂ | 0 < q.im}))
      (hr : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε → ‖H (t : ℂ)‖ = 1)
      (hd : HasStrictDerivAt H (deriv H 0) 0) (hdn : deriv H 0 ≠ 0)
      (hs : ∀ q ∈ Metric.ball (0 : ℂ) ε, ‖H q‖ < 1 →
        0 < q.im ∧ L q ∈ domain ∧ H q = f (L q)) :
      ‖H 0‖ = 1 ∧
      Tendsto f (comap ((↑) : ℂ → OnePoint ℂ)
        (𝓝[RiemannBoundary.onePointDomain domain] OnePoint.infty)) (𝓝 (H 0)) ∧
      Tendsto (fun y => ((RiemannBoundary.discHomeomorphInverse e y : ℂ) : OnePoint ℂ))
        (𝓝[Metric.ball (0 : ℂ) 1] (H 0)) (𝓝 OnePoint.infty) ∧
      (∀ τ > 0, ∃ K : Set ℂ, IsCompact K ∧ ∀ z ∈ domain, z ∉ K → ‖f z - H 0‖ < τ) ∧
      (∀ K : Set ℂ, IsCompact K → ∃ ν > 0,
        ∀ y : Metric.ball (0 : ℂ) 1, ‖(y : ℂ) - H 0‖ < ν → (e.symm y : ℂ) ∉ K) := by
    have hfwd := forward_limit f H hε ha hu
    have hinv := inverse_limit e f H he hε hd hdn hs
    refine ⟨?_, hfwd.2, hinv, hfwd.1, inverse_estimate e (H 0) hinv⟩
    simpa only [Complex.ofReal_zero] using
      hr 0 (by simpa only [Complex.ofReal_zero] using Metric.mem_ball_self hε)
  -- A8b (P138–146): only now choose a native germ for the same original e/f.
  obtain ⟨ε, hε, _, H, _, ha, hu, _, hr, hd, hdn, _, _, _, hs⟩ :=
    W4W1.NativeIdealCusp.exists_reflected_germ e f he hf
  exact ⟨H 0, paired_from_germ e f H he hε ha hu hr hd hdn hs⟩

end W4W1.NativeIdealCusp
