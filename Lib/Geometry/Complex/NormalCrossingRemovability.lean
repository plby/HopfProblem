/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics
import Lib.Analysis.Calculus.ContDiff.ComplexBasic

/-!
# Continuous removability across a normal-crossing divisor

A continuous map between complex manifolds which is holomorphic off a closed set that is locally
a normal-crossing divisor `z₁ ⋯ z_k = 0` is holomorphic
(`RealizationFunctor.ComplexManifold.holomorphic_of_continuous_off_normalCrossing`).

The proof goes through Osgood's lemma in several variables: a continuous function on an open
subset of `ℂ × E` (with `E` finite-dimensional) which is holomorphic in each factor is complex
`C¹`. Indeed, by the Cauchy integral formula in the first variable it is a circle integral whose
integrand is differentiable in both variables with a derivative bounded by the Cauchy estimates
along complex lines, so it may be differentiated under the integral sign, and the derivative is
again continuous since the partial derivatives in the second factor are circle integrals of the
function along complex lines. By induction a continuous function on an open subset of `ℂᵈ`
holomorphic in each coordinate separately is complex `C¹`. Near the divisor, every coordinate
slice is a uniform limit of slices meeting the divisor in at most one point, where the
one-variable removable singularity theorem applies, so the function is holomorphic in each
coordinate separately.
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Filter Topology Manifold Metric MeasureTheory
open scoped ContDiff Real

universe u v w

namespace RealizationFunctor

namespace ComplexManifold

open ComplexGeometry

section Osgood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A circle integral depending continuously on a parameter is continuous in the parameter. -/
private theorem continuousOn_circleIntegral_param {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : X → ℂ → F} {S : Set X} {c : ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hg : ContinuousOn (fun p : X × ℂ => g p.1 p.2) (S ×ˢ sphere c ρ)) :
    ContinuousOn (fun x => ∮ t in C(c, ρ), g x t) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun x : S => ∫ θ in (0:ℝ)..2 * π, deriv (circleMap c ρ) θ • g x (circleMap c ρ θ)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hd : Continuous fun θ => deriv (circleMap c ρ) θ := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 ρ).mul continuous_const
  refine (hd.comp continuous_snd).smul ?_
  exact hg.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_circleMap c ρ).comp continuous_snd))
    fun p => ⟨p.1.property, circleMap_mem_sphere c hρ p.2⟩

/-- **Osgood's lemma** for a product: a continuous function on an open subset of `ℂ × E` which is
holomorphic in each factor separately is complex `C¹`. -/
private theorem contDiffOn_of_separately_prod {U : Set (ℂ × E)} (hU : IsOpen U) {f : ℂ × E → ℂ}
    (hc : ContinuousOn f U)
    (h₁ : ∀ p ∈ U, DifferentiableAt ℂ (fun z => f (z, p.2)) p.1)
    (h₂ : ∀ p ∈ U, DifferentiableAt ℂ (fun w => f (p.1, w)) p.2) :
    ContDiffOn ℂ 1 f U := by
  refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hp
  obtain ⟨a, b⟩ := p
  set r : ℝ := ε / 2 with hr_def
  have hr : 0 < r := by positivity
  have hmem : ∀ ξ ∈ closedBall a r, ∀ w ∈ ball b ε, (ξ, w) ∈ U := fun ξ hξ w hw =>
    hball (by
      rw [mem_ball, Prod.dist_eq]
      refine max_lt ((mem_closedBall.1 hξ).trans_lt (by linarith)) (mem_ball.1 hw))
  -- a bound for `f` on a compact neighbourhood
  have hK : IsCompact (closedBall a r ×ˢ closedBall b (3 * ε / 4)) :=
    (isCompact_closedBall a r).prod (isCompact_closedBall b _)
  have hKU : closedBall a r ×ˢ closedBall b (3 * ε / 4) ⊆ U := by
    rintro ⟨ξ, w⟩ ⟨hξ, hw⟩
    exact hmem ξ hξ w ((mem_closedBall.1 hw).trans_lt (by linarith))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  set M : ℝ := max C 0 with hM_def
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ ξ ∈ closedBall a r, ∀ w ∈ closedBall b (3 * ε / 4), ‖f (ξ, w)‖ ≤ M :=
    fun ξ hξ w hw => (hC _ ⟨hξ, hw⟩).trans (le_max_left _ _)
  -- the partial derivative in the second factor
  let D : ℂ → E → E →L[ℂ] ℂ := fun ξ w => fderiv ℂ (fun w' => f (ξ, w')) w
  have hslice : ∀ ξ ∈ closedBall a r, DifferentiableOn ℂ (fun w => f (ξ, w)) (ball b ε) :=
    fun ξ hξ w hw => (h₂ (ξ, w) (hmem ξ hξ w hw)).differentiableWithinAt
  have hline : ∀ w ∈ ball b (ε / 2), ∀ v : E, ∀ t : ℂ,
      ‖t‖ ≤ ε / (4 * (‖v‖ + 1)) → w + t • v ∈ closedBall b (3 * ε / 4) := by
    intro w hw v t ht
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hw
    have h1 : ‖w + t • v - b‖ ≤ ‖w - b‖ + ‖t‖ * ‖v‖ := by
      calc ‖w + t • v - b‖ = ‖(w - b) + t • v‖ := by abel_nf
        _ ≤ ‖w - b‖ + ‖t • v‖ := norm_add_le _ _
        _ = ‖w - b‖ + ‖t‖ * ‖v‖ := by rw [norm_smul]
    have h2 : ‖t‖ * ‖v‖ ≤ ε / 4 := by
      calc ‖t‖ * ‖v‖ ≤ ε / (4 * (‖v‖ + 1)) * (‖v‖ + 1) := by
            gcongr
            · linarith [norm_nonneg v]
        _ = ε / 4 := by field_simp
    linarith
  have hρpos : ∀ v : E, 0 < ε / (4 * (‖v‖ + 1)) := fun v => by positivity
  have hDformula : ∀ ξ ∈ closedBall a r, ∀ w ∈ ball b (ε / 2), ∀ v : E,
      D ξ w v = (2 * π * Complex.I)⁻¹ •
        ∮ t in C(0, ε / (4 * (‖v‖ + 1))), (1 / (t - 0) ^ 2) • f (ξ, w + t • v) := by
    intro ξ hξ w hw v
    exact _root_.ComplexManifold.fderiv_apply_eq_circleIntegral isOpen_ball (hslice ξ hξ)
      (hρpos v) fun t ht => mem_ball.2 ((mem_closedBall.1
        (hline w hw v t (mem_closedBall_zero_iff.1 ht))).trans_lt (by linarith))
  -- continuity of the partial derivative
  have hDcont : ContinuousOn (fun q : ℂ × E => D q.1 q.2) (closedBall a r ×ˢ ball b (ε / 2)) := by
    rw [continuousOn_clm_apply]
    intro v
    refine ContinuousOn.congr ?_ fun q hq => hDformula q.1 hq.1 q.2 hq.2 v
    refine (continuousOn_circleIntegral_param (F := ℂ)
      (g := fun (q : ℂ × E) (t : ℂ) => (1 / (t - 0) ^ 2) • f (q.1, q.2 + t • v))
      (hρpos v).le ?_).const_smul ((2 * π * Complex.I)⁻¹ : ℂ)
    refine ContinuousOn.smul (f := fun p : (ℂ × E) × ℂ => (1 / (p.2 - 0) ^ 2 : ℂ)) ?_ ?_
    · refine ContinuousOn.div continuousOn_const (by fun_prop) fun p hp => ?_
      have h1 : p.2 ≠ 0 := by
        have := hp.2
        rw [mem_sphere_zero_iff_norm] at this
        intro h0; rw [h0, norm_zero] at this; linarith [hρpos v]
      simpa using pow_ne_zero 2 h1
    · refine hc.comp (by fun_prop) fun p hp => ?_
      have ht : ‖p.2‖ ≤ ε / (4 * (‖v‖ + 1)) := by
        have := hp.2
        rw [mem_sphere_zero_iff_norm] at this
        exact this.le
      exact hmem _ hp.1.1 _ ((mem_closedBall.1 (hline _ hp.1.2 v _ ht)).trans_lt (by linarith))
  -- a bound for the partial derivative
  have hDbound : ∀ ξ ∈ closedBall a r, ∀ w ∈ ball b (ε / 2), ‖D ξ w‖ ≤ 8 * M / ε := by
    intro ξ hξ w hw
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
    rw [hDformula ξ hξ w hw v, hv]
    set ρ := ε / (4 * (1 + 1)) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hint : ‖∮ t in C(0, ρ), (1 / (t - 0) ^ 2) • f (ξ, w + t • v)‖ ≤ 2 * π * ρ * (1 / ρ ^ 2 * M) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hρ0.le fun t ht => ?_
      have htn : ‖t‖ = ρ := by simpa using ht
      have hfw : ‖f (ξ, w + t • v)‖ ≤ M := hM ξ hξ _ (hline w hw v t (by rw [htn, hv]))
      rw [norm_smul, norm_div, norm_one, norm_pow, sub_zero, htn]
      gcongr
    rw [norm_smul]
    have h2 : ‖((2 * π * Complex.I)⁻¹ : ℂ)‖ = (2 * π)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_two, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [h2]
    calc (2 * π)⁻¹ * ‖∮ t in C(0, ρ), (1 / (t - 0) ^ 2) • f (ξ, w + t • v)‖
        ≤ (2 * π)⁻¹ * (2 * π * ρ * (1 / ρ ^ 2 * M)) := by gcongr
      _ = 8 * M / ε := by
        rw [hρ]; field_simp; ring
  -- the integrand of the Cauchy formula and its derivative
  let c : ℝ → ℂ := circleMap a r
  have hc_mem : ∀ θ, c θ ∈ closedBall a r := fun θ => circleMap_mem_closedBall a hr.le θ
  have hc_norm : ∀ θ, ‖c θ - a‖ = r := fun θ => by
    simp [c, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
  set V : Set (ℂ × E) := ball a (r / 2) ×ˢ ball b (ε / 2) with hV_def
  have hVo : IsOpen V := isOpen_ball.prod isOpen_ball
  have hVsub : ∀ q ∈ V, q.2 ∈ ball b ε := fun q hq =>
    (ball_subset_ball (by linarith)) hq.2
  have hfar : ∀ θ, ∀ q ∈ V, r / 2 ≤ ‖c θ - q.1‖ := by
    intro θ q hq
    have h1 := hc_norm θ
    have h2 : ‖q.1 - a‖ < r / 2 := by simpa [dist_eq_norm] using hq.1
    have h3 : ‖c θ - a‖ ≤ ‖c θ - q.1‖ + ‖q.1 - a‖ := by
      calc ‖c θ - a‖ = ‖(c θ - q.1) + (q.1 - a)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hne : ∀ θ, ∀ q ∈ V, c θ - q.1 ≠ 0 := fun θ q hq h => by
    have := hfar θ q hq
    rw [h, norm_zero] at this
    linarith
  let G : ℂ × E → ℝ → ℂ := fun q θ => deriv c θ • ((c θ - q.1)⁻¹ • f (c θ, q.2))
  let G' : ℂ × E → ℝ → ℂ × E →L[ℂ] ℂ := fun q θ => deriv c θ •
    ((c θ - q.1)⁻¹ • (D (c θ) q.2).comp (ContinuousLinearMap.snd ℂ ℂ E) +
      f (c θ, q.2) • ((((c θ - q.1) ^ 2)⁻¹ : ℂ) • ContinuousLinearMap.fst ℂ ℂ E))
  have hcont_dc : Continuous (deriv c) := by
    show Continuous fun θ => deriv (circleMap a r) θ
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hdc_norm : ∀ θ, ‖deriv c θ‖ = r := fun θ => by
    simp [c, deriv_circleMap, norm_circleMap_zero, abs_of_pos hr]
  have hG_diff : ∀ θ, ∀ q ∈ V, HasFDerivAt (fun q => G q θ) (G' q θ) q := by
    intro θ q hq
    have hz : HasDerivAt (fun z : ℂ => (c θ - z)⁻¹) (((c θ - q.1) ^ 2)⁻¹) q.1 := by
      have h1 : HasDerivAt (fun z : ℂ => c θ - z) (-1) q.1 := by
        simpa using (hasDerivAt_id q.1).const_sub (c θ)
      have h2 := (hasDerivAt_inv (hne θ q hq)).comp q.1 h1
      have e : (-((c θ - q.1) ^ 2)⁻¹) * (-1) = ((c θ - q.1) ^ 2)⁻¹ := by ring
      rw [e] at h2
      exact h2
    have hu : HasFDerivAt (fun q : ℂ × E => (c θ - q.1)⁻¹)
        ((((c θ - q.1) ^ 2)⁻¹ : ℂ) • ContinuousLinearMap.fst ℂ ℂ E) q := by
      exact hz.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℂ) (p := q))
    have hv : HasFDerivAt (fun q : ℂ × E => f (c θ, q.2))
        ((D (c θ) q.2).comp (ContinuousLinearMap.snd ℂ ℂ E)) q := by
      have h1 : HasFDerivAt (fun w => f (c θ, w)) (D (c θ) q.2) q.2 :=
        (h₂ (c θ, q.2) (hmem _ (hc_mem θ) _ (hVsub q hq))).hasFDerivAt
      exact h1.comp q (hasFDerivAt_snd (𝕜 := ℂ) (p := q))
    exact (hu.mul hv).const_smul (deriv c θ)
  have hD_circle : Continuous fun p : V × ℝ => D (c p.2) p.1.val.2 :=
    hDcont.comp_continuous ((continuous_circleMap a r).comp continuous_snd |>.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
      fun p => ⟨hc_mem p.2, p.1.property.2⟩
  have hf_circle : Continuous fun p : V × ℝ => f (c p.2, p.1.val.2) :=
    hc.comp_continuous ((continuous_circleMap a r).comp continuous_snd |>.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
      fun p => hmem _ (hc_mem p.2) _ (hVsub _ p.1.property)
  have hinv_cont : Continuous fun p : V × ℝ => (c p.2 - p.1.val.1)⁻¹ :=
    (((continuous_circleMap a r).comp continuous_snd).sub
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).inv₀
      fun p => hne p.2 p.1.val p.1.property
  have hG'_cont : Continuous fun p : V × ℝ => G' p.1.val p.2 := by
    refine (hcont_dc.comp continuous_snd).smul (Continuous.add ?_ ?_)
    · exact hinv_cont.smul ((ContinuousLinearMap.compL ℂ (ℂ × E) E ℂ).flip
        (ContinuousLinearMap.snd ℂ ℂ E) |>.continuous.comp hD_circle)
    · have h3 : Continuous fun p : V × ℝ => (((c p.2 - p.1.val.1) ^ 2)⁻¹ : ℂ) := by
        refine (hinv_cont.pow 2).congr fun p => ?_
        simp [inv_pow]
      exact hf_circle.smul (h3.smul (continuous_const (y := ContinuousLinearMap.fst ℂ ℂ E)))
  have hG_cont : ∀ q ∈ V, Continuous (G q) := by
    intro q hq
    have h1 := hf_circle.comp (Continuous.prodMk (continuous_const (y := (⟨q, hq⟩ : V)))
      continuous_id)
    have h2 := hinv_cont.comp (Continuous.prodMk (continuous_const (y := (⟨q, hq⟩ : V)))
      continuous_id)
    exact hcont_dc.smul (h2.smul h1)
  set B : ℝ := r * (2 / r * (8 * M / ε) + M * (4 / r ^ 2)) with hB
  have hG'_bound : ∀ θ, ∀ q ∈ V, ‖G' q θ‖ ≤ B := by
    intro θ q hq
    have hinvb : ‖(c θ - q.1)⁻¹‖ ≤ 2 / r := by
      rw [norm_inv]
      rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) (hfar θ q hq)) (by positivity)]
      calc (2 / r)⁻¹ = r / 2 := by rw [inv_div]
        _ ≤ ‖c θ - q.1‖ := hfar θ q hq
    have hinv2 : ‖(((c θ - q.1) ^ 2)⁻¹ : ℂ)‖ ≤ 4 / r ^ 2 := by
      rw [norm_inv, norm_pow]
      have h0 : 0 < ‖c θ - q.1‖ := lt_of_lt_of_le (by positivity) (hfar θ q hq)
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      calc (4 / r ^ 2)⁻¹ = (r / 2) ^ 2 := by field_simp; ring
        _ ≤ ‖c θ - q.1‖ ^ 2 := by gcongr; exact hfar θ q hq
    have hDq : ‖D (c θ) q.2‖ ≤ 8 * M / ε := hDbound _ (hc_mem θ) _ hq.2
    have hfq : ‖f (c θ, q.2)‖ ≤ M := hM _ (hc_mem θ) _
      ((mem_ball.1 hq.2).le.trans (by linarith) |> mem_closedBall.2)
    have hsnd : ‖(D (c θ) q.2).comp (ContinuousLinearMap.snd ℂ ℂ E)‖ ≤ 8 * M / ε :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by
          calc ‖D (c θ) q.2‖ * ‖ContinuousLinearMap.snd ℂ ℂ E‖ ≤ ‖D (c θ) q.2‖ * 1 := by
                gcongr; exact ContinuousLinearMap.norm_snd_le ℂ ℂ E
            _ ≤ 8 * M / ε := by rw [mul_one]; exact hDq)
    have hfst : ‖(((c θ - q.1) ^ 2)⁻¹ : ℂ) • ContinuousLinearMap.fst ℂ ℂ E‖ ≤ 4 / r ^ 2 := by
      rw [norm_smul]
      calc ‖(((c θ - q.1) ^ 2)⁻¹ : ℂ)‖ * ‖ContinuousLinearMap.fst ℂ ℂ E‖
          ≤ 4 / r ^ 2 * 1 := by
            gcongr
            exact ContinuousLinearMap.norm_fst_le ℂ ℂ E
        _ = 4 / r ^ 2 := mul_one _
    have hA : ‖(c θ - q.1)⁻¹ • (D (c θ) q.2).comp (ContinuousLinearMap.snd ℂ ℂ E)‖ ≤
        2 / r * (8 * M / ε) := by
      rw [norm_smul]; gcongr
    have hB' : ‖f (c θ, q.2) • ((((c θ - q.1) ^ 2)⁻¹ : ℂ) • ContinuousLinearMap.fst ℂ ℂ E)‖ ≤
        M * (4 / r ^ 2) := by
      rw [norm_smul]; gcongr
    calc ‖G' q θ‖ = ‖deriv c θ‖ * ‖(c θ - q.1)⁻¹ • (D (c θ) q.2).comp (ContinuousLinearMap.snd ℂ ℂ E) +
          f (c θ, q.2) • ((((c θ - q.1) ^ 2)⁻¹ : ℂ) • ContinuousLinearMap.fst ℂ ℂ E)‖ := norm_smul _ _
      _ ≤ r * (2 / r * (8 * M / ε) + M * (4 / r ^ 2)) := by
          rw [hdc_norm]
          gcongr
          exact (norm_add_le _ _).trans (add_le_add hA hB')
  -- differentiation under the integral sign
  have hΦ : ∀ q₀ ∈ V, HasFDerivAt (fun q => ∫ θ in (0 : ℝ)..2 * π, G q θ)
      (∫ θ in (0 : ℝ)..2 * π, G' q₀ θ) q₀ := by
    intro q₀ hq₀
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℂ) (s := V) (bound := fun _ => B) (hVo.mem_nhds hq₀) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Filter.eventually_of_mem (hVo.mem_nhds hq₀) fun q hq => (hG_cont q hq).aestronglyMeasurable
    · exact (hG_cont q₀ hq₀).intervalIntegrable _ _
    · have : Continuous (G' q₀) :=
        hG'_cont.comp (Continuous.prodMk continuous_const continuous_id : Continuous fun θ : ℝ =>
          ((⟨q₀, hq₀⟩ : V), θ))
      exact this.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun θ _ q hq => hG'_bound θ q hq
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun θ _ q hq => hG_diff θ q hq
  have hΦ_cont : ContinuousOn (fun q => ∫ θ in (0 : ℝ)..2 * π, G' q θ) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : V) θ => G' q θ) hG'_cont 0 (2 * π)
  have hΦ_C1 : ContDiffOn ℂ 1 (fun q => ∫ θ in (0 : ℝ)..2 * π, G q θ) V := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
      contDiffOn_succ_iff_fderiv_of_isOpen hVo]
    refine ⟨fun q hq => (hΦ q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hΦ_cont.congr fun q hq => (hΦ q hq).fderiv
  -- the Cauchy formula in the first variable
  have hcauchy : ∀ q ∈ V, f q = (2 * π * Complex.I)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, G q θ := by
    intro q hq
    have hd : DifferentiableOn ℂ (fun ξ => f (ξ, q.2)) (closedBall a r) := fun ξ hξ =>
      (h₁ (ξ, q.2) (hmem ξ hξ _ (hVsub q hq))).differentiableWithinAt
    have hq1 : q.1 ∈ ball a r := (ball_subset_ball (by linarith)) hq.1
    have := hd.circleIntegral_sub_inv_smul hq1
    change f q = (2 * π * Complex.I)⁻¹ • ∮ ξ in C(a, r), (ξ - q.1)⁻¹ • f (ξ, q.2)
    rw [this, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]
  refine ⟨V, hVo, ⟨mem_ball_self (by positivity), mem_ball_self (by positivity)⟩, ?_⟩
  refine ((hΦ_C1.const_smul ((2 * π * Complex.I)⁻¹ : ℂ)).mono inter_subset_right).congr
    fun q hq => ?_
  exact hcauchy q hq.2

/-- The splitting `ℂᵈ⁺¹ ≅ ℂ × ℂᵈ` off the first coordinate. -/
private def splitFirst (d : ℕ) : (Fin (d + 1) → ℂ) ≃L[ℂ] ℂ × (Fin d → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z 0, Fin.tail z)
      invFun := fun p => Fin.cons p.1 p.2
      map_add' := fun z w => rfl
      map_smul' := fun a z => rfl
      left_inv := fun z => Fin.cons_self_tail z
      right_inv := fun p => by simp }

/-- **Osgood's lemma**: a continuous function on an open subset of `ℂᵈ` which is holomorphic in
each coordinate separately is complex `C¹`. -/
private theorem contDiffOn_of_separately_pi : ∀ (d : ℕ) {U : Set (Fin d → ℂ)}, IsOpen U →
    ∀ {f : (Fin d → ℂ) → ℂ}, ContinuousOn f U →
    (∀ z ∈ U, ∀ i, DifferentiableAt ℂ (fun t => f (Function.update z i t)) (z i)) →
    ContDiffOn ℂ 1 f U := by
  intro d
  induction d with
  | zero =>
    intro U hU f _ _
    have hf : f = fun _ => f 0 := funext fun z => congrArg f (Subsingleton.elim z 0)
    rw [hf]
    exact contDiffOn_const
  | succ d ih =>
    intro U hU f hc hsep
    set e := splitFirst d
    set g : ℂ × (Fin d → ℂ) → ℂ := f ∘ e.symm
    set U' := e.symm ⁻¹' U
    have hU' : IsOpen U' := hU.preimage e.symm.continuous
    have hg : ContDiffOn ℂ 1 g U' := by
      refine contDiffOn_of_separately_prod hU' (hc.comp e.symm.continuous.continuousOn fun _ h => h)
        (fun p hp => ?_) (fun p hp => ?_)
      · have h := hsep (Fin.cons p.1 p.2) hp 0
        simp only [Fin.update_cons_zero, Fin.cons_zero] at h
        exact h
      · let Up : Set (Fin d → ℂ) := {w | (Fin.cons p.1 w : Fin (d + 1) → ℂ) ∈ U}
        have hUp : IsOpen Up := hU.preimage (by fun_prop)
        have hpUp : p.2 ∈ Up := hp
        have hcUp : ContinuousOn (fun w => f (Fin.cons p.1 w)) Up :=
          hc.comp (by fun_prop) fun _ h => h
        have hsepUp : ∀ w ∈ Up, ∀ j, DifferentiableAt ℂ
            (fun t => f (Fin.cons p.1 (Function.update w j t))) (w j) := by
          intro w hw j
          have h := hsep (Fin.cons p.1 w) hw j.succ
          simp only [Fin.cons_succ] at h
          simpa only [Fin.cons_update] using h
        have := ih hUp hcUp hsepUp
        exact (this.differentiableOn one_ne_zero).differentiableAt (hUp.mem_nhds hpUp)
    have heq : f = g ∘ e := funext fun z => by simp [g]
    rw [heq]
    exact hg.comp_continuousLinearMap (e : (Fin (d + 1) → ℂ) →L[ℂ] ℂ × (Fin d → ℂ)) |>.mono
      fun z hz => by simpa [U'] using hz

end Osgood

section Removability

/-- The coordinate line through a point is affine. -/
private theorem differentiable_update {d : ℕ} (v : Fin d → ℂ) (j : Fin d) :
    Differentiable ℂ (fun t : ℂ => Function.update v j t) := by
  have he : (fun t : ℂ => Function.update v j t) = fun t => v + (t - v j) • Pi.single j 1 := by
    funext t
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update_of_ne hi, Pi.single_apply, hi]
  rw [he]
  fun_prop

/-- A continuous function on an open subset of `ℂᵈ`, holomorphic off the divisor
`z₀ ⋯ z_{k-1} = 0`, is complex `C¹`. -/
private theorem contDiffOn_of_continuous_off_crossing {d k : ℕ} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) {g : (Fin d → ℂ) → ℂ} (hc : ContinuousOn g U)
    (hd : ∀ w ∈ U, (∏ i : Fin d with i.val < k, w i) ≠ 0 → DifferentiableAt ℂ g w) :
    ContDiffOn ℂ 1 g U := by
  refine contDiffOn_of_separately_pi d hU hc fun w hw j => ?_
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU w hw
  set δ : ℝ := ε / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hKU : closedBall w (2 * δ) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hball
  -- the shifted points
  let ws : ℂ → Fin d → ℂ := fun s i => if i ≠ j ∧ i.val < k ∧ w i = 0 then s else w i
  have hws0 : ws 0 = w := by
    funext i
    simp only [ws]
    split_ifs with h
    · exact h.2.2.symm
    · rfl
  let h : ℂ → ℂ → ℂ := fun s t => g (Function.update (ws s) j t)
  have hdist : ∀ s t, dist (Function.update (ws s) j t) (Function.update w j t) ≤ ‖s‖ := by
    intro s t
    refine (dist_pi_le_iff (norm_nonneg s)).2 fun i => ?_
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      simp only [ws]
      split_ifs with h'
      · rw [h'.2.2, dist_zero_right]
      · simp
  have hin : ∀ s, ‖s‖ < δ → ∀ t ∈ ball (w j) δ,
      Function.update (ws s) j t ∈ closedBall w (2 * δ) := by
    intro s hs t ht
    rw [mem_closedBall]
    calc dist (Function.update (ws s) j t) w
        ≤ dist (Function.update (ws s) j t) (Function.update w j t) + dist (Function.update w j t) w :=
          dist_triangle _ _ _
      _ ≤ ‖s‖ + dist t (w j) := by
          gcongr
          · exact hdist s t
          · refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
            by_cases hi : i = j
            · subst hi; simp
            · simp [Function.update_of_ne hi]
      _ ≤ 2 * δ := by
          have := mem_ball.1 ht
          linarith [this, hs]
  have hcont_h : ∀ s, ‖s‖ < δ → ContinuousOn (h s) (ball (w j) δ) := by
    intro s hs
    exact hc.comp (differentiable_update (ws s) j).continuous.continuousOn
      fun t ht => hKU (hin s hs t ht)
  have hdiff_h : ∀ s, s ≠ 0 → ‖s‖ < δ → DifferentiableOn ℂ (h s) (ball (w j) δ) := by
    intro s hs0 hs
    have hoff : ∀ t ∈ ball (w j) δ, t ≠ 0 → DifferentiableAt ℂ (h s) t := by
      intro t ht ht0
      have hprod : (∏ i : Fin d with i.val < k, Function.update (ws s) j t i) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
        by_cases hij : i = j
        · subst hij; simpa using ht0
        · rw [Function.update_of_ne hij]
          simp only [ws]
          split_ifs with h'
          · exact hs0
          · intro h0
            exact h' ⟨hij, (Finset.mem_filter.1 hi).2, h0⟩
      exact (hd _ (hKU (hin s hs t ht)) hprod).comp t (differentiable_update (ws s) j t)
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hN : ball (w j) δ ∈ 𝓝 (0:ℂ) := isOpen_ball.mem_nhds ht
      have hD : DifferentiableOn ℂ (h s) (ball (w j) δ \ {0}) := fun t' ht' =>
        (hoff t' ht'.1 ht'.2).differentiableWithinAt
      have hC : ContinuousAt (h s) 0 := (hcont_h s hs).continuousAt hN
      exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hN).1 ⟨hD, hC⟩ 0 ht
    · exact (hoff t ht ht0).differentiableWithinAt
  -- uniform convergence of the slices
  have hunif : TendstoUniformlyOn h (h 0) (𝓝[≠] (0:ℂ)) (ball (w j) δ) := by
    have hK : IsCompact (closedBall w (2 * δ)) := isCompact_closedBall w _
    have huc := hK.uniformContinuousOn_of_continuous (hc.mono hKU)
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨μ, hμ, hμη⟩ := huc η hη
    have hev : ∀ᶠ s in 𝓝[≠] (0:ℂ), ‖s‖ < min μ δ := by
      have : ∀ᶠ s in 𝓝 (0:ℂ), ‖s‖ < min μ δ :=
        Filter.mem_of_superset (ball_mem_nhds (0:ℂ) (lt_min hμ hδ0))
          fun s hs => mem_ball_zero_iff.1 hs
      exact nhdsWithin_le_nhds this
    filter_upwards [hev] with s hs t ht
    have hs1 : ‖s‖ < μ := hs.trans_le (min_le_left _ _)
    have hs2 : ‖s‖ < δ := hs.trans_le (min_le_right _ _)
    have h1 := hin 0 (by simpa using hδ0) t ht
    have h2 := hin s hs2 t ht
    change dist (g (Function.update (ws 0) j t)) (g (Function.update (ws s) j t)) < η
    refine hμη _ h1 _ h2 ?_
    rw [hws0, dist_comm]
    exact (hdist s t).trans_lt hs1
  have hlim : DifferentiableOn ℂ (h 0) (ball (w j) δ) := by
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball
    have hev : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 ∧ ‖s‖ < δ := by
      refine (eventually_mem_nhdsWithin).and ?_
      exact nhdsWithin_le_nhds (Filter.mem_of_superset (ball_mem_nhds (0:ℂ) hδ0)
        fun s hs => mem_ball_zero_iff.1 hs)
    filter_upwards [hev] with s hs
    exact hdiff_h s hs.1 hs.2
  have h0eq : h 0 = fun t => g (Function.update w j t) := by
    funext t; simp only [h, hws0]
  rw [← h0eq]
  exact hlim.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ0))

end Removability

/-- A continuous map between complex manifolds which is holomorphic off a closed set that is
locally a normal-crossing divisor `z₀ ⋯ z_{k-1} = 0` in holomorphic charts is holomorphic. -/
theorem holomorphic_of_continuous_off_normalCrossing
    {d e : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (a : Atlas (Fin d → ℂ) M) (b : Atlas (Fin e → ℂ) N)
    (Z : Set M) (hZ : IsClosed Z)
    (hcross : ∀ x ∈ Z, ∃ φ : OpenPartialHomeomorph M (Fin d → ℂ),
      x ∈ φ.source ∧ ∃ k : ℕ, 0 < k ∧ k ≤ d ∧
        HolOn a.charts (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) φ φ.source ∧
        HolOn (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) a.charts φ.symm φ.target ∧
        ∀ y ∈ φ.source, y ∈ Z ↔ ∏ i : Fin d with i.val < k, φ y i = 0)
    (f : M → N) (hf : Continuous f)
    (hhol : HolOn a.charts b.charts f Zᶜ) :
    Hol a.charts b.charts f := by
  letI := a.charts
  haveI := a.manifold
  letI := b.charts
  haveI := b.manifold
  intro x
  by_cases hx : x ∈ Z
  · obtain ⟨φ, hxφ, k, -, -, hφ, hφs, hZφ⟩ := hcross x hx
    have hφ' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ φ.source := hφ
    have hφs' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ.symm φ.target := hφs
    have hhol' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) 1 f Zᶜ := hhol
    set ψ := chartAt (Fin e → ℂ) (f x)
    set W : Set (Fin d → ℂ) := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source) with hW_def
    have hWo : IsOpen W := φ.isOpen_inter_preimage_symm (ψ.open_source.preimage hf)
    have hxW : φ x ∈ W := ⟨φ.map_source hxφ, by
      simp only [Set.mem_preimage, φ.left_inv hxφ]; exact mem_chart_source _ _⟩
    let G : (Fin d → ℂ) → (Fin e → ℂ) := fun y => ψ (f (φ.symm y))
    have hGc : ContinuousOn G W := by
      refine ψ.continuousOn.comp
        (hf.comp_continuousOn (φ.continuousOn_symm.mono fun y hy => hy.1)) fun y hy => hy.2
    have hGd : ∀ y ∈ W, (∏ i : Fin d with i.val < k, y i) ≠ 0 →
        ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) 1 G y := by
      intro y hy hprod
      have hys : φ.symm y ∈ φ.source := φ.map_target hy.1
      have hyZ : φ.symm y ∉ Z := by
        intro hz
        exact hprod (by rw [← φ.right_inv hy.1]; exact (hZφ _ hys).1 hz)
      have h1 := hφs'.contMDiffAt (φ.open_target.mem_nhds hy.1)
      have h2 := hhol'.contMDiffAt (hZ.isOpen_compl.mem_nhds hyZ)
      have h3 := (contMDiffOn_chart (I := 𝓘(ℂ, Fin e → ℂ)) (n := 1) (x := f x)).contMDiffAt
        (ψ.open_source.mem_nhds hy.2)
      exact h3.comp y (h2.comp y h1)
    have hGC1 : ContDiffOn ℂ 1 G W := by
      refine contDiffOn_pi.2 fun m => ?_
      refine contDiffOn_of_continuous_off_crossing (k := k) hWo
        ((continuous_apply m).comp_continuousOn hGc) fun y hy hprod => ?_
      have := (contMDiffAt_iff_contDiffAt.1 (hGd y hy hprod)).differentiableAt one_ne_zero
      exact (differentiable_apply m).differentiableAt.comp y this
    have hGat : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) 1 G (φ x) :=
      (hGC1.contDiffAt (hWo.mem_nhds hxW)).contMDiffAt
    have hψs : ContMDiffAt 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin e → ℂ) 1 ψ.symm (G (φ x)) := by
      have hmem : G (φ x) ∈ ψ.target := by
        simp only [G, φ.left_inv hxφ]
        exact ψ.map_source (mem_chart_source _ _)
      exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, Fin e → ℂ)) (n := 1) (x := f x)).contMDiffAt
        (ψ.open_target.mem_nhds hmem)
    have hcomp := hψs.comp x (hGat.comp x (hφ'.contMDiffAt (φ.open_source.mem_nhds hxφ)))
    refine hcomp.congr_of_eventuallyEq ?_
    have hN : φ.source ∩ f ⁻¹' ψ.source ∈ 𝓝 x :=
      (φ.open_source.inter (ψ.open_source.preimage hf)).mem_nhds ⟨hxφ, mem_chart_source _ _⟩
    filter_upwards [hN] with y hy
    simp only [Function.comp_apply, G, φ.left_inv hy.1]
    exact (ψ.left_inv hy.2).symm
  · exact (hhol x hx).contMDiffAt (hZ.isOpen_compl.mem_nhds hx)

end ComplexManifold

end RealizationFunctor
