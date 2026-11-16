/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics
import Lib.Analysis.Calculus.ContDiff.ComplexBasic
import Lib.Analysis.Complex.Osgood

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
