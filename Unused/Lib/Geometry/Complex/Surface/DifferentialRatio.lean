/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.Surface.DifferentialRatio
noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace ComplexGeometry
universe u

/-- A holomorphic map of the plane at a point, in the model charts, is analytic there. -/
private theorem chain_analytic {g : ℂ → ℂ} {z : ℂ}
    (hg : ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 g z) :
    AnalyticAt ℂ g z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (((contMDiffAt_iff_contDiffAt.mp hg).eventually (by norm_num)).mono
      fun _ hw => hw.differentiableAt one_ne_zero)

/-- Chain rule for ratios of differentials: if `H` is invariant and `t` transforms by an analytic
germ `F` under a local biholomorphism `e`, then the differential ratio `K = dt/dH` transforms by
`F'(t)`, as an equality of germs off the point. -/
theorem differentialRatio_chain {X : Type u} [TopologicalSpace X]
    (a : ComplexGeometry.Atlas ℂ X) (t H K : X → ℂ)
    (e : OpenPartialHomeomorph X X) (x : X) (hx : x ∈ e.source)
    (ht : ComplexGeometry.HolOn a.charts
      ComplexGeometry.complexCharts t (e.source ∪ e.target))
    (hH : ComplexGeometry.HolOn a.charts
      ComplexGeometry.complexCharts H (e.source ∪ e.target))
    (he : ComplexGeometry.HolOn a.charts a.charts e e.source)
    (he_inv : ComplexGeometry.HolOn a.charts a.charts e.symm e.target)
    (hKx : ∀ c : ComplexGeometry.CenteredCurveChart a x,
      (K ∘ c.chart.symm) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z => deriv (t ∘ c.chart.symm) z / deriv (H ∘ c.chart.symm) z))
    (hKex : ∀ c : ComplexGeometry.CenteredCurveChart a (e x),
      (K ∘ c.chart.symm) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z => deriv (t ∘ c.chart.symm) z / deriv (H ∘ c.chart.symm) z))
    (F : ℂ → ℂ) (hF : AnalyticAt ℂ F (t x))
    (hHe : (H ∘ e) =ᶠ[𝓝 x] H) (hte : (t ∘ e) =ᶠ[𝓝 x] (F ∘ t)) :
    (fun y => K (e y)) =ᶠ[𝓝[≠] x] (fun y => deriv F (t y)*K y) := by
  let := a.charts
  obtain ⟨c⟩ := centeredCurveChart_exists a x
  obtain ⟨d⟩ := centeredCurveChart_exists a (e x)
  have hex : e x ∈ e.target := e.map_source hx
  have h0c : (0 : ℂ) ∈ c.chart.target := c.center ▸ c.chart.map_source c.mem_source
  have h0d : (0 : ℂ) ∈ d.chart.target := d.center ▸ d.chart.map_source d.mem_source
  have hc0 : c.chart.symm 0 = x := by rw [← c.center, c.chart.left_inv c.mem_source]
  have hd0 : d.chart.symm 0 = e x := by rw [← d.center, d.chart.left_inv d.mem_source]
  have hU : IsOpen (e.source ∪ e.target) := e.open_source.union e.open_target
  -- holomorphy at the relevant points
  have htx := ht.contMDiffAt (hU.mem_nhds (Or.inl hx))
  have htex := ht.contMDiffAt (hU.mem_nhds (Or.inr hex))
  have hHx := hH.contMDiffAt (hU.mem_nhds (Or.inl hx))
  have hHex := hH.contMDiffAt (hU.mem_nhds (Or.inr hex))
  have heAt := he.contMDiffAt (e.open_source.mem_nhds hx)
  have heInv := he_inv.contMDiffAt (e.open_target.mem_nhds hex)
  have hcs := c.inverse_holomorphic.contMDiffAt (c.chart.open_target.mem_nhds h0c)
  have hds := d.inverse_holomorphic.contMDiffAt (d.chart.open_target.mem_nhds h0d)
  have hcAt := c.holomorphic.contMDiffAt (c.chart.open_source.mem_nhds c.mem_source)
  have hdAt := d.holomorphic.contMDiffAt (d.chart.open_source.mem_nhds d.mem_source)
  -- the local functions
  set T : ℂ → ℂ := t ∘ c.chart.symm with hT
  set Hc : ℂ → ℂ := H ∘ c.chart.symm with hHc
  set Td : ℂ → ℂ := t ∘ d.chart.symm with hTd
  set Hd : ℂ → ℂ := H ∘ d.chart.symm with hHd
  set ζ : ℂ → ℂ := fun z => d.chart (e (c.chart.symm z)) with hζ
  set η : ℂ → ℂ := fun w => c.chart (e.symm (d.chart.symm w)) with hη
  have hTa : AnalyticAt ℂ T 0 := chain_analytic (htx.comp_of_eq hcs hc0)
  have hHca : AnalyticAt ℂ Hc 0 := chain_analytic (hHx.comp_of_eq hcs hc0)
  have hTda : AnalyticAt ℂ Td 0 := chain_analytic (htex.comp_of_eq hds hd0)
  have hHda : AnalyticAt ℂ Hd 0 := chain_analytic (hHex.comp_of_eq hds hd0)
  have hecs : e (c.chart.symm 0) = e x := by rw [hc0]
  have hζa : AnalyticAt ℂ ζ 0 :=
    chain_analytic (hdAt.comp_of_eq (heAt.comp_of_eq hcs hc0) hecs)
  have hηs : e.symm (d.chart.symm 0) = x := by rw [hd0, e.left_inv hx]
  have hηa : AnalyticAt ℂ η 0 :=
    chain_analytic (hcAt.comp_of_eq (heInv.comp_of_eq hds hd0) hηs)
  have hζ0 : ζ 0 = 0 := by simp only [hζ, hc0, d.center]
  have hη0 : η 0 = 0 := by simp only [hη, hηs, c.center]
  -- continuity of the inverse chart of `c` at zero
  have hcsc : Tendsto c.chart.symm (𝓝 0) (𝓝 x) := by
    simpa only [hc0] using hcs.continuousAt.tendsto
  have hζc : Tendsto ζ (𝓝 0) (𝓝 0) := by simpa only [hζ0] using hζa.continuousAt.tendsto
  have hTc : Tendsto T (𝓝 0) (𝓝 (t x)) := by
    have := hTa.continuousAt.tendsto
    simpa only [hT, Function.comp_apply, hc0] using this
  have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), c.chart.symm z ∈ e.source := hcsc.eventually
    (e.open_source.mem_nhds hx)
  have hdsrc : ∀ᶠ z in 𝓝 (0 : ℂ), e (c.chart.symm z) ∈ d.chart.source := by
    have h1 : Tendsto (fun z => e (c.chart.symm z)) (𝓝 0) (𝓝 (e x)) := by
      have := (heAt.comp_of_eq hcs hc0).continuousAt.tendsto
      rw [Function.comp_apply, hc0] at this
      exact this
    exact h1.eventually (d.chart.open_source.mem_nhds d.mem_source)
  have hctgt : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ c.chart.target := c.chart.open_target.mem_nhds h0c
  -- `η` is a left inverse of `ζ`
  have hleft : ∀ᶠ z in 𝓝 (0 : ℂ), η (ζ z) = z := by
    filter_upwards [hsrc, hdsrc, hctgt] with z h1 h2 h3
    simp only [hη, hζ]
    rw [d.chart.left_inv h2, e.left_inv h1, c.chart.right_inv h3]
  have hζd : deriv ζ 0 ≠ 0 := by
    have hcomp : HasDerivAt (η ∘ ζ) (deriv η (ζ 0) * deriv ζ 0) 0 := by
      have hηd : HasDerivAt η (deriv η (ζ 0)) (ζ 0) := by
        rw [hζ0]; exact hηa.differentiableAt.hasDerivAt
      exact hηd.comp 0 hζa.differentiableAt.hasDerivAt
    have hid : HasDerivAt (η ∘ ζ) 1 0 :=
      (hasDerivAt_id 0).congr_of_eventuallyEq (hleft.mono fun z hz => by simpa using hz)
    have h1 := hcomp.unique hid
    intro h
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  have hζd' : ∀ᶠ z in 𝓝 (0 : ℂ), deriv ζ z ≠ 0 :=
    hζa.deriv.continuousAt.eventually_ne hζd
  have hζne : ∀ᶠ z in 𝓝 (0 : ℂ), ζ z = 0 → z = 0 := by
    filter_upwards [hleft] with z hz h
    rw [← hz, h, hη0]
  -- the two transformation laws in the charts
  have hHrel : (Hd ∘ ζ) =ᶠ[𝓝 (0 : ℂ)] Hc := by
    filter_upwards [hsrc, hdsrc, hcsc.eventually hHe] with z h1 h2 h3
    simp only [hHd, hHc, hζ, Function.comp_apply] at h3 ⊢
    rw [d.chart.left_inv h2, h3]
  have htrel : (Td ∘ ζ) =ᶠ[𝓝 (0 : ℂ)] (F ∘ T) := by
    filter_upwards [hsrc, hdsrc, hcsc.eventually hte] with z h1 h2 h3
    simp only [hTd, hT, hζ, Function.comp_apply] at h3 ⊢
    rw [d.chart.left_inv h2, h3]
  have hHda' : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ Hd (ζ z) :=
    hζc.eventually hHda.eventually_analyticAt
  have hTda' : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ Td (ζ z) :=
    hζc.eventually hTda.eventually_analyticAt
  have hFa' : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ F (T z) := hTc.eventually hF.eventually_analyticAt
  have hA : ∀ᶠ z in 𝓝 (0 : ℂ), deriv Hd (ζ z) * deriv ζ z = deriv Hc z := by
    filter_upwards [hHrel.deriv, hHda', hζa.eventually_analyticAt] with z h1 h2 h3
    rw [← h1, deriv_comp z h2.differentiableAt h3.differentiableAt]
  have hB : ∀ᶠ z in 𝓝 (0 : ℂ), deriv Td (ζ z) * deriv ζ z = deriv F (T z) * deriv T z := by
    filter_upwards [htrel.deriv, hTda', hζa.eventually_analyticAt, hFa',
      hTa.eventually_analyticAt] with z h1 h2 h3 h4 h5
    rw [← deriv_comp z h4.differentiableAt h5.differentiableAt, ← h1,
      deriv_comp z h2.differentiableAt h3.differentiableAt]
  -- the ratio in the chart at `e x`, pulled back along `ζ`
  have hζw : Tendsto ζ (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hζc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hζne, self_mem_nhdsWithin] with z h1 h2
    exact fun h => h2 (h1 h)
  have hKd := hζw.eventually (hKex d)
  have hloc : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      K (e (c.chart.symm z)) = deriv F (t (c.chart.symm z)) * K (c.chart.symm z) := by
    filter_upwards [hKd, hKx c, nhdsWithin_le_nhds hdsrc, nhdsWithin_le_nhds hA,
      nhdsWithin_le_nhds hB, nhdsWithin_le_nhds hζd'] with z h1 h2 h3 h4 h5 h6
    simp only [Function.comp_apply] at h1 h2
    have hKe : K (e (c.chart.symm z)) = K (d.chart.symm (ζ z)) := by
      simp only [hζ]; rw [d.chart.left_inv h3]
    rw [hKe, h1, h2, ← mul_div_mul_right _ _ h6, h4, h5, mul_div_assoc]
    rfl
  -- transfer to the curve
  have hcw : Tendsto c.chart (𝓝[≠] x) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have := (c.chart.continuousAt c.mem_source).tendsto
      rw [c.center] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (c.chart.open_source.mem_nhds c.mem_source),
        self_mem_nhdsWithin] with y hy hyx
      intro h
      apply hyx
      exact c.chart.injOn hy c.mem_source (by rw [c.center]; exact h)
  filter_upwards [hcw.eventually hloc,
    nhdsWithin_le_nhds (c.chart.open_source.mem_nhds c.mem_source)] with y hy hys
  rwa [c.chart.left_inv hys] at hy

end ComplexGeometry
end
