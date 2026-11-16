/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.PeriodBasics
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uX
theorem real_valued_holomorphic_constant {X : Type uX} [TopologicalSpace X]
    [ConnectedSpace X] (a : Atlas ℂ X) (f : X → ℂ)
    (hf : Hol a.charts complexCharts f) (hr : ∀ x, (f x).im=0) :
    ∃ c : ℝ, ∀ x, f x=c := by
  let _ := a.charts
  let _ := a.manifold
  have hlocal : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open f).mpr
    intro x
    obtain ⟨c⟩ := centeredCurveChart_exists a x
    have hh : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 (f ∘ c.chart.symm) c.chart.target :=
      hf.comp_contMDiffOn c.inverse_holomorphic
    have ha : AnalyticOnNhd ℂ (f ∘ c.chart.symm) c.chart.target :=
      ((contMDiffOn_iff_contDiffOn.mp hh).differentiableOn (by norm_num)).analyticOnNhd c.chart.open_target
    have hconn : IsConnected c.chart.target := by
      rw [c.target]
      exact (convex_ball (0:ℂ) c.radius).isConnected ⟨0,Metric.mem_ball_self c.positive⟩
    obtain ⟨v,hv⟩ := ha.eq_const_of_im_eq_const (fun z _ => hr (c.chart.symm z)) c.chart.open_target hconn
    refine ⟨c.chart.source,c.chart.open_source,c.mem_source,?_⟩
    intro y hy
    have hfx := hv (c.chart x) (c.chart.map_source c.mem_source)
    have hfy := hv (c.chart y) (c.chart.map_source hy)
    simp only [Function.comp_apply,c.chart.left_inv c.mem_source,c.chart.left_inv hy] at hfx hfy
    exact hfy.trans hfx.symm
  let x₀ : X := Classical.arbitrary X
  refine ⟨(f x₀).re,fun x => ?_⟩
  rw [hlocal.apply_eq_of_preconnectedSpace x x₀]
  exact Complex.ext rfl (by simpa using hr x₀)
end ComplexGeometry
end
