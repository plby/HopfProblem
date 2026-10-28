/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient
import Mathlib.Geometry.Manifold.Complex

/-!
# Holomorphic functions on compact curves and on the sphere

A holomorphic function on a compact connected complex curve is constant, and a bounded
holomorphic function on a punctured disc extends uniquely across the puncture.
-/

noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace ComplexGeometry
universe u

/-- A holomorphic function on a compact connected complex curve is constant. -/
theorem compact_holomorphic_constancy {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    (a : ComplexGeometry.Atlas ℂ X) (f : X → ℂ)
    (hf : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts f) :
    ∃ c : ℂ, ∀ x, f x = c := by
  let := a.charts
  let := a.manifold
  have hm : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f :=
    (hf : ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 f).mdifferentiable
      one_ne_zero
  obtain ⟨v, hv⟩ := hm.exists_eq_const_of_compactSpace
  exact ⟨v, fun x => congrFun hv x⟩

/-- Riemann's removable singularity theorem: a bounded holomorphic function on a punctured disc
extends uniquely to a holomorphic function on the disc. -/
theorem bounded_puncture_extension (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r \ {0}))
    (hb : ∃ M : ℝ, ∀ z ∈ Metric.ball 0 r \ {0}, ‖f z‖ ≤ M) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧
      Set.EqOn F f (Metric.ball 0 r \ {0}) ∧
      ∀ F' : ℂ → ℂ, AnalyticOnNhd ℂ F' (Metric.ball 0 r) →
        Set.EqOn F' f (Metric.ball 0 r \ {0}) → Set.EqOn F' F (Metric.ball 0 r) := by
  obtain ⟨M, hM⟩ := hb
  have hbdd : BddAbove (norm ∘ f '' (Metric.ball 0 r \ {0})) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hM z hz
  let F : ℂ → ℂ := Function.update f 0 ((𝓝[{(0 : ℂ)}ᶜ] (0 : ℂ)).limUnder f)
  have hd : DifferentiableOn ℂ F (Metric.ball 0 r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hr)
      hf.differentiableOn hbdd
  have hFa : AnalyticOnNhd ℂ F (Metric.ball 0 r) := hd.analyticOnNhd Metric.isOpen_ball
  have hEq : Set.EqOn F f (Metric.ball 0 r \ {0}) := by
    intro z hz
    exact Function.update_of_ne hz.2 _ _
  refine ⟨F, hFa, hEq, ?_⟩
  intro F' hF' hF'eq z hz
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
    have hev : F' =ᶠ[𝓝[≠] (0 : ℂ)] F := by
      have hball : Metric.ball (0 : ℂ) r ∈ 𝓝[≠] (0 : ℂ) :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)
      filter_upwards [hball, self_mem_nhdsWithin] with w hw hw0
      rw [hF'eq ⟨hw, hw0⟩, hEq ⟨hw, hw0⟩]
    have h1 := ((hF' 0 h0).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    have h2 := ((hFa 0 h0).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    exact tendsto_nhds_unique (h1.congr' hev) h2
  · rw [hF'eq ⟨hz, hz0⟩, hEq ⟨hz, hz0⟩]

end ComplexGeometry

end
