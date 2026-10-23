# Checked meromorphic-root proof prefix

C3-N09 is incomplete. Three of five frozen outputs and three helpers are
proved in the code block below. Source and axiom probe: exit 0;
`N09Partial type comparison: 3 match; 0 mismatches`; all six axiom sets are
within `[propext, Classical.choice, Quot.sound]`.
Source SHA-256: `73069fa3a4e3073b55d3ef458fffce49e32b43ab08e7cefab48fef3b50bec816`.

Completed frozen outputs: `curveMeromorphic_coordinate_independent`,
`curveMeromorphic_finite_order`, and `curveMeromorphic_holomorphic_iff`.
The helpers identify normal form in centered/preferred coordinates, characterize
infinite order by a zero germ, and show that zero germs form a clopen set.

Restore this code block to `Lib/Geometry/Complex/Surface/MeromorphicRoot.lean`.
The remaining outputs are `curveMeromorphic_root` and
`curveMeromorphic_root_based_unique`. P011b constructs the root by a covering
of local meromorphic branches with signed powers. N08 provides checked germ
covering/topology, common-disc analytic roots, and monodromy patterns. The
landed `SquareRoot.lean` has a local analytic unit-root theorem and an analytic
square-root presheaf on plane domains; it does not directly supply the frozen
arbitrary-order theorem for meromorphic functions on arbitrary curves.
No return is established: this is unfinished proof construction.

The three N08 helper inputs used below have verbatim current-HEAD signatures
in the receipt. No registered hypothesis was added. The incomplete module is
not registered; its source is archived here for resumption from the branch.

```lean
/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Surface.BranchedCover
import Lib.Analysis.Complex.SquareRoot

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uX
section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] (a : Atlas ℂ X)

/-- Normal-form meromorphy in a centered chart agrees with normal-form meromorphy in the preferred chart. -/
theorem curveMeromorphicNFAt_centered_iff (f : X → ℂ) (x : X) (c : CenteredCurveChart a x) :
    MeromorphicNFAt (f ∘ c.chart.symm) 0 ↔
      letI := a.charts
      MeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x x) := by
  letI := a.charts
  let t := c.chart.symm.trans (chartAt ℂ x)
  obtain ⟨hta,htd,ht0⟩ := liftGerm_preferred_transition a x c
  have h0 : (0 : ℂ) ∈ c.chart.target := c.center ▸ c.chart.map_source c.mem_source
  have hn : ∀ᶠ w in 𝓝 (0 : ℂ), c.chart.symm w ∈ (chartAt ℂ x).source := by
    apply (c.chart.symm.continuousAt h0).tendsto
    rw [liftGerm_chart_symm_zero a x c]
    exact (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
  have he : curveLocalFunction a f x ∘ t =ᶠ[𝓝 (0 : ℂ)] f ∘ c.chart.symm := by
    filter_upwards [hn] with w hw
    exact congrArg f ((chartAt ℂ x).left_inv hw)
  rw [← meromorphicNFAt_congr he]
  have hh := meromorphicNFAt_comp_iff_of_deriv_ne_zero (f := curveLocalFunction a f x) hta htd
  rwa [ht0] at hh

/-- Normal-form meromorphy on a complex curve is independent of centered coordinates. -/
theorem curveMeromorphic_coordinate_independent (f : X → ℂ) (x : X)
    (c d : CenteredCurveChart a x) :
    MeromorphicNFAt (f ∘ c.chart.symm) 0 ↔ MeromorphicNFAt (f ∘ d.chart.symm) 0 :=
  (curveMeromorphicNFAt_centered_iff a f x c).trans (curveMeromorphicNFAt_centered_iff a f x d).symm

/-- Infinite meromorphic order is equivalent to vanishing on a neighbourhood of the point. -/
theorem curveMeromorphicOrder_top_iff (f : X → ℂ) (hf : CurveMeromorphic a f) (x : X) :
    curveMeromorphicOrder a f x = ⊤ ↔ f =ᶠ[𝓝 x] fun _ => 0 := by
  letI := a.charts
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  constructor
  · intro ho
    have hz : curveLocalFunction a f x =ᶠ[𝓝 (e x)] fun _ => 0 :=
      ((hf x).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds analyticAt_const.meromorphicNFAt).mp
        (meromorphicOrderAt_eq_top_iff.mp ho)
    filter_upwards [hz.comp_tendsto (e.continuousAt hx),e.open_source.mem_nhds hx] with y hy hye
    change f (e.symm (e y)) = 0 at hy
    rwa [e.left_inv hye] at hy
  · intro hz
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hdn : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
    exact (hz.comp_tendsto hdn).filter_mono nhdsWithin_le_nhds

/-- The points where a normal-form meromorphic curve function vanishes locally form a clopen set. -/
theorem curveMeromorphic_zeroGerm_clopen (f : X → ℂ) (hf : CurveMeromorphic a f) :
    IsClopen {x | f =ᶠ[𝓝 x] fun _ => 0} := by
  letI := a.charts
  refine ⟨isOpen_compl_iff.mp ?_,isOpen_setOfPred_eventually_nhds⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have ho : curveMeromorphicOrder a f x ≠ ⊤ :=
    fun h => hx ((curveMeromorphicOrder_top_iff a f hf x).mp h)
  let e := chartAt ℂ x
  have hxs := mem_chart_source ℂ x
  have hn := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf x).meromorphicAt).mp ho
  have hn' : ∀ᶠ z in 𝓝 (e x), z ≠ e x → curveLocalFunction a f x z ≠ 0 :=
    eventually_nhdsWithin_iff.mp hn
  filter_upwards [(e.continuousAt hxs).tendsto hn',e.open_source.mem_nhds hxs] with y hy hys
  intro hyzero
  by_cases hyx : y = x
  · exact hx (hyx ▸ hyzero)
  · have hey : e y ≠ e x := fun he => hyx (e.injOn hys hxs he)
    have hfy := hy hey
    apply hfy
    change f (e.symm (e y)) = 0
    rw [e.left_inv hys]
    exact hyzero.self_of_nhds

/-- A nonzero meromorphic function on a connected curve has finite order at every point. -/
theorem curveMeromorphic_finite_order (f : X → ℂ) (hf : CurveMeromorphic a f)
    (hnonzero : ∃ x, f x ≠ 0) (x : X) : curveMeromorphicOrder a f x ≠ ⊤ := by
  intro ho
  have hx := (curveMeromorphicOrder_top_iff a f hf x).mp ho
  have hU := (curveMeromorphic_zeroGerm_clopen a f hf).eq_univ ⟨x,hx⟩
  obtain ⟨y,hy⟩ := hnonzero
  have hyzero : f =ᶠ[𝓝 y] fun _ => 0 := by
    have hm : y ∈ {x | f =ᶠ[𝓝 x] fun _ => 0} := by rw [hU]; trivial
    exact hm
  exact hy hyzero.self_of_nhds

/-- A normal-form meromorphic function on a complex curve is holomorphic exactly when all orders are nonnegative. -/
theorem curveMeromorphic_holomorphic_iff (f : X → ℂ) (hf : CurveMeromorphic a f) :
    Hol a.charts complexCharts f ↔ ∀ x, 0 ≤ curveMeromorphicOrder a f x := by
  letI := a.charts
  letI := a.manifold
  constructor
  · intro h x
    apply (hf x).meromorphicOrderAt_nonneg_iff_analyticAt.mpr
    have hi := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
    have hsi := contMDiffAt_symm_of_mem_maximalAtlas hi (mem_chart_target ℂ x)
    exact liftGerm_contDiffAt_analytic (contMDiffAt_iff_contDiffAt.mp
      ((h ((chartAt ℂ x).symm (chartAt ℂ x x))).comp (chartAt ℂ x x) hsi))
  · intro h x
    have ha : AnalyticAt ℂ (curveLocalFunction a f x) (chartAt ℂ x x) :=
      (hf x).meromorphicOrderAt_nonneg_iff_analyticAt.mp (h x)
    have hi := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
    have hc := contMDiffAt_of_mem_maximalAtlas hi (mem_chart_source ℂ x)
    have hcomp := ha.contDiffAt.contMDiffAt.comp x hc
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
    exact (congrArg f ((chartAt ℂ x).left_inv hy)).symm

end
end ComplexGeometry
end
```
