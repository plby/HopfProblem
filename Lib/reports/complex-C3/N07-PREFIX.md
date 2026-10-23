# Checked triangle quotient proof prefix

C3-N07 remains unfinished. C3-N49 is now complete at `8655965f`; its primitive
sector conclusions are production inputs. No current mathematical or interface
return is established for N07.

The code below extends the previous seat's local-curve prefix by constructing
the chamber homeomorphism to the open disc, its planar domain, simple
connectivity, properness, the chosen Riemann map and its analytic specification,
and the Riemann-map homeomorphism. These implement the start of P010.

Both the source and its 28-declaration axiom probe exited 0 through this seat's
guarded wrapper on cores 16–19. Every axiom set is contained in
`[propext, Classical.choice, Quot.sound]`. This is not a complete N07 focused
check. The final compact quotient atlas, normalized sphere coordinate, branch
orders, uniqueness, and primitive cusp pole are not yet declared.

Restore the code block to `Lib/Analysis/Complex/RiemannMapping/TriangleQuotient.lean`.
Next: construct the finite-corner root charts from N49's sectors, use the C1
conformal-extension theorems at the sides, finite vertices and cusp, then carry
out P010's compact boundary extension and doubling. Preserve all frozen N07
signatures. The current supplier types are in the main receipt.

Source SHA-256: `32cb78230016af0719d4ba2c712f0cc1a3b64ff39d823796a7d71f5c4fe08310`.
Model: GPT-6 (Codex), effort xhigh.

```lean
/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Analysis.Complex.RiemannMapping.TriangleGeometry
import Lib.Geometry.Complex.PeriodBasics
import Lib.Analysis.Complex.RiemannMapping.Existence
import Lib.Analysis.Complex.RiemannMapping.ConformalExtension

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uX uY
abbrev complexCharts : ChartedSpace ℂ ℂ := inferInstance
section
variable {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)
structure CenteredCurveChart (x : X) where
  chart : OpenPartialHomeomorph X ℂ
  mem_source : x ∈ chart.source
  center : chart x = 0
  radius : ℝ
  positive : 0 < radius
  target : chart.target = Metric.ball 0 radius
  holomorphic : HolOn a.charts complexCharts chart chart.source
  inverse_holomorphic : HolOn complexCharts a.charts chart.symm chart.target
def curveLocalFunction (f : X → ℂ) (x : X) : ℂ → ℂ :=
  letI := a.charts
  f ∘ (chartAt ℂ x).symm
def curveMeromorphicOrder (f : X → ℂ) (x : X) : WithTop ℤ :=
  letI := a.charts
  meromorphicOrderAt (curveLocalFunction a f x) (chartAt ℂ x x)
def CurveMeromorphic (f : X → ℂ) : Prop :=
  letI := a.charts
  ∀ x, MeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x x)
def curveMultiplicity {Y : Type uY} [TopologicalSpace Y] (b : Atlas ℂ Y)
    (f : X → Y) (x : X) : ℕ∞ :=
  letI := a.charts
  letI := b.charts
  analyticOrderAt (fun z => chartAt ℂ (f x) (f ((chartAt ℂ x).symm z)) -
    chartAt ℂ (f x) (f x)) (chartAt ℂ x x)
theorem centeredCurveChart_exists (x : X) : Nonempty (CenteredCurveChart a x) := by
  letI := a.charts
  letI := a.manifold
  let e := chartAt ℂ x
  let c := e.trans (Homeomorph.addRight (-(e x))).toOpenPartialHomeomorph
  have hx : x ∈ c.source := ⟨mem_chart_source ℂ x, trivial⟩
  have hc : c x = 0 := add_neg_cancel _
  have h0 : (0 : ℂ) ∈ c.target := hc ▸ c.map_source hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 c.open_target 0 h0
  let d := (c.symm.restrOpen (Metric.ball 0 r) Metric.isOpen_ball).symm
  have hm := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  refine ⟨{ chart := d
            mem_source := ?_
            center := hc
            radius := r
            positive := hr
            target := ?_
            holomorphic := ?_
            inverse_holomorphic := ?_ }⟩
  · exact ⟨hx, hc ▸ Metric.mem_ball_self hr⟩
  · exact Set.inter_eq_right.mpr hball
  · change ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun p => e p + -(e x)) _
    exact (contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hm).mono fun p hp => hp.1.1)
  · change ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun z => e.symm (z + -(-(e x)))) _
    exact (contMDiffOn_symm_of_mem_maximalAtlas hm).comp
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun z hz => hz.1.2

theorem curveMeromorphicOrder_chart (f : X → ℂ) (hf : CurveMeromorphic a f)
    (x : X) (c : CenteredCurveChart a x) :
    curveMeromorphicOrder a f x = meromorphicOrderAt (f ∘ c.chart.symm) 0 := by
  letI := a.charts
  letI := a.manifold
  let e := chartAt ℂ x
  let t := c.chart.symm.trans e
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have h0 : (0 : ℂ) ∈ c.chart.target := c.center ▸ c.chart.map_source c.mem_source
  have hs : c.chart.symm 0 = x := by
    rw [← c.center, c.chart.left_inv c.mem_source]
  have ht : (0 : ℂ) ∈ t.source := ⟨h0, by
    change c.chart.symm 0 ∈ e.source
    rw [hs]
    exact hx⟩
  have ht0 : t 0 = e x := congrArg e hs
  have hm := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  have hhol : ContDiffOn ℂ 1 t t.source := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_of_mem_maximalAtlas hm).comp
      ((c.inverse_holomorphic : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 _ _).mono
        fun z hz => hz.1) fun z hz => hz.2
  have hinv : ContDiffOn ℂ 1 t.symm t.target := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (c.holomorphic : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 _ _).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hm).mono fun z hz => hz.1)
      fun z hz => hz.2
  have hta : AnalyticAt ℂ t 0 :=
    (hhol.differentiableOn one_ne_zero).analyticAt (t.open_source.mem_nhds ht)
  have hts : DifferentiableAt ℂ t.symm (t 0) :=
    ((hinv.differentiableOn one_ne_zero) _ (t.map_source ht)).differentiableAt
      (t.open_target.mem_nhds (t.map_source ht))
  have hprod : deriv t.symm (t 0) * deriv t 0 = 1 := by
    have hid := hts.hasDerivAt.comp 0 hta.differentiableAt.hasDerivAt
    have heq : t.symm ∘ t =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [t.open_source.mem_nhds ht] with z hz
      exact t.left_inv hz
    exact (hid.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id 0)
  have hd : deriv t 0 ≠ 0 := by
    intro h
    simpa [h] using hprod
  have hcomp : (curveLocalFunction a f x) ∘ t =ᶠ[𝓝 (0 : ℂ)] f ∘ c.chart.symm := by
    filter_upwards [t.open_source.mem_nhds ht] with z hz
    exact congrArg f (e.left_inv hz.2)
  have hord := meromorphicOrderAt_comp_of_deriv_ne_zero
    (f := curveLocalFunction a f x) hta hd
  rw [ht0] at hord
  exact hord.symm.trans (meromorphicOrderAt_congr (hcomp.filter_mono nhdsWithin_le_nhds))
end
end ComplexGeometry
end

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uG
section
variable {G : Type uG} [Group G] [MulAction G UpperHalfPlane]
variable {m n : ℕ} (T : ReflectedTriangle G m n)

/-- The specified closed-disc compactification restricts to a homeomorphism of the chamber with the open disc. -/
def triangleChamberDiscHomeomorph :
    (T.chamber : Set UpperHalfPlane) ≃ₜ Metric.ball (0 : ℂ) 1 := by
  let K := closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' T.chamber)
  let incl : ↥(T.chamber : Set UpperHalfPlane) → K :=
    fun z => ⟨(z.val : OnePoint UpperHalfPlane),subset_closure ⟨z.val,z.property,rfl⟩⟩
  have hi : Topology.IsEmbedding incl :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict K _
  have htarget (z : (T.chamber : Set UpperHalfPlane)) :
      (T.compactTriangle (incl z)).val ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (T.interior (incl z)).mpr ⟨z.val,z.property,rfl⟩
  let f : ↥(T.chamber : Set UpperHalfPlane) → Metric.ball (0 : ℂ) 1 :=
    fun z => ⟨(T.compactTriangle (incl z)).val,htarget z⟩
  have hf : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.subtypeVal.comp (T.compactTriangle.isEmbedding.comp hi)).codRestrict _ _
  apply hf.toHomeomorphOfSurjective
  intro w
  let v : Metric.closedBall (0 : ℂ) 1 := ⟨w.val,Metric.ball_subset_closedBall w.property⟩
  let q := T.compactTriangle.symm v
  have hq : ‖(T.compactTriangle q).val‖ < 1 := by
    rw [T.compactTriangle.apply_symm_apply]
    simpa only [Metric.mem_ball,dist_zero_right] using w.property
  obtain ⟨z,hz,he⟩ := (T.interior q).mp hq
  refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
  change (T.compactTriangle (incl ⟨z,hz⟩)).val = w.val
  have hiq : incl ⟨z,hz⟩ = q := Subtype.ext he
  rw [hiq,T.compactTriangle.apply_symm_apply]

/-- The chamber as an open subset of the complex plane. -/
def triangleDomain : TopologicalSpace.Opens ℂ :=
  ⟨((↑) : UpperHalfPlane → ℂ) '' T.chamber,
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ T.chamber.isOpen⟩

/-- The complex-plane chamber is homeomorphic to the unit disc. -/
def triangleDomainDiscHomeomorph :
    (triangleDomain T : Set ℂ) ≃ₜ Metric.ball (0 : ℂ) 1 :=
  (UpperHalfPlane.isEmbedding_coe.homeomorphImage (T.chamber : Set UpperHalfPlane)).symm.trans
    (triangleChamberDiscHomeomorph T)

/-- The planar chamber is simply connected. -/
theorem triangleDomain_simplyConnected : IsSimplyConnected (triangleDomain T : Set ℂ) := by
  letI : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0,Metric.mem_ball_self (by norm_num)⟩
  letI : ContractibleSpace (triangleDomain T : Set ℂ) :=
    (triangleDomainDiscHomeomorph T).contractibleSpace_iff.mpr inferInstance
  exact inferInstanceAs (SimplyConnectedSpace (triangleDomain T : Set ℂ))

/-- The planar chamber is a proper subset of the complex plane. -/
theorem triangleDomain_ne_univ : (triangleDomain T : Set ℂ) ≠ Set.univ := by
  intro h
  have hz : (0 : ℂ) ∈ triangleDomain T := by
    change (0 : ℂ) ∈ (triangleDomain T : Set ℂ)
    rw [h]
    trivial
  obtain ⟨z,_,hz⟩ := hz
  have hi := congrArg Complex.im hz
  have hpos : 0 < (z : ℂ).im := z.im_pos
  simp only [Complex.zero_im] at hi
  linarith

/-- A chosen point of the nonempty planar chamber. -/
def triangleDomainPoint : triangleDomain T :=
  ⟨(T.nonempty.choose : ℂ),⟨T.nonempty.choose,T.nonempty.choose_spec,rfl⟩⟩

/-- A conformal map from the planar chamber onto the unit disc, normalized at its chosen point. -/
def triangleRiemannMap : ℂ → ℂ :=
  RiemannMapping.riemannMap (triangleDomain T) (triangleDomain_simplyConnected T)
    (triangleDomain_ne_univ T) (triangleDomainPoint T)

/-- The chosen Riemann map is a bijective holomorphic map with nonzero derivative throughout the chamber. -/
theorem triangleRiemannMap_spec :
    DifferentiableOn ℂ (triangleRiemannMap T) (triangleDomain T : Set ℂ) ∧
    Set.BijOn (triangleRiemannMap T) (triangleDomain T : Set ℂ) (Metric.ball (0 : ℂ) 1) ∧
    (∀ z ∈ triangleDomain T, deriv (triangleRiemannMap T) z ≠ 0) ∧
    triangleRiemannMap T (triangleDomainPoint T) = 0 :=
  RiemannMapping.riemannMap_spec (triangleDomain T) (triangleDomain_simplyConnected T)
    (triangleDomain_ne_univ T) (triangleDomainPoint T)

/-- The chamber Riemann map is open on its domain. -/
theorem triangleRiemannMap_isOpenMap :
    IsOpenMap (fun z : triangleDomain T => triangleRiemannMap T z) := by
  rw [isOpenMap_iff_nhds_le]
  intro z
  have hspec := triangleRiemannMap_spec T
  have hanalytic : AnalyticAt ℂ (triangleRiemannMap T) z.val :=
    hspec.1.analyticAt ((triangleDomain T).isOpen.mem_nhds z.property)
  have hmap := hanalytic.hasStrictDerivAt.map_nhds_eq (hspec.2.2.1 z.val z.property)
  have hcoe := (triangleDomain T).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq z
  change 𝓝 (triangleRiemannMap T z.val) ≤
    Filter.map (triangleRiemannMap T ∘ Subtype.val) (𝓝 z)
  rw [← Filter.map_map]
  apply le_of_eq
  calc
    𝓝 (triangleRiemannMap T z.val) = Filter.map (triangleRiemannMap T) (𝓝 z.val) := hmap.symm
    _ = Filter.map (triangleRiemannMap T) (Filter.map Subtype.val (𝓝 z)) :=
      congrArg (Filter.map (triangleRiemannMap T)) hcoe.symm

/-- The Riemann map restricts to a homeomorphism from the chamber onto the unit disc. -/
def triangleRiemannHomeomorph :
    (triangleDomain T : Set ℂ) ≃ₜ Metric.ball (0 : ℂ) 1 := by
  let f := fun z : triangleDomain T =>
    (⟨triangleRiemannMap T z.val,(triangleRiemannMap_spec T).2.1.mapsTo z.property⟩ : Metric.ball (0 : ℂ) 1)
  have hf : Function.Bijective f := (triangleRiemannMap_spec T).2.1.bijective
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen
    ((continuousOn_iff_continuous_domRestrict.mp (triangleRiemannMap_spec T).1.continuousOn).subtype_mk _)
    ((triangleRiemannMap_isOpenMap T).subtype_mk _)

/-- The disc homeomorphism agrees with the chosen Riemann map. -/
theorem triangleRiemannHomeomorph_apply (z : triangleDomain T) :
    (triangleRiemannHomeomorph T z).val = triangleRiemannMap T z.val := rfl
end
end ComplexGeometry
end
```
