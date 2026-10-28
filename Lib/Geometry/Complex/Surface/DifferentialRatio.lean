/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Surface.MeromorphicRoot
import Lib.Analysis.Complex.Cousin

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uX
section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] (a : Atlas ℂ X)
def DifferentialRatio (f g K : X → ℂ) : Prop := CurveMeromorphic a K ∧
  ∀ x, ∀ c : CenteredCurveChart a x,
    (K ∘ c.chart.symm) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun z => deriv (f ∘ c.chart.symm) z / deriv (g ∘ c.chart.symm) z)

private theorem differentialRatio_unique (f g K L : X → ℂ)
    (hK : DifferentialRatio a f g K) (hL : DifferentialRatio a f g L) : K=L := by
  funext x
  obtain ⟨c⟩ := centeredCurveChart_exists a x
  have hKn : MeromorphicNFAt (K ∘ c.chart.symm) 0 :=
    (curveMeromorphicNFAt_centered_iff a K x c).mpr (hK.1 x)
  have hLn : MeromorphicNFAt (L ∘ c.chart.symm) 0 :=
    (curveMeromorphicNFAt_centered_iff a L x c).mpr (hL.1 x)
  have he := (hKn.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hLn).mp
    ((hK.2 x c).trans (hL.2 x c).symm)
  simpa only [Function.comp_apply,liftGerm_chart_symm_zero] using he.eq_of_nhds

end

private theorem logarithmic_numerator_order (b : ℂ) (hb : b ≠ 0)
    (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) :
    MeromorphicAt (fun z => b/z+h z) 0 ∧
      meromorphicOrderAt (fun z => b/z+h z) 0 = (-1:ℤ) := by
  let u : ℂ → ℂ := fun z => b+z*h z
  have hu : AnalyticAt ℂ u 0 := analyticAt_const.add (analyticAt_id.mul hh)
  have hu0 : u 0 ≠ 0 := by simpa only [u,zero_mul,add_zero] using hb
  have he : (fun z => b/z+h z) =ᶠ[𝓝[≠] (0:ℂ)] fun z => z^(-1:ℤ)*u z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    dsimp only [u]
    rw [zpow_neg_one]
    field_simp
  have hm : MeromorphicAt (fun z : ℂ => z^(-1:ℤ)*u z) 0 :=
    (analyticAt_id.meromorphicAt.zpow (-1)).mul hu.meromorphicAt
  refine ⟨(MeromorphicAt.meromorphicAt_congr he).mpr hm,?_⟩
  rw [meromorphicOrderAt_congr he]
  have hord := meromorphicOrderAt_mul (f := fun z : ℂ => z^(-1:ℤ)) (g := u)
    (analyticAt_id.meromorphicAt.zpow (-1)) hu.meromorphicAt
  change meromorphicOrderAt (fun z : ℂ => z^(-1:ℤ)*u z) 0=_ at hord
  rw [hord,(hu.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hu0),add_zero]
  have hzord := meromorphicOrderAt_zpow_id_sub_const (𝕜 := ℂ) (x := 0) (n := -1)
  simp only [sub_zero] at hzord
  change meromorphicOrderAt (fun z : ℂ => z^(-1:ℤ)) 0=_ at hzord
  exact hzord

/-- The quotient of a logarithmic differential by a differential of order `a-1` has order `-a`. -/
theorem logarithmic_differential_ratio (a : ℤ) (ha : a ≠ 0) (b : ℂ) (hb : b ≠ 0)
    (u h : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) (hh : AnalyticAt ℂ h 0) :
    ∃ K : ℂ → ℂ, MeromorphicNFAt K 0 ∧ meromorphicOrderAt K 0 = -a ∧
      K =ᶠ[𝓝[≠] (0:ℂ)] (fun z => (b/z+h z)/deriv (fun w => w^a*u w) z) := by
  obtain ⟨hnum,hnumord⟩ := logarithmic_numerator_order b hb h hh
  let F : ℂ → ℂ := fun z => z^a*u z
  have hF : MeromorphicAt F 0 := (analyticAt_id.meromorphicAt.zpow a).mul hu.meromorphicAt
  have hFord : meromorphicOrderAt F 0=(a:WithTop ℤ) := by
    have hord := meromorphicOrderAt_mul (f := fun z : ℂ => z^a) (g := u)
      (analyticAt_id.meromorphicAt.zpow a) hu.meromorphicAt
    change meromorphicOrderAt F 0=_ at hord
    rw [hord,(hu.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hu0),add_zero]
    have hzord := meromorphicOrderAt_zpow_id_sub_const (𝕜 := ℂ) (x := 0) (n := a)
    simp only [sub_zero] at hzord
    change meromorphicOrderAt (fun z : ℂ => z^a) 0=_ at hzord
    exact hzord
  have hdord := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr ha : (a:ℂ) ≠ 0) hFord
  let R : ℂ → ℂ := fun z => (b/z+h z)/deriv F z
  have hR : MeromorphicAt R 0 := hnum.div hF.deriv
  refine ⟨toMeromorphicNFAt R 0,meromorphicNFAt_toMeromorphicNFAt,?_,hR.eq_nhdsNE_toMeromorphicNFAt.symm⟩
  rw [hR.meromorphicOrderAt_toMeromorphicNFAt]
  have hord := meromorphicOrderAt_div (f := fun z => b/z+h z) (g := deriv F) hnum hF.deriv
  change meromorphicOrderAt R 0=_ at hord
  rw [hord,hnumord,hdord]
  norm_cast
  omega

private theorem differentialRatio_raw_comp (f g t : ℂ → ℂ) (x : ℂ)
    (hf : MeromorphicAt f (t x)) (hg : MeromorphicAt g (t x))
    (ht : AnalyticAt ℂ t x) (htd : deriv t x ≠ 0) :
    (fun z => deriv (f ∘ t) z / deriv (g ∘ t) z) =ᶠ[𝓝[≠] x]
      (fun z => deriv f (t z) / deriv g (t z)) := by
  have hmap := ht.differentiableAt.hasDerivAt.tendsto_nhdsNE htd
  have hdt := ht.deriv.continuousAt.eventually_ne htd
  filter_upwards [hmap.eventually hf.eventually_analyticAt,hmap.eventually hg.eventually_analyticAt,
    ht.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,hdt.filter_mono nhdsWithin_le_nhds]
    with z hfz hgz htz hdz
  rw [deriv_comp z hfz.differentiableAt htz.differentiableAt,
    deriv_comp z hgz.differentiableAt htz.differentiableAt]
  exact mul_div_mul_right _ _ hdz

private theorem differentialRatio_normalized_comp (f g t : ℂ → ℂ) (x : ℂ)
    (hf : MeromorphicAt f (t x)) (hg : MeromorphicAt g (t x))
    (ht : AnalyticAt ℂ t x) (htd : deriv t x ≠ 0) :
    toMeromorphicNFAt (fun z => deriv (f ∘ t) z / deriv (g ∘ t) z) x x=
      toMeromorphicNFAt (fun z => deriv f z / deriv g z) (t x) (t x) := by
  let R : ℂ → ℂ := fun z => deriv f z / deriv g z
  let S : ℂ → ℂ := fun z => deriv (f ∘ t) z / deriv (g ∘ t) z
  have hR : MeromorphicAt R (t x) := hf.deriv.div hg.deriv
  have hS : MeromorphicAt S x :=
    ((hf.comp_analyticAt ht).deriv).div ((hg.comp_analyticAt ht).deriv)
  have hnR : MeromorphicNFAt (toMeromorphicNFAt R (t x) ∘ t) x :=
    meromorphicNFAt_toMeromorphicNFAt.comp_analyticAt ht
  have hnS : MeromorphicNFAt (toMeromorphicNFAt S x) x := meromorphicNFAt_toMeromorphicNFAt
  have hcomp := (ht.differentiableAt.hasDerivAt.tendsto_nhdsNE htd).eventually
    hR.eq_nhdsNE_toMeromorphicNFAt
  have he : toMeromorphicNFAt S x =ᶠ[𝓝[≠] x] toMeromorphicNFAt R (t x) ∘ t :=
    hS.eq_nhdsNE_toMeromorphicNFAt.symm.trans
      ((differentialRatio_raw_comp f g t x hf hg ht htd).trans hcomp)
  exact ((hnS.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hnR).mp he).eq_of_nhds

private theorem differentialRatio_normalized_congr (f g F G : ℂ → ℂ) (x : ℂ)
    (hf : f =ᶠ[𝓝 x] F) (hg : g =ᶠ[𝓝 x] G) :
    toMeromorphicNFAt (fun z => deriv f z / deriv g z) x x=
      toMeromorphicNFAt (fun z => deriv F z / deriv G z) x x := by
  have he : (fun z => deriv f z / deriv g z) =ᶠ[𝓝[≠] x]
      (fun z => deriv F z / deriv G z) := by
    filter_upwards [hf.deriv.filter_mono nhdsWithin_le_nhds,hg.deriv.filter_mono nhdsWithin_le_nhds]
      with z hfz hgz
    rw [hfz,hgz]
  exact (toMeromorphicNFAt_eventuallyEq_nhds_congr he).eq_of_nhds

section
variable {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)

private structure DifferentialChart where
  chart : OpenPartialHomeomorph X ℂ
  holomorphic : HolOn a.charts complexCharts chart chart.source
  inverse_holomorphic : HolOn complexCharts a.charts chart.symm chart.target

private def differentialPreferredChart (x : X) : DifferentialChart a := by
  letI := a.charts
  letI := a.manifold
  have hi := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  exact ⟨chartAt ℂ x,contMDiffOn_of_mem_maximalAtlas hi,contMDiffOn_symm_of_mem_maximalAtlas hi⟩

private def differentialCenteredChart (x : X) (c : CenteredCurveChart a x) : DifferentialChart a :=
  ⟨c.chart,c.holomorphic,c.inverse_holomorphic⟩

private theorem differentialChart_transition (e d : DifferentialChart a) (x : X)
    (he : x ∈ e.chart.source) (hd : x ∈ d.chart.source) :
    let t := e.chart.symm.trans d.chart
    AnalyticAt ℂ t (e.chart x) ∧ deriv t (e.chart x) ≠ 0 ∧ t (e.chart x)=d.chart x := by
  let := a.charts
  let t := e.chart.symm.trans d.chart
  have hs : e.chart x ∈ t.source := ⟨e.chart.map_source he,by
    change e.chart.symm (e.chart x) ∈ d.chart.source
    rwa [e.chart.left_inv he]⟩
  have hh : ContDiffOn ℂ 1 t t.source := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact d.holomorphic.comp (e.inverse_holomorphic.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have ht : AnalyticAt ℂ t (e.chart x) :=
    (hh.differentiableOn one_ne_zero).analyticAt (t.open_source.mem_nhds hs)
  refine ⟨ht,liftGerm_injective_deriv ht (t.open_source.mem_nhds hs) t.injOn,?_⟩
  change d.chart (e.chart.symm (e.chart x))=d.chart x
  rw [e.chart.left_inv he]

private theorem differentialChart_meromorphic (e : DifferentialChart a) (f : X → ℂ)
    (hf : CurveMeromorphic a f) : MeromorphicNFOn (f ∘ e.chart.symm) e.chart.target := by
  let := a.charts
  intro w hw
  let x := e.chart.symm w
  let d := differentialPreferredChart a x
  have hex : x ∈ e.chart.source := e.chart.map_target hw
  have hdx : x ∈ d.chart.source := mem_chart_source ℂ x
  have hew : e.chart x=w := e.chart.right_inv hw
  let t := e.chart.symm.trans d.chart
  obtain ⟨ht,_,ht0⟩ := differentialChart_transition a e d x hex hdx
  rw [hew] at ht ht0
  have hfd : MeromorphicNFAt (f ∘ d.chart.symm) (d.chart x) := hf x
  have hfc : MeromorphicNFAt ((f ∘ d.chart.symm) ∘ t) w :=
    (show MeromorphicNFAt (f ∘ d.chart.symm) (t w) by rwa [ht0]).comp_analyticAt ht
  have hs : w ∈ t.source := by
    refine ⟨hw,?_⟩
    exact hdx
  have heq : (f ∘ d.chart.symm) ∘ t =ᶠ[𝓝 w] f ∘ e.chart.symm := by
    filter_upwards [t.open_source.mem_nhds hs] with v hv
    exact congrArg f (d.chart.left_inv hv.2)
  exact (meromorphicNFAt_congr heq).mp hfc

private def differentialChartRatio (e : DifferentialChart a) (f g : X → ℂ) : ℂ → ℂ :=
  fun z => deriv (f ∘ e.chart.symm) z / deriv (g ∘ e.chart.symm) z

private theorem differentialChartRatio_meromorphic (e : DifferentialChart a) (f g : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) :
    MeromorphicOn (differentialChartRatio a e f g) e.chart.target := by
  intro z hz
  exact ((differentialChart_meromorphic a e f hf hz).meromorphicAt.deriv).div
    ((differentialChart_meromorphic a e g hg hz).meromorphicAt.deriv)

private theorem differentialChartRatio_compatible (e d : DifferentialChart a) (f g : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) (x : X)
    (he : x ∈ e.chart.source) (hd : x ∈ d.chart.source) :
    toMeromorphicNFAt (differentialChartRatio a e f g) (e.chart x) (e.chart x)=
      toMeromorphicNFAt (differentialChartRatio a d f g) (d.chart x) (d.chart x) := by
  let t := e.chart.symm.trans d.chart
  obtain ⟨ht,htd,ht0⟩ := differentialChart_transition a e d x he hd
  have hs : e.chart x ∈ t.source := ⟨e.chart.map_source he,by
    change e.chart.symm (e.chart x) ∈ d.chart.source
    rwa [e.chart.left_inv he]⟩
  have hcomp (F : X → ℂ) : F ∘ e.chart.symm =ᶠ[𝓝 (e.chart x)] (F ∘ d.chart.symm) ∘ t := by
    filter_upwards [t.open_source.mem_nhds hs] with v hv
    exact (congrArg F (d.chart.left_inv hv.2)).symm
  have hfd : MeromorphicAt (f ∘ d.chart.symm) (t (e.chart x)) := by
    rw [ht0]
    exact (differentialChart_meromorphic a d f hf (d.chart.map_source hd)).meromorphicAt
  have hgd : MeromorphicAt (g ∘ d.chart.symm) (t (e.chart x)) := by
    rw [ht0]
    exact (differentialChart_meromorphic a d g hg (d.chart.map_source hd)).meromorphicAt
  have h1 := differentialRatio_normalized_congr (f ∘ e.chart.symm) (g ∘ e.chart.symm)
    ((f ∘ d.chart.symm) ∘ t) ((g ∘ d.chart.symm) ∘ t) (e.chart x) (hcomp f) (hcomp g)
  have h2 := differentialRatio_normalized_comp (f ∘ d.chart.symm) (g ∘ d.chart.symm)
    t (e.chart x) hfd hgd ht htd
  rw [ht0] at h2
  exact h1.trans h2

end

section
variable {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)

private def differentialRatioValue (f g : X → ℂ) (x : X) : ℂ :=
  let e := differentialPreferredChart a x
  toMeromorphicNFAt (differentialChartRatio a e f g) (e.chart x) (e.chart x)

private theorem differentialRatioValue_chart (e : DifferentialChart a) (f g : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) :
    EqOn (differentialRatioValue a f g ∘ e.chart.symm)
      (toMeromorphicNFOn (differentialChartRatio a e f g) e.chart.target) e.chart.target := by
  let := a.charts
  intro w hw
  let x := e.chart.symm w
  let d := differentialPreferredChart a x
  have hex : x ∈ e.chart.source := e.chart.map_target hw
  have hdx : x ∈ d.chart.source := mem_chart_source ℂ x
  have hew : e.chart x=w := e.chart.right_inv hw
  have hcompat := differentialChartRatio_compatible a d e f g hf hg x hdx hex
  rw [hew] at hcompat
  have hn := toMeromorphicNFOn_eq_toMeromorphicNFAt (differentialChartRatio_meromorphic a e f g hf hg) hw
  exact hcompat.trans hn.symm

private theorem differentialRatioValue_meromorphic (f g : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) :
    CurveMeromorphic a (differentialRatioValue a f g) := by
  let := a.charts
  intro x
  let e := differentialPreferredChart a x
  have hx : e.chart x ∈ e.chart.target := e.chart.map_source (mem_chart_source ℂ x)
  have hnormal : MeromorphicNFAt (toMeromorphicNFOn (differentialChartRatio a e f g) e.chart.target) (e.chart x) :=
    meromorphicNFOn_toMeromorphicNFOn _ _ hx
  have heq : differentialRatioValue a f g ∘ e.chart.symm =ᶠ[𝓝 (e.chart x)]
      toMeromorphicNFOn (differentialChartRatio a e f g) e.chart.target :=
    Filter.eventually_of_mem (e.chart.open_target.mem_nhds hx) (differentialRatioValue_chart a e f g hf hg)
  exact (meromorphicNFAt_congr heq).mpr hnormal

private theorem differentialRatioValue_punctured (e : DifferentialChart a) (f g : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) (w : ℂ) (hw : w ∈ e.chart.target) :
    differentialRatioValue a f g ∘ e.chart.symm =ᶠ[𝓝[≠] w] differentialChartRatio a e f g := by
  have heq : differentialRatioValue a f g ∘ e.chart.symm =ᶠ[𝓝 w]
      toMeromorphicNFOn (differentialChartRatio a e f g) e.chart.target :=
    Filter.eventually_of_mem (e.chart.open_target.mem_nhds hw) (differentialRatioValue_chart a e f g hf hg)
  exact (heq.filter_mono nhdsWithin_le_nhds).trans
    ((differentialChartRatio_meromorphic a e f g hf hg).toMeromorphicNFOn_eq_self_on_nhdsNE hw)

private theorem differentialRatioValue_spec (f g : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) :
    DifferentialRatio a f g (differentialRatioValue a f g) := by
  refine ⟨differentialRatioValue_meromorphic a f g hf hg,fun x c => ?_⟩
  exact differentialRatioValue_punctured a (differentialCenteredChart a x c) f g hf hg 0
    (c.center ▸ c.chart.map_source c.mem_source)

end
section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] (a : Atlas ℂ X)

/-- A meromorphic differential ratio is uniquely determined by the coordinate quotients. -/
theorem differentialRatio_exists_unique (f g : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) :
    ∃! K : X → ℂ, DifferentialRatio a f g K := by
  refine ⟨differentialRatioValue a f g,differentialRatioValue_spec a f g hf hg,?_⟩
  intro K hK
  exact differentialRatio_unique a f g K _ hK (differentialRatioValue_spec a f g hf hg)

/-- The normalized meromorphic quotient of the differentials of two functions. -/
def differentialRatio (f g : X → ℂ) (hf : CurveMeromorphic a f)
    (hg : CurveMeromorphic a g) : X → ℂ :=
  Classical.choose (differentialRatio_exists_unique a f g hf hg)

/-- The chosen meromorphic function represents the quotient in every centered chart. -/
theorem differentialRatio_spec (f g : X → ℂ) (hf : CurveMeromorphic a f)
    (hg : CurveMeromorphic a g) :
    DifferentialRatio a f g (differentialRatio a f g hf hg) :=
  (Classical.choose_spec (differentialRatio_exists_unique a f g hf hg)).1

private theorem differentialRatio_chart (f g K : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) (hK : DifferentialRatio a f g K)
    (e : DifferentialChart a) (w : ℂ) (hw : w ∈ e.chart.target) :
    K ∘ e.chart.symm =ᶠ[𝓝[≠] w] differentialChartRatio a e f g := by
  rw [differentialRatio_unique a f g K _ hK (differentialRatioValue_spec a f g hf hg)]
  exact differentialRatioValue_punctured a e f g hf hg w hw

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] in
private theorem differentialHol_meromorphic (f : X → ℂ) (hf : Hol a.charts complexCharts f) :
    CurveMeromorphic a f := by
  let := a.charts
  let := a.manifold
  intro x
  have hi := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  have hsi := contMDiffAt_symm_of_mem_maximalAtlas hi (mem_chart_target ℂ x)
  exact (liftGerm_contDiffAt_analytic (contMDiffAt_iff_contDiffAt.mp
    ((hf ((chartAt ℂ x).symm (chartAt ℂ x x))).comp (chartAt ℂ x x) hsi))).meromorphicNFAt

end

section
variable {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)

private theorem differentialChart_holomorphic (e : DifferentialChart a) (f : X → ℂ)
    (hf : Hol a.charts complexCharts f) : AnalyticOnNhd ℂ (f ∘ e.chart.symm) e.chart.target := by
  let := a.charts
  intro w hw
  have hi := e.inverse_holomorphic.contMDiffAt (e.chart.open_target.mem_nhds hw)
  exact liftGerm_contDiffAt_analytic (contMDiffAt_iff_contDiffAt.mp ((hf (e.chart.symm w)).comp w hi))

end
section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] (a : Atlas ℂ X)

/-- The order of a differential quotient is the difference of the local multiplicities. -/
theorem differentialRatio_order (f g K : X → ℂ) (hf : Hol a.charts complexCharts f)
    (hg : Hol a.charts complexCharts g) (hK : DifferentialRatio a f g K)
    (x : X) (b c : ℕ) (hb : 0 < b) (hc : 0 < c)
    (hfOrder : curveMultiplicity a ⟨complexCharts,by infer_instance⟩ f x = b)
    (hgOrder : curveMultiplicity a ⟨complexCharts,by infer_instance⟩ g x = c) :
    curveMeromorphicOrder a K x = ((b:ℤ)-(c:ℤ)) := by
  let := a.charts
  let e := differentialPreferredChart a x
  let F : ℂ → ℂ := f ∘ e.chart.symm
  let G : ℂ → ℂ := g ∘ e.chart.symm
  have hx : e.chart x ∈ e.chart.target := e.chart.map_source (mem_chart_source ℂ x)
  have hF : AnalyticAt ℂ F (e.chart x) := differentialChart_holomorphic a e f hf _ hx
  have hG : AnalyticAt ℂ G (e.chart x) := differentialChart_holomorphic a e g hg _ hx
  rw [curveMultiplicity_complexCharts] at hfOrder hgOrder
  have hFord : meromorphicOrderAt (fun z => F z-f x) (e.chart x)=(b:ℤ) := by
    have hF0 : AnalyticAt ℂ (fun z => F z-f x) (e.chart x) := hF.sub analyticAt_const
    rw [hF0.meromorphicOrderAt_eq,
      show analyticOrderAt (fun z => F z-f x) (e.chart x)=b from hfOrder]
    simp
  have hGord : meromorphicOrderAt (fun z => G z-g x) (e.chart x)=(c:ℤ) := by
    have hG0 : AnalyticAt ℂ (fun z => G z-g x) (e.chart x) := hG.sub analyticAt_const
    rw [hG0.meromorphicOrderAt_eq,
      show analyticOrderAt (fun z => G z-g x) (e.chart x)=c from hgOrder]
    simp
  have hFd := meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hb.ne' : ((b:ℤ):ℂ) ≠ 0) hFord
  have hGd := meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hc.ne' : ((c:ℤ):ℂ) ≠ 0) hGord
  rw [deriv_sub_const_fun] at hFd hGd
  have hKchart := differentialRatio_chart a f g K (differentialHol_meromorphic a f hf)
    (differentialHol_meromorphic a g hg) hK e (e.chart x) hx
  change meromorphicOrderAt (K ∘ e.chart.symm) (e.chart x)=_
  rw [meromorphicOrderAt_congr hKchart]
  have hquot := meromorphicOrderAt_div (f := deriv F) (g := deriv G) hF.meromorphicAt.deriv hG.meromorphicAt.deriv
  change meromorphicOrderAt (differentialChartRatio a e f g) (e.chart x)=_ at hquot
  rw [hquot,hFd,hGd]
  norm_cast
  simp only [Int.subNatNat_eq_coe]
  ring

end

private theorem differentialSphere_chart_formula (b : Bool) (z : ℂ) :
    sphereFiniteCoordinate (RiemannSphere.standardCharts.affineMap b z)=if b then z⁻¹ else z := by
  cases b
  · rfl
  · change sphereFiniteCoordinate (RiemannSphere.infinityParametrization z)=z⁻¹
    by_cases hz : z=0
    · simp only [hz,RiemannSphere.infinityParametrization_zero,inv_zero]
      rfl
    · rw [RiemannSphere.infinityParametrization_of_ne hz]
      rfl

private theorem differentialSphere_meromorphic (F : ℂ → RiemannSphere) (w : ℂ)
    (hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 F w) : MeromorphicNFAt (sphereFiniteCoordinate ∘ F) w := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, F w ∈ (RiemannSphere.standardCharts.parametrization b).target := by
    obtain ⟨z,hz⟩ | ⟨z,hz⟩ := RiemannSphere.standardCharts.covered (F w)
    · exact ⟨false,by rw [TwoAffineCharts.parametrization_target]; exact ⟨z,hz⟩⟩
    · exact ⟨true,by rw [TwoAffineCharts.parametrization_target]; exact ⟨z,hz⟩⟩
  let e := RiemannSphere.standardCharts.parametrization b
  have hm : e.symm ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℂ ℂ) 1 RiemannSphere :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self b)
  have he := (contMDiffOn_of_mem_maximalAtlas hm).contMDiffAt (e.open_target.mem_nhds hb)
  let C : ℂ → ℂ := e.symm ∘ F
  have hC : AnalyticAt ℂ C w :=
    liftGerm_contDiffAt_analytic (contMDiffAt_iff_contDiffAt.mp (he.comp w hF))
  have hnear : ∀ᶠ z in 𝓝 w, F z ∈ e.target := hF.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hb)
  have hform : sphereFiniteCoordinate ∘ F =ᶠ[𝓝 w] (fun z => if b then (C z)⁻¹ else C z) := by
    filter_upwards [hnear] with z hz
    rw [TwoAffineCharts.parametrization_target] at hz
    obtain ⟨q,hq⟩ := hz
    change sphereFiniteCoordinate (F z)=(if b then (e.symm (F z))⁻¹ else e.symm (F z))
    rw [← hq,differentialSphere_chart_formula]
    rw [TwoAffineCharts.parametrization_symm_apply]
  apply (meromorphicNFAt_congr hform).mpr
  cases b
  · exact hC.meromorphicNFAt
  · exact hC.meromorphicNFAt.inv

section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] (a : Atlas ℂ X)

/-- The finite coordinate of a holomorphic sphere-valued map is meromorphic in normal form. -/
theorem sphereMap_meromorphic_coordinate (H : X → RiemannSphere)
    (hH : Hol a.charts sphereAtlas.charts H) :
    CurveMeromorphic a (sphereFiniteCoordinate ∘ H) := by
  let := a.charts
  let := a.manifold
  intro x
  have hi := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  have hsi := contMDiffAt_symm_of_mem_maximalAtlas hi (mem_chart_target ℂ x)
  exact differentialSphere_meromorphic (H ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
    ((hH ((chartAt ℂ x).symm (chartAt ℂ x x))).comp (chartAt ℂ x x) hsi)

end

private theorem differentialRatio_normalized_mobius (f g : ℂ → ℂ) (x A B C D : ℂ)
    (hf : AnalyticAt ℂ f x) (hg : MeromorphicAt g x) (hdet : A*D-B*C ≠ 0)
    (hden : C*f x+D ≠ 0) :
    toMeromorphicNFAt (fun z => deriv (fun w => (A*f w+B)/(C*f w+D)) z / deriv g z) x x=
      (A*D-B*C)/(C*f x+D)^2 * toMeromorphicNFAt (fun z => deriv f z / deriv g z) x x := by
  let F : ℂ → ℂ := fun z => (A*f z+B)/(C*f z+D)
  let φ : ℂ → ℂ := fun z => (A*D-B*C)/(C*f z+D)^2
  let R : ℂ → ℂ := fun z => deriv f z / deriv g z
  let S : ℂ → ℂ := fun z => deriv F z / deriv g z
  have hF : AnalyticAt ℂ F x :=
    ((analyticAt_const.mul hf).add analyticAt_const).div ((analyticAt_const.mul hf).add analyticAt_const) hden
  have hφ : AnalyticAt ℂ φ x :=
    analyticAt_const.div (((analyticAt_const.mul hf).add analyticAt_const).pow 2) (pow_ne_zero 2 hden)
  have hφ0 : φ x ≠ 0 := div_ne_zero hdet (pow_ne_zero 2 hden)
  have hR : MeromorphicAt R x := hf.meromorphicAt.deriv.div hg.deriv
  have hS : MeromorphicAt S x := hF.meromorphicAt.deriv.div hg.deriv
  have hdn : ∀ᶠ z in 𝓝 x, C*f z+D ≠ 0 :=
    ((continuousAt_const.mul hf.continuousAt).add continuousAt_const).eventually_ne hden
  have hraw : S =ᶠ[𝓝 x] fun z => φ z*R z := by
    filter_upwards [hf.eventually_analyticAt,hdn] with z hfz hdz
    have hd := (((hfz.differentiableAt.hasDerivAt.const_mul A).add_const B).div
      ((hfz.differentiableAt.hasDerivAt.const_mul C).add_const D) hdz).deriv
    change deriv F z=_ at hd
    dsimp only [S,R,φ]
    rw [hd]
    ring
  have hnS : MeromorphicNFAt (toMeromorphicNFAt S x) x := meromorphicNFAt_toMeromorphicNFAt
  have hnR : MeromorphicNFAt (φ*toMeromorphicNFAt R x) x :=
    (meromorphicNFAt_mul_iff_right hφ hφ0).mpr meromorphicNFAt_toMeromorphicNFAt
  have he : toMeromorphicNFAt S x =ᶠ[𝓝[≠] x] φ*toMeromorphicNFAt R x := by
    filter_upwards [hS.eq_nhdsNE_toMeromorphicNFAt,hR.eq_nhdsNE_toMeromorphicNFAt,
      hraw.filter_mono nhdsWithin_le_nhds] with z hsz hrz hrawz
    change toMeromorphicNFAt S x z=φ z*toMeromorphicNFAt R x z
    rw [← hsz,hrawz,hrz]
  exact ((hnS.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hnR).mp he).eq_of_nhds

section
variable {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)

private def differentialChart_transport (d : DifferentialChart a) (e : X ≃ₜ X)
    (he : Bihol a.charts a.charts e) : DifferentialChart a := by
  letI := a.charts
  refine ⟨e.symm.toOpenPartialHomeomorph.trans d.chart,?_,?_⟩
  · exact d.holomorphic.comp he.2.contMDiffOn (fun _ hz => hz.2)
  · exact he.1.comp_contMDiffOn (d.inverse_holomorphic.mono (fun _ hz => hz.1))

end
section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] (a : Atlas ℂ X)

private theorem differentialRatio_normalized_value (f g K : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) (hK : DifferentialRatio a f g K)
    (d : DifferentialChart a) (x : X) (hx : x ∈ d.chart.source) :
    K x=toMeromorphicNFAt (differentialChartRatio a d f g) (d.chart x) (d.chart x) := by
  have hx' := d.chart.map_source hx
  have hratio := differentialChartRatio_meromorphic a d f g hf hg _ hx'
  have hKn := differentialChart_meromorphic a d K hK.1 hx'
  have hEq := (hKn.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds meromorphicNFAt_toMeromorphicNFAt).mp
    ((differentialRatio_chart a f g K hf hg hK d (d.chart x) hx').trans hratio.eq_nhdsNE_toMeromorphicNFAt)
  simpa only [Function.comp_apply,d.chart.left_inv hx] using hEq.eq_of_nhds

/-- A differential quotient transforms by the derivative of its target Mobius transformation. -/
theorem differentialRatio_mobius (f g K : X → ℂ) (hf : Hol a.charts complexCharts f)
    (hg : CurveMeromorphic a g) (hK : DifferentialRatio a f g K)
    (e : X ≃ₜ X) (he : Bihol a.charts a.charts e) (A B C D : ℂ)
    (hdet : A*D-B*C ≠ 0) (hden : ∀ x, C*f x+D ≠ 0)
    (hfEq : ∀ x, f (e x) = (A*f x+B)/(C*f x+D)) (hgEq : ∀ x, g (e x)=g x) :
    ∀ x, K (e x) = (A*D-B*C)/(C*f x+D)^2*K x := by
  let := a.charts
  intro x
  let d := differentialPreferredChart a x
  let E := differentialChart_transport a d e he
  have hx : x ∈ d.chart.source := mem_chart_source ℂ x
  have hEx : e x ∈ E.chart.source := ⟨trivial,by
    change e.symm (e x) ∈ d.chart.source
    rwa [e.symm_apply_apply]⟩
  have hpoint : E.chart (e x)=d.chart x := by
    change d.chart (e.symm (e x))=d.chart x
    rw [e.symm_apply_apply]
  have hFe : f ∘ E.chart.symm=(fun w => (A*(f ∘ d.chart.symm) w+B)/(C*(f ∘ d.chart.symm) w+D)) := by
    funext w
    exact hfEq (d.chart.symm w)
  have hGe : g ∘ E.chart.symm=g ∘ d.chart.symm := by
    funext w
    exact hgEq (d.chart.symm w)
  have hleft := differentialRatio_normalized_value a f g K (differentialHol_meromorphic a f hf) hg hK E (e x) hEx
  have hright := differentialRatio_normalized_value a f g K (differentialHol_meromorphic a f hf) hg hK d x hx
  rw [hpoint] at hleft
  have hden' : C*(f ∘ d.chart.symm) (d.chart x)+D ≠ 0 := by
    simpa only [Function.comp_apply,d.chart.left_inv hx] using hden x
  have hM := differentialRatio_normalized_mobius (f ∘ d.chart.symm) (g ∘ d.chart.symm)
    (d.chart x) A B C D (differentialChart_holomorphic a d f hf _ (d.chart.map_source hx))
    (differentialChart_meromorphic a d g hg (d.chart.map_source hx)).meromorphicAt hdet hden'
  change K (e x)=toMeromorphicNFAt (fun z => deriv (f ∘ E.chart.symm) z/deriv (g ∘ E.chart.symm) z) (d.chart x) (d.chart x) at hleft
  rw [hFe,hGe] at hleft
  have hh := hleft.trans hM
  change K (e x)=(A*D-B*C)/(C*(f ∘ d.chart.symm) (d.chart x)+D)^2*
    toMeromorphicNFAt (differentialChartRatio a d f g) (d.chart x) (d.chart x) at hh
  rw [← hright] at hh
  simpa only [Function.comp_apply,d.chart.left_inv hx] using hh

end

private theorem squareRoot_germ_character (F c t : ℂ → ℂ) (k : ℕ) (ζ : ℂ)
    (hF : AnalyticAt ℂ F 0) (hc : AnalyticAt ℂ c 0) (hc0 : c 0 ≠ 0)
    (ht : AnalyticAt ℂ t 0) (ht0 : t 0=0)
    (horder : meromorphicOrderAt F 0=(k:ℤ)) (hderiv : deriv t 0=ζ) (hcharacter : c 0=ζ^k)
    (hpow : ∀ᶠ z in 𝓝 (0:ℂ), F (t z)^2=(c z*F z)^2) :
    F ∘ t =ᶠ[𝓝 (0:ℂ)] fun z => c z*F z := by
  obtain ⟨u,hu,hu0,hFu⟩ := (meromorphicOrderAt_eq_int_iff hF.meromorphicAt).mp horder
  have hFup : F =ᶠ[𝓝[≠] (0:ℂ)] fun z => z^k*u z := by
    filter_upwards [hFu] with z hz
    simpa only [sub_zero,zpow_natCast,smul_eq_mul] using hz
  have hFunit : F =ᶠ[𝓝 (0:ℂ)] fun z => z^k*u z :=
    (hF.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ((analyticAt_id.pow k).mul hu).meromorphicNFAt).mp hFup
  obtain ⟨v,hv,htv⟩ := ht.exists_eq_sum_add_pow_mul 1
  have htv' (z : ℂ) : t z=z*v z := by simpa [ht0] using htv z
  have hv0 : v 0=ζ := by
    have hd := ((hasDerivAt_id (0:ℂ)).mul hv.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall htv')
    have hdz := hd.deriv
    simpa only [hderiv,id_eq,one_mul,zero_mul,add_zero] using hdz.symm
  let A : ℂ → ℂ := fun z => v z^k*u (t z)
  let B : ℂ → ℂ := fun z => c z*u z
  have hucomp : AnalyticAt ℂ (u ∘ t) 0 := by
    apply AnalyticAt.comp _ ht
    rwa [ht0]
  have hA : AnalyticAt ℂ A 0 := (hv.pow k).mul hucomp
  have hB : AnalyticAt ℂ B 0 := hc.mul hu
  have hAB0 : A 0=B 0 := by simp only [A,B,hv0,ht0,hcharacter]
  have hB0 : B 0 ≠ 0 := mul_ne_zero hc0 hu0
  have hsum0 : A 0+B 0 ≠ 0 := by
    rw [hAB0,← two_mul]
    exact mul_ne_zero (by norm_num) hB0
  have hsum := (hA.continuousAt.add hB.continuousAt).eventually_ne hsum0
  have hmap : Tendsto t (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by simpa only [ht0] using ht.continuousAt.tendsto
  have hFut := hmap.eventually hFunit
  have hAB : A =ᶠ[𝓝[≠] (0:ℂ)] B := by
    filter_upwards [hpow.filter_mono nhdsWithin_le_nhds,hFunit.filter_mono nhdsWithin_le_nhds,
      hFut.filter_mono nhdsWithin_le_nhds,hsum.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with z hp hfz hftz hsz hz
    have hz0 : z ≠ 0 := hz
    rw [hfz,hftz,htv' z,mul_pow] at hp
    have hsquare : A z^2=B z^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero k hz0))
      dsimp only [A,B]
      rw [htv' z]
      linear_combination hp
    have hprod : (A z-B z)*(A z+B z)=0 := by linear_combination hsquare
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsz)
  have heq : F ∘ t =ᶠ[𝓝[≠] (0:ℂ)] fun z => c z*F z := by
    filter_upwards [hFunit.filter_mono nhdsWithin_le_nhds,hFut.filter_mono nhdsWithin_le_nhds,hAB]
      with z hfz hftz habz
    change F (t z)=c z*F z
    rw [hfz,hftz,htv' z,mul_pow]
    change v z^k*u (t z)=c z*u z at habz
    rw [htv' z] at habz
    linear_combination z^k*habz
  have hFt : AnalyticAt ℂ (F ∘ t) 0 := by
    apply AnalyticAt.comp _ ht
    rwa [ht0]
  exact (hFt.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hc.mul hF).meromorphicNFAt).mp heq

section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] (a : Atlas ℂ X)

/-- The leading term at a fixed point determines the character of a holomorphic square root. -/
theorem squareRoot_character_from_order (F G c : X → ℂ)
    (hF : Hol a.charts complexCharts F)
    (hc : Hol a.charts complexCharts c) (hc0 : ∀ x, c x ≠ 0) (hpow : ∀ x, F x^2=G x)
    (e : X ≃ₜ X) (he : Bihol a.charts a.charts e) (hGaction : ∀ x, G (e x)=c x^2*G x)
    (p : X) (hp : e p=p) (k : ℕ) (horder : curveMeromorphicOrder a F p = k)
    (chart : CenteredCurveChart a p) (ζ : ℂ)
    (hderiv : deriv (fun z => chart.chart (e (chart.chart.symm z))) 0 = ζ)
    (hcharacter : c p=ζ^k) : ∀ x, F (e x)=c x*F x := by
  let := a.charts
  let F₀ : ℂ → ℂ := F ∘ chart.chart.symm
  let C₀ : ℂ → ℂ := c ∘ chart.chart.symm
  let t : ℂ → ℂ := fun z => chart.chart (e (chart.chart.symm z))
  let d := differentialCenteredChart a p chart
  have h0 : (0:ℂ) ∈ chart.chart.target := chart.center ▸ chart.chart.map_source chart.mem_source
  have hFa : AnalyticAt ℂ F₀ 0 := differentialChart_holomorphic a d F hF 0 h0
  have hCa : AnalyticAt ℂ C₀ 0 := differentialChart_holomorphic a d c hc 0 h0
  have hC0 : C₀ 0 ≠ 0 := by
    change c (chart.chart.symm 0) ≠ 0
    rw [liftGerm_chart_symm_zero]
    exact hc0 p
  have hchar : C₀ 0=ζ^k := by
    change c (chart.chart.symm 0)=ζ^k
    rwa [liftGerm_chart_symm_zero]
  have hi := chart.inverse_holomorphic.contMDiffAt (chart.chart.open_target.mem_nhds h0)
  have hei := (he.1 (chart.chart.symm 0)).comp 0 hi
  have hsource : e (chart.chart.symm 0) ∈ chart.chart.source := by
    rw [liftGerm_chart_symm_zero,hp]
    exact chart.mem_source
  have hout := chart.holomorphic.contMDiffAt (chart.chart.open_source.mem_nhds hsource)
  have ht : AnalyticAt ℂ t 0 := liftGerm_contDiffAt_analytic (contMDiffAt_iff_contDiffAt.mp (hout.comp 0 hei))
  have ht0 : t 0=0 := by
    dsimp only [t]
    rw [liftGerm_chart_symm_zero,hp,chart.center]
  have hForder : meromorphicOrderAt F₀ 0=(k:ℤ) := by
    have hh := curveMeromorphicOrder_chart a F (differentialHol_meromorphic a F hF) p chart
    rw [horder] at hh
    exact hh.symm
  have hnear : ∀ᶠ z in 𝓝 (0:ℂ), e (chart.chart.symm z) ∈ chart.chart.source :=
    hei.continuousAt.preimage_mem_nhds (chart.chart.open_source.mem_nhds hsource)
  have hlocalpow : ∀ᶠ z in 𝓝 (0:ℂ), F₀ (t z)^2=(C₀ z*F₀ z)^2 := by
    filter_upwards [hnear] with z hz
    change F (chart.chart.symm (chart.chart (e (chart.chart.symm z))))^2=
      (c (chart.chart.symm z)*F (chart.chart.symm z))^2
    rw [chart.chart.left_inv hz,hpow (e (chart.chart.symm z)),hGaction (chart.chart.symm z),
      ← hpow (chart.chart.symm z),mul_pow]
  have hlocal := squareRoot_germ_character F₀ C₀ t k ζ hFa hCa hC0 ht ht0 hForder hderiv hchar hlocalpow
  have hchart : Tendsto chart.chart (𝓝 p) (𝓝 (0:ℂ)) := by
    simpa only [chart.center] using (chart.chart.continuousAt chart.mem_source).tendsto
  have hex : ∀ᶠ x in 𝓝 p, e x ∈ chart.chart.source :=
    (he.1.continuous.continuousAt (x := p)).preimage_mem_nhds (by
      simpa only [hp] using chart.chart.open_source.mem_nhds chart.mem_source)
  have hlocaleq : F ∘ e =ᶠ[𝓝 p] fun x => c x*F x := by
    filter_upwards [hchart.eventually hlocal,chart.chart.open_source.mem_nhds chart.mem_source,hex]
      with x hx hxs hexs
    dsimp only [F₀,C₀,t,Function.comp_apply] at hx
    rwa [chart.chart.left_inv hxs,chart.chart.left_inv hexs] at hx
  have hglobal := curveMeromorphic_eq_of_eventuallyEq a (F ∘ e) (fun x => c x*F x)
    (differentialHol_meromorphic a _ (hF.comp he.1))
    (differentialHol_meromorphic a _ (hc.mul hF)) p hlocaleq
  exact fun x => congrFun hglobal x

end

end ComplexGeometry
end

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
