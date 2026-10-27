/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Analysis.Complex.Cousin

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
instance riemannSphereSecondCountable : SecondCountableTopology RiemannSphere :=
  ChartedSpace.secondCountable_of_sigmaCompact ℂ RiemannSphere
universe uX uI
section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] (a : Atlas ℂ X)
def CurveMeromorphicOn (f : X → ℂ) (U : Set X) : Prop :=
  letI := a.charts
  ∀ x ∈ U, MeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x x)
variable {a} {ι : Type uI}
structure MeromorphicLineSection (L : LineTransition a ι) where
  coefficient : ι → X → ℂ
  meromorphic : ∀ i, CurveMeromorphicOn a (coefficient i) (L.domain i)
  overlap : ∀ i j x, x ∈ L.domain i → x ∈ L.domain j →
    coefficient i x = L.change i j x * coefficient j x
  nonzero : ∃ i x, x ∈ L.domain i ∧ coefficient i x ≠ 0
end

section
variable {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)

private theorem lineChart_transition (x y p : X)
    (hx : letI := a.charts; p ∈ (chartAt ℂ x).source)
    (hy : letI := a.charts; p ∈ (chartAt ℂ y).source) :
    letI := a.charts
    let e := chartAt ℂ x
    let d := chartAt ℂ y
    let t := e.symm.trans d
    AnalyticAt ℂ t (e p) ∧ deriv t (e p) ≠ 0 ∧ t (e p)=d p := by
  let := a.charts
  let := a.manifold
  let e := chartAt ℂ x
  let d := chartAt ℂ y
  let t := e.symm.trans d
  have hs : e p ∈ t.source := ⟨e.map_source hx,by
    change e.symm (e p) ∈ d.source
    rwa [e.left_inv hx]⟩
  have hm := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  have hn := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) y
  have hh : ContDiffOn ℂ 1 t t.source := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_of_mem_maximalAtlas hn).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hm).mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have hi : ContDiffOn ℂ 1 t.symm t.target := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_of_mem_maximalAtlas hm).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hn).mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have ht : AnalyticAt ℂ t (e p) :=
    (hh.differentiableOn one_ne_zero).analyticAt (t.open_source.mem_nhds hs)
  have hti : DifferentiableAt ℂ t.symm (t (e p)) :=
    ((hi.differentiableOn one_ne_zero) _ (t.map_source hs)).differentiableAt
      (t.open_target.mem_nhds (t.map_source hs))
  have hprod : deriv t.symm (t (e p))*deriv t (e p)=1 := by
    have hid := hti.hasDerivAt.comp (e p) ht.differentiableAt.hasDerivAt
    have heq : t.symm ∘ t =ᶠ[𝓝 (e p)] id := by
      filter_upwards [t.open_source.mem_nhds hs] with z hz
      exact t.left_inv hz
    exact (hid.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id (e p))
  have hd : deriv t (e p) ≠ 0 := by
    intro h
    rw [h,mul_zero] at hprod
    exact zero_ne_one hprod
  refine ⟨ht,hd,?_⟩
  change d (e.symm (e p))=d p
  rw [e.left_inv hx]

private theorem lineLocal_comp (f : X → ℂ) (x y p : X)
    (hx : letI := a.charts; p ∈ (chartAt ℂ x).source)
    (hy : letI := a.charts; p ∈ (chartAt ℂ y).source) :
    letI := a.charts
    curveLocalFunction a f x =ᶠ[𝓝 (chartAt ℂ x p)]
      curveLocalFunction a f y ∘ ((chartAt ℂ x).symm.trans (chartAt ℂ y)) := by
  let := a.charts
  let e := chartAt ℂ x
  let d := chartAt ℂ y
  let t := e.symm.trans d
  have hs : e p ∈ t.source := ⟨e.map_source hx,by
    change e.symm (e p) ∈ d.source
    rwa [e.left_inv hx]⟩
  filter_upwards [t.open_source.mem_nhds hs] with w hw
  exact (congrArg f (d.left_inv hw.2)).symm

private theorem lineLocal_nf (f : X → ℂ) (x p : X)
    (hx : letI := a.charts; p ∈ (chartAt ℂ x).source) :
    letI := a.charts
    MeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x p) ↔
      MeromorphicNFAt (curveLocalFunction a f p) (chartAt ℂ p p) := by
  let := a.charts
  obtain ⟨ht,hd,hp⟩ := lineChart_transition a x p p hx (mem_chart_source ℂ p)
  rw [meromorphicNFAt_congr (lineLocal_comp a f x p p hx (mem_chart_source ℂ p))]
  have he := meromorphicNFAt_comp_iff_of_deriv_ne_zero (f := curveLocalFunction a f p) ht hd
  rwa [hp] at he

private theorem lineLocal_mero (f : X → ℂ) (x p : X)
    (hx : letI := a.charts; p ∈ (chartAt ℂ x).source) :
    letI := a.charts
    MeromorphicAt (curveLocalFunction a f p) (chartAt ℂ p p) →
      MeromorphicAt (curveLocalFunction a f x) (chartAt ℂ x p) := by
  let := a.charts
  intro hf
  obtain ⟨ht,_,hp⟩ := lineChart_transition a x p p hx (mem_chart_source ℂ p)
  have hc := (show MeromorphicAt (curveLocalFunction a f p)
    (((chartAt ℂ x).symm.trans (chartAt ℂ p)) (chartAt ℂ x p)) by rwa [hp]).comp_analyticAt ht
  exact hc.congr ((lineLocal_comp a f x p p hx (mem_chart_source ℂ p)).symm.filter_mono nhdsWithin_le_nhds)

private theorem lineLocal_order (f : X → ℂ) (x p : X)
    (hx : letI := a.charts; p ∈ (chartAt ℂ x).source) :
    letI := a.charts
    meromorphicOrderAt (curveLocalFunction a f x) (chartAt ℂ x p)=curveMeromorphicOrder a f p := by
  let := a.charts
  obtain ⟨ht,hd,hp⟩ := lineChart_transition a x p p hx (mem_chart_source ℂ p)
  have he := meromorphicOrderAt_congr
    ((lineLocal_comp a f x p p hx (mem_chart_source ℂ p)).filter_mono nhdsWithin_le_nhds)
  have hc := meromorphicOrderAt_comp_of_deriv_ne_zero (f := curveLocalFunction a f p) ht hd
  rw [hp] at hc
  exact he.trans hc

private theorem lineLocal_hol (f : X → ℂ) (U : Set X) (hU : IsOpen U)
    (hf : HolOn a.charts complexCharts f U) (x p : X)
    (hx : letI := a.charts; p ∈ (chartAt ℂ x).source) (hp : p ∈ U) :
    letI := a.charts
    AnalyticAt ℂ (curveLocalFunction a f x) (chartAt ℂ x p) := by
  let := a.charts
  let := a.manifold
  let e := chartAt ℂ x
  have hm := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  have hi := (contMDiffOn_symm_of_mem_maximalAtlas hm).contMDiffAt
    (e.open_target.mem_nhds (e.map_source hx))
  have hfp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 f (e.symm (e p)) := by
    rw [e.left_inv hx]
    exact hf.contMDiffAt (hU.mem_nhds hp)
  have hc : ContDiffAt ℂ 1 (f ∘ e.symm) (e p) :=
    contMDiffAt_iff_contDiffAt.mp (hfp.comp _ hi)
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((hc.eventually (by norm_num)).mono fun _ h => h.differentiableAt one_ne_zero)

private theorem lineLocal_nhdsNE (x p : X)
    (hx : letI := a.charts; p ∈ (chartAt ℂ x).source) :
    letI := a.charts
    Tendsto (chartAt ℂ x) (𝓝[≠] p) (𝓝[≠] (chartAt ℂ x p)) := by
  let := a.charts
  exact tendsto_nhdsWithin_iff.mpr ⟨(chartAt ℂ x).continuousAt hx |>.tendsto.mono_left nhdsWithin_le_nhds,
    (chartAt ℂ x).eventually_ne_nhdsWithin hx⟩

private theorem lineLocal_nhdsNE_symm (x p : X)
    (hx : letI := a.charts; p ∈ (chartAt ℂ x).source) :
    letI := a.charts
    Tendsto (chartAt ℂ x).symm (𝓝[≠] (chartAt ℂ x p)) (𝓝[≠] p) := by
  let := a.charts
  let e := chartAt ℂ x
  have h := e.symm.eventually_ne_nhdsWithin (e.map_source hx)
  rw [e.left_inv hx] at h
  exact tendsto_nhdsWithin_iff.mpr ⟨(e.tendsto_symm hx).mono_left nhdsWithin_le_nhds,h⟩

end

section
variable {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)

private theorem lineLocal_eq (f g : X → ℂ) (x : X)
    (hf : letI := a.charts; MeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x x))
    (hg : letI := a.charts; MeromorphicNFAt (curveLocalFunction a g x) (chartAt ℂ x x))
    (he : f =ᶠ[𝓝[≠] x] g) : f =ᶠ[𝓝 x] g := by
  let := a.charts
  have hloc := (lineLocal_nhdsNE_symm a x x (mem_chart_source ℂ x)).eventually he
  exact (curveLocalFunction_eventuallyEq_iff a f g x).mp
    ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp hloc)

private theorem lineLocal_top (f : X → ℂ) (x : X)
    (hf : letI := a.charts; MeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x x)) :
    curveMeromorphicOrder a f x=⊤ ↔ f =ᶠ[𝓝 x] fun _ => 0 := by
  let := a.charts
  rw [← curveLocalFunction_eventuallyEq_iff a f (fun _ => 0) x]
  exact meromorphicOrderAt_eq_top_iff.trans
    (hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds analyticAt_const.meromorphicNFAt)

private theorem lineLocal_ne_zero (f : X → ℂ) (x : X)
    (hf : letI := a.charts; MeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x x))
    (hn : curveMeromorphicOrder a f x ≠ ⊤) : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
  let := a.charts
  let e := chartAt ℂ x
  have hh := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf.meromorphicAt).mp hn
  filter_upwards [(lineLocal_nhdsNE a x x (mem_chart_source ℂ x)).eventually hh,
    mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds (mem_chart_source ℂ x))] with y hy hys
  change f (e.symm (e y)) ≠ 0 at hy
  rwa [e.left_inv hys] at hy

variable {a} {ι : Type uI} (L : LineTransition a ι) (s : MeromorphicLineSection L)

private theorem lineSection_order_equal (i j : ι) (x : X)
    (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
    curveMeromorphicOrder a (s.coefficient i) x=curveMeromorphicOrder a (s.coefficient j) x := by
  let := a.charts
  have hchange := lineLocal_hol a (L.change i j) (L.domain i ∩ L.domain j)
    ((L.domain i).isOpen.inter (L.domain j).isOpen) (L.holomorphic i j) x x
    (mem_chart_source ℂ x) ⟨hi,hj⟩
  have hnonzero : curveLocalFunction a (L.change i j) x (chartAt ℂ x x) ≠ 0 := by
    change L.change i j ((chartAt ℂ x).symm (chartAt ℂ x x)) ≠ 0
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact L.nonzero i j x hi hj
  have hzero := hchange.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hnonzero
  have he : s.coefficient i =ᶠ[𝓝 x] fun y => L.change i j y*s.coefficient j y := by
    filter_upwards [(L.domain i).isOpen.mem_nhds hi,(L.domain j).isOpen.mem_nhds hj] with y hiy hjy
    exact s.overlap i j y hiy hjy
  have hc := (curveLocalFunction_eventuallyEq_iff a _ _ x).mpr he
  have ho := meromorphicOrderAt_congr (hc.filter_mono nhdsWithin_le_nhds)
  change meromorphicOrderAt (curveLocalFunction a (s.coefficient i) x) (chartAt ℂ x x)=_
  rw [ho]
  change meromorphicOrderAt (curveLocalFunction a (L.change i j) x*
    curveLocalFunction a (s.coefficient j) x) (chartAt ℂ x x)=_
  rw [meromorphicOrderAt_mul hchange.meromorphicAt (s.meromorphic j x hj).meromorphicAt,hzero,zero_add]
  rfl

private def lineSectionZero (x : X) : Prop :=
  ∀ i, x ∈ L.domain i → s.coefficient i =ᶠ[𝓝 x] fun _ => 0

private theorem lineSection_zero_iff (i : ι) (x : X) (hi : x ∈ L.domain i) :
    lineSectionZero L s x ↔ s.coefficient i =ᶠ[𝓝 x] fun _ => 0 := by
  refine ⟨fun h => h i hi,?_⟩
  intro h j hj
  filter_upwards [h,(L.domain i).isOpen.mem_nhds hi,(L.domain j).isOpen.mem_nhds hj] with y hy hiy hjy
  rw [s.overlap j i y hjy hiy,hy,mul_zero]

private theorem lineSection_zero_clopen : IsClopen {x | lineSectionZero L s x} := by
  refine ⟨isOpen_compl_iff.mp ?_,?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨i,hi⟩ := L.cover x
    have hn : curveMeromorphicOrder a (s.coefficient i) x ≠ ⊤ := by
      intro ho
      exact hx ((lineSection_zero_iff L s i x hi).mpr
        ((lineLocal_top a _ x (s.meromorphic i x hi)).mp ho))
    have hne := eventually_nhdsWithin_iff.mp (lineLocal_ne_zero a _ x (s.meromorphic i x hi) hn)
    filter_upwards [hne,(L.domain i).isOpen.mem_nhds hi] with y hy hiy
    intro hzero
    by_cases hyx : y=x
    · exact hx (hyx ▸ hzero)
    · exact hy hyx ((hzero i hiy).eq_of_nhds)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨i,hi⟩ := L.cover x
    have hzero := (lineSection_zero_iff L s i x hi).mp hx
    filter_upwards [eventually_eventually_nhds.mpr hzero,(L.domain i).isOpen.mem_nhds hi] with y hy hiy
    exact (lineSection_zero_iff L s i y hiy).mpr hy

private theorem lineSection_order_finite [ConnectedSpace X] (i : ι) (x : X)
    (hi : x ∈ L.domain i) : curveMeromorphicOrder a (s.coefficient i) x ≠ ⊤ := by
  intro ho
  have hzero : lineSectionZero L s x := (lineSection_zero_iff L s i x hi).mpr
    ((lineLocal_top a _ x (s.meromorphic i x hi)).mp ho)
  have hall := (lineSection_zero_clopen L s).eq_univ ⟨x,hzero⟩
  obtain ⟨j,y,hj,hn⟩ := s.nonzero
  have hy : lineSectionZero L s y := by
    change y ∈ {x | lineSectionZero L s x}
    rw [hall]
    trivial
  exact hn ((hy j hj).eq_of_nhds)

end

section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] {a : Atlas ℂ X} {ι : Type uI}
variable (L : LineTransition a ι) (s : MeromorphicLineSection L)

/-- The divisor of a nonzero meromorphic section, computed in any local holomorphic frame. -/
def lineSectionDivisor [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    (L : LineTransition a ι) (s : MeromorphicLineSection L) : X → ℤ := fun x =>
  (curveMeromorphicOrder a (s.coefficient (Classical.choose (L.cover x))) x).untop
    (lineSection_order_finite L s _ x (Classical.choose_spec (L.cover x)))

theorem lineSectionDivisor_frame (i : ι) (x : X) (hx : x ∈ L.domain i) :
    curveMeromorphicOrder a (s.coefficient i) x = lineSectionDivisor L s x := by
  rw [lineSectionDivisor,WithTop.coe_untop]
  exact lineSection_order_equal L s i _ x hx (Classical.choose_spec (L.cover x))

theorem lineSectionDivisor_locallyFinite :
    LocallyFinite (fun x : {x : X // lineSectionDivisor L s x ≠ 0} => ({x.val} : Set X)) := by
  let := a.charts
  intro x
  obtain ⟨i,hi⟩ := L.cover x
  let e := chartAt ℂ x
  have hm := (s.meromorphic i x hi).meromorphicAt
  have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp
    (lineSection_order_finite L s i x hi)
  have hzero : ∀ᶠ y in 𝓝[≠] x, lineSectionDivisor L s y=0 := by
    filter_upwards [(lineLocal_nhdsNE a x x (mem_chart_source ℂ x)).eventually hm.eventually_analyticAt,
      (lineLocal_nhdsNE a x x (mem_chart_source ℂ x)).eventually hne,
      mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds (mem_chart_source ℂ x)),
      mem_nhdsWithin_of_mem_nhds ((L.domain i).isOpen.mem_nhds hi)] with y hya hyn hys hiy
    have ho := hya.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hyn
    rw [lineLocal_order a _ x y hys,lineSectionDivisor_frame L s i y hiy] at ho
    exact WithTop.coe_eq_zero.mp ho
  let V := {y | y ≠ x → lineSectionDivisor L s y=0}
  have hV : V ∈ 𝓝 x := eventually_nhdsWithin_iff.mp hzero
  refine ⟨V,hV,?_⟩
  apply Set.Finite.of_finite_image (f := fun z : {x : X // lineSectionDivisor L s x ≠ 0} => z.val)
  · apply (Set.finite_singleton x).subset
    rintro _ ⟨y,⟨z,hzy,hzV⟩,rfl⟩
    have hyV : y.val ∈ V := (Set.mem_singleton_iff.mp hzy) ▸ hzV
    by_contra hne
    exact y.property (hyV hne)
  · exact Subtype.val_injective.injOn

end


section
variable {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X)

private def LineMeromorphicOn (f : X → ℂ) (U : Set X) : Prop :=
  letI := a.charts
  ∀ x ∈ U, MeromorphicAt (curveLocalFunction a f x) (chartAt ℂ x x)

private def lineNormalize (f : X → ℂ) (x : X) : ℂ :=
  letI := a.charts
  toMeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x x) (chartAt ℂ x x)

private theorem lineNormalize_chart (f : X → ℂ) (x p : X)
    (hx : letI := a.charts; p ∈ (chartAt ℂ x).source)
    (hf : letI := a.charts; MeromorphicAt (curveLocalFunction a f p) (chartAt ℂ p p)) :
    letI := a.charts
    lineNormalize a f p=toMeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x p) (chartAt ℂ x p) := by
  let := a.charts
  let e := chartAt ℂ x
  let d := chartAt ℂ p
  let t := e.symm.trans d
  obtain ⟨ht,hd,hp⟩ := lineChart_transition a x p p hx (mem_chart_source ℂ p)
  have hS := lineLocal_mero a f x p hx hf
  have hnR : MeromorphicNFAt (toMeromorphicNFAt (curveLocalFunction a f p) (d p) ∘ t) (e p) := by
    apply MeromorphicNFAt.comp_analyticAt _ ht
    rw [hp]
    exact meromorphicNFAt_toMeromorphicNFAt
  have hnS : MeromorphicNFAt (toMeromorphicNFAt (curveLocalFunction a f x) (e p)) (e p) :=
    meromorphicNFAt_toMeromorphicNFAt
  have hf' : MeromorphicAt (curveLocalFunction a f p) (t (e p)) := by rwa [hp]
  have hmap := (ht.differentiableAt.hasDerivAt.tendsto_nhdsNE hd).eventually hf'.eq_nhdsNE_toMeromorphicNFAt
  rw [hp] at hmap
  have he : toMeromorphicNFAt (curveLocalFunction a f x) (e p) =ᶠ[𝓝[≠] (e p)]
      toMeromorphicNFAt (curveLocalFunction a f p) (d p) ∘ t :=
    hS.eq_nhdsNE_toMeromorphicNFAt.symm.trans
      (((lineLocal_comp a f x p p hx (mem_chart_source ℂ p)).filter_mono nhdsWithin_le_nhds).trans hmap)
  have heq := ((hnS.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hnR).mp he).eq_of_nhds
  change toMeromorphicNFAt (curveLocalFunction a f x) (e p) (e p)=
    toMeromorphicNFAt (curveLocalFunction a f p) (d p) (t (e p)) at heq
  rw [show t (e p)=d p from hp] at heq
  exact heq.symm

private theorem lineNormalize_local (f : X → ℂ) (U : Set X) (hU : IsOpen U)
    (hf : LineMeromorphicOn a f U) (x : X) (hx : x ∈ U) :
    letI := a.charts
    curveLocalFunction a (lineNormalize a f) x =ᶠ[𝓝 (chartAt ℂ x x)]
      toMeromorphicNFAt (curveLocalFunction a f x) (chartAt ℂ x x) := by
  let := a.charts
  let e := chartAt ℂ x
  let V := e.target ∩ e.symm ⁻¹' U
  have hV : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hxV : e x ∈ V := ⟨e.map_source (mem_chart_source ℂ x),by
    change e.symm (e x) ∈ U
    rwa [e.left_inv (mem_chart_source ℂ x)]⟩
  have hfm : MeromorphicOn (curveLocalFunction a f x) V := by
    intro w hw
    have hh := lineLocal_mero a f x (e.symm w) (e.map_target hw.1) (hf _ hw.2)
    rwa [e.right_inv hw.1] at hh
  have hEq : curveLocalFunction a (lineNormalize a f) x =ᶠ[𝓝 (e x)]
      toMeromorphicNFOn (curveLocalFunction a f x) V := by
    filter_upwards [hV.mem_nhds hxV] with w hw
    have hh := lineNormalize_chart a f x (e.symm w) (e.map_target hw.1) (hf _ hw.2)
    rw [e.right_inv hw.1] at hh
    exact hh.trans (toMeromorphicNFOn_eq_toMeromorphicNFAt hfm hw).symm
  exact hEq.trans (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hfm hxV)

private theorem lineNormalize_meromorphic (f : X → ℂ) (U : Set X) (hU : IsOpen U)
    (hf : LineMeromorphicOn a f U) : CurveMeromorphicOn a (lineNormalize a f) U := by
  let := a.charts
  intro x hx
  rw [meromorphicNFAt_congr (lineNormalize_local a f U hU hf x hx)]
  exact meromorphicNFAt_toMeromorphicNFAt

private theorem lineNormalize_germ (f : X → ℂ) (U : Set X) (hU : IsOpen U)
    (hf : LineMeromorphicOn a f U) (x : X) (hx : x ∈ U) :
    lineNormalize a f =ᶠ[𝓝[≠] x] f := by
  let := a.charts
  let e := chartAt ℂ x
  have he := ((lineNormalize_local a f U hU hf x hx).filter_mono nhdsWithin_le_nhds).trans
    (hf x hx).eq_nhdsNE_toMeromorphicNFAt.symm
  filter_upwards [(lineLocal_nhdsNE a x x (mem_chart_source ℂ x)).eventually he,
    mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds (mem_chart_source ℂ x))] with y hy hys
  change lineNormalize a f (e.symm (e y))=f (e.symm (e y)) at hy
  rwa [e.left_inv hys] at hy

private theorem lineNormalize_order (f : X → ℂ) (U : Set X) (hU : IsOpen U)
    (hf : LineMeromorphicOn a f U) (x : X) (hx : x ∈ U) :
    curveMeromorphicOrder a (lineNormalize a f) x=curveMeromorphicOrder a f x := by
  let := a.charts
  exact (meromorphicOrderAt_congr
    ((lineNormalize_local a f U hU hf x hx).filter_mono nhdsWithin_le_nhds)).trans
      (hf x hx).meromorphicOrderAt_toMeromorphicNFAt

private theorem lineHol_of_order (f : X → ℂ) (U : Set X)
    (hf : CurveMeromorphicOn a f U) (ho : ∀ x ∈ U, 0 ≤ curveMeromorphicOrder a f x) :
    HolOn a.charts complexCharts f U := by
  let := a.charts
  let := a.manifold
  intro x hx
  have ha := (hf x hx).meromorphicOrderAt_nonneg_iff_analyticAt.mp (ho x hx)
  have hi := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  have hc := contMDiffAt_of_mem_maximalAtlas hi (mem_chart_source ℂ x)
  have hcomp := ha.contDiffAt.contMDiffAt.comp x hc
  apply ContMDiffAt.contMDiffWithinAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  exact (congrArg f ((chartAt ℂ x).left_inv hy)).symm

private theorem lineCut_germ (f : X → ℂ) (U : Set X) (hU : IsOpen U) (x : X) (hx : x ∈ U) :
    U.indicator f =ᶠ[𝓝 x] f := by
  filter_upwards [hU.mem_nhds hx] with y hy
  exact Set.indicator_of_mem hy f

private theorem lineCut_meromorphic (f : X → ℂ) (U : Set X) (hU : IsOpen U)
    (hf : CurveMeromorphicOn a f U) : CurveMeromorphicOn a (U.indicator f) U := by
  let := a.charts
  intro x hx
  exact (meromorphicNFAt_congr ((curveLocalFunction_eventuallyEq_iff a _ _ x).mpr
    (lineCut_germ f U hU x hx))).mpr (hf x hx)

private theorem lineCut_hol (f : X → ℂ) (U : Set X) (_hU : IsOpen U)
    (hf : HolOn a.charts complexCharts f U) : HolOn a.charts complexCharts (U.indicator f) U := by
  let := a.charts
  apply hf.congr
  intro x hx
  exact Set.indicator_of_mem hx f

private theorem lineLocal_order_congr (f g : X → ℂ) (x : X) (he : f =ᶠ[𝓝[≠] x] g) :
    curveMeromorphicOrder a f x=curveMeromorphicOrder a g x := by
  let := a.charts
  exact meromorphicOrderAt_congr ((lineLocal_nhdsNE_symm a x x (mem_chart_source ℂ x)).eventually he)

end

section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] {a : Atlas ℂ X} {ι : Type uI}
variable (L : LineTransition a ι) (s : MeromorphicLineSection L)

structure DivisorSection (D : X → ℤ) (U : TopologicalSpace.Opens X) where
  value : X → ℂ
  meromorphic : CurveMeromorphicOn a value U
  outside : ∀ x, x ∉ U → value x = 0
  order : ∀ x ∈ U, 0 ≤ curveMeromorphicOrder a value x + (D x : WithTop ℤ)
structure LineSectionOn (U : TopologicalSpace.Opens X) where
  coefficient : ι → X → ℂ
  holomorphic : ∀ i, HolOn a.charts complexCharts (coefficient i) (L.domain i ∩ U)
  outside : ∀ i x, x ∉ (L.domain i ∩ U : Set X) → coefficient i x = 0
  overlap : ∀ i j x, x ∈ L.domain i → x ∈ L.domain j → x ∈ U →
    coefficient i x = L.change i j x * coefficient j x

end


section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] {a : Atlas ℂ X} {ι : Type uI}
variable (L : LineTransition a ι) (s : MeromorphicLineSection L)

private def lineProduct (U : TopologicalSpace.Opens X)
    (f : DivisorSection (a := a) (lineSectionDivisor L s) U) (i : ι) : X → ℂ :=
  (L.domain i ∩ U : Set X).indicator (lineNormalize a (fun x => f.value x*s.coefficient i x))

private theorem lineProduct_meromorphic (U : TopologicalSpace.Opens X)
    (f : DivisorSection (a := a) (lineSectionDivisor L s) U) (i : ι) :
    LineMeromorphicOn a (fun x => f.value x*s.coefficient i x) (L.domain i ∩ U) := by
  let := a.charts
  intro x hx
  exact (f.meromorphic x hx.2).meromorphicAt.mul (s.meromorphic i x hx.1).meromorphicAt

private theorem lineProduct_order (U : TopologicalSpace.Opens X)
    (f : DivisorSection (a := a) (lineSectionDivisor L s) U) (i : ι) (x : X)
    (hi : x ∈ L.domain i) (hx : x ∈ U) :
    0 ≤ curveMeromorphicOrder a (fun y => f.value y*s.coefficient i y) x := by
  let := a.charts
  have ho := meromorphicOrderAt_mul (f.meromorphic x hx).meromorphicAt (s.meromorphic i x hi).meromorphicAt
  change curveMeromorphicOrder a (fun y => f.value y*s.coefficient i y) x=
    curveMeromorphicOrder a f.value x+curveMeromorphicOrder a (s.coefficient i) x at ho
  rw [ho,lineSectionDivisor_frame L s i x hi]
  exact f.order x hx

private theorem lineProduct_hol (U : TopologicalSpace.Opens X)
    (f : DivisorSection (a := a) (lineSectionDivisor L s) U) (i : ι) :
    HolOn a.charts complexCharts (lineProduct L s U f i) (L.domain i ∩ U) := by
  apply lineCut_hol a _ _ ((L.domain i).isOpen.inter U.isOpen)
  apply lineHol_of_order a _ _
    (lineNormalize_meromorphic a _ _ ((L.domain i).isOpen.inter U.isOpen)
      (lineProduct_meromorphic L s U f i))
  intro x hx
  rw [lineNormalize_order a _ _ ((L.domain i).isOpen.inter U.isOpen)
    (lineProduct_meromorphic L s U f i) x hx]
  exact lineProduct_order L s U f i x hx.1 hx.2

private theorem lineProduct_germ (U : TopologicalSpace.Opens X)
    (f : DivisorSection (a := a) (lineSectionDivisor L s) U) (i : ι) (x : X)
    (hi : x ∈ L.domain i) (hx : x ∈ U) :
    lineProduct L s U f i =ᶠ[𝓝[≠] x] fun y => f.value y*s.coefficient i y :=
  ((lineCut_germ _ _ ((L.domain i).isOpen.inter U.isOpen) x ⟨hi,hx⟩).filter_mono nhdsWithin_le_nhds).trans
    (lineNormalize_germ a _ _ ((L.domain i).isOpen.inter U.isOpen)
      (lineProduct_meromorphic L s U f i) x ⟨hi,hx⟩)

private def lineMultiply (U : TopologicalSpace.Opens X)
    (f : DivisorSection (a := a) (lineSectionDivisor L s) U) : LineSectionOn L U where
  coefficient := lineProduct L s U f
  holomorphic := lineProduct_hol L s U f
  outside := fun i x hx => Set.indicator_of_notMem hx _
  overlap := by
    let := a.charts
    intro i j x hi hj hx
    have hleft := lineLocal_hol a _ _ ((L.domain i).isOpen.inter U.isOpen)
      (lineProduct_hol L s U f i) x x (mem_chart_source ℂ x) ⟨hi,hx⟩
    have hright := (lineLocal_hol a _ _ ((L.domain i).isOpen.inter (L.domain j).isOpen)
      (L.holomorphic i j) x x (mem_chart_source ℂ x) ⟨hi,hj⟩).mul
        (lineLocal_hol a _ _ ((L.domain j).isOpen.inter U.isOpen)
          (lineProduct_hol L s U f j) x x (mem_chart_source ℂ x) ⟨hj,hx⟩)
    apply Filter.EventuallyEq.eq_of_nhds
    apply lineLocal_eq a (lineProduct L s U f i) (fun y => L.change i j y*lineProduct L s U f j y) x
      hleft.meromorphicNFAt hright.meromorphicNFAt
    filter_upwards [lineProduct_germ L s U f i x hi hx,lineProduct_germ L s U f j x hj hx,
      mem_nhdsWithin_of_mem_nhds ((L.domain i).isOpen.mem_nhds hi),
      mem_nhdsWithin_of_mem_nhds ((L.domain j).isOpen.mem_nhds hj)] with y hiy hjy hdi hdj
    rw [hiy,hjy,s.overlap i j y hdi hdj]
    ring

private def lineRawDivision (U : TopologicalSpace.Opens X) (f : LineSectionOn L U) (x : X) : ℂ :=
  f.coefficient (Classical.choose (L.cover x)) x/s.coefficient (Classical.choose (L.cover x)) x

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] in
private theorem lineRawDivision_local (U : TopologicalSpace.Opens X) (f : LineSectionOn L U)
    (i : ι) (x : X) (hi : x ∈ L.domain i) (hx : x ∈ U) :
    lineRawDivision L s U f =ᶠ[𝓝 x] fun y => f.coefficient i y/s.coefficient i y := by
  filter_upwards [(L.domain i).isOpen.mem_nhds hi,U.isOpen.mem_nhds hx] with y hiy hyU
  dsimp only [lineRawDivision]
  let j := Classical.choose (L.cover y)
  have hj : y ∈ L.domain j := Classical.choose_spec (L.cover y)
  rw [f.overlap j i y hj hiy hyU,s.overlap j i y hj hiy]
  exact mul_div_mul_left _ _ (L.nonzero j i y hj hiy)

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] in
private theorem lineRawDivision_meromorphic (U : TopologicalSpace.Opens X) (f : LineSectionOn L U) :
    LineMeromorphicOn a (lineRawDivision L s U f) U := by
  let := a.charts
  intro x hx
  obtain ⟨i,hi⟩ := L.cover x
  have hn := lineLocal_hol a _ _ ((L.domain i).isOpen.inter U.isOpen)
    (f.holomorphic i) x x (mem_chart_source ℂ x) ⟨hi,hx⟩
  have hq := hn.meromorphicAt.div (s.meromorphic i x hi).meromorphicAt
  have he := (curveLocalFunction_eventuallyEq_iff a _ _ x).mpr
    (lineRawDivision_local L s U f i x hi hx)
  exact hq.congr (he.symm.filter_mono nhdsWithin_le_nhds)

private theorem lineRawDivision_order (U : TopologicalSpace.Opens X) (f : LineSectionOn L U)
    (x : X) (hx : x ∈ U) :
    0 ≤ curveMeromorphicOrder a (lineRawDivision L s U f) x+(lineSectionDivisor L s x : WithTop ℤ) := by
  let := a.charts
  obtain ⟨i,hi⟩ := L.cover x
  have hn := lineLocal_hol a _ _ ((L.domain i).isOpen.inter U.isOpen)
    (f.holomorphic i) x x (mem_chart_source ℂ x) ⟨hi,hx⟩
  have he : lineRawDivision L s U f =ᶠ[𝓝[≠] x] fun y => f.coefficient i y/s.coefficient i y :=
    (lineRawDivision_local L s U f i x hi hx).filter_mono nhdsWithin_le_nhds
  rw [lineLocal_order_congr a _ _ x he]
  have ho := meromorphicOrderAt_div hn.meromorphicAt (s.meromorphic i x hi).meromorphicAt
  change curveMeromorphicOrder a (fun y => f.coefficient i y/s.coefficient i y) x=
    curveMeromorphicOrder a (f.coefficient i) x-curveMeromorphicOrder a (s.coefficient i) x at ho
  rw [ho,lineSectionDivisor_frame L s i x hi]
  have hnonneg : 0 ≤ curveMeromorphicOrder a (f.coefficient i) x := hn.meromorphicOrderAt_nonneg
  simpa using hnonneg

private def lineDivide (U : TopologicalSpace.Opens X) (f : LineSectionOn L U) :
    DivisorSection (a := a) (lineSectionDivisor L s) U where
  value := (U : Set X).indicator (lineNormalize a (lineRawDivision L s U f))
  meromorphic := lineCut_meromorphic a _ U U.isOpen
    (lineNormalize_meromorphic a _ U U.isOpen (lineRawDivision_meromorphic L s U f))
  outside := fun x hx => Set.indicator_of_notMem hx _
  order := by
    intro x hx
    rw [lineLocal_order_congr a _ _ x ((lineCut_germ _ U U.isOpen x hx).filter_mono nhdsWithin_le_nhds),
      lineNormalize_order a _ U U.isOpen (lineRawDivision_meromorphic L s U f) x hx]
    exact lineRawDivision_order L s U f x hx

private theorem lineDivide_germ (U : TopologicalSpace.Opens X) (f : LineSectionOn L U)
    (i : ι) (x : X) (hi : x ∈ L.domain i) (hx : x ∈ U) :
    (lineDivide L s U f).value =ᶠ[𝓝[≠] x] fun y => f.coefficient i y/s.coefficient i y := by
  change (U : Set X).indicator (lineNormalize a (lineRawDivision L s U f)) =ᶠ[𝓝[≠] x] _
  exact (((lineCut_germ (lineNormalize a (lineRawDivision L s U f)) (U : Set X) U.isOpen x hx).filter_mono nhdsWithin_le_nhds).trans
    (lineNormalize_germ a _ U U.isOpen (lineRawDivision_meromorphic L s U f) x hx)).trans
      ((lineRawDivision_local L s U f i x hi hx).filter_mono nhdsWithin_le_nhds)

end


section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] {a : Atlas ℂ X} {ι : Type uI}
variable (L : LineTransition a ι) (s : MeromorphicLineSection L)

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] in
private theorem divisorSection_ext {D : X → ℤ} {U : TopologicalSpace.Opens X}
    (f g : DivisorSection (a := a) D U) (he : f.value=g.value) : f=g := by
  cases f
  cases g
  cases he
  rfl

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] in
private theorem lineSectionOn_ext {U : TopologicalSpace.Opens X}
    (f g : LineSectionOn L U) (he : f.coefficient=g.coefficient) : f=g := by
  cases f
  cases g
  cases he
  rfl

private theorem lineDivide_multiply (U : TopologicalSpace.Opens X)
    (f : DivisorSection (a := a) (lineSectionDivisor L s) U) :
    lineDivide L s U (lineMultiply L s U f)=f := by
  apply divisorSection_ext
  funext x
  by_cases hx : x ∈ U
  · obtain ⟨i,hi⟩ := L.cover x
    apply Filter.EventuallyEq.eq_of_nhds
    apply lineLocal_eq a (lineDivide L s U (lineMultiply L s U f)).value f.value x
      ((lineDivide L s U (lineMultiply L s U f)).meromorphic x hx) (f.meromorphic x hx)
    filter_upwards [lineDivide_germ L s U (lineMultiply L s U f) i x hi hx,
      lineProduct_germ L s U f i x hi hx,
      lineLocal_ne_zero a _ x (s.meromorphic i x hi) (lineSection_order_finite L s i x hi)]
      with y hdiv hmul hne
    change (lineDivide L s U (lineMultiply L s U f)).value y=lineProduct L s U f i y/s.coefficient i y at hdiv
    rw [hdiv,hmul,mul_div_cancel_right₀ _ hne]
  · rw [(lineDivide L s U (lineMultiply L s U f)).outside x hx,f.outside x hx]

private theorem lineMultiply_divide (U : TopologicalSpace.Opens X) (f : LineSectionOn L U) :
    lineMultiply L s U (lineDivide L s U f)=f := by
  let := a.charts
  apply lineSectionOn_ext L
  funext i x
  by_cases hx : x ∈ (L.domain i ∩ U : Set X)
  · have hleft := lineLocal_hol a _ _ ((L.domain i).isOpen.inter U.isOpen)
      ((lineMultiply L s U (lineDivide L s U f)).holomorphic i) x x (mem_chart_source ℂ x) hx
    have hright := lineLocal_hol a _ _ ((L.domain i).isOpen.inter U.isOpen)
      (f.holomorphic i) x x (mem_chart_source ℂ x) hx
    apply Filter.EventuallyEq.eq_of_nhds
    apply lineLocal_eq a ((lineMultiply L s U (lineDivide L s U f)).coefficient i) (f.coefficient i) x
      hleft.meromorphicNFAt hright.meromorphicNFAt
    filter_upwards [lineProduct_germ L s U (lineDivide L s U f) i x hx.1 hx.2,
      lineDivide_germ L s U f i x hx.1 hx.2,
      lineLocal_ne_zero a _ x (s.meromorphic i x hx.1) (lineSection_order_finite L s i x hx.1)]
      with y hmul hdiv hne
    change lineProduct L s U (lineDivide L s U f) i y=f.coefficient i y
    rw [hmul,hdiv,div_mul_cancel₀ _ hne]
  · rw [(lineMultiply L s U (lineDivide L s U f)).outside i x hx,f.outside i x hx]


/-- Multiplication by a meromorphic section identifies its divisor sheaf with its line sheaf. -/
def divisorMultiplication [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    (U : TopologicalSpace.Opens X) :
    DivisorSection (a := a) (lineSectionDivisor L s) U ≃ LineSectionOn L U where
  toFun := lineMultiply L s U
  invFun := lineDivide L s U
  left_inv := lineDivide_multiply L s U
  right_inv := lineMultiply_divide L s U

theorem divisorMultiplication_germ (U : TopologicalSpace.Opens X)
    (f : DivisorSection (a := a) (lineSectionDivisor L s) U) (i : ι) (x : X)
    (hx : x ∈ U) (hi : x ∈ L.domain i) :
    (divisorMultiplication L s U f).coefficient i =ᶠ[𝓝[≠] x] (fun y => f.value y*s.coefficient i y) :=
  lineProduct_germ L s U f i x hi hx

theorem divisorDivision_germ (U : TopologicalSpace.Opens X) (f : LineSectionOn L U)
    (i : ι) (x : X) (hx : x ∈ U) (hi : x ∈ L.domain i) :
    ((divisorMultiplication L s U).symm f).value =ᶠ[𝓝[≠] x]
      (fun y => f.coefficient i y/s.coefficient i y) :=
  lineDivide_germ L s U f i x hi hx

/-- Restriction of a divisor section, extended by zero outside the smaller open set. -/
def divisorSectionRestrict [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    (D : X → ℤ) (U V : TopologicalSpace.Opens X) (hVU : V ≤ U)
    (f : DivisorSection (a := a) D U) : DivisorSection (a := a) D V where
  value := (V : Set X).indicator f.value
  meromorphic := lineCut_meromorphic a _ V V.isOpen (fun x hx => f.meromorphic x (hVU hx))
  outside := fun x hx => Set.indicator_of_notMem hx _
  order := by
    intro x hx
    rw [lineLocal_order_congr a _ _ x ((lineCut_germ _ V V.isOpen x hx).filter_mono nhdsWithin_le_nhds)]
    exact f.order x (hVU hx)

/-- Restriction of a line section, extended by zero outside each restricted frame domain. -/
def lineSectionRestrict [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    (U V : TopologicalSpace.Opens X) (hVU : V ≤ U)
    (f : LineSectionOn L U) : LineSectionOn L V where
  coefficient := fun i => (L.domain i ∩ V : Set X).indicator (f.coefficient i)
  holomorphic := by
    let := a.charts
    intro i
    exact lineCut_hol a _ _ ((L.domain i).isOpen.inter V.isOpen)
      ((f.holomorphic i).mono (fun _ hx => ⟨hx.1,hVU hx.2⟩))
  outside := fun i x hx => Set.indicator_of_notMem hx _
  overlap := by
    intro i j x hi hj hx
    rw [Set.indicator_of_mem (show x ∈ (L.domain i ∩ V : Set X) from ⟨hi,hx⟩),
      Set.indicator_of_mem (show x ∈ (L.domain j ∩ V : Set X) from ⟨hj,hx⟩)]
    exact f.overlap i j x hi hj (hVU hx)

theorem divisorMultiplication_natural (U V : TopologicalSpace.Opens X) (hVU : V ≤ U)
    (f : DivisorSection (a := a) (lineSectionDivisor L s) U) :
    divisorMultiplication L s V (divisorSectionRestrict (lineSectionDivisor L s) U V hVU f) =
      lineSectionRestrict L U V hVU (divisorMultiplication L s U f) := by
  let := a.charts
  let fV := divisorSectionRestrict (lineSectionDivisor L s) U V hVU f
  let A := divisorMultiplication L s V fV
  let B := lineSectionRestrict L U V hVU (divisorMultiplication L s U f)
  apply lineSectionOn_ext L
  funext i x
  by_cases hx : x ∈ (L.domain i ∩ V : Set X)
  · have hA := lineLocal_hol a _ _ ((L.domain i).isOpen.inter V.isOpen)
      (A.holomorphic i) x x (mem_chart_source ℂ x) hx
    have hB := lineLocal_hol a _ _ ((L.domain i).isOpen.inter V.isOpen)
      (B.holomorphic i) x x (mem_chart_source ℂ x) hx
    apply Filter.EventuallyEq.eq_of_nhds
    apply lineLocal_eq a (A.coefficient i) (B.coefficient i) x hA.meromorphicNFAt hB.meromorphicNFAt
    have hV := (lineCut_germ f.value V V.isOpen x hx.2).filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ))
    have hR := (lineCut_germ ((divisorMultiplication L s U f).coefficient i)
      (L.domain i ∩ V : Set X) ((L.domain i).isOpen.inter V.isOpen) x hx)
    filter_upwards [divisorMultiplication_germ L s V fV i x hx.2 hx.1,
      divisorMultiplication_germ L s U f i x (hVU hx.2) hx.1,hV,
      hR.filter_mono nhdsWithin_le_nhds] with y hyV hyU hyf hyR
    change fV.value y=f.value y at hyf
    change B.coefficient i y=(divisorMultiplication L s U f).coefficient i y at hyR
    exact hyV.trans ((congrArg (fun z => z*s.coefficient i y) hyf).trans (hyU.symm.trans hyR.symm))
  · exact (A.outside i x hx).trans (B.outside i x hx).symm

end

section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] {a : Atlas ℂ X} {ι : Type uI}

theorem divisorSectionRestrict_value (D : X → ℤ) (U V : TopologicalSpace.Opens X) (hVU : V ≤ U)
    (f : DivisorSection (a := a) D U) (x : X) (hx : x ∈ V) :
    (divisorSectionRestrict D U V hVU f).value x=f.value x := Set.indicator_of_mem hx _

theorem lineSectionRestrict_coefficient (L : LineTransition a ι)
    (U V : TopologicalSpace.Opens X) (hVU : V ≤ U) (f : LineSectionOn L U)
    (i : ι) (x : X) (hx : x ∈ V) (hi : x ∈ L.domain i) :
    (lineSectionRestrict L U V hVU f).coefficient i x=f.coefficient i x :=
  Set.indicator_of_mem (show x ∈ (L.domain i ∩ V : Set X) from ⟨hi,hx⟩) _

end

end ComplexGeometry
end
