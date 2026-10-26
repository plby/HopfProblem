/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Analysis.Complex.RiemannMapping.TriangleGeometry
import Lib.Geometry.Complex.PeriodBasics
import Lib.Analysis.Complex.RiemannMapping.Existence
import Lib.Analysis.Complex.RiemannMapping.ConformalExtension
import Lib.Analysis.Complex.RiemannMapping.DiscCompactification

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

/-- Equality of curve functions near a point is equivalent to equality in its preferred coordinate. -/
theorem curveLocalFunction_eventuallyEq_iff (f g : X → ℂ) (x : X) :
    (letI := a.charts
     curveLocalFunction a f x =ᶠ[𝓝 (chartAt ℂ x x)] curveLocalFunction a g x) ↔
    f =ᶠ[𝓝 x] g := by
  letI := a.charts
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  constructor
  · intro h
    filter_upwards [h.comp_tendsto (e.continuousAt hx),e.open_source.mem_nhds hx] with y hy hys
    change f (e.symm (e y)) = g (e.symm (e y)) at hy
    rwa [e.left_inv hys] at hy
  · intro h
    apply h.comp_tendsto
    simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto

/-- Identity theorem: the points near which two normal-form meromorphic curve functions agree
form a clopen set. -/
theorem curveMeromorphic_eventuallyEq_isClopen (f g : X → ℂ)
    (hf : CurveMeromorphic a f) (hg : CurveMeromorphic a g) :
    IsClopen {x | f =ᶠ[𝓝 x] g} := by
  letI := a.charts
  refine ⟨isOpen_compl_iff.mp ?_,isOpen_setOfPred_eventually_nhds⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let e := chartAt ℂ x
  have hxs := mem_chart_source ℂ x
  have hn : ∀ᶠ z in 𝓝[≠] (e x), curveLocalFunction a f x z ≠ curveLocalFunction a g x z := by
    rw [← Filter.not_frequently]
    intro h
    apply hx
    apply (curveLocalFunction_eventuallyEq_iff a f g x).mp
    exact ((hf x).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg x)).mp
      ((MeromorphicAt.frequently_eq_iff_eventuallyEq (hf x).meromorphicAt (hg x).meromorphicAt).mp h)
  have hn' := eventually_nhdsWithin_iff.mp hn
  filter_upwards [(e.continuousAt hxs).tendsto hn',e.open_source.mem_nhds hxs] with y hy hys
  intro he
  by_cases hyx : y = x
  · exact hx (hyx ▸ he)
  · have hey : e y ≠ e x := fun h => hyx (e.injOn hys hxs h)
    apply hy hey
    change f (e.symm (e y)) = g (e.symm (e y))
    rw [e.left_inv hys]
    exact he.self_of_nhds

/-- Identity theorem: on a connected curve, two normal-form meromorphic functions agreeing near
one point agree everywhere. -/
theorem curveMeromorphic_eq_of_eventuallyEq [PreconnectedSpace X] (f g : X → ℂ) (hf : CurveMeromorphic a f)
    (hg : CurveMeromorphic a g) (x : X) (he : f =ᶠ[𝓝 x] g) : f = g := by
  have hU := (curveMeromorphic_eventuallyEq_isClopen a f g hf hg).eq_univ ⟨x,he⟩
  funext y
  have hy : y ∈ {x | f =ᶠ[𝓝 x] g} := by rw [hU]; trivial
  exact hy.self_of_nhds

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

/-- The principal root used to straighten a finite upper-half-plane corner. -/
def triangleCornerRoot (k : ℕ) (q : ℂ) : ℂ := q ^ ((k : ℂ)⁻¹)

/-- Raising the principal root to its positive integral degree recovers the input. -/
theorem triangleCornerRoot_pow (k : ℕ) (hk : k ≠ 0) (q : ℂ) :
    triangleCornerRoot k q ^ k = q := Complex.cpow_nat_inv_pow q hk

/-- The principal root of zero vanishes at positive degree. -/
theorem triangleCornerRoot_zero (k : ℕ) (hk : k ≠ 0) : triangleCornerRoot k 0 = 0 := by
  simp [triangleCornerRoot,Complex.zero_cpow,inv_ne_zero,Nat.cast_ne_zero.mpr hk]

/-- The principal root is continuous at zero for positive degree. -/
theorem triangleCornerRoot_continuousAt_zero (k : ℕ) (hk : 0 < k) :
    ContinuousAt (triangleCornerRoot k) 0 := by
  apply Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp))
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  simpa only [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re] using inv_pos.mpr hkr

/-- Away from zero the principal root has radius exp(log(norm(q))/k) and angle arg(q)/k. -/
theorem triangleCornerRoot_polar (k : ℕ) {q : ℂ} (hq : q ≠ 0) :
    triangleCornerRoot k q =
      (Real.exp (Real.log ‖q‖ / k) : ℂ) * Complex.exp (Complex.I * (q.arg / k : ℝ)) := by
  rw [triangleCornerRoot,Complex.cpow_def_of_ne_zero hq]
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  apply Complex.ext
  · simp [Complex.mul_re,Complex.log_re,div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv]
  · simp [Complex.mul_im,Complex.log_im,div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv]

/-- The principal root is holomorphic in the open upper half-plane. -/
theorem triangleCornerRoot_differentiableOn (k : ℕ) :
    DifferentiableOn ℂ (triangleCornerRoot k) {q : ℂ | 0 < q.im} := by
  apply differentiableOn_id.cpow_const
  intro q hq
  exact Or.inr (ne_of_gt hq)

/-- The principal root is continuous on the closed upper half-plane for positive degree. -/
theorem triangleCornerRoot_continuousOn (k : ℕ) (hk : 0 < k) :
    ContinuousOn (triangleCornerRoot k) {q : ℂ | 0 ≤ q.im} := by
  intro q hq
  by_cases hq0 : q = 0
  · subst q
    exact (triangleCornerRoot_continuousAt_zero k hk).continuousWithinAt
  · have he : triangleCornerRoot k =ᶠ[𝓝 q] fun w => Complex.exp (Complex.log w * (k : ℂ)⁻¹) := by
      filter_upwards [eventually_ne_nhds hq0] with w hw
      exact Complex.cpow_def_of_ne_zero hw _
    exact ((RiemannBoundary.continuousWithinAt_log_closedUpper hq0).mul_const _).cexp.congr_of_eventuallyEq
      (he.filter_mono nhdsWithin_le_nhds) (Complex.cpow_def_of_ne_zero hq0 _)

/-- Principal roots of sufficiently small inputs have arbitrarily small norm. -/
theorem triangleCornerRoot_small (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ Metric.ball (0 : ℂ) δ, ‖triangleCornerRoot k q‖ < ε := by
  have hcont := (triangleCornerRoot_continuousAt_zero k hk).norm
  have he : ‖triangleCornerRoot k 0‖ < ε := by
    simpa only [triangleCornerRoot_zero k hk.ne',norm_zero] using hε
  exact Metric.mem_nhds_iff.mp (hcont.eventually (gt_mem_nhds he))

/-- A polar point strictly inside a sector of angle pi/k has its kth power in the upper half-plane. -/
theorem triangle_sector_power_im_pos (k : ℕ) (hk : 0 < k) {t θ : ℝ}
    (ht : 0 < t) (hθ : 0 < θ) (hθk : θ < Real.pi / k) :
    0 < (((t : ℂ) * Complex.exp (Complex.I * θ))^k).im := by
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : ((t : ℂ) * Complex.exp (Complex.I * θ))^k =
      (t^k : ℝ) * Complex.exp (Complex.I * ((k : ℝ)*θ : ℝ)) := by
    rw [mul_pow,← Complex.exp_nat_mul]
    push_cast
    congr 1
    congr 1
    ring
  rw [he,triangle_polar_im]
  apply mul_pos (pow_pos ht k)
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hkr hθ)
  have h := (lt_div_iff₀ hkr).mp hθk
  nlinarith

/-- The inverse of a centered coordinate followed by the principal root. -/
def triangleCornerInverse (p : UpperHalfPlane) (u : ℂ) (k : ℕ) (q : ℂ) : ℂ :=
  triangleDiscInverse p (conj u * triangleCornerRoot k q)

/-- The root corner coordinate sends zero to its finite vertex. -/
theorem triangleCornerInverse_zero (p : UpperHalfPlane) (u : ℂ) (k : ℕ) (hk : k ≠ 0) :
    triangleCornerInverse p u k 0 = p := by
  simp [triangleCornerInverse,triangleCornerRoot_zero k hk,triangleDiscInverse]

/-- Small root coordinates lie in the upper half-plane after the inverse Möbius map. -/
theorem triangleCornerInverse_im_pos (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) {q : ℂ} (hq : ‖triangleCornerRoot k q‖ < 1) :
    0 < (triangleCornerInverse p u k q).im := by
  apply triangleDiscInverse_im_pos p
  simpa only [norm_mul,Complex.norm_conj,hu,one_mul] using hq

/-- The centered coordinate of a point in a root corner chart equals its principal root. -/
theorem triangleCornerInverse_coordinate (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) {q : ℂ} (hq : ‖triangleCornerRoot k q‖ < 1) :
    triangleCornerCoordinate p u ⟨triangleCornerInverse p u k q,triangleCornerInverse_im_pos p hu k hq⟩ =
      triangleCornerRoot k q := by
  have hqu : ‖conj u * triangleCornerRoot k q‖ < 1 := by
    simpa only [norm_mul,Complex.norm_conj,hu,one_mul] using hq
  have he := triangleCoordinate_discInverse p hqu
  rw [triangleCornerCoordinate_factor]
  change u * triangleCornerCoordinate p 1 ⟨triangleDiscInverse p (conj u * triangleCornerRoot k q),
    triangleDiscInverse_im_pos p hqu⟩ = triangleCornerRoot k q
  rw [he,← mul_assoc,triangle_unit_mul_conj hu,one_mul]

/-- The denominator of a root corner chart is nonzero whenever its root lies in the unit disc. -/
theorem triangleCornerInverse_denominator_ne {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) {q : ℂ} (hq : ‖triangleCornerRoot k q‖ < 1) :
    1 - conj u * triangleCornerRoot k q ≠ 0 := by
  intro h
  have hn := congrArg norm (sub_eq_zero.mp h)
  simp only [norm_one,norm_mul,Complex.norm_conj,hu,one_mul] at hn
  linarith

/-- A root corner chart is holomorphic at points of the open upper half-plane where its root is small. -/
theorem triangleCornerInverse_differentiableAt (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) {q : ℂ} (hqi : 0 < q.im) (hq : ‖triangleCornerRoot k q‖ < 1) :
    DifferentiableAt ℂ (triangleCornerInverse p u k) q := by
  have hd := ((triangleCornerRoot_differentiableOn k) q hqi).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hqi)
  have hg := (differentiableAt_const (conj u)).mul hd
  exact ((differentiableAt_const (p : ℂ)).sub (hg.mul_const (conj (p : ℂ)))).div
    ((differentiableAt_const (1 : ℂ)).sub hg) (triangleCornerInverse_denominator_ne hu k hq)

/-- A root corner chart is continuous from the closed upper half-plane where its root is small. -/
theorem triangleCornerInverse_continuousWithinAt (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) (hk : 0 < k) {q : ℂ} (hqi : 0 ≤ q.im) (hq : ‖triangleCornerRoot k q‖ < 1) :
    ContinuousWithinAt (triangleCornerInverse p u k) {q : ℂ | 0 ≤ q.im} q := by
  have hc := (triangleCornerRoot_continuousOn k hk) q hqi
  exact (continuousWithinAt_const.sub ((continuousWithinAt_const.mul hc).mul_const _)).div
    (continuousWithinAt_const.sub (continuousWithinAt_const.mul hc))
    (triangleCornerInverse_denominator_ne hu k hq)

/-- The positive half of a small root chart maps into a primitive corner sector. -/
theorem triangleCornerInverse_mem_domain (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε1 : ε < 1)
    (hsector : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi/k ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)))
    {q : ℂ} (hqi : 0 < q.im) (hq : ‖triangleCornerRoot k q‖ < ε) :
    triangleCornerInverse p u k q ∈ triangleDomain T := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq0 : q ≠ 0 := by intro h; simp [h] at hqi
  have harg : 0 < q.arg := by
    have hle := Complex.arg_nonneg_iff.mpr hqi.le
    have hne : q.arg ≠ 0 := fun h => hqi.ne' (Complex.arg_eq_zero_iff.mp h).2
    exact lt_of_le_of_ne hle hne.symm
  have hargπ : q.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hqi.ne')
  let z : UpperHalfPlane := ⟨triangleCornerInverse p u k q,
    triangleCornerInverse_im_pos p hu k (lt_trans hq hε1)⟩
  have he : triangleCornerCoordinate p u z = triangleCornerRoot k q :=
    triangleCornerInverse_coordinate p hu k (lt_trans hq hε1)
  refine ⟨z,?_,rfl⟩
  apply (hsector z (he.symm ▸ hq)).mpr
  have hp := triangleCornerRoot_polar k hq0
  refine ⟨Real.exp (Real.log ‖q‖ / k),q.arg/k,Real.exp_pos _,?_,
    div_pos harg hkR,(div_lt_div_iff_of_pos_right hkR).mpr hargπ,he.trans hp⟩
  rw [hp,triangle_polar_norm (Real.exp_pos _).le] at hq
  exact hq

/-- The real diameter of a small root chart lies outside the open chamber. -/
theorem triangleCornerInverse_real_notMem (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε1 : ε < 1)
    (hsector : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi/k ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)))
    (x : ℝ) (hx : ‖triangleCornerRoot k (x : ℂ)‖ < ε) :
    triangleCornerInverse p u k (x : ℂ) ∉ triangleDomain T := by
  rintro ⟨z,hz,he⟩
  let z' : UpperHalfPlane := ⟨triangleCornerInverse p u k (x : ℂ),
    triangleCornerInverse_im_pos p hu k (lt_trans hx hε1)⟩
  have hzz : z = z' := UpperHalfPlane.coe_injective he
  have hcoord : triangleCornerCoordinate p u z = triangleCornerRoot k (x : ℂ) := by
    rw [hzz]
    exact triangleCornerInverse_coordinate p hu k (lt_trans hx hε1)
  obtain ⟨t,θ,ht,_,hθ,hθk,hpolar⟩ := (hsector z (hcoord.symm ▸ hx)).mp hz
  have hpos := triangle_sector_power_im_pos k hk ht hθ hθk
  rw [← hpolar,hcoord,triangleCornerRoot_pow k hk.ne',Complex.ofReal_im] at hpos
  exact lt_irrefl 0 hpos

/-- The chamber Riemann map extends conformally in the root coordinate of a primitive finite corner. -/
theorem triangleCorner_conformal_extension (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hsector : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi/k ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ))) :
    ∃ r > 0, ∃ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r) ∧
      Set.EqOn H (triangleRiemannMap T ∘ triangleCornerInverse p u k)
        (Metric.ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im}) ∧
      Set.EqOn H (fun z => (conj (triangleRiemannMap T (triangleCornerInverse p u k (conj z))))⁻¹)
        (Metric.ball (0 : ℂ) r ∩ {z : ℂ | z.im < 0}) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) r → ‖H (t : ℂ)‖ = 1) ∧
      HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ‖H z‖ < 1 ↔ 0 < z.im := by
  obtain ⟨δ,hδ,hsmall⟩ := triangleCornerRoot_small k hk hε
  apply RiemannBoundary.exists_conformal_extension_discHomeomorph_in_half_chart
    (triangleRiemannHomeomorph T) (fun z => (triangleRiemannHomeomorph_apply T z).symm)
    (U := Metric.ball (0 : ℂ) δ) Metric.isOpen_ball (triangleRiemannMap_spec T).1
  · intro q hq
    exact (triangleCornerInverse_differentiableAt p hu k hq.2
      (lt_trans (hsmall q hq.1) hε1)).differentiableWithinAt
  · intro q hq
    exact (triangleCornerInverse_continuousWithinAt p hu k hk hq.2
      (lt_trans (hsmall q hq.1) hε1)).mono Set.inter_subset_right
  · intro q hq
    exact triangleCornerInverse_mem_domain T p hu k hk hε1 hsector hq.2 (hsmall q hq.1)
  · intro t ht
    exact triangleCornerInverse_real_notMem T p hu k hk hε1 hsector t (hsmall (t : ℂ) ht)
  · exact Metric.mem_ball_self hδ

/-- The principal root inverts the kth power on a primitive open sector. -/
theorem triangleCornerRoot_polar_power (k : ℕ) (hk : 0 < k) {t θ : ℝ}
    (ht : 0 < t) (hθ : 0 < θ) (hθk : θ < Real.pi / k) :
    triangleCornerRoot k (((t : ℂ) * Complex.exp (Complex.I * θ))^k) =
      (t : ℂ) * Complex.exp (Complex.I * θ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hθπ : θ < Real.pi := lt_of_lt_of_le hθk (div_le_self Real.pi_pos.le hkR)
  have harg : (((t : ℂ) * Complex.exp (Complex.I * θ))).arg = θ := by
    rw [mul_comm Complex.I,Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I ht ⟨by linarith [Real.pi_pos],hθπ.le⟩
  apply Complex.pow_cpow_nat_inv hk.ne'
  · rw [harg]
    have hpi : 0 < Real.pi / (k : ℝ) := div_pos Real.pi_pos (by exact_mod_cast hk)
    linarith
  · rw [harg]
    exact hθk.le

/-- The inverse root chart recovers a chamber point from its powered centered coordinate. -/
theorem triangleCornerInverse_power (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) (hk : 0 < k) {z : UpperHalfPlane}
    (hpolar : ∃ t θ : ℝ, 0 < t ∧ 0 < θ ∧ θ < Real.pi/k ∧
      triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)) :
    triangleCornerInverse p u k (triangleCornerCoordinate p u z ^ k) = z := by
  obtain ⟨t,θ,ht,hθ,hθk,he⟩ := hpolar
  have hroot : triangleCornerRoot k (triangleCornerCoordinate p u z ^ k) =
      triangleCornerCoordinate p u z := by
    rw [he,triangleCornerRoot_polar_power k hk ht hθ hθk]
  rw [triangleCornerInverse,hroot,triangleCornerCoordinate_factor,← mul_assoc,
    mul_comm (conj u) u,triangle_unit_mul_conj hu,one_mul,triangleDiscInverse_coordinate]

/-- A conformal extension in the powered corner coordinate gives a unique boundary limit of the chamber Riemann map. -/
theorem triangleCorner_riemannMap_tendsto (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (hsector : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi/k ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)))
    {r : ℝ} (hr : 0 < r) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r))
    (he : Set.EqOn H (triangleRiemannMap T ∘ triangleCornerInverse p u k)
      (Metric.ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im})) :
    Tendsto (fun z : UpperHalfPlane => triangleRiemannMap T z) (𝓝[T.chamber] p) (𝓝 (H 0)) := by
  have hw : Tendsto (fun z : UpperHalfPlane => triangleCornerCoordinate p u z ^ k)
      (𝓝 p) (𝓝 (0 : ℂ)) := by
    have hc : Continuous (fun z : UpperHalfPlane => triangleCornerCoordinate p u z ^ k) :=
      (triangleCornerCoordinate_continuous p u).pow k
    simpa only [triangleCornerCoordinate_center,zero_pow hk.ne'] using hc.continuousAt.tendsto (x := p)
  have hsmall : ∀ᶠ z in 𝓝 p, ‖triangleCornerCoordinate p u z‖ < ε := by
    have h := (triangleCornerCoordinate_continuous p u).norm.continuousAt.tendsto (x := p)
    exact h.eventually (gt_mem_nhds (by
      simpa only [triangleCornerCoordinate_center,norm_zero] using hε))
  have hnear : ∀ᶠ z in 𝓝 p, triangleCornerCoordinate p u z ^ k ∈ Metric.ball (0 : ℂ) r :=
    hw.eventually (Metric.ball_mem_nhds (0 : ℂ) hr)
  have heq : (fun z : UpperHalfPlane => triangleRiemannMap T z) =ᶠ[𝓝[T.chamber] p]
      fun z => H (triangleCornerCoordinate p u z ^ k) := by
    filter_upwards [self_mem_nhdsWithin,hsmall.filter_mono nhdsWithin_le_nhds,
      hnear.filter_mono nhdsWithin_le_nhds] with z hz hsmall hnear
    obtain ⟨t,θ,ht,_,hθ,hθk,hpolar⟩ := (hsector z hsmall).mp hz
    have hpos : 0 < (triangleCornerCoordinate p u z ^ k).im := by
      rw [hpolar]
      exact triangle_sector_power_im_pos k hk ht hθ hθk
    have h := he ⟨hnear,hpos⟩
    change H (triangleCornerCoordinate p u z ^ k) =
      triangleRiemannMap T (triangleCornerInverse p u k (triangleCornerCoordinate p u z ^ k)) at h
    rw [triangleCornerInverse_power p hu k hk ⟨t,θ,ht,hθ,hθk,hpolar⟩] at h
    exact h.symm
  exact ((hH 0 (Metric.mem_ball_self hr)).continuousAt.tendsto.comp
    (hw.mono_left nhdsWithin_le_nhds)).congr' heq.symm

/-- The planar chamber in the chosen cusp coordinate. -/
def triangleCuspDomain : TopologicalSpace.Opens ℂ :=
  ⟨((↑) : UpperHalfPlane → ℂ) '' (T.cusp '' (T.chamber : Set UpperHalfPlane)),
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ (T.cusp.isOpenMap _ T.chamber.isOpen)⟩

/-- A point lies in the cusp domain exactly when its inverse cusp coordinate lies in the chamber. -/
theorem triangleCuspDomain_mem_iff (z : UpperHalfPlane) :
    (z : ℂ) ∈ triangleCuspDomain T ↔ T.cusp.symm z ∈ T.chamber := by
  constructor
  · rintro ⟨w,⟨v,hv,rfl⟩,he⟩
    have h := UpperHalfPlane.coe_injective he
    rw [← h,T.cusp.symm_apply_apply]
    exact hv
  · intro h
    exact ⟨z,⟨T.cusp.symm z,h,T.cusp.apply_symm_apply z⟩,rfl⟩

/-- The cusp domain is carried homeomorphically back to the planar chamber. -/
def triangleCuspDomainHomeomorph : (triangleCuspDomain T : Set ℂ) ≃ₜ (triangleDomain T : Set ℂ) :=
  (UpperHalfPlane.isEmbedding_coe.homeomorphImage (T.cusp '' (T.chamber : Set UpperHalfPlane))).symm.trans
    ((T.cusp.image (T.chamber : Set UpperHalfPlane)).symm.trans
      (UpperHalfPlane.isEmbedding_coe.homeomorphImage (T.chamber : Set UpperHalfPlane)))

/-- The cusp-domain homeomorphism is the inverse cusp transformation. -/
theorem triangleCuspDomainHomeomorph_apply (z : triangleCuspDomain T) :
    (triangleCuspDomainHomeomorph T z).val = (T.cusp.symm (UpperHalfPlane.ofComplex z.val) : ℂ) := by
  rcases z with ⟨z,⟨w,⟨v,hv,rfl⟩,rfl⟩⟩
  let e₁ := T.cusp.image (T.chamber : Set UpperHalfPlane)
  let e₂ := UpperHalfPlane.isEmbedding_coe.homeomorphImage (T.cusp '' (T.chamber : Set UpperHalfPlane))
  change ((UpperHalfPlane.isEmbedding_coe.homeomorphImage (T.chamber : Set UpperHalfPlane))
    (e₁.symm (e₂.symm (e₂ (e₁ ⟨v,hv⟩))))).val =
      (T.cusp.symm (UpperHalfPlane.ofComplex (T.cusp v : ℂ)) : ℂ)
  rw [e₂.symm_apply_apply,e₁.symm_apply_apply]
  change (v : ℂ) = (T.cusp.symm (UpperHalfPlane.ofComplex (T.cusp v : ℂ)) : ℂ)
  rw [UpperHalfPlane.ofComplex_apply,T.cusp.symm_apply_apply]

/-- The chamber Riemann map written in the cusp coordinate. -/
def triangleCuspRiemannMap (z : ℂ) : ℂ :=
  triangleRiemannMap T (T.cusp.symm (UpperHalfPlane.ofComplex z) : ℂ)

/-- The cusp-coordinate Riemann map restricts to a homeomorphism onto the disc. -/
def triangleCuspRiemannHomeomorph :
    (triangleCuspDomain T : Set ℂ) ≃ₜ Metric.ball (0 : ℂ) 1 :=
  (triangleCuspDomainHomeomorph T).trans (triangleRiemannHomeomorph T)

/-- The cusp-coordinate disc homeomorphism agrees with its complex function. -/
theorem triangleCuspRiemannHomeomorph_apply (z : triangleCuspDomain T) :
    (triangleCuspRiemannHomeomorph T z).val = triangleCuspRiemannMap T z.val := by
  change (triangleRiemannHomeomorph T (triangleCuspDomainHomeomorph T z)).val = _
  rw [triangleRiemannHomeomorph_apply,triangleCuspDomainHomeomorph_apply]
  rfl

/-- The cusp-coordinate Riemann map is holomorphic on its planar domain. -/
theorem triangleCuspRiemannMap_differentiableOn :
    DifferentiableOn ℂ (triangleCuspRiemannMap T) (triangleCuspDomain T : Set ℂ) := by
  intro z hz
  obtain ⟨w,⟨v,hv,rfl⟩,rfl⟩ := hz
  have hf : ContDiffAt ℂ 1 (triangleRiemannMap T) (v : ℂ) :=
    ((triangleRiemannMap_spec T).1.contDiffOn (triangleDomain T).isOpen).contDiffAt
      ((triangleDomain T).isOpen.mem_nhds ⟨v,hv,rfl⟩)
  have hback : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1
      (fun z : ℂ => (T.cusp.symm (UpperHalfPlane.ofComplex z) : ℂ)) (T.cusp v : ℂ) := by
    exact (UpperHalfPlane.contMDiff_coe _).comp _
      ((T.cusp_holomorphic.2 _).comp _ (UpperHalfPlane.contMDiffAt_ofComplex (T.cusp v).im_pos))
  have he : (T.cusp.symm (UpperHalfPlane.ofComplex (T.cusp v : ℂ)) : ℂ) = v := by
    rw [UpperHalfPlane.ofComplex_apply,T.cusp.symm_apply_apply]
  have hf' : ContDiffAt ℂ 1 (triangleRiemannMap T)
      (T.cusp.symm (UpperHalfPlane.ofComplex (T.cusp v : ℂ)) : ℂ) := he.symm ▸ hf
  have hcomp := hf'.comp (T.cusp v : ℂ) (contMDiffAt_iff_contDiffAt.mp hback)
  exact hcomp.differentiableAt one_ne_zero |>.differentiableWithinAt

/-- Above the prescribed height, the cusp domain is exactly the prescribed open half-strip. -/
theorem triangleCuspDomain_strip (z : ℂ) (hz : T.height < z.im) :
    z ∈ triangleCuspDomain T ↔ T.strip_left < z.re ∧ z.re < T.strip_left + 1/2 := by
  let w : UpperHalfPlane := ⟨z,lt_trans T.height_positive hz⟩
  have hheight : T.height < (T.cusp (T.cusp.symm w) : ℂ).im := by
    simpa only [T.cusp.apply_symm_apply] using hz
  have h := T.strip (T.cusp.symm w) hheight
  rw [T.cusp.apply_symm_apply] at h
  exact (triangleCuspDomain_mem_iff T w).trans h

/-- The chamber Riemann map extends conformally in the primitive cusp half-strip coordinate. -/
theorem triangleCusp_conformal_extension :
    ∃ r > 0, ∃ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r) ∧
      Set.EqOn H (triangleCuspRiemannMap T ∘ RiemannBoundary.logHalfStrip T.strip_left (1/(2*Real.pi)))
        (Metric.ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im}) ∧
      Set.EqOn H (fun z => (conj (triangleCuspRiemannMap T
        (RiemannBoundary.logHalfStrip T.strip_left (1/(2*Real.pi)) (conj z))))⁻¹)
        (Metric.ball (0 : ℂ) r ∩ {z : ℂ | z.im < 0}) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) r → ‖H (t : ℂ)‖ = 1) ∧
      HasStrictDerivAt H (deriv H 0) 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ‖H z‖ < 1 ↔ 0 < z.im := by
  have hc : 0 < 1/(2*Real.pi) := one_div_pos.mpr Real.two_pi_pos
  have hwidth : (1/(2*Real.pi))*Real.pi = 1/2 := by
    field_simp
  apply RiemannBoundary.exists_conformal_extension_discHomeomorph_at_ideal_vertex
    (triangleCuspRiemannHomeomorph T) (fun z => (triangleCuspRiemannHomeomorph_apply T z).symm)
    (triangleCuspRiemannMap_differentiableOn T) T.strip_left T.height hc
  · intro z hl hr hh
    apply (triangleCuspDomain_strip T z hh).mpr
    rw [hwidth] at hr
    exact ⟨hl,hr⟩
  · intro z hh hedge hz
    have hs := (triangleCuspDomain_strip T z hh).mp hz
    rw [hwidth] at hedge
    rcases hedge with h | h <;> linarith

/-- A point with exactly one incident reflection has a local half-disc chamber coordinate. -/
theorem triangle_side_halfDisc (p : UpperHalfPlane) (a : Fin 3)
    (hp : p ∈ closure (T.chamber : Set UpperHalfPlane)) (ha : T.reflection a p = p)
    (ho : ∀ i : Fin 3, i ≠ a → T.reflection i p ≠ p) :
    ∃ u : ℂ, ∃ ε : ℝ, ‖u‖ = 1 ∧ 0 < ε ∧ ε < 1 ∧
      (∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
        (z ∈ T.chamber ↔ 0 < (triangleCornerCoordinate p u z).im)) ∧
      ∀ z : UpperHalfPlane, T.reflection a z = z ↔ (triangleCornerCoordinate p u z).im = 0 := by
  obtain ⟨u,hu,hr,hC⟩ := triangle_reflection_positive_coordinate T a p ha
  have hex (i : Fin 3) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ z : UpperHalfPlane,
      ‖triangleCornerCoordinate p u z‖ < ε → i ≠ a → T.reflection i z ≠ z := by
    by_cases hi : i = a
    · exact ⟨1/2,by norm_num,by norm_num,fun _ _ h => (h hi).elim⟩
    · obtain ⟨ε,hε,hε1,havoid⟩ := triangle_reflection_avoiding_disc T i p (ho i hi) hu
      exact ⟨ε,hε,hε1,fun z hz _ => havoid z hz⟩
  choose e he he1 havoid using hex
  let ε := min (e 0) (min (e 1) (e 2))
  have hε : 0 < ε := lt_min (he 0) (lt_min (he 1) (he 2))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (he1 0)
  have hεi (i : Fin 3) : ε ≤ e i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨u,ε,hu,hε,hε1,?_,triangle_reflection_fixed_iff_real T a p hu hr⟩
  let S : Set UpperHalfPlane := {z | ‖triangleCornerCoordinate p u z‖ < ε ∧
    0 < (triangleCornerCoordinate p u z).im}
  have hS : IsPreconnected S := by
    simpa [S] using triangle_wedge_preconnected p hu (-1) hε1
  have hmeet : (S ∩ (T.chamber : Set UpperHalfPlane)).Nonempty := by
    have hopen : IsOpen {z : UpperHalfPlane | ‖triangleCornerCoordinate p u z‖ < ε} :=
      isOpen_lt (triangleCornerCoordinate_continuous p u).norm continuous_const
    have hpc : p ∈ {z : UpperHalfPlane | ‖triangleCornerCoordinate p u z‖ < ε} := by
      simpa only [Set.mem_setOf_eq,triangleCornerCoordinate_center,norm_zero] using hε
    obtain ⟨z,hz,hzc⟩ := mem_closure_iff.mp hp _ hopen hpc
    exact ⟨z,⟨hz,hC z hzc⟩,hzc⟩
  have hsub : S ⊆ (T.chamber : Set UpperHalfPlane) := by
    apply triangle_chamber_contains_connected T S hS hmeet
    intro z hz i hi
    by_cases hia : i = a
    · subst i
      exact hz.2.ne' ((triangle_reflection_fixed_iff_real T a p hu hr z).mp hi)
    · exact havoid i z (lt_of_lt_of_le hz.1 (hεi i)) hia hi
  intro z hz
  exact ⟨fun hc => hC z hc,fun hi => hsub ⟨hz,hi⟩⟩

/-- The upper half-plane has positive polar radius and angle strictly between zero and pi. -/
theorem triangle_upperHalf_polar (w : ℂ) :
    0 < w.im ↔ ∃ t θ : ℝ, 0 < t ∧ 0 < θ ∧ θ < Real.pi ∧
      w = (t : ℂ) * Complex.exp (Complex.I * θ) := by
  constructor
  · intro hw
    have hθ : 0 < w.arg := by
      have hle := Complex.arg_nonneg_iff.mpr hw.le
      have hne : w.arg ≠ 0 := fun h => hw.ne' (Complex.arg_eq_zero_iff.mp h).2
      exact lt_of_le_of_ne hle hne.symm
    have hw0 : w ≠ 0 := by intro h; simp [h] at hw
    refine ⟨‖w‖,w.arg,norm_pos_iff.mpr hw0,hθ,Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne'),?_⟩
    simpa only [mul_comm Complex.I] using (Complex.norm_mul_exp_arg_mul_I w).symm
  · rintro ⟨t,θ,ht,hθ,hθπ,rfl⟩
    rw [triangle_polar_im]
    exact mul_pos ht (Real.sin_pos_of_pos_of_lt_pi hθ hθπ)

/-- An ordinary side point has the same polar half-chart description with degree one. -/
theorem triangle_side_sector (p : UpperHalfPlane) (a : Fin 3)
    (hp : p ∈ closure (T.chamber : Set UpperHalfPlane)) (ha : T.reflection a p = p)
    (ho : ∀ i : Fin 3, i ≠ a → T.reflection i p ≠ p) :
    ∃ u : ℂ, ∃ ε : ℝ, ‖u‖ = 1 ∧ 0 < ε ∧ ε < 1 ∧
      ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
        (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi/1 ∧
          triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)) := by
  obtain ⟨u,ε,hu,hε,hε1,hlocal,_⟩ := triangle_side_halfDisc T p a hp ha ho
  refine ⟨u,ε,hu,hε,hε1,?_⟩
  intro z hz
  rw [hlocal z hz,triangle_upperHalf_polar,div_one]
  constructor
  · rintro ⟨t,θ,ht,hθ,hθπ,he⟩
    have htε : t < ε := by rw [he,triangle_polar_norm ht.le] at hz; exact hz
    exact ⟨t,θ,ht,htε,hθ,hθπ,he⟩
  · rintro ⟨t,θ,ht,_,hθ,hθπ,he⟩
    exact ⟨t,θ,ht,hθ,hθπ,he⟩

/-- Away from the two finite vertices a boundary point lies on precisely one reflection locus. -/
theorem triangle_boundary_unique_reflection (p : UpperHalfPlane)
    (hp : p ∈ frontier (T.chamber : Set UpperHalfPlane))
    (h₁ : p ≠ T.p₁) (h₂ : p ≠ T.p₂) :
    ∃ a : Fin 3, T.reflection a p = p ∧ ∀ i : Fin 3, i ≠ a → T.reflection i p ≠ p := by
  have hpc := frontier_subset_closure hp
  have h01 : ¬ (T.reflection 0 p = p ∧ T.reflection 1 p = p) := by
    intro h
    have hm : p ∈ {z ∈ closure (T.chamber : Set UpperHalfPlane) |
        T.reflection 0 z = z ∧ T.reflection 1 z = z} := ⟨hpc,h⟩
    rw [T.first_vertex] at hm
    exact h₁ hm
  have h12 : ¬ (T.reflection 1 p = p ∧ T.reflection 2 p = p) := by
    intro h
    have hm : p ∈ {z ∈ closure (T.chamber : Set UpperHalfPlane) |
        T.reflection 1 z = z ∧ T.reflection 2 z = z} := ⟨hpc,h⟩
    rw [T.second_vertex] at hm
    exact h₂ hm
  have h02 : ¬ (T.reflection 0 p = p ∧ T.reflection 2 p = p) :=
    fun h => T.no_third_finite_vertex ⟨p,hpc,h⟩
  rw [T.edge_boundary] at hp
  obtain ⟨a,ha⟩ := hp.2
  refine ⟨a,ha,?_⟩
  intro i hi he
  fin_cases a <;> fin_cases i <;> simp_all

/-- Every finite boundary point has a primitive power half-chart. -/
theorem triangle_boundary_sector (p : UpperHalfPlane)
    (hp : p ∈ frontier (T.chamber : Set UpperHalfPlane)) :
    ∃ k : ℕ, 0 < k ∧ (p = T.p₁ → k = m) ∧ (p = T.p₂ → k = n) ∧
      (p ≠ T.p₁ → p ≠ T.p₂ → k = 1) ∧
      ∃ u : ℂ, ∃ ε : ℝ, ‖u‖ = 1 ∧ 0 < ε ∧ ε < 1 ∧
        ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
          (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi/k ∧
            triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)) := by
  by_cases h₁ : p = T.p₁
  · subst p
    obtain ⟨u,ε,hu,hε,hε1,hsector,_⟩ := (triangle_primitive_sectors T).1
    exact ⟨m,by have := T.orders.1; omega,fun _ => rfl,
      fun h => (T.distinct h).elim,fun h => (h rfl).elim,u,ε,hu,hε,hε1,hsector⟩
  by_cases h₂ : p = T.p₂
  · subst p
    obtain ⟨u,ε,hu,hε,hε1,hsector,_⟩ := (triangle_primitive_sectors T).2
    exact ⟨n,by have := T.orders.2.1; omega,fun h => (h₁ h).elim,
      fun _ => rfl,fun _ h => (h rfl).elim,u,ε,hu,hε,hε1,hsector⟩
  obtain ⟨a,ha,ho⟩ := triangle_boundary_unique_reflection T p hp h₁ h₂
  obtain ⟨u,ε,hu,hε,hε1,hsector⟩ := triangle_side_sector T p a (frontier_subset_closure hp) ha ho
  exact ⟨1,by norm_num,fun h => (h₁ h).elim,fun h => (h₂ h).elim,
    fun _ _ => rfl,u,ε,hu,hε,hε1,by simpa only [Nat.cast_one] using hsector⟩

/-- The chamber Riemann map has a unit-circle limit at every finite boundary point. -/
theorem triangleRiemannMap_boundary_limit (p : UpperHalfPlane)
    (hp : p ∈ frontier (T.chamber : Set UpperHalfPlane)) :
    ∃ b : ℂ, ‖b‖ = 1 ∧
      Tendsto (fun z : UpperHalfPlane => triangleRiemannMap T z) (𝓝[T.chamber] p) (𝓝 b) := by
  obtain ⟨k,hk,_,_,_,u,ε,hu,hε,hε1,hsector⟩ := triangle_boundary_sector T p hp
  obtain ⟨r,hr,H,hH,he,_,hreal,_⟩ :=
    triangleCorner_conformal_extension T p hu k hk hε hε1 hsector
  refine ⟨H 0,?_,triangleCorner_riemannMap_tendsto T p hu k hk hε hsector hr hH he⟩
  exact hreal 0 (Metric.mem_ball_self hr)

/-- The chamber Riemann map has a limit at every point of its finite closure. -/
theorem triangleRiemannMap_closure_limit (p : UpperHalfPlane)
    (hp : p ∈ closure (T.chamber : Set UpperHalfPlane)) :
    ∃ b : ℂ, Tendsto (fun z : UpperHalfPlane => triangleRiemannMap T z)
      (𝓝[T.chamber] p) (𝓝 b) := by
  by_cases hc : p ∈ T.chamber
  · refine ⟨triangleRiemannMap T p,?_⟩
    have hf := (((triangleRiemannMap_spec T).1 p ⟨p,hc,rfl⟩).differentiableAt
      ((triangleDomain T).isOpen.mem_nhds ⟨p,hc,rfl⟩)).continuousAt
    exact (hf.tendsto.comp UpperHalfPlane.continuous_coe.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  · obtain ⟨b,_,hb⟩ := triangleRiemannMap_boundary_limit T p
      (T.chamber.isOpen.frontier_eq ▸ ⟨hp,hc⟩)
    exact ⟨b,hb⟩

/-- The chamber is densely embedded in its closure in the upper half-plane. -/
theorem triangleChamber_denseInducing :
    IsDenseInducing (Set.inclusion (s := (T.chamber : Set UpperHalfPlane)) subset_closure) :=
  ⟨(Topology.IsEmbedding.subtypeVal.codRestrict _ _).isInducing,
    (denseRange_inclusion_iff subset_closure).mpr subset_rfl⟩

/-- Every point of the finite closure admits a limit along the dense chamber inclusion. -/
theorem triangleRiemannMap_dense_limit (p : closure (T.chamber : Set UpperHalfPlane)) :
    ∃ b : ℂ, Tendsto (fun z : (T.chamber : Set UpperHalfPlane) => triangleRiemannMap T z.val)
      (Filter.comap (Set.inclusion subset_closure) (𝓝 p)) (𝓝 b) := by
  obtain ⟨b,hb⟩ := triangleRiemannMap_closure_limit T p.val p.property
  refine ⟨b,?_⟩
  rw [nhds_subtype_eq_comap,Filter.comap_comap]
  change Tendsto ((fun z : UpperHalfPlane => triangleRiemannMap T z) ∘ Subtype.val)
    (Filter.comap ((↑) : ↥(T.chamber : Set UpperHalfPlane) → UpperHalfPlane) (𝓝 p.val)) (𝓝 b)
  apply hb.comp
  change Filter.map ((↑) : ↥(T.chamber : Set UpperHalfPlane) → UpperHalfPlane)
    (Filter.comap ((↑) : ↥(T.chamber : Set UpperHalfPlane) → UpperHalfPlane) (𝓝 p.val)) ≤
      𝓝[T.chamber] p.val
  rw [Filter.map_comap_setCoe_val]
  exact le_rfl

/-- The continuous extension of the chamber disc map to the finite sides and vertices. -/
def triangleFiniteRiemannMap : closure (T.chamber : Set UpperHalfPlane) → ℂ :=
  (triangleChamber_denseInducing T).extend
    (fun z : (T.chamber : Set UpperHalfPlane) => triangleRiemannMap T z.val)

/-- The finite-boundary extension agrees with the Riemann map in the chamber. -/
theorem triangleFiniteRiemannMap_eq (z : UpperHalfPlane) (hz : z ∈ T.chamber) :
    triangleFiniteRiemannMap T ⟨z,subset_closure hz⟩ = triangleRiemannMap T z :=
  (triangleChamber_denseInducing T).extend_eq' (triangleRiemannMap_dense_limit T) ⟨z,hz⟩

/-- Boundary limits identify the value of the finite-boundary extension. -/
theorem triangleFiniteRiemannMap_eq_of_tendsto (p : closure (T.chamber : Set UpperHalfPlane))
    {b : ℂ} (hb : Tendsto (fun z : UpperHalfPlane => triangleRiemannMap T z)
      (𝓝[T.chamber] p.val) (𝓝 b)) : triangleFiniteRiemannMap T p = b := by
  apply (triangleChamber_denseInducing T).extend_eq_of_tendsto
  rw [nhds_subtype_eq_comap,Filter.comap_comap]
  apply hb.comp
  change Filter.map ((↑) : ↥(T.chamber : Set UpperHalfPlane) → UpperHalfPlane)
    (Filter.comap ((↑) : ↥(T.chamber : Set UpperHalfPlane) → UpperHalfPlane) (𝓝 p.val)) ≤
      𝓝[T.chamber] p.val
  rw [Filter.map_comap_setCoe_val]
  exact le_rfl

/-- Finite boundary points map to the unit circle. -/
theorem triangleFiniteRiemannMap_norm_boundary (p : UpperHalfPlane)
    (hp : p ∈ frontier (T.chamber : Set UpperHalfPlane)) :
    ‖triangleFiniteRiemannMap T ⟨p,frontier_subset_closure hp⟩‖ = 1 := by
  obtain ⟨b,hb,hlim⟩ := triangleRiemannMap_boundary_limit T p hp
  rw [triangleFiniteRiemannMap_eq_of_tendsto T _ hlim,hb]

/-- The finite-boundary extension takes the closure to the closed unit disc. -/
theorem triangleFiniteRiemannMap_norm_le (p : closure (T.chamber : Set UpperHalfPlane)) :
    ‖triangleFiniteRiemannMap T p‖ ≤ 1 := by
  by_cases hp : p.val ∈ T.chamber
  · rw [triangleFiniteRiemannMap_eq T p.val hp]
    have h := (triangleRiemannMap_spec T).2.1.mapsTo ⟨p.val,hp,rfl⟩
    exact (by simpa only [Metric.mem_ball,dist_zero_right] using h :
      ‖triangleRiemannMap T p.val‖ < 1).le
  · exact (triangleFiniteRiemannMap_norm_boundary T p.val
      (T.chamber.isOpen.frontier_eq ▸ ⟨p.property,hp⟩)).le

/-- The inverse power chart is continuous at its finite vertex. -/
theorem triangleCornerInverse_continuousAt_zero (p : UpperHalfPlane) (u : ℂ)
    (k : ℕ) (hk : 0 < k) : ContinuousAt (triangleCornerInverse p u k) 0 := by
  have hc := triangleCornerRoot_continuousAt_zero k hk
  exact (continuousAt_const.sub ((continuousAt_const.mul hc).mul_const _)).div
    (continuousAt_const.sub (continuousAt_const.mul hc)) (by
      simp only [triangleCornerRoot_zero k hk.ne',mul_zero,sub_zero,ne_eq,one_ne_zero,not_false_eq_true])

/-- The inverse chamber disc map tends to the finite vertex of a conformal power half-chart. -/
theorem triangleCorner_riemannMapInverse_tendsto (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hsector : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi/k ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)))
    {r : ℝ} (hr : 0 < r) {H : ℂ → ℂ}
    (he : Set.EqOn H (triangleRiemannMap T ∘ triangleCornerInverse p u k)
      (Metric.ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im}))
    (hH : HasStrictDerivAt H (deriv H 0) 0) (hd : deriv H 0 ≠ 0)
    (hside : ∀ᶠ z in 𝓝 (0 : ℂ), ‖H z‖ < 1 ↔ 0 < z.im) :
    Tendsto (RiemannBoundary.discHomeomorphInverse (triangleRiemannHomeomorph T))
      (𝓝[Metric.ball (0 : ℂ) 1] (H 0)) (𝓝 (p : ℂ)) := by
  have hφ := triangleCornerInverse_continuousAt_zero p u k hk
  have hcoord : ∀ᶠ q in 𝓝 (0 : ℂ), ‖H q‖ < 1 →
      triangleCornerInverse p u k q ∈ triangleDomain T ∧
      triangleRiemannMap T (triangleCornerInverse p u k q) = H q := by
    obtain ⟨δ,hδ,hsmall⟩ := triangleCornerRoot_small k hk hε
    filter_upwards [hside,Metric.ball_mem_nhds (0 : ℂ) hr,
      Metric.ball_mem_nhds (0 : ℂ) hδ] with q hside hqr hqδ hnorm
    have hqi := hside.mp hnorm
    exact ⟨triangleCornerInverse_mem_domain T p hu k hk hε1 hsector hqi (hsmall q hqδ),
      (he ⟨hqr,hqi⟩).symm⟩
  have h := RiemannBoundary.tendsto_discHomeomorphInverse_of_boundary_chart
    (triangleRiemannHomeomorph T) (fun z => (triangleRiemannHomeomorph_apply T z).symm)
    hφ hH hd hcoord
  rwa [triangleCornerInverse_zero p u k hk.ne'] at h

/-- The inverse disc map tends to each finite boundary point at its extended disc value. -/
theorem triangleFiniteRiemannMap_inverse_boundary_limit (p : UpperHalfPlane)
    (hp : p ∈ frontier (T.chamber : Set UpperHalfPlane)) :
    Tendsto (RiemannBoundary.discHomeomorphInverse (triangleRiemannHomeomorph T))
      (𝓝[Metric.ball (0 : ℂ) 1] (triangleFiniteRiemannMap T ⟨p,frontier_subset_closure hp⟩))
      (𝓝 (p : ℂ)) := by
  obtain ⟨k,hk,_,_,_,u,ε,hu,hε,hε1,hsector⟩ := triangle_boundary_sector T p hp
  obtain ⟨r,hr,H,hH,he,_,_,hderiv,hd,hside⟩ :=
    triangleCorner_conformal_extension T p hu k hk hε hε1 hsector
  have hlim := triangleCorner_riemannMap_tendsto T p hu k hk hε hsector hr hH he
  rw [triangleFiniteRiemannMap_eq_of_tendsto T _ hlim]
  exact triangleCorner_riemannMapInverse_tendsto T p hu k hk hε hε1 hsector hr he hderiv hd hside

/-- The continuous finite-boundary extension is one-to-one. -/
theorem triangleFiniteRiemannMap_injective : Function.Injective (triangleFiniteRiemannMap T) := by
  intro p q hpq
  have hcircle (x : closure (T.chamber : Set UpperHalfPlane)) (hx : x.val ∉ T.chamber) :
      ‖triangleFiniteRiemannMap T x‖ = 1 := triangleFiniteRiemannMap_norm_boundary T x.val
    (T.chamber.isOpen.frontier_eq ▸ ⟨x.property,hx⟩)
  have hinterior (x : closure (T.chamber : Set UpperHalfPlane)) (hx : x.val ∈ T.chamber) :
      ‖triangleFiniteRiemannMap T x‖ < 1 := by
    rw [triangleFiniteRiemannMap_eq T x.val hx]
    simpa only [Metric.mem_ball,dist_zero_right] using
      (triangleRiemannMap_spec T).2.1.mapsTo ⟨x.val,hx,rfl⟩
  by_cases hp : p.val ∈ T.chamber
  · by_cases hq : q.val ∈ T.chamber
    · apply Subtype.ext
      apply UpperHalfPlane.coe_injective
      apply (triangleRiemannMap_spec T).2.1.injOn ⟨p.val,hp,rfl⟩ ⟨q.val,hq,rfl⟩
      simpa only [triangleFiniteRiemannMap_eq T p.val hp,triangleFiniteRiemannMap_eq T q.val hq]
        using hpq
    · exact ((hinterior p hp).ne (hpq ▸ hcircle q hq)).elim
  · by_cases hq : q.val ∈ T.chamber
    · exact ((hinterior q hq).ne (hpq ▸ hcircle p hp)).elim
    · have hpb : p.val ∈ frontier (T.chamber : Set UpperHalfPlane) :=
        T.chamber.isOpen.frontier_eq ▸ ⟨p.property,hp⟩
      have hqb : q.val ∈ frontier (T.chamber : Set UpperHalfPlane) :=
        T.chamber.isOpen.frontier_eq ▸ ⟨q.property,hq⟩
      have hpLim := triangleFiniteRiemannMap_inverse_boundary_limit T p.val hpb
      have hqLim := triangleFiniteRiemannMap_inverse_boundary_limit T q.val hqb
      rw [hpq] at hpLim
      have : Filter.NeBot (𝓝[Metric.ball (0 : ℂ) 1] (triangleFiniteRiemannMap T q)) :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (RiemannBoundary.unitCircle_mem_closure_unitBall (hcircle q hq))
      exact Subtype.ext (UpperHalfPlane.coe_injective (tendsto_nhds_unique hpLim hqLim))

/-- Above the prescribed height, the closed chamber lies in the closed cusp strip. -/
theorem triangle_closure_cusp_strip (z : UpperHalfPlane)
    (hz : z ∈ closure (T.chamber : Set UpperHalfPlane)) (hy : T.height < (T.cusp z : ℂ).im) :
    T.strip_left ≤ (T.cusp z : ℂ).re ∧ (T.cusp z : ℂ).re ≤ T.strip_left+1/2 := by
  haveI : Filter.NeBot (𝓝[T.chamber] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hc : Continuous (fun z : UpperHalfPlane => (T.cusp z : ℂ)) :=
    UpperHalfPlane.continuous_coe.comp T.cusp.continuous
  have hnear : ∀ᶠ w in 𝓝[T.chamber] z, T.height < (T.cusp w : ℂ).im :=
    ((Complex.continuous_im.comp hc).continuousAt.tendsto.eventually (lt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds
  have hevent : ∀ᶠ w in 𝓝[T.chamber] z,
      T.strip_left ≤ (T.cusp w : ℂ).re ∧ (T.cusp w : ℂ).re ≤ T.strip_left+1/2 := by
    filter_upwards [self_mem_nhdsWithin,hnear] with w hw hheight
    exact ⟨((T.strip w hheight).mp hw).1.le,((T.strip w hheight).mp hw).2.le⟩
  exact (isClosed_le continuous_const (Complex.continuous_re.comp hc) |>.inter
    (isClosed_le (Complex.continuous_re.comp hc) continuous_const)).mem_of_tendsto
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) hevent

/-- A horizontal level of the closed chamber above the cusp threshold is compact. -/
theorem triangle_cusp_level_compact (Y : ℝ) (hY : T.height < Y) :
    IsCompact {z : UpperHalfPlane | z ∈ closure (T.chamber : Set UpperHalfPlane) ∧
      (T.cusp z : ℂ).im = Y} := by
  have hY0 : 0 < Y := lt_trans T.height_positive hY
  let line : ℝ → UpperHalfPlane := fun x => ⟨(x : ℂ)+(Y : ℂ)*Complex.I,by simpa using hY0⟩
  have hline : Continuous line := by
    apply UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    exact Complex.continuous_ofReal.add continuous_const
  let K := (fun x => T.cusp.symm (line x)) '' Set.Icc T.strip_left (T.strip_left+1/2)
  have hK : IsCompact K := isCompact_Icc.image (T.cusp.symm.continuous.comp hline)
  have hc : Continuous (fun z : UpperHalfPlane => (T.cusp z : ℂ).im) :=
    Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp T.cusp.continuous)
  apply hK.of_isClosed_subset (isClosed_closure.inter (isClosed_eq hc continuous_const))
  intro z hz
  obtain ⟨hl,hr⟩ := triangle_closure_cusp_strip T z hz.1 (hz.2.symm ▸ hY)
  refine ⟨(T.cusp z : ℂ).re,⟨hl,hr⟩,?_⟩
  apply T.cusp.injective
  rw [T.cusp.apply_symm_apply]
  apply UpperHalfPlane.coe_injective
  apply Complex.ext
  · simp [line]
  · simpa only [line,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add] using hz.2.symm

/-- A vertical ray through the middle of the cusp strip. -/
def triangleCuspRay (t : ℝ) : UpperHalfPlane :=
  T.cusp.symm ⟨(T.strip_left+1/4 : ℝ)+(T.height+Real.exp t : ℝ)*Complex.I,
    by simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add]
      using add_pos T.height_positive (Real.exp_pos t)⟩

/-- Every point of the vertical cusp ray lies in the open chamber. -/
theorem triangleCuspRay_mem (t : ℝ) : triangleCuspRay T t ∈ T.chamber := by
  have he : (T.cusp (triangleCuspRay T t) : ℂ) =
      (T.strip_left+1/4 : ℝ)+(T.height+Real.exp t : ℝ)*Complex.I := by
    simp only [triangleCuspRay,T.cusp.apply_symm_apply]
  apply (T.strip _ (by rw [he]; simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add]
    using lt_add_of_pos_right T.height (Real.exp_pos t))).mpr
  rw [he]
  constructor <;> simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] <;> linarith

/-- The vertical cusp ray escapes every compact subset of the upper half-plane. -/
theorem triangleCuspRay_tendsto_cocompact :
    Tendsto (triangleCuspRay T) Filter.atTop (Filter.cocompact UpperHalfPlane) := by
  have hc : Continuous (fun z : UpperHalfPlane => (T.cusp z : ℂ).im) :=
    Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp T.cusp.continuous)
  have hh : Tendsto (fun t => (T.cusp (triangleCuspRay T t) : ℂ).im) Filter.atTop Filter.atTop := by
    simpa only [triangleCuspRay,T.cusp.apply_symm_apply,Complex.add_im,Complex.ofReal_im,
      Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add]
      using (Filter.tendsto_atTop_add_const_left atTop T.height Real.tendsto_exp_atTop)
  have ht : Tendsto (triangleCuspRay T) atTop
      (Filter.comap (fun z : UpperHalfPlane => (T.cusp z : ℂ).im) (Filter.cocompact ℝ)) :=
    Filter.tendsto_comap_iff.mpr (hh.mono_right atTop_le_cocompact)
  exact ht.mono_right (Filter.comap_cocompact_le hc)

/-- The cusp is a point of the specified closed-disc compactification of the chamber. -/
theorem triangle_infty_mem_closure : (OnePoint.infty : OnePoint UpperHalfPlane) ∈
    closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' (T.chamber : Set UpperHalfPlane)) := by
  have ht : Tendsto (fun t : ℝ => (triangleCuspRay T t : OnePoint UpperHalfPlane)) Filter.atTop
      (𝓝 (OnePoint.infty : OnePoint UpperHalfPlane)) :=
    OnePoint.tendsto_coe_infty.comp
      ((triangleCuspRay_tendsto_cocompact T).mono_right cocompact_le_coclosedCompact)
  exact mem_closure_of_tendsto ht (Filter.Eventually.of_forall fun t =>
    ⟨triangleCuspRay T t,triangleCuspRay_mem T t,rfl⟩)

/-- A ball about a boundary point of a closed disc remains connected after removing that point. -/
theorem triangle_closedDisc_puncturedBall_preconnected
    (b : Metric.closedBall (0 : ℂ) 1) (hb : ‖b.val‖ = 1) (δ : ℝ) :
    IsPreconnected {z : Metric.closedBall (0 : ℂ) 1 | dist z b < δ ∧ z ≠ b} := by
  have he : b.val ∈ (Metric.closedBall (0 : ℂ) 1).extremePoints ℝ := by
    apply StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : ℂ) one_ne_zero
    simpa only [Metric.mem_sphere,dist_zero_right] using hb
  have hd : Convex ℝ (Metric.closedBall (0 : ℂ) 1 \ {b.val}) :=
    ((convex_closedBall (0 : ℂ) (1 : ℝ)).mem_extremePoints_iff_convex_sdiff.mp he).2
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  convert (hd.inter (convex_ball b.val δ)).isPreconnected using 1
  ext z
  constructor
  · rintro ⟨w,⟨hw,hwne⟩,rfl⟩
    exact ⟨⟨w.property,fun h => hwne (Subtype.ext h)⟩,hw⟩
  · rintro ⟨⟨hz,hzne⟩,hdist⟩
    exact ⟨⟨z,hz⟩,⟨hdist,fun h => hzne (congrArg Subtype.val h)⟩,rfl⟩

/-- Compact level sets and one unbounded approach force height to infinity at a punctured boundary point of a disc. -/
theorem triangle_disc_height_tendsto (b : Metric.closedBall (0 : ℂ) 1) (hb : ‖b.val‖ = 1)
    (f : Metric.closedBall (0 : ℂ) 1 → ℝ) (hc : ContinuousOn f ({b}ᶜ)) (B : ℝ)
    (hlevels : ∀ Y : ℝ, B < Y → IsCompact {z | z ≠ b ∧ f z = Y})
    (ray : ℝ → Metric.closedBall (0 : ℂ) 1) (hray : ∀ t, ray t ≠ b)
    (hraylim : Tendsto ray atTop (𝓝 b)) (hrayheight : Tendsto (f ∘ ray) atTop atTop) :
    Tendsto f (𝓝[≠] b) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro Y
  let Z := max Y B + 1
  have hYZ : Y < Z := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hBZ : B < Z := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hbnot : b ∉ {z | z ≠ b ∧ f z = Z} := fun h => h.1 rfl
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp
    ((hlevels Z hBZ).isClosed.isOpen_compl.mem_nhds hbnot)
  let S : Set (Metric.closedBall (0 : ℂ) 1) := {z | dist z b < δ ∧ z ≠ b}
  have hS : IsPreconnected S := triangle_closedDisc_puncturedBall_preconnected b hb δ
  have hrayS : ∀ᶠ t in atTop, ray t ∈ S := by
    filter_upwards [hraylim.eventually (Metric.ball_mem_nhds b hδ)] with t ht
    exact ⟨ht,hray t⟩
  obtain ⟨t,ht,hheight⟩ := (hrayS.and (hrayheight.eventually_gt_atTop Z)).exists
  have hbound : ∀ z ∈ S, Z < f z := by
    intro z hz
    by_contra h
    have hzle : f z ≤ Z := le_of_not_gt h
    obtain ⟨w,hw,hew⟩ := hS.intermediate_value hz ht
      (hc.mono fun w hw => hw.2) ⟨hzle,hheight.le⟩
    exact hδsub hw.1 ⟨hw.2,hew⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hδ)] with z hz hδz
  exact le_trans hYZ.le (hbound z ⟨hδz,hz⟩).le

/-- The closed chamber in the one-point compactification of the upper half-plane. -/
abbrev triangleClosedChamber :=
  closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' (T.chamber : Set UpperHalfPlane))

/-- The ideal vertex of the closed chamber. -/
def triangleClosedCusp : triangleClosedChamber T := ⟨OnePoint.infty,triangle_infty_mem_closure T⟩

/-- The finite points of the compactified closed chamber are precisely the finite closure. -/
theorem triangleClosedChamber_coe_iff (z : UpperHalfPlane) :
    (z : OnePoint UpperHalfPlane) ∈ triangleClosedChamber T ↔
      z ∈ closure (T.chamber : Set UpperHalfPlane) := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
  rfl

/-- The ideal vertex lies on the circle of the prescribed closed-disc parametrization. -/
theorem triangleClosedCusp_norm : ‖(T.compactTriangle (triangleClosedCusp T)).val‖ = 1 := by
  have hle : ‖(T.compactTriangle (triangleClosedCusp T)).val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (T.compactTriangle (triangleClosedCusp T)).property
  apply le_antisymm hle
  by_contra h
  obtain ⟨z,_,he⟩ := (T.interior (triangleClosedCusp T)).mp (lt_of_not_ge h)
  exact OnePoint.coe_ne_infty z he

/-- Cusp height on the finite closed chamber, assigned zero at its ideal vertex. -/
def triangleClosedHeight (x : triangleClosedChamber T) : ℝ :=
  x.val.elim 0 (fun z => (T.cusp z : ℂ).im)

/-- Cusp height is continuous away from the ideal vertex. -/
theorem triangleClosedHeight_continuousOn :
    ContinuousOn (triangleClosedHeight T) ({triangleClosedCusp T}ᶜ) := by
  intro x hx
  have hne : x.val ≠ OnePoint.infty := fun he => hx (Subtype.ext he)
  obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hne
  have hc : ContinuousAt (fun p : OnePoint UpperHalfPlane => p.elim 0
      (fun z => (T.cusp z : ℂ).im)) x.val := by
    rw [← hz]
    apply OnePoint.continuousAt_coe.mpr
    exact (Complex.continuous_im.comp
      (UpperHalfPlane.continuous_coe.comp T.cusp.continuous)).continuousAt
  exact (hc.comp continuousAt_subtype_val).continuousWithinAt

/-- Height levels above the cusp threshold are compact in the closed chamber and avoid the ideal vertex. -/
theorem triangleClosedHeight_level_compact (Y : ℝ) (hY : T.height < Y) :
    IsCompact {x : triangleClosedChamber T | x ≠ triangleClosedCusp T ∧ triangleClosedHeight T x = Y} := by
  have h := (triangle_cusp_level_compact T Y hY).image OnePoint.continuous_coe
  have hi : Topology.IsClosedEmbedding
      ((↑) : triangleClosedChamber T → OnePoint UpperHalfPlane) :=
    Topology.IsClosedEmbedding.subtypeVal isClosed_closure
  have hpre := hi.isCompact_preimage h
  convert hpre using 1
  ext x
  constructor
  · rintro ⟨hx,hheight⟩
    have hne : x.val ≠ OnePoint.infty := fun he => hx (Subtype.ext he)
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hne
    refine ⟨z,⟨(triangleClosedChamber_coe_iff T z).mp (hz.symm ▸ x.property),?_⟩,hz⟩
    change x.val.elim 0 _ = Y at hheight
    simpa only [← hz,OnePoint.elim_some] using hheight
  · rintro ⟨z,⟨hz,hheight⟩,he⟩
    refine ⟨fun h => OnePoint.coe_ne_infty z (he.trans (congrArg Subtype.val h)),?_⟩
    change x.val.elim 0 _ = Y
    simpa only [← he,OnePoint.elim_some] using hheight

/-- The vertical cusp ray considered in the closed chamber. -/
def triangleClosedRay (t : ℝ) : triangleClosedChamber T :=
  ⟨(triangleCuspRay T t : OnePoint UpperHalfPlane),
    subset_closure ⟨triangleCuspRay T t,triangleCuspRay_mem T t,rfl⟩⟩

/-- The cusp ray converges to the ideal vertex in the closed chamber. -/
theorem triangleClosedRay_tendsto : Tendsto (triangleClosedRay T) atTop (𝓝 (triangleClosedCusp T)) := by
  apply tendsto_subtype_rng.mpr
  exact OnePoint.tendsto_coe_infty.comp
    ((triangleCuspRay_tendsto_cocompact T).mono_right cocompact_le_coclosedCompact)

/-- Height goes to infinity along the cusp ray. -/
theorem triangleClosedRay_height_tendsto :
    Tendsto (triangleClosedHeight T ∘ triangleClosedRay T) atTop atTop := by
  simpa only [triangleClosedHeight,triangleClosedRay,OnePoint.elim_some,Function.comp_def,
    triangleCuspRay,T.cusp.apply_symm_apply,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add]
    using (Filter.tendsto_atTop_add_const_left atTop T.height Real.tendsto_exp_atTop)

/-- Every approach to the ideal vertex in the closed chamber has cusp height tending to infinity. -/
theorem triangleClosedHeight_tendsto :
    Tendsto (triangleClosedHeight T) (𝓝[≠] (triangleClosedCusp T)) atTop := by
  let b := T.compactTriangle (triangleClosedCusp T)
  let f := triangleClosedHeight T ∘ T.compactTriangle.symm
  have hc : ContinuousOn f ({b}ᶜ) := by
    apply (triangleClosedHeight_continuousOn T).comp T.compactTriangle.symm.continuous.continuousOn
    intro w hw he
    apply hw
    change T.compactTriangle.symm w = triangleClosedCusp T at he
    exact T.compactTriangle.symm.injective (he.trans (T.compactTriangle.symm_apply_apply _).symm)
  have hl (Y : ℝ) (hY : T.height < Y) : IsCompact {z | z ≠ b ∧ f z = Y} := by
    convert (T.compactTriangle.symm.isCompact_preimage).mpr
      (triangleClosedHeight_level_compact T Y hY) using 1
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_preimage,Function.comp_def]
    have he : T.compactTriangle.symm z = triangleClosedCusp T ↔ z = b := by
      constructor
      · intro h
        exact T.compactTriangle.symm.injective (h.trans (T.compactTriangle.symm_apply_apply _).symm)
      · rintro rfl
        exact T.compactTriangle.symm_apply_apply _
    exact and_congr (not_congr he).symm Iff.rfl
  have hray (t : ℝ) : T.compactTriangle (triangleClosedRay T t) ≠ b := by
    intro he
    have h := congrArg Subtype.val (T.compactTriangle.injective he)
    exact OnePoint.coe_ne_infty (triangleCuspRay T t) h
  have hlim := triangle_disc_height_tendsto b (triangleClosedCusp_norm T) f hc T.height hl
    (T.compactTriangle ∘ triangleClosedRay T) hray
    (T.compactTriangle.continuous.continuousAt.tendsto.comp (triangleClosedRay_tendsto T))
    (by simpa only [f,Function.comp_def,T.compactTriangle.symm_apply_apply] using
      triangleClosedRay_height_tendsto T)
  have he : Tendsto T.compactTriangle (𝓝[≠] (triangleClosedCusp T)) (𝓝[≠] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨T.compactTriangle.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s := {triangleClosedCusp T}ᶜ)
      (a := triangleClosedCusp T)] with x hx
    exact fun h => hx (T.compactTriangle.injective h)
  simpa only [f,Function.comp_def,T.compactTriangle.symm_apply_apply] using hlim.comp he

/-- Inclusion of the open chamber into its compactification. -/
def triangleChamberInclusion (z : (T.chamber : Set UpperHalfPlane)) : triangleClosedChamber T :=
  ⟨(z.val : OnePoint UpperHalfPlane),subset_closure ⟨z.val,z.property,rfl⟩⟩

/-- The open chamber is densely embedded in its compactification. -/
theorem triangleChamberInclusion_denseInducing : IsDenseInducing (triangleChamberInclusion T) := by
  letI : NoncompactSpace UpperHalfPlane :=
    noncompactSpace_of_neBot (triangleCuspRay_tendsto_cocompact T).neBot
  exact (OnePoint.isDenseEmbedding_coe.subtype (fun z : UpperHalfPlane => z ∈ T.chamber)).isDenseInducing

/-- Height tends to infinity along the open chamber at the ideal vertex. -/
theorem triangleChamber_height_tendsto :
    Tendsto (fun z : (T.chamber : Set UpperHalfPlane) => (T.cusp z.val : ℂ).im)
      (Filter.comap (triangleChamberInclusion T) (𝓝 (triangleClosedCusp T))) atTop := by
  have hi : Tendsto (triangleChamberInclusion T)
      (Filter.comap (triangleChamberInclusion T) (𝓝 (triangleClosedCusp T)))
      (𝓝[≠] triangleClosedCusp T) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Filter.tendsto_comap,Filter.Eventually.of_forall ?_⟩
    intro z he
    exact OnePoint.coe_ne_infty z.val (congrArg Subtype.val he)
  exact (triangleClosedHeight_tendsto T).comp hi

/-- The straightening exponential tends to zero along the open chamber at the ideal vertex. -/
theorem triangleChamber_cuspExponential_tendsto :
    Tendsto (fun z : (T.chamber : Set UpperHalfPlane) =>
      RiemannBoundary.halfStripExp T.strip_left (1/(2*Real.pi)) (T.cusp z.val : ℂ))
      (Filter.comap (triangleChamberInclusion T) (𝓝 (triangleClosedCusp T))) (𝓝 (0 : ℂ)) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [RiemannBoundary.norm_halfStripExp,neg_div]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.Tendsto.atTop_div_const (by positivity : 0 < 1/(2*Real.pi))
      (triangleChamber_height_tendsto T))

/-- A logarithmic conformal cusp extension gives the boundary limit in the prescribed compactification. -/
theorem triangleCusp_riemannMap_tendsto {r : ℝ} (hr : 0 < r) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r))
    (he : Set.EqOn H (triangleCuspRiemannMap T ∘
      RiemannBoundary.logHalfStrip T.strip_left (1/(2*Real.pi)))
      (Metric.ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im})) :
    Tendsto (fun z : (T.chamber : Set UpperHalfPlane) => triangleRiemannMap T z.val)
      (Filter.comap (triangleChamberInclusion T) (𝓝 (triangleClosedCusp T))) (𝓝 (H 0)) := by
  let q := fun z : (T.chamber : Set UpperHalfPlane) =>
    RiemannBoundary.halfStripExp T.strip_left (1/(2*Real.pi)) (T.cusp z.val : ℂ)
  have hc : 0 < 1/(2*Real.pi) := by positivity
  have hwidth : 1/(2*Real.pi)*Real.pi = (1/2 : ℝ) := by field_simp
  have heq : (fun z : (T.chamber : Set UpperHalfPlane) => triangleRiemannMap T z.val) =ᶠ[
      Filter.comap (triangleChamberInclusion T) (𝓝 (triangleClosedCusp T))] H ∘ q := by
    filter_upwards [(triangleChamber_height_tendsto T).eventually_gt_atTop T.height,
      (triangleChamber_cuspExponential_tendsto T).eventually (Metric.ball_mem_nhds (0 : ℂ) hr)]
      with z hheight hq
    have hs := (T.strip z.val hheight).mp z.property
    have hstrip : (T.cusp z.val : ℂ).re ∈ Set.Ioo T.strip_left
        (T.strip_left+(1/(2*Real.pi))*Real.pi) := by simpa only [hwidth,Set.mem_Ioo] using hs
    have hpos := RiemannBoundary.halfStripExp_im_pos T.strip_left hc hstrip
    have hv := he ⟨hq,hpos⟩
    change H (q z) = triangleCuspRiemannMap T
      (RiemannBoundary.logHalfStrip T.strip_left (1/(2*Real.pi)) (q z)) at hv
    dsimp only [q] at hv
    rw [RiemannBoundary.logHalfStrip_halfStripExp T.strip_left hc hstrip] at hv
    simpa only [triangleCuspRiemannMap,UpperHalfPlane.ofComplex_apply,T.cusp.symm_apply_apply,
      Function.comp_def,q]
      using hv.symm
  exact ((hH 0 (Metric.mem_ball_self hr)).continuousAt.tendsto.comp
    (triangleChamber_cuspExponential_tendsto T)).congr' heq.symm

/-- The chamber Riemann map has a unit-circle limit at the ideal vertex. -/
theorem triangleRiemannMap_cusp_limit : ∃ b : ℂ, ‖b‖ = 1 ∧
    Tendsto (fun z : (T.chamber : Set UpperHalfPlane) => triangleRiemannMap T z.val)
      (Filter.comap (triangleChamberInclusion T) (𝓝 (triangleClosedCusp T))) (𝓝 b) := by
  obtain ⟨r,hr,H,hH,he,_,hreal,_⟩ := triangleCusp_conformal_extension T
  exact ⟨H 0,hreal 0 (Metric.mem_ball_self hr),triangleCusp_riemannMap_tendsto T hr hH he⟩

/-- Finite boundary limits are unchanged when the chamber is included in its compactification. -/
theorem triangleRiemannMap_closed_finite_tendsto (z : UpperHalfPlane)
    (hz : z ∈ closure (T.chamber : Set UpperHalfPlane)) {b : ℂ}
    (hb : Tendsto (fun w : UpperHalfPlane => triangleRiemannMap T w) (𝓝[T.chamber] z) (𝓝 b)) :
    Tendsto (fun w : (T.chamber : Set UpperHalfPlane) => triangleRiemannMap T w.val)
      (Filter.comap (triangleChamberInclusion T)
        (𝓝 (⟨(z : OnePoint UpperHalfPlane),(triangleClosedChamber_coe_iff T z).mpr hz⟩ :
          triangleClosedChamber T))) (𝓝 b) := by
  rw [nhds_subtype_eq_comap,Filter.comap_comap]
  change Tendsto ((fun w : UpperHalfPlane => triangleRiemannMap T w) ∘ Subtype.val)
    (Filter.comap (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) ∘ Subtype.val)
      (𝓝 (z : OnePoint UpperHalfPlane))) (𝓝 b)
  rw [← Filter.comap_comap,OnePoint.comap_coe_nhds]
  apply hb.comp
  change Filter.map ((↑) : ↥(T.chamber : Set UpperHalfPlane) → UpperHalfPlane)
    (Filter.comap ((↑) : ↥(T.chamber : Set UpperHalfPlane) → UpperHalfPlane) (𝓝 z)) ≤ 𝓝[T.chamber] z
  rw [Filter.map_comap_setCoe_val]
  exact le_rfl

/-- Every point of the compactified closed chamber admits a limit of the disc map. -/
theorem triangleRiemannMap_closed_limit (x : triangleClosedChamber T) :
    ∃ b : ℂ, Tendsto (fun z : (T.chamber : Set UpperHalfPlane) => triangleRiemannMap T z.val)
      (Filter.comap (triangleChamberInclusion T) (𝓝 x)) (𝓝 b) := by
  by_cases hx : x = triangleClosedCusp T
  · subst x
    obtain ⟨b,_,hb⟩ := triangleRiemannMap_cusp_limit T
    exact ⟨b,hb⟩
  · have hne : x.val ≠ OnePoint.infty := fun he => hx (Subtype.ext he)
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hne
    have hzc := (triangleClosedChamber_coe_iff T z).mp (hz.symm ▸ x.property)
    obtain ⟨b,hb⟩ := triangleRiemannMap_closure_limit T z hzc
    refine ⟨b,?_⟩
    have he : x = (⟨(z : OnePoint UpperHalfPlane),(triangleClosedChamber_coe_iff T z).mpr hzc⟩ :
        triangleClosedChamber T) := Subtype.ext hz.symm
    rw [he]
    exact triangleRiemannMap_closed_finite_tendsto T z hzc hb

/-- The continuous disc coordinate on the entire compactified closed chamber. -/
def triangleClosedRiemannMap : triangleClosedChamber T → ℂ :=
  (triangleChamberInclusion_denseInducing T).extend
    (fun z : (T.chamber : Set UpperHalfPlane) => triangleRiemannMap T z.val)

/-- The compactified chamber disc map is continuous. -/
theorem triangleClosedRiemannMap_continuous : Continuous (triangleClosedRiemannMap T) :=
  (triangleChamberInclusion_denseInducing T).continuous_extend (triangleRiemannMap_closed_limit T)

/-- The compactified chamber disc map agrees with the original Riemann map in the interior. -/
theorem triangleClosedRiemannMap_eq (z : (T.chamber : Set UpperHalfPlane)) :
    triangleClosedRiemannMap T (triangleChamberInclusion T z) = triangleRiemannMap T z.val :=
  (triangleChamberInclusion_denseInducing T).extend_eq' (triangleRiemannMap_closed_limit T) z

/-- Boundary limits identify the values of the compactified disc map. -/
theorem triangleClosedRiemannMap_eq_of_tendsto (x : triangleClosedChamber T) {b : ℂ}
    (hb : Tendsto (fun z : (T.chamber : Set UpperHalfPlane) => triangleRiemannMap T z.val)
      (Filter.comap (triangleChamberInclusion T) (𝓝 x)) (𝓝 b)) : triangleClosedRiemannMap T x = b :=
  (triangleChamberInclusion_denseInducing T).extend_eq_of_tendsto hb

/-- The compactified and finite extensions agree at all finite chamber points. -/
theorem triangleClosedRiemannMap_finite (z : UpperHalfPlane)
    (hz : z ∈ closure (T.chamber : Set UpperHalfPlane)) :
    triangleClosedRiemannMap T ⟨(z : OnePoint UpperHalfPlane),(triangleClosedChamber_coe_iff T z).mpr hz⟩ =
      triangleFiniteRiemannMap T ⟨z,hz⟩ := by
  obtain ⟨b,hb⟩ := triangleRiemannMap_closure_limit T z hz
  rw [triangleFiniteRiemannMap_eq_of_tendsto T _ hb]
  exact triangleClosedRiemannMap_eq_of_tendsto T _
    (triangleRiemannMap_closed_finite_tendsto T z hz hb)

/-- The cusp maps to the unit circle. -/
theorem triangleClosedRiemannMap_cusp_norm : ‖triangleClosedRiemannMap T (triangleClosedCusp T)‖ = 1 := by
  obtain ⟨b,hb,hlim⟩ := triangleRiemannMap_cusp_limit T
  rw [triangleClosedRiemannMap_eq_of_tendsto T _ hlim,hb]

/-- The compactified disc map has values in the closed unit disc. -/
theorem triangleClosedRiemannMap_norm_le (x : triangleClosedChamber T) :
    ‖triangleClosedRiemannMap T x‖ ≤ 1 := by
  by_cases hx : x = triangleClosedCusp T
  · rw [hx,triangleClosedRiemannMap_cusp_norm T]
  · have hne : x.val ≠ OnePoint.infty := fun he => hx (Subtype.ext he)
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hne
    have hzc := (triangleClosedChamber_coe_iff T z).mp (hz.symm ▸ x.property)
    have he : x = (⟨(z : OnePoint UpperHalfPlane),(triangleClosedChamber_coe_iff T z).mpr hzc⟩ :
        triangleClosedChamber T) := Subtype.ext hz.symm
    rw [he,triangleClosedRiemannMap_finite T z hzc]
    exact triangleFiniteRiemannMap_norm_le T ⟨z,hzc⟩

/-- Every point of the closed unit disc is attained by the compactified chamber map. -/
theorem triangleClosedRiemannMap_range :
    Set.range (triangleClosedRiemannMap T) = Metric.closedBall (0 : ℂ) 1 := by
  letI : CompactSpace (triangleClosedChamber T) := T.compactTriangle.symm.compactSpace
  apply Set.Subset.antisymm
  · rintro z ⟨x,rfl⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using triangleClosedRiemannMap_norm_le T x
  · have hclosed : IsClosed (Set.range (triangleClosedRiemannMap T)) :=
      (isCompact_range (triangleClosedRiemannMap_continuous T)).isClosed
    have hdisc : Metric.ball (0 : ℂ) 1 ⊆ Set.range (triangleClosedRiemannMap T) := by
      intro w hw
      obtain ⟨z,⟨p,hp,hpz⟩,hzw⟩ := (triangleRiemannMap_spec T).2.1.surjOn hw
      refine ⟨triangleChamberInclusion T ⟨p,hp⟩,?_⟩
      rw [triangleClosedRiemannMap_eq,hpz,hzw]
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact closure_minimal hdisc hclosed

/-- The inverse disc map recovers every chamber point. -/
theorem triangleRiemannMap_inverse (z : UpperHalfPlane) (hz : z ∈ T.chamber) :
    RiemannBoundary.discHomeomorphInverse (triangleRiemannHomeomorph T) (triangleRiemannMap T z) =
      (z : ℂ) := by
  have hm := (triangleRiemannMap_spec T).2.1.mapsTo ⟨z,hz,rfl⟩
  rw [RiemannBoundary.discHomeomorphInverse_of_mem _ hm]
  have he : triangleRiemannHomeomorph T ⟨z,⟨z,hz,rfl⟩⟩ = ⟨triangleRiemannMap T z,hm⟩ :=
    Subtype.ext (triangleRiemannHomeomorph_apply T _)
  rw [← he,(triangleRiemannHomeomorph T).symm_apply_apply]

/-- The disc-map values along the cusp ray converge to the extended cusp value. -/
theorem triangleClosedRay_riemannMap_tendsto :
    Tendsto (fun t : ℝ => triangleRiemannMap T (triangleCuspRay T t)) atTop
      (𝓝 (triangleClosedRiemannMap T (triangleClosedCusp T))) := by
  have h := (triangleClosedRiemannMap_continuous T).continuousAt.tendsto.comp
    (triangleClosedRay_tendsto T)
  apply h.congr'
  exact Filter.Eventually.of_forall fun t =>
    triangleClosedRiemannMap_eq T ⟨triangleCuspRay T t,triangleCuspRay_mem T t⟩

/-- The cusp value is distinct from the value at every finite closed-chamber point. -/
theorem triangleClosedRiemannMap_cusp_ne_finite (p : UpperHalfPlane)
    (hp : p ∈ closure (T.chamber : Set UpperHalfPlane)) :
    triangleClosedRiemannMap T (triangleClosedCusp T) ≠ triangleFiniteRiemannMap T ⟨p,hp⟩ := by
  intro he
  by_cases hc : p ∈ T.chamber
  · have hnorm := triangleClosedRiemannMap_cusp_norm T
    rw [he,triangleFiniteRiemannMap_eq T p hc] at hnorm
    have hlt : ‖triangleRiemannMap T p‖ < 1 := by
      simpa only [Metric.mem_ball,dist_zero_right] using (triangleRiemannMap_spec T).2.1.mapsTo ⟨p,hc,rfl⟩
    exact hlt.ne hnorm
  · have hpb : p ∈ frontier (T.chamber : Set UpperHalfPlane) :=
      T.chamber.isOpen.frontier_eq ▸ ⟨hp,hc⟩
    have hval : Tendsto (fun t : ℝ => triangleRiemannMap T (triangleCuspRay T t)) atTop
        (𝓝[Metric.ball (0 : ℂ) 1] (triangleFiniteRiemannMap T ⟨p,hp⟩)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨he ▸ triangleClosedRay_riemannMap_tendsto T,Filter.Eventually.of_forall ?_⟩
      intro t
      exact (triangleRiemannMap_spec T).2.1.mapsTo ⟨triangleCuspRay T t,triangleCuspRay_mem T t,rfl⟩
    have hinv := (triangleFiniteRiemannMap_inverse_boundary_limit T p hpb).comp hval
    have hpC : Tendsto (fun t : ℝ => (triangleCuspRay T t : ℂ)) atTop (𝓝 (p : ℂ)) := by
      apply hinv.congr'
      exact Filter.Eventually.of_forall fun t => triangleRiemannMap_inverse T _ (triangleCuspRay_mem T t)
    have hpH : Tendsto (triangleCuspRay T) atTop (𝓝 p) :=
      UpperHalfPlane.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hpC
    have hpX := OnePoint.continuous_coe.continuousAt.tendsto.comp hpH
    have hinfty := OnePoint.tendsto_coe_infty.comp
      ((triangleCuspRay_tendsto_cocompact T).mono_right cocompact_le_coclosedCompact)
    exact OnePoint.coe_ne_infty p (tendsto_nhds_unique hpX hinfty)

/-- The compactified chamber disc map is injective. -/
theorem triangleClosedRiemannMap_injective : Function.Injective (triangleClosedRiemannMap T) := by
  intro x y hxy
  by_cases hx : x = triangleClosedCusp T
  · subst x
    by_cases hy : y = triangleClosedCusp T
    · exact hy.symm
    · obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp
        (show y.val ≠ OnePoint.infty from fun h => hy (Subtype.ext h))
      have hzc := (triangleClosedChamber_coe_iff T z).mp (hz.symm ▸ y.property)
      have hey : y = (⟨(z : OnePoint UpperHalfPlane),(triangleClosedChamber_coe_iff T z).mpr hzc⟩ :
          triangleClosedChamber T) := Subtype.ext hz.symm
      rw [hey,triangleClosedRiemannMap_finite T z hzc] at hxy
      exact (triangleClosedRiemannMap_cusp_ne_finite T z hzc hxy).elim
  · obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp
      (show x.val ≠ OnePoint.infty from fun h => hx (Subtype.ext h))
    have hzc := (triangleClosedChamber_coe_iff T z).mp (hz.symm ▸ x.property)
    have hex : x = (⟨(z : OnePoint UpperHalfPlane),(triangleClosedChamber_coe_iff T z).mpr hzc⟩ :
        triangleClosedChamber T) := Subtype.ext hz.symm
    by_cases hy : y = triangleClosedCusp T
    · rw [hex,hy,triangleClosedRiemannMap_finite T z hzc] at hxy
      exact (triangleClosedRiemannMap_cusp_ne_finite T z hzc hxy.symm).elim
    · obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp
        (show y.val ≠ OnePoint.infty from fun h => hy (Subtype.ext h))
      have hwc := (triangleClosedChamber_coe_iff T w).mp (hw.symm ▸ y.property)
      have hey : y = (⟨(w : OnePoint UpperHalfPlane),(triangleClosedChamber_coe_iff T w).mpr hwc⟩ :
          triangleClosedChamber T) := Subtype.ext hw.symm
      rw [hex,hey,triangleClosedRiemannMap_finite T z hzc,triangleClosedRiemannMap_finite T w hwc] at hxy
      have hzw := congrArg Subtype.val (triangleFiniteRiemannMap_injective T hxy)
      apply Subtype.ext
      exact hz.symm.trans ((congrArg ((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) hzw).trans hw)

/-- The conformal disc map extends to a homeomorphism of the compactified closed chamber with the closed unit disc. -/
def triangleClosedDiscHomeomorph : triangleClosedChamber T ≃ₜ Metric.closedBall (0 : ℂ) 1 := by
  letI : CompactSpace (triangleClosedChamber T) := T.compactTriangle.symm.compactSpace
  let F : triangleClosedChamber T → Metric.closedBall (0 : ℂ) 1 :=
    fun x => ⟨triangleClosedRiemannMap T x,by
      simpa only [Metric.mem_closedBall,dist_zero_right] using triangleClosedRiemannMap_norm_le T x⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      exact triangleClosedRiemannMap_injective T (congrArg Subtype.val hxy)
    · intro z
      have hz : z.val ∈ Set.range (triangleClosedRiemannMap T) := by
        rw [triangleClosedRiemannMap_range T]
        exact z.property
      obtain ⟨x,hx⟩ := hz
      exact ⟨x,Subtype.ext hx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
    ((triangleClosedRiemannMap_continuous T).subtype_mk _)

/-- The first finite marked value on the disc boundary. -/
def triangleDiscFirst : ℂ := triangleFiniteRiemannMap T ⟨T.p₁,(triangle_vertex_properties T).1.1⟩

/-- The second finite marked value on the disc boundary. -/
def triangleDiscSecond : ℂ := triangleFiniteRiemannMap T ⟨T.p₂,(triangle_vertex_properties T).2.1⟩

/-- The ideal marked value on the disc boundary. -/
def triangleDiscCusp : ℂ := triangleClosedRiemannMap T (triangleClosedCusp T)

/-- The three marked disc values are distinct and lie on the unit circle. -/
theorem triangleDisc_marks :
    ‖triangleDiscFirst T‖ = 1 ∧ ‖triangleDiscSecond T‖ = 1 ∧ ‖triangleDiscCusp T‖ = 1 ∧
    triangleDiscFirst T ≠ triangleDiscSecond T ∧ triangleDiscFirst T ≠ triangleDiscCusp T ∧
    triangleDiscSecond T ≠ triangleDiscCusp T := by
  have hp := triangle_vertex_properties T
  have h₁ : T.p₁ ∈ frontier (T.chamber : Set UpperHalfPlane) := by
    rw [T.edge_boundary]
    exact ⟨hp.1.1,1,hp.1.2.2⟩
  have h₂ : T.p₂ ∈ frontier (T.chamber : Set UpperHalfPlane) := by
    rw [T.edge_boundary]
    exact ⟨hp.2.1,1,hp.2.2.1⟩
  refine ⟨triangleFiniteRiemannMap_norm_boundary T T.p₁ h₁,
    triangleFiniteRiemannMap_norm_boundary T T.p₂ h₂,triangleClosedRiemannMap_cusp_norm T,?_,?_,?_⟩
  · intro he
    exact T.distinct (congrArg Subtype.val (triangleFiniteRiemannMap_injective T he))
  · exact (triangleClosedRiemannMap_cusp_ne_finite T T.p₁ hp.1.1).symm
  · exact (triangleClosedRiemannMap_cusp_ne_finite T T.p₂ hp.2.1).symm

/-- The finite closed chamber is homeomorphic to the closed disc with its ideal marked point removed. -/
def triangleFiniteDiscHomeomorph : closure (T.chamber : Set UpperHalfPlane) ≃ₜ
    RiemannSphere.closedDiscWithoutPole (triangleDiscCusp T) := by
  let incl : closure (T.chamber : Set UpperHalfPlane) → triangleClosedChamber T :=
    fun z => ⟨(z.val : OnePoint UpperHalfPlane),(triangleClosedChamber_coe_iff T z.val).mpr z.property⟩
  have hi : Topology.IsEmbedding incl :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _
  have hmem (z : closure (T.chamber : Set UpperHalfPlane)) :
      triangleClosedRiemannMap T (incl z) ∈ RiemannSphere.closedDiscWithoutPole (triangleDiscCusp T) := by
    refine ⟨triangleClosedRiemannMap_norm_le T _,?_⟩
    intro he
    exact OnePoint.coe_ne_infty z.val
      (congrArg Subtype.val (triangleClosedRiemannMap_injective T he))
  let F : closure (T.chamber : Set UpperHalfPlane) →
      RiemannSphere.closedDiscWithoutPole (triangleDiscCusp T) :=
    fun z => ⟨triangleClosedRiemannMap T (incl z),hmem z⟩
  have hF : Topology.IsEmbedding F :=
    (Topology.IsEmbedding.subtypeVal.comp ((triangleClosedDiscHomeomorph T).isEmbedding.comp hi)).codRestrict _ _
  apply hF.toHomeomorphOfSurjective
  intro z
  have hz : z.val ∈ Set.range (triangleClosedRiemannMap T) := by
    rw [triangleClosedRiemannMap_range T]
    simpa only [Metric.mem_closedBall,dist_zero_right] using z.property.1
  obtain ⟨x,hx⟩ := hz
  have hne : x.val ≠ OnePoint.infty := by
    intro he
    have hec : x = triangleClosedCusp T := Subtype.ext he
    exact z.property.2 (by simpa only [hec,triangleDiscCusp] using hx.symm)
  obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp hne
  have hwc := (triangleClosedChamber_coe_iff T w).mp (hw.symm ▸ x.property)
  refine ⟨⟨w,hwc⟩,Subtype.ext ?_⟩
  change triangleClosedRiemannMap T (incl ⟨w,hwc⟩) = z.val
  have hiw : incl ⟨w,hwc⟩ = x := Subtype.ext hw
  rw [hiw,hx]

/-- The finite disc homeomorphism computes the finite-boundary extension. -/
theorem triangleFiniteDiscHomeomorph_apply (z : closure (T.chamber : Set UpperHalfPlane)) :
    (triangleFiniteDiscHomeomorph T z).val = triangleFiniteRiemannMap T z :=
  triangleClosedRiemannMap_finite T z.val z.property

/-- The orientation of the half-plane determined by the ordered three marked values. -/
abbrev triangleHalfPlaneOrientation : ℝ :=
  RiemannSphere.MobiusCircle.orientation (triangleDiscFirst T) (triangleDiscSecond T) (triangleDiscCusp T)

/-- The three marked values determine a nonzero half-plane orientation. -/
theorem triangleHalfPlaneOrientation_ne_zero : triangleHalfPlaneOrientation T ≠ 0 := by
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := triangleDisc_marks T
  exact RiemannSphere.MobiusCircle.orientation_ne_zero ha hb hc hab.symm hbc hac

/-- The three-point normalization of a disc value. -/
def triangleDiscNormalization : ℂ → ℂ :=
  RiemannSphere.MobiusCircle.crossRatio (triangleDiscFirst T) (triangleDiscSecond T) (triangleDiscCusp T)

/-- The normalized finite closed chamber is a closed oriented half-plane. -/
def triangleHalfPlaneHomeomorph : closure (T.chamber : Set UpperHalfPlane) ≃ₜ
    RiemannSphere.closedOrientedHalfPlane (triangleHalfPlaneOrientation T) :=
  (triangleFiniteDiscHomeomorph T).trans
    (RiemannSphere.closedDiscHalfPlaneHomeomorph (triangleDisc_marks T).2.2.2.1
      (triangleDisc_marks T).2.2.2.2.1 (triangleDisc_marks T).2.2.2.2.2
      (triangleDisc_marks T).1 (triangleDisc_marks T).2.1 (triangleDisc_marks T).2.2.1)

/-- The normalized chamber homeomorphism computes the three-point cross ratio. -/
theorem triangleHalfPlaneHomeomorph_apply (z : closure (T.chamber : Set UpperHalfPlane)) :
    (triangleHalfPlaneHomeomorph T z).val = triangleDiscNormalization T (triangleFiniteRiemannMap T z) := by
  dsimp only [triangleHalfPlaneHomeomorph,Homeomorph.trans_apply]
  rw [RiemannSphere.closedDiscHalfPlaneHomeomorph_apply,triangleFiniteDiscHomeomorph_apply]
  rfl

/-- The first finite marked vertex has normalized value zero. -/
theorem triangleHalfPlaneHomeomorph_first :
    (triangleHalfPlaneHomeomorph T ⟨T.p₁,(triangle_vertex_properties T).1.1⟩).val = 0 := by
  rw [triangleHalfPlaneHomeomorph_apply]
  exact RiemannSphere.MobiusCircle.crossRatio_at_zero _ _ _

/-- The second finite marked vertex has normalized value one. -/
theorem triangleHalfPlaneHomeomorph_second :
    (triangleHalfPlaneHomeomorph T ⟨T.p₂,(triangle_vertex_properties T).2.1⟩).val = 1 := by
  rw [triangleHalfPlaneHomeomorph_apply]
  obtain ⟨_,_,_,hab,_,hbc⟩ := triangleDisc_marks T
  exact RiemannSphere.MobiusCircle.crossRatio_at_one hab.symm hbc

/-- A finite chamber point lies in the interior precisely when its disc value has norm less than one. -/
theorem triangleFiniteRiemannMap_norm_lt_iff (z : closure (T.chamber : Set UpperHalfPlane)) :
    ‖triangleFiniteRiemannMap T z‖ < 1 ↔ z.val ∈ T.chamber := by
  constructor
  · intro h
    by_contra hz
    have hb : z.val ∈ frontier (T.chamber : Set UpperHalfPlane) :=
      T.chamber.isOpen.frontier_eq ▸ ⟨z.property,hz⟩
    exact h.ne (triangleFiniteRiemannMap_norm_boundary T z.val hb)
  · intro hz
    rw [triangleFiniteRiemannMap_eq T z.val hz]
    simpa only [Metric.mem_ball,dist_zero_right] using
      (triangleRiemannMap_spec T).2.1.mapsTo ⟨z.val,hz,rfl⟩

/-- The normalized chamber homeomorphism identifies the open chamber with the open half-plane. -/
theorem triangleHalfPlaneHomeomorph_strict_iff (z : closure (T.chamber : Set UpperHalfPlane)) :
    0 < triangleHalfPlaneOrientation T * (triangleHalfPlaneHomeomorph T z).val.im ↔
      z.val ∈ T.chamber := by
  dsimp only [triangleHalfPlaneHomeomorph,Homeomorph.trans_apply]
  rw [RiemannSphere.closedDiscHalfPlaneHomeomorph_strict_iff,triangleFiniteDiscHomeomorph_apply]
  exact triangleFiniteRiemannMap_norm_lt_iff T z

/-- The normalized chamber homeomorphism maps its finite boundary precisely to the real axis. -/
theorem triangleHalfPlaneHomeomorph_real_iff (z : closure (T.chamber : Set UpperHalfPlane)) :
    (triangleHalfPlaneHomeomorph T z).val.im = 0 ↔ z.val ∈ frontier (T.chamber : Set UpperHalfPlane) := by
  have hn := (triangleHalfPlaneHomeomorph T z).property
  change 0 ≤ triangleHalfPlaneOrientation T * (triangleHalfPlaneHomeomorph T z).val.im at hn
  rw [T.chamber.isOpen.frontier_eq]
  change (triangleHalfPlaneHomeomorph T z).val.im = 0 ↔ z.val ∈ closure (T.chamber : Set UpperHalfPlane) ∧
    z.val ∉ T.chamber
  constructor
  · intro hi
    refine ⟨z.property,?_⟩
    intro hz
    have hpos := (triangleHalfPlaneHomeomorph_strict_iff T z).mpr hz
    rw [hi,mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hz
    have hnot : ¬ 0 < triangleHalfPlaneOrientation T * (triangleHalfPlaneHomeomorph T z).val.im :=
      fun h => hz.2 ((triangleHalfPlaneHomeomorph_strict_iff T z).mp h)
    exact (mul_eq_zero.mp (le_antisymm (le_of_not_gt hnot) hn)).resolve_left
      (triangleHalfPlaneOrientation_ne_zero T)


/-- The middle reflection conjugates every group translate to a group translate. -/
theorem triangle_middle_reflection_normalizes (g : G) : ∃ h : G, ∀ z : UpperHalfPlane,
    T.reflection 1 (g • z) = h • T.reflection 1 z := by
  let S : Subgroup G :=
    { carrier := {g | ∃ h : G, ∀ z, T.reflection 1 (g • z) = h • T.reflection 1 z}
      one_mem' := ⟨1,by intro z; simp⟩
      mul_mem' := by
        rintro g h ⟨a,ha⟩ ⟨b,hb⟩
        refine ⟨a*b,?_⟩
        intro z
        rw [mul_smul,ha,hb,mul_smul]
      inv_mem' := by
        rintro g ⟨a,ha⟩
        refine ⟨a⁻¹,?_⟩
        intro z
        apply MulAction.injective a
        dsimp only
        rw [smul_inv_smul,← ha,smul_inv_smul] }
  have h₁ : T.g₁ ∈ S := by
    refine ⟨T.g₁⁻¹,?_⟩
    intro z
    apply MulAction.injective T.g₁
    dsimp only
    rw [smul_inv_smul,T.first_product,T.involution,T.first_product,T.involution]
  have h₂ : T.g₂ ∈ S := by
    refine ⟨T.g₂⁻¹,?_⟩
    intro z
    apply MulAction.injective T.g₂
    dsimp only
    rw [smul_inv_smul,T.second_product,T.second_product,T.involution,T.involution]
  have htop : (⊤ : Subgroup G) ≤ S := by
    rw [← T.generators]
    apply (Subgroup.closure_le S).mpr
    intro a ha
    rcases ha with rfl | ha
    · exact h₁
    · exact (Set.mem_singleton_iff.mp ha) ▸ h₂
  exact htop (Subgroup.mem_top g)

/-- The middle reflection preserves and reflects equality of orbit classes. -/
theorem triangleOrbit_reflection_iff (z w : UpperHalfPlane) :
    triangleOrbit G (T.reflection 1 z) = triangleOrbit G (T.reflection 1 w) ↔
      triangleOrbit G z = triangleOrbit G w := by
  have hforward (z w : UpperHalfPlane) (he : triangleOrbit G z = triangleOrbit G w) :
      triangleOrbit G (T.reflection 1 z) = triangleOrbit G (T.reflection 1 w) := by
    obtain ⟨g,hg⟩ := Quotient.exact he
    obtain ⟨h,hh⟩ := triangle_middle_reflection_normalizes T g
    apply Quotient.sound
    exact ⟨h,(hh w).symm.trans (congrArg (T.reflection 1) hg)⟩
  constructor
  · intro he
    simpa only [T.involution] using hforward (T.reflection 1 z) (T.reflection 1 w) he
  · exact hforward z w

/-- The two normalized half-planes map to the two chamber copies in the orbit space. -/
def trianglePlaneOrbit (w : ℂ) : MulAction.orbitRel.Quotient G UpperHalfPlane :=
  if hw : 0 ≤ triangleHalfPlaneOrientation T * w.im then
    triangleOrbit G ((triangleHalfPlaneHomeomorph T).symm ⟨w,hw⟩).val
  else triangleOrbit G (T.reflection 1 ((triangleHalfPlaneHomeomorph T).symm
    ⟨conj w,by change 0 ≤ triangleHalfPlaneOrientation T * (conj w).im
               rw [Complex.conj_im,mul_neg]; linarith⟩).val)

/-- On the first closed half-plane the orbit map uses the original chamber representative. -/
theorem trianglePlaneOrbit_of_nonneg (w : ℂ) (hw : 0 ≤ triangleHalfPlaneOrientation T * w.im) :
    trianglePlaneOrbit T w = triangleOrbit G ((triangleHalfPlaneHomeomorph T).symm ⟨w,hw⟩).val := by
  simp only [trianglePlaneOrbit,dif_pos hw]

/-- On the reflected closed half-plane the orbit map uses the reflected chamber representative. -/
theorem trianglePlaneOrbit_of_nonpos (w : ℂ) (hw : triangleHalfPlaneOrientation T * w.im ≤ 0) :
    trianglePlaneOrbit T w = triangleOrbit G (T.reflection 1 ((triangleHalfPlaneHomeomorph T).symm
      ⟨conj w,by change 0 ≤ triangleHalfPlaneOrientation T * (conj w).im
                 rw [Complex.conj_im,mul_neg]; exact neg_nonneg.mpr hw⟩).val) := by
  by_cases hp : 0 ≤ triangleHalfPlaneOrientation T * w.im
  · have hi : w.im = 0 :=
      (mul_eq_zero.mp (le_antisymm hw hp)).resolve_left (triangleHalfPlaneOrientation_ne_zero T)
    have hc : conj w = w := Complex.ext (by simp) (by simp [hi])
    let z := (triangleHalfPlaneHomeomorph T).symm ⟨w,hp⟩
    have hz : z.val ∈ frontier (T.chamber : Set UpperHalfPlane) := by
      apply (triangleHalfPlaneHomeomorph_real_iff T z).mp
      simpa only [z,(triangleHalfPlaneHomeomorph T).apply_symm_apply] using hi
    rw [trianglePlaneOrbit_of_nonneg T w hp]
    have he : (triangleHalfPlaneHomeomorph T).symm
        ⟨conj w,by change 0 ≤ triangleHalfPlaneOrientation T * (conj w).im
                   rw [Complex.conj_im,mul_neg]; exact neg_nonneg.mpr hw⟩ = z :=
      congrArg (triangleHalfPlaneHomeomorph T).symm (Subtype.ext hc)
    rw [he]
    exact (T.across_triangles z.val z.val z.property z.property).mpr ⟨rfl,hz⟩
  · simp only [trianglePlaneOrbit,dif_neg hp]

/-- The orbit map obtained by doubling the normalized chamber is continuous. -/
theorem trianglePlaneOrbit_continuous : Continuous (trianglePlaneOrbit T) := by
  have hq : Continuous (triangleOrbit G) := continuous_quotient_mk'
  have hp : ContinuousOn (trianglePlaneOrbit T) {w | 0 ≤ triangleHalfPlaneOrientation T * w.im} := by
    rw [continuousOn_iff_continuous_restrict]
    have hc := hq.comp (continuous_subtype_val.comp (triangleHalfPlaneHomeomorph T).symm.continuous)
    exact hc.congr fun w => (trianglePlaneOrbit_of_nonneg T w.val w.property).symm
  have hn : ContinuousOn (trianglePlaneOrbit T) {w | triangleHalfPlaneOrientation T * w.im ≤ 0} := by
    rw [continuousOn_iff_continuous_restrict]
    let c : {w : ℂ | triangleHalfPlaneOrientation T * w.im ≤ 0} →
        RiemannSphere.closedOrientedHalfPlane (triangleHalfPlaneOrientation T) :=
      fun w => ⟨conj w.val,by
        change 0 ≤ triangleHalfPlaneOrientation T * (conj w.val).im
        rw [Complex.conj_im,mul_neg]
        exact neg_nonneg.mpr w.property⟩
    have hc : Continuous c := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
    have h := hq.comp ((T.reflection 1).continuous.comp
      (continuous_subtype_val.comp ((triangleHalfPlaneHomeomorph T).symm.continuous.comp hc)))
    exact h.congr fun w => (trianglePlaneOrbit_of_nonpos T w.val w.property).symm
  have hc : Continuous (fun w : ℂ => triangleHalfPlaneOrientation T * w.im) :=
    continuous_const.mul Complex.continuous_im
  rw [← continuousOn_univ]
  convert hp.union_of_isClosed hn (isClosed_le continuous_const hc) (isClosed_le hc continuous_const) using 1
  ext w
  simp only [Set.mem_univ,Set.mem_union,Set.mem_setOf_eq,true_iff]
  exact le_total 0 (triangleHalfPlaneOrientation T * w.im)

/-- Doubling sends the normalized original chamber to its orbit class. -/
theorem trianglePlaneOrbit_chamber (p : closure (T.chamber : Set UpperHalfPlane)) :
    trianglePlaneOrbit T (triangleHalfPlaneHomeomorph T p).val = triangleOrbit G p.val := by
  rw [trianglePlaneOrbit_of_nonneg T _ (triangleHalfPlaneHomeomorph T p).property]
  change triangleOrbit G ((triangleHalfPlaneHomeomorph T).symm
    (triangleHalfPlaneHomeomorph T p)).val = _
  rw [(triangleHalfPlaneHomeomorph T).symm_apply_apply]

/-- Doubling sends the conjugate normalized chamber to the reflected orbit class. -/
theorem trianglePlaneOrbit_reflected (p : closure (T.chamber : Set UpperHalfPlane)) :
    trianglePlaneOrbit T (conj (triangleHalfPlaneHomeomorph T p).val) =
      triangleOrbit G (T.reflection 1 p.val) := by
  have hn : triangleHalfPlaneOrientation T * (conj (triangleHalfPlaneHomeomorph T p).val).im ≤ 0 := by
    rw [Complex.conj_im,mul_neg]
    exact neg_nonpos.mpr (triangleHalfPlaneHomeomorph T p).property
  rw [trianglePlaneOrbit_of_nonpos T _ hn]
  have he : (⟨conj (conj (triangleHalfPlaneHomeomorph T p).val),by
      change 0 ≤ triangleHalfPlaneOrientation T * (conj (conj (triangleHalfPlaneHomeomorph T p).val)).im
      simpa only [Complex.conj_conj,RiemannSphere.closedOrientedHalfPlane,Set.mem_setOf_eq]
        using (triangleHalfPlaneHomeomorph T p).property⟩ :
      RiemannSphere.closedOrientedHalfPlane (triangleHalfPlaneOrientation T)) =
      triangleHalfPlaneHomeomorph T p := Subtype.ext (Complex.conj_conj _)
  rw [he,(triangleHalfPlaneHomeomorph T).symm_apply_apply]

/-- Every complex number is a normalized chamber value or its reflected value. -/
theorem triangleHalfPlane_representation (w : ℂ) :
    ∃ p : closure (T.chamber : Set UpperHalfPlane),
      w = (triangleHalfPlaneHomeomorph T p).val ∨ w = conj (triangleHalfPlaneHomeomorph T p).val := by
  by_cases hw : 0 ≤ triangleHalfPlaneOrientation T * w.im
  · refine ⟨(triangleHalfPlaneHomeomorph T).symm ⟨w,hw⟩,Or.inl ?_⟩
    rw [(triangleHalfPlaneHomeomorph T).apply_symm_apply]
  · have hc : 0 ≤ triangleHalfPlaneOrientation T * (conj w).im := by
      rw [Complex.conj_im,mul_neg]
      exact neg_nonneg.mpr (le_of_not_ge hw)
    refine ⟨(triangleHalfPlaneHomeomorph T).symm ⟨conj w,hc⟩,Or.inr ?_⟩
    rw [(triangleHalfPlaneHomeomorph T).apply_symm_apply,Complex.conj_conj]

/-- The doubled normalized chamber maps injectively to the orbit space. -/
theorem trianglePlaneOrbit_injective : Function.Injective (trianglePlaneOrbit T) := by
  intro w v he
  obtain ⟨p,hp | hp⟩ := triangleHalfPlane_representation T w <;>
    obtain ⟨q,hq | hq⟩ := triangleHalfPlane_representation T v <;> subst w <;> subst v
  · rw [trianglePlaneOrbit_chamber,trianglePlaneOrbit_chamber] at he
    have hpq : p = q := Subtype.ext (T.same_triangle p.val q.val p.property q.property he)
    rw [hpq]
  · rw [trianglePlaneOrbit_chamber,trianglePlaneOrbit_reflected] at he
    obtain ⟨hpq,hb⟩ := (T.across_triangles p.val q.val p.property q.property).mp he
    have hpq' : p = q := Subtype.ext hpq
    subst q
    have hi := (triangleHalfPlaneHomeomorph_real_iff T p).mpr hb
    apply Complex.ext <;> simp [hi]
  · rw [trianglePlaneOrbit_reflected,trianglePlaneOrbit_chamber] at he
    obtain ⟨hqp,hb⟩ := (T.across_triangles q.val p.val q.property p.property).mp he.symm
    have hqp' : q = p := Subtype.ext hqp
    subst q
    have hi := (triangleHalfPlaneHomeomorph_real_iff T p).mpr hb
    apply Complex.ext <;> simp [hi]
  · rw [trianglePlaneOrbit_reflected,trianglePlaneOrbit_reflected] at he
    have hpq : p = q := Subtype.ext (T.same_triangle p.val q.val p.property q.property
      ((triangleOrbit_reflection_iff T p.val q.val).mp he))
    rw [hpq]

/-- The tiling makes the doubled normalized chamber surjective onto the orbit space. -/
theorem trianglePlaneOrbit_surjective : Function.Surjective (trianglePlaneOrbit T) := by
  intro q
  obtain ⟨z,rfl⟩ := Quotient.exists_rep q
  obtain ⟨g,hg | hg⟩ := T.cover z
  · refine ⟨(triangleHalfPlaneHomeomorph T ⟨g • z,hg⟩).val,?_⟩
    rw [trianglePlaneOrbit_chamber]
    exact Quotient.sound ⟨g,rfl⟩
  · refine ⟨conj (triangleHalfPlaneHomeomorph T ⟨T.reflection 1 (g • z),hg⟩).val,?_⟩
    rw [trianglePlaneOrbit_reflected,T.involution]
    exact Quotient.sound ⟨g,rfl⟩

/-- The set-theoretic plane coordinate determined by the doubled normalized chamber. -/
def trianglePlaneEquiv : MulAction.orbitRel.Quotient G UpperHalfPlane ≃ ℂ :=
  (Equiv.ofBijective (trianglePlaneOrbit T)
    ⟨trianglePlaneOrbit_injective T,trianglePlaneOrbit_surjective T⟩).symm

/-- The plane coordinate inverts the doubled chamber map. -/
theorem trianglePlaneEquiv_apply (w : ℂ) : trianglePlaneEquiv T (trianglePlaneOrbit T w) = w :=
  (Equiv.ofBijective (trianglePlaneOrbit T)
    ⟨trianglePlaneOrbit_injective T,trianglePlaneOrbit_surjective T⟩).symm_apply_apply w

/-- The doubled chamber map inverts the plane coordinate. -/
theorem trianglePlaneOrbit_equiv (q : MulAction.orbitRel.Quotient G UpperHalfPlane) :
    trianglePlaneOrbit T (trianglePlaneEquiv T q) = q :=
  (Equiv.ofBijective (trianglePlaneOrbit T)
    ⟨trianglePlaneOrbit_injective T,trianglePlaneOrbit_surjective T⟩).apply_symm_apply q

/-- Equal powers of a centered rotation coordinate give equal group orbits. -/
theorem triangle_power_eq_orbit (p : UpperHalfPlane) {u q : ℂ} (hu : ‖u‖ = 1)
    (g : G) (k : ℕ) (hk : 0 < k) (horder : orderOf q = k)
    (hg : ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (g • z) =
      q * triangleCornerCoordinate p u z) (z w : UpperHalfPlane)
    (he : triangleCornerCoordinate p u z ^ k = triangleCornerCoordinate p u w ^ k) :
    triangleOrbit G z = triangleOrbit G w := by
  letI : NeZero k := ⟨hk.ne'⟩
  have hi := triangleCornerCoordinate_injective p
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  by_cases hw : triangleCornerCoordinate p u w = 0
  · have hz : triangleCornerCoordinate p u z = 0 := by
      apply (pow_eq_zero_iff hk.ne').mp
      rw [he,hw,zero_pow hk.ne']
    exact congrArg (triangleOrbit G) (hi (hz.trans hw.symm))
  · have hp : IsPrimitiveRoot q k := IsPrimitiveRoot.iff_orderOf.mpr horder
    obtain ⟨i,_,hpow⟩ := hp.eq_pow_of_pow_eq_one (ξ := triangleCornerCoordinate p u z /
      triangleCornerCoordinate p u w) (by rw [div_pow,he,div_self (pow_ne_zero _ hw)])
    apply Quotient.sound
    refine ⟨g^i,hi ?_⟩
    rw [triangle_rotation_powers p u q g hg,hpow,div_mul_cancel₀ _ hw]

/-- The product of two incident reflections identifies equal powers of the centered corner coordinate. -/
theorem triangle_vertex_power_eq_orbit (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (i j : Fin 3) (hi : T.reflection i p = p) (hj : T.reflection j p = p)
    (g : G) (hg : ∀ z, g • z = T.reflection i (T.reflection j z))
    (k : ℕ) (hk : 0 < k) (horder : orderOf g = k) (z w : UpperHalfPlane)
    (he : triangleCornerCoordinate p u z ^ k = triangleCornerCoordinate p u w ^ k) :
    triangleOrbit G z = triangleOrbit G w := by
  obtain ⟨a,_,ha⟩ := triangle_reflection_rotated_coordinate T i p hi hu
  obtain ⟨b,_,hb⟩ := triangle_reflection_rotated_coordinate T j p hj hu
  have hrot (z : UpperHalfPlane) : triangleCornerCoordinate p u (g • z) =
      (a*conj b)*triangleCornerCoordinate p u z := by
    rw [hg,ha,hb,map_mul,Complex.conj_conj,mul_assoc]
  exact triangle_power_eq_orbit p hu g k hk
    ((triangle_rotation_order T p hu g hrot).trans horder) hrot z w he

/-- A reflection whose local fixed diameter is real is conjugation in the centered coordinate. -/
theorem triangle_reflection_of_real_diameter (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (i : Fin 3) (hi : T.reflection i p = p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (T.reflection i z = z ↔ (triangleCornerCoordinate p u z).im = 0)) :
    ∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection i z) =
      conj (triangleCornerCoordinate p u z) := by
  obtain ⟨v,_,hv⟩ := triangle_reflection_rotated_coordinate T i p hi hu
  have ht : 0 < ε/2 := by linarith
  have htε : ε/2 < ε := by linarith
  have hn : ‖conj u * (ε/2 : ℝ)‖ = ε/2 := by
    rw [norm_mul,Complex.norm_conj,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hsmall : ‖conj u * (ε/2 : ℝ)‖ < 1 := by rw [hn]; linarith
  let z : UpperHalfPlane := ⟨triangleDiscInverse p (conj u * (ε/2 : ℝ)),
    triangleDiscInverse_im_pos p hsmall⟩
  have hz : triangleCornerCoordinate p u z = (ε/2 : ℝ) := by
    rw [triangleCornerCoordinate_factor p z u,triangleCoordinate_discInverse p hsmall,
      ← mul_assoc,triangle_unit_mul_conj hu,one_mul]
  have hnorm : ‖triangleCornerCoordinate p u z‖ < ε := by
    rw [hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact htε
  have hfix := (hr z hnorm).mpr (by rw [hz,Complex.ofReal_im])
  have he := hv z
  rw [hfix,hz,Complex.conj_ofReal] at he
  have hv1 : v = 1 := by
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')
    simpa only [one_mul] using he.symm
  intro w
  simpa only [hv1,one_mul] using hv w

/-- Any side reflection has the same effect on orbit classes as the middle reflection. -/
theorem triangleOrbit_side_reflection (i : Fin 3) (z : UpperHalfPlane) :
    triangleOrbit G (T.reflection i z) = triangleOrbit G (T.reflection 1 z) := by
  fin_cases i
  · apply Quotient.sound
    refine ⟨T.g₁,?_⟩
    change T.g₁ • T.reflection 1 z = T.reflection 0 z
    rw [T.first_product,T.involution]
  · rfl
  · apply Eq.symm
    apply Quotient.sound
    refine ⟨T.g₂,?_⟩
    change T.g₂ • T.reflection 2 z = T.reflection 1 z
    rw [T.second_product,T.involution]

/-- A primitive corner sector has a real reflecting diameter and a power coordinate separating the finite rotation orbits. -/
theorem triangle_sector_power_data (p : UpperHalfPlane) (k : ℕ) (hk : 0 < k)
    (i j : Fin 3) (hi : T.reflection i p = p) (hj : T.reflection j p = p)
    (g : G) (hg : ∀ z, g • z = T.reflection i (T.reflection j z)) (horder : orderOf g = k)
    (hs : TriangleCornerSector T.chamber T.reflection p k i j) :
    ∃ u : ℂ, ∃ ε : ℝ, ∃ a : Fin 3, ‖u‖ = 1 ∧ 0 < ε ∧ ε < 1 ∧
      (∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
        (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi/k ∧
          triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ))) ∧
      (∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection a z) =
        conj (triangleCornerCoordinate p u z)) ∧
      ∀ z w : UpperHalfPlane, triangleCornerCoordinate p u z ^ k = triangleCornerCoordinate p u w ^ k →
        triangleOrbit G z = triangleOrbit G w := by
  obtain ⟨u,ε,hu,hε,hε1,hop,_,haxes⟩ := hs
  have hrefl : ∃ a : Fin 3, ∀ z : UpperHalfPlane,
      triangleCornerCoordinate p u (T.reflection a z) = conj (triangleCornerCoordinate p u z) := by
    rcases haxes with ha | ha
    · exact ⟨i,triangle_reflection_of_real_diameter T p hu i hi hε hε1
        (fun z hz => (ha z hz).1)⟩
    · exact ⟨j,triangle_reflection_of_real_diameter T p hu j hj hε hε1
        (fun z hz => (ha z hz).1)⟩
  obtain ⟨a,ha⟩ := hrefl
  exact ⟨u,ε,a,hu,hε,hε1,hop,ha,triangle_vertex_power_eq_orbit T p hu i j hi hj g hg k hk horder⟩

/-- Every finite boundary point has a primitive power chart whose real reflection agrees with the doubled orbit identification. -/
theorem triangle_boundary_power_data (p : UpperHalfPlane)
    (hp : p ∈ frontier (T.chamber : Set UpperHalfPlane)) :
    ∃ k : ℕ, 0 < k ∧ (p = T.p₁ → k = m) ∧ (p = T.p₂ → k = n) ∧
      (p ≠ T.p₁ → p ≠ T.p₂ → k = 1) ∧
      ∃ u : ℂ, ∃ ε : ℝ, ∃ a : Fin 3, ‖u‖ = 1 ∧ 0 < ε ∧ ε < 1 ∧
        (∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
          (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi/k ∧
            triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ))) ∧
        (∀ z : UpperHalfPlane, triangleCornerCoordinate p u (T.reflection a z) =
          conj (triangleCornerCoordinate p u z)) ∧
        ∀ z w : UpperHalfPlane, triangleCornerCoordinate p u z ^ k = triangleCornerCoordinate p u w ^ k →
          triangleOrbit G z = triangleOrbit G w := by
  have hv := triangle_vertex_properties T
  by_cases h₁ : p = T.p₁
  · subst p
    have hm : 0 < m := by have := T.orders.1; omega
    refine ⟨m,hm,fun _ => rfl,fun h => (T.distinct h).elim,fun h => (h rfl).elim,?_⟩
    exact triangle_sector_power_data T T.p₁ m hm 0 1 hv.1.2.1 hv.1.2.2 T.g₁
      T.first_product T.first_order (triangle_primitive_sectors T).1
  by_cases h₂ : p = T.p₂
  · subst p
    have hn : 0 < n := by have := T.orders.2.1; omega
    refine ⟨n,hn,fun h => (h₁ h).elim,fun _ => rfl,fun _ h => (h rfl).elim,?_⟩
    exact triangle_sector_power_data T T.p₂ n hn 1 2 hv.2.2.1 hv.2.2.2 T.g₂
      T.second_product T.second_order (triangle_primitive_sectors T).2
  obtain ⟨a,ha,ho⟩ := triangle_boundary_unique_reflection T p hp h₁ h₂
  obtain ⟨u,ε,hu,hε,hε1,hlocal,hreal⟩ := triangle_side_halfDisc T p a (frontier_subset_closure hp) ha ho
  refine ⟨1,by norm_num,fun h => (h₁ h).elim,fun h => (h₂ h).elim,fun _ _ => rfl,
    u,ε,a,hu,hε,hε1,?_,triangle_reflection_of_real_diameter T p hu a ha hε hε1
      (fun z _ => hreal z),?_⟩
  · intro z hz
    rw [hlocal z hz,triangle_upperHalf_polar]
    simp only [Nat.cast_one,div_one]
    constructor
    · rintro ⟨t,θ,ht,hθ,hθπ,he⟩
      have htε : t < ε := by rw [he,triangle_polar_norm ht.le] at hz; exact hz
      exact ⟨t,θ,ht,htε,hθ,hθπ,he⟩
    · rintro ⟨t,θ,ht,_,hθ,hθπ,he⟩
      exact ⟨t,θ,ht,hθ,hθπ,he⟩
  · intro z w he
    simp only [pow_one] at he
    exact congrArg (triangleOrbit G) (triangleCornerCoordinate_injective p
      (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) he)

/-- The set-theoretic plane coordinate lifted to the upper half-plane. -/
def trianglePlaneLift (z : UpperHalfPlane) : ℂ := trianglePlaneEquiv T (triangleOrbit G z)

/-- On the closed chamber the lifted plane coordinate is the normalized disc coordinate. -/
theorem trianglePlaneLift_chamber (p : closure (T.chamber : Set UpperHalfPlane)) :
    trianglePlaneLift T p.val = (triangleHalfPlaneHomeomorph T p).val := by
  rw [trianglePlaneLift,← trianglePlaneOrbit_chamber T p,trianglePlaneEquiv_apply]

/-- Conjugating a doubled chamber value reflects its orbit representative. -/
theorem trianglePlaneOrbit_conj (w : ℂ) (z : UpperHalfPlane)
    (he : trianglePlaneOrbit T w = triangleOrbit G z) :
    trianglePlaneOrbit T (conj w) = triangleOrbit G (T.reflection 1 z) := by
  obtain ⟨p,rfl | rfl⟩ := triangleHalfPlane_representation T w
  · rw [trianglePlaneOrbit_chamber] at he
    rw [trianglePlaneOrbit_reflected]
    exact (triangleOrbit_reflection_iff T p.val z).mpr he
  · rw [trianglePlaneOrbit_reflected] at he
    rw [Complex.conj_conj,trianglePlaneOrbit_chamber]
    have h := (triangleOrbit_reflection_iff T (T.reflection 1 p.val) z).mpr he
    simpa only [T.involution] using h

/-- Every side reflection conjugates the lifted plane coordinate. -/
theorem trianglePlaneLift_reflection (i : Fin 3) (z : UpperHalfPlane) :
    trianglePlaneLift T (T.reflection i z) = conj (trianglePlaneLift T z) := by
  apply trianglePlaneOrbit_injective T
  rw [trianglePlaneLift,trianglePlaneOrbit_equiv,triangleOrbit_side_reflection T i z]
  exact (trianglePlaneOrbit_conj T (trianglePlaneLift T z) z
    (trianglePlaneOrbit_equiv T (triangleOrbit G z))).symm

/-- The lifted plane coordinate is invariant under the acting group. -/
theorem trianglePlaneLift_smul (g : G) (z : UpperHalfPlane) : trianglePlaneLift T (g • z) = trianglePlaneLift T z := by
  rw [trianglePlaneLift,triangleOrbit_smul]
  rfl

/-- The conformal power half-chart agrees with the continuous chamber map on its closed upper half. -/
theorem triangleCornerInverse_closed_value (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε1 : ε < 1)
    (hsector : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi/k ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)))
    {δ r : ℝ} (hsmall : ∀ q ∈ Metric.ball (0 : ℂ) δ, ‖triangleCornerRoot k q‖ < ε)
    {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r))
    (he : Set.EqOn H (triangleRiemannMap T ∘ triangleCornerInverse p u k)
      (Metric.ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im})) {q : ℂ}
    (hqδ : q ∈ Metric.ball (0 : ℂ) δ) (hqr : q ∈ Metric.ball (0 : ℂ) r) (hqi : 0 ≤ q.im) :
    ∃ hz : UpperHalfPlane.ofComplex (triangleCornerInverse p u k q) ∈ closure (T.chamber : Set UpperHalfPlane),
      triangleFiniteRiemannMap T ⟨UpperHalfPlane.ofComplex (triangleCornerInverse p u k q),hz⟩ = H q := by
  let S : Set ℂ := (Metric.ball (0 : ℂ) δ ∩ Metric.ball (0 : ℂ) r) ∩ {w : ℂ | 0 < w.im}
  have hqS : q ∈ closure S :=
    (Metric.isOpen_ball.inter Metric.isOpen_ball).inter_closure
      ⟨⟨hqδ,hqr⟩,by simpa only [Complex.closure_setOfPred_lt_im,Set.mem_setOf_eq] using hqi⟩
  haveI : Filter.NeBot (𝓝[S] q) := mem_closure_iff_nhdsWithin_neBot.mp hqS
  let φ : ℂ → UpperHalfPlane := fun w => UpperHalfPlane.ofComplex (triangleCornerInverse p u k w)
  have hqpos := triangleCornerInverse_im_pos p hu k (lt_trans (hsmall q hqδ) hε1)
  have hcont : ContinuousAt UpperHalfPlane.ofComplex (triangleCornerInverse p u k q) := by
    apply UpperHalfPlane.ofComplex.continuousAt
    exact ⟨⟨triangleCornerInverse p u k q,hqpos⟩,Set.mem_univ _,rfl⟩
  have hφ : Tendsto φ (𝓝[S] q) (𝓝 (φ q)) := hcont.tendsto.comp
    ((triangleCornerInverse_continuousWithinAt p hu k hk hqi
      (lt_trans (hsmall q hqδ) hε1)).mono fun w (hw : w ∈ S) =>
        show 0 ≤ w.im from hw.2.le)
  have hmem (w : ℂ) (hw : w ∈ S) : φ w ∈ T.chamber := by
    obtain ⟨z,hz,he⟩ := triangleCornerInverse_mem_domain T p hu k hk hε1 hsector hw.2
      (hsmall w hw.1.1)
    change UpperHalfPlane.ofComplex (triangleCornerInverse p u k w) ∈ T.chamber
    rw [← he,UpperHalfPlane.ofComplex_apply]
    exact hz
  have hevent : ∀ᶠ w in 𝓝[S] q, φ w ∈ T.chamber := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hmem w hw
  have hcl : φ q ∈ closure (T.chamber : Set UpperHalfPlane) :=
    mem_closure_of_tendsto hφ hevent
  refine ⟨hcl,?_⟩
  obtain ⟨b,hb⟩ := triangleRiemannMap_closure_limit T (φ q) hcl
  rw [triangleFiniteRiemannMap_eq_of_tendsto T _ hb]
  have hφC : Tendsto φ (𝓝[S] q) (𝓝[T.chamber] φ q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ,hevent⟩
  have hf := hb.comp hφC
  have heq : (fun w : ℂ => triangleRiemannMap T (φ w : ℂ)) =ᶠ[𝓝[S] q] H := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hip := triangleCornerInverse_im_pos p hu k (lt_trans (hsmall w hw.1.1) hε1)
    change triangleRiemannMap T (UpperHalfPlane.ofComplex (triangleCornerInverse p u k w) : ℂ) = H w
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hip]
    exact (he ⟨hw.1.2,hw.2⟩).symm
  exact tendsto_nhds_unique (hf.congr' heq) ((hH q hqr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- The inverse corner coordinate computes the principal root when viewed in the upper half-plane. -/
theorem triangleCornerInverse_ofComplex_coordinate (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) {q : ℂ} (hq : ‖triangleCornerRoot k q‖ < 1) :
    triangleCornerCoordinate p u (UpperHalfPlane.ofComplex (triangleCornerInverse p u k q)) =
      triangleCornerRoot k q := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (triangleCornerInverse_im_pos p hu k hq)]
  exact triangleCornerInverse_coordinate p hu k hq

/-- Three-point normalization is analytic away from the ideal marked value. -/
theorem triangleDiscNormalization_analyticAt {v : ℂ} (hv : v ≠ triangleDiscCusp T) :
    AnalyticAt ℂ (triangleDiscNormalization T) v := by
  have hba := sub_ne_zero.mpr (triangleDisc_marks T).2.2.2.1.symm
  exact ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).div
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const) (mul_ne_zero (sub_ne_zero.mpr hv) hba)

/-- Cross ratios with three unit-circle marks intertwine circle reflection and conjugation. -/
theorem triangle_unit_crossRatio_reflection {a b c v : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hv : v ≠ 0) (hvc : v ≠ c) :
    RiemannSphere.MobiusCircle.crossRatio a b c ((conj v)⁻¹) =
      conj (RiemannSphere.MobiusCircle.crossRatio a b c v) := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  have hw0 : conj v ≠ 0 := map_ne_zero (starRingEnd ℂ) |>.mpr hv
  have hwc : conj v ≠ c⁻¹ := by
    rw [Complex.inv_eq_conj hc]
    exact (starRingEnd ℂ).injective.ne hvc
  have hwci : (conj v)⁻¹ ≠ c := by
    intro h
    apply hwc
    simpa only [inv_inv] using congrArg Inv.inv h
  have hba : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hwc' : conj v - c⁻¹ ≠ 0 := sub_ne_zero.mpr hwc
  have hwci' : (conj v)⁻¹-c ≠ 0 := sub_ne_zero.mpr hwci
  have hbia : b⁻¹-a⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hab.symm)
  simp only [RiemannSphere.MobiusCircle.crossRatio,map_div₀,map_mul,map_sub,
    ← Complex.inv_eq_conj ha,← Complex.inv_eq_conj hb,← Complex.inv_eq_conj hc]
  apply (div_eq_div_iff (mul_ne_zero hwci' hba) (mul_ne_zero hwc' hbia)).mpr
  field_simp
  <;> ring

/-- The disc normalization intertwines circle reflection and conjugation. -/
theorem triangleDiscNormalization_reflection {v : ℂ} (hv : v ≠ 0)
    (hvc : v ≠ triangleDiscCusp T) :
    triangleDiscNormalization T ((conj v)⁻¹) = conj (triangleDiscNormalization T v) := by
  obtain ⟨ha,hb,hc,hab,_,_⟩ := triangleDisc_marks T
  exact triangle_unit_crossRatio_reflection ha hb hc hab hv hvc

/-- The doubled orbit coordinate is the analytic reflection of its power half-chart. -/
theorem trianglePlaneLift_power_formula (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε1 : ε < 1)
    (hsector : ∀ z : UpperHalfPlane, ‖triangleCornerCoordinate p u z‖ < ε →
      (z ∈ T.chamber ↔ ∃ t θ : ℝ, 0 < t ∧ t < ε ∧ 0 < θ ∧ θ < Real.pi/k ∧
        triangleCornerCoordinate p u z = (t : ℂ) * Complex.exp (Complex.I * θ)))
    (a : Fin 3) (hrefl : ∀ z : UpperHalfPlane,
      triangleCornerCoordinate p u (T.reflection a z) = conj (triangleCornerCoordinate p u z))
    (horbit : ∀ z w : UpperHalfPlane, triangleCornerCoordinate p u z ^ k =
      triangleCornerCoordinate p u w ^ k → triangleOrbit G z = triangleOrbit G w)
    {δ r : ℝ} (hsmall : ∀ q ∈ Metric.ball (0 : ℂ) δ, ‖triangleCornerRoot k q‖ < ε)
    {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r))
    (he : Set.EqOn H (triangleRiemannMap T ∘ triangleCornerInverse p u k)
      (Metric.ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im}))
    (hl : Set.EqOn H (fun z => (conj (triangleRiemannMap T (triangleCornerInverse p u k (conj z))))⁻¹)
      (Metric.ball (0 : ℂ) r ∩ {z : ℂ | z.im < 0}))
    (z : UpperHalfPlane) (hqδ : triangleCornerCoordinate p u z ^ k ∈ Metric.ball (0 : ℂ) δ)
    (hqr : triangleCornerCoordinate p u z ^ k ∈ Metric.ball (0 : ℂ) r)
    (hH0 : H (conj (triangleCornerCoordinate p u z ^ k)) ≠ 0) :
    trianglePlaneLift T z = triangleDiscNormalization T (H (triangleCornerCoordinate p u z ^ k)) := by
  let q := triangleCornerCoordinate p u z ^ k
  have hclosed (v : ℂ) (hvδ : v ∈ Metric.ball (0 : ℂ) δ)
      (hvr : v ∈ Metric.ball (0 : ℂ) r) (hvi : 0 ≤ v.im) :=
    triangleCornerInverse_closed_value T p hu k hk hε1 hsector hsmall hH he hvδ hvr hvi
  have hroot (v : ℂ) (hvδ : v ∈ Metric.ball (0 : ℂ) δ) :
      triangleCornerCoordinate p u (UpperHalfPlane.ofComplex (triangleCornerInverse p u k v)) ^ k = v := by
    rw [triangleCornerInverse_ofComplex_coordinate p hu k (lt_trans (hsmall v hvδ) hε1),
      triangleCornerRoot_pow k hk.ne']
  by_cases hqi : 0 ≤ q.im
  · obtain ⟨hw,hval⟩ := hclosed q hqδ hqr hqi
    have horb := horbit z (UpperHalfPlane.ofComplex (triangleCornerInverse p u k q))
      (hroot q hqδ).symm
    change trianglePlaneEquiv T (triangleOrbit G z) = _
    rw [horb]
    change trianglePlaneLift T (UpperHalfPlane.ofComplex (triangleCornerInverse p u k q)) = _
    rw [trianglePlaneLift_chamber T ⟨_,hw⟩,triangleHalfPlaneHomeomorph_apply,hval]
  · have hqi' : q.im < 0 := lt_of_not_ge hqi
    have hcδ : conj q ∈ Metric.ball (0 : ℂ) δ := by
      simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_conj] using hqδ
    have hcr : conj q ∈ Metric.ball (0 : ℂ) r := by
      simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_conj] using hqr
    have hci : 0 < (conj q).im := by simpa only [Complex.conj_im] using neg_pos.mpr hqi'
    obtain ⟨hw,hval⟩ := hclosed (conj q) hcδ hcr hci.le
    let w := UpperHalfPlane.ofComplex (triangleCornerInverse p u k (conj q))
    have horb : triangleOrbit G z = triangleOrbit G (T.reflection a w) := by
      apply horbit
      rw [hrefl,← map_pow,hroot (conj q) hcδ,Complex.conj_conj]
    have hvc : H (conj q) ≠ triangleDiscCusp T := by
      rw [← hval]
      exact (triangleClosedRiemannMap_cusp_ne_finite T w hw).symm
    have heq : H q = (conj (H (conj q)))⁻¹ := by
      rw [hl ⟨hqr,hqi'⟩,he ⟨hcr,hci⟩]
      rfl
    change trianglePlaneEquiv T (triangleOrbit G z) = _
    rw [horb]
    change trianglePlaneLift T (T.reflection a w) = _
    rw [trianglePlaneLift_reflection,trianglePlaneLift_chamber T ⟨w,hw⟩,
      triangleHalfPlaneHomeomorph_apply,hval,heq,triangleDiscNormalization_reflection T hH0 hvc]

/-- The centered fractional-linear coordinate is holomorphic on the upper half-plane. -/
theorem triangleCornerCoordinate_mdifferentiable (p : UpperHalfPlane) (u : ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (triangleCornerCoordinate p u) := by
  intro z
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hd : DifferentiableAt ℂ (fun w : ℂ => u * (w-p) / (w-conj (p : ℂ))) (z : ℂ) :=
    ((differentiableAt_const u).mul (differentiableAt_id.sub_const _)).div
      (differentiableAt_id.sub_const _) (triangleCornerCoordinate_denominator_ne p z)
  apply hd.congr_of_eventuallyEq
  have hev : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), 0 < w.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  filter_upwards [hev] with w hw
  simp only [Function.comp_def,triangleCornerCoordinate,UpperHalfPlane.ofComplex_apply_of_im_pos hw]


/-- The disc normalization has nonzero derivative away from its pole. -/
theorem triangleDiscNormalization_deriv_ne_zero {v : ℂ} (hv : v ≠ triangleDiscCusp T) :
    deriv (triangleDiscNormalization T) v ≠ 0 := by
  let a := triangleDiscFirst T
  let b := triangleDiscSecond T
  let c := triangleDiscCusp T
  obtain ⟨_,_,_,hab,hac,hbc⟩ := triangleDisc_marks T
  have hba : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hvc : v-c ≠ 0 := sub_ne_zero.mpr hv
  have hd := (((hasDerivAt_id v).sub_const a).mul_const (b-c)).div
    (((hasDerivAt_id v).sub_const c).mul_const (b-a)) (mul_ne_zero hvc hba)
  change deriv ((fun y : ℂ => (id y-a)*(b-c)) / (fun y : ℂ => (id y-c)*(b-a))) v ≠ 0
  rw [hd.deriv]
  apply div_ne_zero
  · have hn := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hbc) hba) (sub_ne_zero.mpr hac)
    convert hn using 1 <;> ring
  · exact pow_ne_zero _ (mul_ne_zero hvc hba)

/-- Near a finite boundary point the orbit coordinate is a primitive power followed by a conformal germ. -/
theorem trianglePlaneLift_boundary_germ (p : UpperHalfPlane)
    (hp : p ∈ frontier (T.chamber : Set UpperHalfPlane)) :
    ∃ k : ℕ, 0 < k ∧ (p = T.p₁ → k = m) ∧ (p = T.p₂ → k = n) ∧
      (p ≠ T.p₁ → p ≠ T.p₂ → k = 1) ∧
      ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ deriv A 0 ≠ 0 ∧
      trianglePlaneLift T =ᶠ[𝓝 p] fun z => A (triangleCornerCoordinate p u z ^ k) := by
  obtain ⟨k,hk,h₁,h₂,hother,u,ε,a,hu,hε,hε1,hsector,hrefl,horbit⟩ :=
    triangle_boundary_power_data T p hp
  obtain ⟨r,hr,H,hH,he,hl,hnorm,hderiv,hderivne,_⟩ :=
    triangleCorner_conformal_extension T p hu k hk hε hε1 hsector
  obtain ⟨δ,hδ,hsmall⟩ := triangleCornerRoot_small k hk hε
  have hzero : triangleFiniteRiemannMap T ⟨p,frontier_subset_closure hp⟩ = H 0 :=
    triangleFiniteRiemannMap_eq_of_tendsto T _
      (triangleCorner_riemannMap_tendsto T p hu k hk hε hsector hr hH he)
  have hHc : H 0 ≠ triangleDiscCusp T := by
    rw [← hzero]
    exact (triangleClosedRiemannMap_cusp_ne_finite T p (frontier_subset_closure hp)).symm
  have hnorm0 : ‖H 0‖ = 1 := by simpa using hnorm 0 (Metric.mem_ball_self hr)
  have hHz : H 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm0]; norm_num)
  have hA := (triangleDiscNormalization_analyticAt T hHc).comp (hH 0 (Metric.mem_ball_self hr))
  have hAd := ((triangleDiscNormalization_analyticAt T hHc).differentiableAt.hasDerivAt).comp 0
    hderiv.hasDerivAt
  refine ⟨k,hk,h₁,h₂,hother,u,hu,triangleDiscNormalization T ∘ H,hA,?_,?_⟩
  · rw [hAd.deriv]
    exact mul_ne_zero (triangleDiscNormalization_deriv_ne_zero T hHc) hderivne
  · have hw : Tendsto (fun z : UpperHalfPlane => triangleCornerCoordinate p u z ^ k)
        (𝓝 p) (𝓝 (0 : ℂ)) := by
      have hc : Continuous (fun z : UpperHalfPlane => triangleCornerCoordinate p u z ^ k) :=
        (triangleCornerCoordinate_continuous p u).pow k
      simpa only [triangleCornerCoordinate_center,zero_pow hk.ne'] using hc.continuousAt.tendsto (x := p)
    have hc : Tendsto (fun z : UpperHalfPlane => conj (triangleCornerCoordinate p u z ^ k))
        (𝓝 p) (𝓝 (0 : ℂ)) := by simpa only [map_zero,Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp hw
    have hnonzero : ∀ᶠ z in 𝓝 p, H (conj (triangleCornerCoordinate p u z ^ k)) ≠ 0 :=
      (((hH 0 (Metric.mem_ball_self hr)).continuousAt.tendsto.comp hc).eventually (isOpen_ne.mem_nhds hHz))
    filter_upwards [hw.eventually (Metric.ball_mem_nhds (0 : ℂ) hδ),
      hw.eventually (Metric.ball_mem_nhds (0 : ℂ) hr),hnonzero] with z hzδ hzr hnz
    exact trianglePlaneLift_power_formula T p hu k hk hε1 hsector a hrefl horbit hsmall hH he hl z hzδ hzr hnz

/-- The orbit coordinate is holomorphic at each finite boundary point of the chamber. -/
theorem trianglePlaneLift_mdifferentiableAt_boundary (p : UpperHalfPlane)
    (hp : p ∈ frontier (T.chamber : Set UpperHalfPlane)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (trianglePlaneLift T) p := by
  obtain ⟨k,hk,_,_,_,u,_,A,hA,_,heq⟩ := trianglePlaneLift_boundary_germ T p hp
  have hAp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) A (triangleCornerCoordinate p u p ^ k) := by
    rw [triangleCornerCoordinate_center,zero_pow hk.ne']
    exact hA.differentiableAt.mdifferentiableAt
  exact (hAp.comp p ((triangleCornerCoordinate_mdifferentiable p u p).pow k)).congr_of_eventuallyEq heq


/-- The lifted orbit coordinate is holomorphic in the open chamber. -/
theorem trianglePlaneLift_mdifferentiableAt_interior (p : UpperHalfPlane) (hp : p ∈ T.chamber) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (trianglePlaneLift T) p := by
  have hpc : (p : ℂ) ∈ triangleDomain T := ⟨p,hp,rfl⟩
  have hf := ((triangleRiemannMap_spec T).1 p hpc).differentiableAt ((triangleDomain T).isOpen.mem_nhds hpc)
  have hfc : triangleRiemannMap T p ≠ triangleDiscCusp T := by
    rw [← triangleFiniteRiemannMap_eq T p hp]
    exact (triangleClosedRiemannMap_cusp_ne_finite T p (subset_closure hp)).symm
  have hd := ((triangleDiscNormalization_analyticAt T hfc).differentiableAt.comp (p : ℂ) hf).mdifferentiableAt.comp p
    (UpperHalfPlane.mdifferentiable_coe p)
  apply hd.congr_of_eventuallyEq
  filter_upwards [T.chamber.isOpen.mem_nhds hp] with z hz
  rw [trianglePlaneLift_chamber T ⟨z,subset_closure hz⟩,triangleHalfPlaneHomeomorph_apply,
    triangleFiniteRiemannMap_eq T z hz]
  rfl

/-- The lifted orbit coordinate is holomorphic on the finite closed chamber. -/
theorem trianglePlaneLift_mdifferentiableAt_closure (p : UpperHalfPlane)
    (hp : p ∈ closure (T.chamber : Set UpperHalfPlane)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (trianglePlaneLift T) p := by
  by_cases hi : p ∈ T.chamber
  · exact trianglePlaneLift_mdifferentiableAt_interior T p hi
  · exact trianglePlaneLift_mdifferentiableAt_boundary T p (T.chamber.isOpen.frontier_eq ▸ ⟨hp,hi⟩)

/-- Complex conjugation turns each real fractional-linear reflection into a holomorphic map. -/
theorem triangleReflection_conjugate_mdifferentiable (i : Fin 3) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : UpperHalfPlane => conj (T.reflection i z : ℂ)) := by
  obtain ⟨a,b,c,d,hdet,hr⟩ := T.antiMobius i
  have hden (z : UpperHalfPlane) : (c : ℂ) * (z : ℂ) + d ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.zero_im] at him
    have hz : 0 < (z : ℂ).im := z.im_pos
    have hc : c = 0 := by nlinarith
    simp only [hc,Complex.ofReal_zero,zero_mul,zero_add,Complex.ofReal_re,Complex.zero_re] at hre
    subst c
    subst d
    norm_num at hdet
  have he : (fun z : UpperHalfPlane => conj (T.reflection i z : ℂ)) =
      fun z : UpperHalfPlane => ((a : ℂ)*(z : ℂ)+b)/((c : ℂ)*(z : ℂ)+d) := by
    funext z
    rw [hr]
    simp only [map_div₀,map_add,map_mul,Complex.conj_ofReal,Complex.conj_conj]
  rw [he]
  intro p
  exact (((mdifferentiableAt_const.mul (UpperHalfPlane.mdifferentiable_coe p)).add mdifferentiableAt_const).div
    ((mdifferentiableAt_const.mul (UpperHalfPlane.mdifferentiable_coe p)).add mdifferentiableAt_const) (hden p))

/-- Holomorphicity of the orbit coordinate transfers across a reflecting side. -/
theorem trianglePlaneLift_mdifferentiableAt_of_reflection (i : Fin 3) (p : UpperHalfPlane)
    (hp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (trianglePlaneLift T) (T.reflection i p)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (trianglePlaneLift T) p := by
  have hd := (UpperHalfPlane.mdifferentiableAt_iff.mp hp).conj_conj
  have hc := hd.mdifferentiableAt.comp p (triangleReflection_conjugate_mdifferentiable T i p)
  convert hc using 1
  funext z
  simp only [Function.comp_def,Complex.conj_conj,UpperHalfPlane.ofComplex_apply,
    trianglePlaneLift_reflection]

/-- The lifted orbit coordinate is complex differentiable throughout the upper half-plane. -/
theorem trianglePlaneLift_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (trianglePlaneLift T) := by
  intro z
  obtain ⟨g,hg | hg⟩ := T.cover z
  · have hp := trianglePlaneLift_mdifferentiableAt_closure T (g • z) hg
    have hgd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w : UpperHalfPlane => g • w) :=
      (T.holomorphic g).mdifferentiable one_ne_zero
    have hd := hp.comp z (hgd z)
    convert hd using 1
    funext w
    exact (trianglePlaneLift_smul T g w).symm
  · have hp := trianglePlaneLift_mdifferentiableAt_closure T (T.reflection 1 (g • z)) hg
    have hr := trianglePlaneLift_mdifferentiableAt_of_reflection T 1 (g • z) hp
    have hgd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w : UpperHalfPlane => g • w) :=
      (T.holomorphic g).mdifferentiable one_ne_zero
    have hd := hr.comp z (hgd z)
    convert hd using 1
    funext w
    exact (trianglePlaneLift_smul T g w).symm

/-- The lifted orbit coordinate is holomorphic throughout the upper half-plane. -/
theorem trianglePlaneLift_holomorphic : Hol upperAtlas.charts complexCharts (trianglePlaneLift T) := by
  have hd := UpperHalfPlane.mdifferentiable_iff.mp (trianglePlaneLift_mdifferentiable T)
  have hc : ContDiffOn ℂ 1 (trianglePlaneLift T ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
    hd.contDiffOn UpperHalfPlane.isOpen_upperHalfPlaneSet
  intro p
  exact UpperHalfPlane.contMDiffAt_iff.mpr (hc.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos))


/-- The normalized plane equivalence is continuous for the orbit quotient topology. -/
theorem trianglePlaneEquiv_continuous : Continuous (trianglePlaneEquiv T) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact (trianglePlaneLift_mdifferentiable T).continuous

/-- The normalized finite orbit space is homeomorphic to the complex plane. -/
def trianglePlaneHomeomorph : MulAction.orbitRel.Quotient G UpperHalfPlane ≃ₜ ℂ where
  toEquiv := trianglePlaneEquiv T
  continuous_toFun := trianglePlaneEquiv_continuous T
  continuous_invFun := trianglePlaneOrbit_continuous T

/-- The normalized sphere coordinate on the compactified triangle quotient. -/
def triangleSphereCoordinate (T : ReflectedTriangle G m n) :
    CompactifiedTriangleQuotient G ≃ₜ RiemannSphere :=
  (trianglePlaneHomeomorph T).onePointCongr

/-- The complex atlas defined by the normalized sphere coordinate. -/
def triangleCompactAtlas (T : ReflectedTriangle G m n) : Atlas ℂ (CompactifiedTriangleQuotient G) where
  charts := ManifoldAtlasTransport.chartedSpace (H := ℂ) (triangleSphereCoordinate T).symm
  manifold := ManifoldAtlasTransport.isManifold 𝓘(ℂ) 1 (triangleSphereCoordinate T).symm

/-- The normalized finite coordinate of a triangle orbit. -/
def triangleCoordinate (T : ReflectedTriangle G m n) (z : UpperHalfPlane) : ℂ :=
  (triangleSphereCoordinate T (triangleOrbit G z)).elim 0 id

/-- The primitive exponential coordinate at the ideal vertex. -/
def triangleCuspExponential (z : UpperHalfPlane) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I*(T.cusp z : ℂ))

/-- The finite normalized coordinate agrees with the lifted plane coordinate. -/
theorem triangleCoordinate_eq : triangleCoordinate T = trianglePlaneLift T := by
  funext z
  rfl

/-- The normalized sphere coordinate is biholomorphic and sends the three marked vertices to zero, one, and infinity. -/
theorem triangleSphereCoordinate_biholomorphic :
    Bihol (triangleCompactAtlas T).charts (inferInstance : ChartedSpace ℂ RiemannSphere)
      (triangleSphereCoordinate T) ∧
    triangleSphereCoordinate T (triangleOrbit G T.p₁) = (0:ℂ) ∧
    triangleSphereCoordinate T (triangleOrbit G T.p₂) = (1:ℂ) ∧
    triangleSphereCoordinate T OnePoint.infty = OnePoint.infty := by
  refine ⟨?_,?_,?_,rfl⟩
  · change Bihol (ManifoldAtlasTransport.chartedSpace (H := ℂ) (triangleSphereCoordinate T).symm)
      RiemannSphere.chartedSpace (triangleSphereCoordinate T)
    letI := ManifoldAtlasTransport.chartedSpace (H := ℂ) (triangleSphereCoordinate T).symm
    obtain ⟨e,he⟩ := ComplexManifold.transport_biholomorph (E := ℂ) (triangleSphereCoordinate T).symm
    exact ⟨by simpa only [Hol,← Diffeomorph.coe_toHomeomorph_symm,he,Homeomorph.symm_symm]
        using e.symm.contMDiff,
      by simpa only [Hol,← Diffeomorph.coe_toHomeomorph,he] using e.contMDiff⟩
  · change (trianglePlaneLift T T.p₁ : OnePoint ℂ) = (0 : ℂ)
    rw [trianglePlaneLift_chamber T ⟨T.p₁,(triangle_vertex_properties T).1.1⟩,
      triangleHalfPlaneHomeomorph_first]
  · change (trianglePlaneLift T T.p₂ : OnePoint ℂ) = (1 : ℂ)
    rw [trianglePlaneLift_chamber T ⟨T.p₂,(triangle_vertex_properties T).2.1⟩,
      triangleHalfPlaneHomeomorph_second]

/-- The normalized finite coordinate is holomorphic. -/
theorem triangleCoordinate_holomorphic : Hol upperAtlas.charts complexCharts (triangleCoordinate T) := by
  rw [triangleCoordinate_eq]
  exact trianglePlaneLift_holomorphic T

/-- The finite coordinate separates precisely the acting-group orbits. -/
theorem triangleCoordinate_orbits (z w : UpperHalfPlane) :
    triangleCoordinate T z = triangleCoordinate T w ↔ triangleOrbit G z = triangleOrbit G w := by
  rw [triangleCoordinate_eq]
  exact (trianglePlaneEquiv T).injective.eq_iff


/-- In the standard upper-half-plane chart, multiplicity is the analytic order in the ambient complex coordinate. -/
theorem triangleMultiplicity_upper (f : UpperHalfPlane → ℂ) (p : UpperHalfPlane) :
    curveMultiplicity upperAtlas ⟨complexCharts,by infer_instance⟩ f p =
      analyticOrderAt (fun w : ℂ => f (UpperHalfPlane.ofComplex w) - f p) (p : ℂ) := by
  rfl

/-- The ambient centered fractional-linear function is analytic and unramified at its center. -/
theorem triangleCorner_complex_germ (p : UpperHalfPlane) {u : ℂ} (hu : ‖u‖ = 1) :
    AnalyticAt ℂ (fun w : ℂ => u*(w-p)/(w-conj (p : ℂ))) (p : ℂ) ∧
      deriv (fun w : ℂ => u*(w-p)/(w-conj (p : ℂ))) (p : ℂ) ≠ 0 := by
  have hden := triangleCornerCoordinate_denominator_ne p p
  refine ⟨(analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_id.sub analyticAt_const) hden,?_⟩
  have hd := (((hasDerivAt_id (p : ℂ)).sub_const (p : ℂ)).const_mul u).div
    ((hasDerivAt_id (p : ℂ)).sub_const (conj (p : ℂ))) hden
  have he : deriv (fun w : ℂ => u*(w-p)/(w-conj (p : ℂ))) (p : ℂ) =
      u/((p : ℂ)-conj (p : ℂ)) := by
    calc
      _ = (u*1*((p : ℂ)-conj (p : ℂ))-u*((p : ℂ)-p)*1)/((p : ℂ)-conj (p : ℂ))^2 := hd.deriv
      _ = _ := by field_simp; ring
  rw [he]
  exact div_ne_zero (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hden

/-- A primitive power between two conformal germs has its exponent as analytic multiplicity. -/
theorem triangle_power_germ_order {p : ℂ} {g A : ℂ → ℂ} (hg : AnalyticAt ℂ g p)
    (hg0 : g p = 0) (hgd : deriv g p ≠ 0) (hA : AnalyticAt ℂ A 0) (hAd : deriv A 0 ≠ 0)
    (k : ℕ) (hk : 0 < k) :
    analyticOrderAt (fun w => A (g w ^ k) - A 0) p = k := by
  have hAk : AnalyticAt ℂ (fun w => A w - A 0) (g p ^ k) := by
    rw [hg0,zero_pow hk.ne']
    exact hA.sub analyticAt_const
  have horder := hAk.analyticOrderAt_comp (g := fun w => g w ^ k) (z₀ := p) (hg.pow k)
  have hgorder := hg.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hg0 hgd
  have hAorder := hA.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hAd
  have hporder : analyticOrderAt (fun w => g w ^ k) p = k := by
    change analyticOrderAt (g ^ k) p = k
    rw [analyticOrderAt_pow hg,hgorder]
    simp
  simpa only [Function.comp_def,hg0,zero_pow hk.ne',sub_zero,hAorder,one_mul,hporder] using horder

/-- Multiplicity in a primitive finite-boundary chart equals the primitive sector order. -/
theorem trianglePlaneLift_boundary_multiplicity (p : UpperHalfPlane)
    (hp : p ∈ frontier (T.chamber : Set UpperHalfPlane)) :
    ∃ k : ℕ, (p = T.p₁ → k = m) ∧ (p = T.p₂ → k = n) ∧
      (p ≠ T.p₁ → p ≠ T.p₂ → k = 1) ∧
      curveMultiplicity upperAtlas ⟨complexCharts,by infer_instance⟩ (trianglePlaneLift T) p = k := by
  obtain ⟨k,hk,h₁,h₂,ho,u,hu,A,hA,hAd,heq⟩ := trianglePlaneLift_boundary_germ T p hp
  refine ⟨k,h₁,h₂,ho,?_⟩
  rw [triangleMultiplicity_upper]
  have hval : trianglePlaneLift T p = A 0 := by
    simpa only [triangleCornerCoordinate_center,zero_pow hk.ne'] using heq.self_of_nhds
  have hc : Tendsto UpperHalfPlane.ofComplex (𝓝 (p : ℂ)) (𝓝 p) := by
    simpa only [UpperHalfPlane.ofComplex_apply] using
      (UpperHalfPlane.contMDiffAt_ofComplex (n := 1) p.im_pos).continuousAt.tendsto
  have he := heq.comp_tendsto hc
  let g : ℂ → ℂ := fun w => u*(w-p)/(w-conj (p : ℂ))
  have hlocal : (fun w : ℂ => trianglePlaneLift T (UpperHalfPlane.ofComplex w) - trianglePlaneLift T p)
      =ᶠ[𝓝 (p : ℂ)] fun w => A (g w ^ k) - A 0 := by
    filter_upwards [he,UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos] with w hw hwi
    dsimp only [Function.comp_def] at hw
    rw [hw,hval]
    simp only [triangleCornerCoordinate,UpperHalfPlane.ofComplex_apply_of_im_pos hwi,g]
  rw [analyticOrderAt_congr hlocal]
  obtain ⟨hg,hgd⟩ := triangleCorner_complex_germ p hu
  exact triangle_power_germ_order hg (by simp [g]) hgd hA hAd k hk

/-- The two finite marked vertices have precisely their prescribed multiplicities. -/
theorem triangleCoordinate_vertex_orders :
    curveMultiplicity upperAtlas ⟨complexCharts,by infer_instance⟩ (triangleCoordinate T) T.p₁ = m ∧
    curveMultiplicity upperAtlas ⟨complexCharts,by infer_instance⟩ (triangleCoordinate T) T.p₂ = n := by
  have hv := triangle_vertex_properties T
  have h₁ : T.p₁ ∈ frontier (T.chamber : Set UpperHalfPlane) := by
    rw [T.edge_boundary]
    exact ⟨hv.1.1,0,hv.1.2.1⟩
  have h₂ : T.p₂ ∈ frontier (T.chamber : Set UpperHalfPlane) := by
    rw [T.edge_boundary]
    exact ⟨hv.2.1,1,hv.2.2.1⟩
  obtain ⟨k,hk,_,_,he⟩ := trianglePlaneLift_boundary_multiplicity T T.p₁ h₁
  obtain ⟨l,_,hl,_,hf⟩ := trianglePlaneLift_boundary_multiplicity T T.p₂ h₂
  rw [triangleCoordinate_eq]
  exact ⟨he.trans (congrArg (Nat.cast : ℕ → ℕ∞) (hk rfl)),hf.trans (congrArg (Nat.cast : ℕ → ℕ∞) (hl rfl))⟩


/-- A complex germ representing an upper-half-plane function computes its ambient derivative. -/
theorem triangle_upper_deriv_eq_of_eventuallyEq (f : UpperHalfPlane → ℂ) (p : UpperHalfPlane)
    (K : ℂ → ℂ) (he : f =ᶠ[𝓝 p] fun z => K (z : ℂ)) :
    deriv (f ∘ UpperHalfPlane.ofComplex) (p : ℂ) = deriv K (p : ℂ) := by
  have hc : Tendsto UpperHalfPlane.ofComplex (𝓝 (p : ℂ)) (𝓝 p) := by
    simpa only [UpperHalfPlane.ofComplex_apply] using
      (UpperHalfPlane.contMDiffAt_ofComplex (n := 1) p.im_pos).continuousAt.tendsto
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [he.comp_tendsto hc,UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos] with w hw hwi
  simpa only [Function.comp_def,UpperHalfPlane.ofComplex_apply_of_im_pos hwi] using hw

/-- The orbit coordinate has nonzero derivative on the closed chamber away from its two finite vertices. -/
theorem trianglePlaneLift_deriv_ne_zero_closure (p : UpperHalfPlane)
    (hp : p ∈ closure (T.chamber : Set UpperHalfPlane)) (h₁ : p ≠ T.p₁) (h₂ : p ≠ T.p₂) :
    deriv (trianglePlaneLift T ∘ UpperHalfPlane.ofComplex) (p : ℂ) ≠ 0 := by
  by_cases hi : p ∈ T.chamber
  · have hpc : (p : ℂ) ∈ triangleDomain T := ⟨p,hi,rfl⟩
    have hf := ((triangleRiemannMap_spec T).1 p hpc).differentiableAt ((triangleDomain T).isOpen.mem_nhds hpc)
    have hfc : triangleRiemannMap T p ≠ triangleDiscCusp T := by
      rw [← triangleFiniteRiemannMap_eq T p hi]
      exact (triangleClosedRiemannMap_cusp_ne_finite T p hp).symm
    have hd := (triangleDiscNormalization_analyticAt T hfc).differentiableAt.hasDerivAt.comp (p : ℂ) hf.hasDerivAt
    have he : trianglePlaneLift T =ᶠ[𝓝 p] fun z =>
        (triangleDiscNormalization T ∘ triangleRiemannMap T) (z : ℂ) := by
      filter_upwards [T.chamber.isOpen.mem_nhds hi] with z hz
      rw [trianglePlaneLift_chamber T ⟨z,subset_closure hz⟩,triangleHalfPlaneHomeomorph_apply,
        triangleFiniteRiemannMap_eq T z hz]
      rfl
    rw [triangle_upper_deriv_eq_of_eventuallyEq _ _ _ he,hd.deriv]
    exact mul_ne_zero (triangleDiscNormalization_deriv_ne_zero T hfc) ((triangleRiemannMap_spec T).2.2.1 p hpc)
  · obtain ⟨k,_,_,_,ho,u,hu,A,hA,hAd,he⟩ :=
      trianglePlaneLift_boundary_germ T p (T.chamber.isOpen.frontier_eq ▸ ⟨hp,hi⟩)
    have hk : k = 1 := ho h₁ h₂
    subst k
    simp only [pow_one] at he
    let g : ℂ → ℂ := fun w => u*(w-p)/(w-conj (p : ℂ))
    have hg0 : g p = 0 := by simp [g]
    obtain ⟨hg,hgd⟩ := triangleCorner_complex_germ p hu
    have hAp : AnalyticAt ℂ A (g p) := hg0 ▸ hA
    have hd := hAp.differentiableAt.hasDerivAt.comp (p : ℂ) hg.differentiableAt.hasDerivAt
    rw [triangle_upper_deriv_eq_of_eventuallyEq _ _ (A ∘ g) he,hd.deriv,hg0]
    exact mul_ne_zero hAd hgd

/-- The conjugated reflection has nonzero complex derivative in every upper-half-plane chart. -/
theorem triangleReflection_conjugate_deriv_ne_zero (i : Fin 3) (p : UpperHalfPlane) :
    deriv ((fun z : UpperHalfPlane => conj (T.reflection i z : ℂ)) ∘ UpperHalfPlane.ofComplex) (p : ℂ) ≠ 0 := by
  let R : ℂ → ℂ := (fun z : UpperHalfPlane => conj (T.reflection i z : ℂ)) ∘ UpperHalfPlane.ofComplex
  have hd : DifferentiableAt ℂ R (p : ℂ) := UpperHalfPlane.mdifferentiableAt_iff.mp
    (triangleReflection_conjugate_mdifferentiable T i p)
  have hb : DifferentiableAt ℂ R (T.reflection i p : ℂ) := UpperHalfPlane.mdifferentiableAt_iff.mp
    (triangleReflection_conjugate_mdifferentiable T i (T.reflection i p))
  have hpR : R p = conj (T.reflection i p : ℂ) := by simp only [R,Function.comp_def,UpperHalfPlane.ofComplex_apply]
  have hback : HasDerivAt (conj ∘ R ∘ conj) (conj (deriv R (T.reflection i p : ℂ))) (R p) := by
    rw [hpR]
    exact hb.hasDerivAt.conj_conj
  have hcomp := hback.comp (p : ℂ) hd.hasDerivAt
  have hid : (conj ∘ R ∘ conj) ∘ R =ᶠ[𝓝 (p : ℂ)] id := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos] with w hw
    simp only [R,Function.comp_def,Complex.conj_conj,UpperHalfPlane.ofComplex_apply,
      T.involution,UpperHalfPlane.ofComplex_apply_of_im_pos hw,id_eq]
  have he := (hcomp.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id (p : ℂ))
  intro hz
  change deriv R (p : ℂ) = 0 at hz
  simp only [hz,mul_zero] at he
  exact zero_ne_one he

/-- Nonvanishing of the orbit-coordinate derivative transfers across reflection. -/
theorem trianglePlaneLift_deriv_ne_zero_of_reflection (i : Fin 3) (p : UpperHalfPlane)
    (hp : deriv (trianglePlaneLift T ∘ UpperHalfPlane.ofComplex) (T.reflection i p : ℂ) ≠ 0) :
    deriv (trianglePlaneLift T ∘ UpperHalfPlane.ofComplex) (p : ℂ) ≠ 0 := by
  let F : ℂ → ℂ := trianglePlaneLift T ∘ UpperHalfPlane.ofComplex
  let R : ℂ → ℂ := (fun z : UpperHalfPlane => conj (T.reflection i z : ℂ)) ∘ UpperHalfPlane.ofComplex
  have hf : DifferentiableAt ℂ F (T.reflection i p : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (trianglePlaneLift_mdifferentiable T (T.reflection i p))
  have hr : DifferentiableAt ℂ R (p : ℂ) := UpperHalfPlane.mdifferentiableAt_iff.mp
    (triangleReflection_conjugate_mdifferentiable T i p)
  have hpR : R p = conj (T.reflection i p : ℂ) := by simp only [R,Function.comp_def,UpperHalfPlane.ofComplex_apply]
  have hback : HasDerivAt (conj ∘ F ∘ conj) (conj (deriv F (T.reflection i p : ℂ))) (R p) := by
    rw [hpR]
    exact hf.hasDerivAt.conj_conj
  have hd := hback.comp (p : ℂ) hr.hasDerivAt
  have heq : F =ᶠ[𝓝 (p : ℂ)] (conj ∘ F ∘ conj) ∘ R := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos] with w hw
    simp only [R,F,Function.comp_def,Complex.conj_conj,UpperHalfPlane.ofComplex_apply,
      trianglePlaneLift_reflection]
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  exact mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hp)
    (triangleReflection_conjugate_deriv_ne_zero T i p)


/-- The complex coordinate expression of each acting-group element has nonzero derivative. -/
theorem triangleAction_deriv_ne_zero (T : ReflectedTriangle G m n) (g : G) (p : UpperHalfPlane) :
    deriv (fun w : ℂ => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) (p : ℂ) ≠ 0 := by
  let A (a : G) : ℂ → ℂ := fun w => ((a • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdiff (a : G) (z : UpperHalfPlane) : DifferentiableAt ℂ (A a) (z : ℂ) := by
    have ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w : UpperHalfPlane => a • w) :=
      (T.holomorphic a).mdifferentiable one_ne_zero
    exact UpperHalfPlane.mdifferentiableAt_iff.mp ((UpperHalfPlane.mdifferentiable_coe (a • z)).comp z (ha z))
  have hpA : A g p = ((g • p : UpperHalfPlane) : ℂ) := by simp only [A,UpperHalfPlane.ofComplex_apply]
  have hb : HasDerivAt (A g⁻¹) (deriv (A g⁻¹) ((g • p : UpperHalfPlane) : ℂ)) (A g p) := by
    rw [hpA]
    exact (hdiff g⁻¹ (g • p)).hasDerivAt
  have hd := hb.comp (p : ℂ) (hdiff g p).hasDerivAt
  have heq : A g⁻¹ ∘ A g =ᶠ[𝓝 (p : ℂ)] id := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos] with w hw
    simp only [A,Function.comp_def,UpperHalfPlane.ofComplex_apply,inv_smul_smul,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw,id_eq]
  have he := (hd.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id (p : ℂ))
  intro hz
  change deriv (A g) (p : ℂ) = 0 at hz
  simp only [hz,mul_zero] at he
  exact zero_ne_one he

/-- Nonvanishing of the orbit-coordinate derivative transfers under the acting group. -/
theorem trianglePlaneLift_deriv_ne_zero_of_smul (g : G) (p : UpperHalfPlane)
    (hp : deriv (trianglePlaneLift T ∘ UpperHalfPlane.ofComplex) ((g • p : UpperHalfPlane) : ℂ) ≠ 0) :
    deriv (trianglePlaneLift T ∘ UpperHalfPlane.ofComplex) (p : ℂ) ≠ 0 := by
  let F : ℂ → ℂ := trianglePlaneLift T ∘ UpperHalfPlane.ofComplex
  let A : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hf : DifferentiableAt ℂ F ((g • p : UpperHalfPlane) : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (trianglePlaneLift_mdifferentiable T (g • p))
  have ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w : UpperHalfPlane => g • w) :=
    (T.holomorphic g).mdifferentiable one_ne_zero
  have hA : DifferentiableAt ℂ A (p : ℂ) := UpperHalfPlane.mdifferentiableAt_iff.mp
    ((UpperHalfPlane.mdifferentiable_coe (g • p)).comp p (ha p))
  have hpA : A p = ((g • p : UpperHalfPlane) : ℂ) := by simp only [A,UpperHalfPlane.ofComplex_apply]
  have hfA : HasDerivAt F (deriv F ((g • p : UpperHalfPlane) : ℂ)) (A p) := by
    rw [hpA]
    exact hf.hasDerivAt
  have hd := hfA.comp (p : ℂ) hA.hasDerivAt
  have heq : F =ᶠ[𝓝 (p : ℂ)] F ∘ A := by
    exact Filter.Eventually.of_forall fun w => by
      simp only [F,A,Function.comp_def,UpperHalfPlane.ofComplex_apply,trianglePlaneLift_smul]
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  exact mul_ne_zero hp (triangleAction_deriv_ne_zero T g p)

/-- The lifted plane coordinate has its prescribed values at the finite marked vertices. -/
theorem trianglePlaneLift_vertex_values : trianglePlaneLift T T.p₁ = 0 ∧ trianglePlaneLift T T.p₂ = 1 := by
  constructor
  · rw [trianglePlaneLift_chamber T ⟨T.p₁,(triangle_vertex_properties T).1.1⟩,
      triangleHalfPlaneHomeomorph_first]
  · rw [trianglePlaneLift_chamber T ⟨T.p₂,(triangle_vertex_properties T).2.1⟩,
      triangleHalfPlaneHomeomorph_second]

/-- The lifted orbit coordinate is unramified outside the two marked finite orbits. -/
theorem trianglePlaneLift_deriv_ne_zero (p : UpperHalfPlane)
    (h₀ : trianglePlaneLift T p ≠ 0) (h₁ : trianglePlaneLift T p ≠ 1) :
    deriv (trianglePlaneLift T ∘ UpperHalfPlane.ofComplex) (p : ℂ) ≠ 0 := by
  have hregular (z : UpperHalfPlane) (hz : z ∈ closure (T.chamber : Set UpperHalfPlane))
      (hz₀ : trianglePlaneLift T z ≠ 0) (hz₁ : trianglePlaneLift T z ≠ 1) :
      deriv (trianglePlaneLift T ∘ UpperHalfPlane.ofComplex) (z : ℂ) ≠ 0 := by
    apply trianglePlaneLift_deriv_ne_zero_closure T z hz
    · intro he
      exact hz₀ (he ▸ (trianglePlaneLift_vertex_values T).1)
    · intro he
      exact hz₁ (he ▸ (trianglePlaneLift_vertex_values T).2)
  obtain ⟨g,hg | hg⟩ := T.cover p
  · apply trianglePlaneLift_deriv_ne_zero_of_smul T g p
    apply hregular (g • p) hg
    · simpa only [trianglePlaneLift_smul] using h₀
    · simpa only [trianglePlaneLift_smul] using h₁
  · apply trianglePlaneLift_deriv_ne_zero_of_smul T g p
    apply trianglePlaneLift_deriv_ne_zero_of_reflection T 1 (g • p)
    apply hregular (T.reflection 1 (g • p)) hg
    · rw [trianglePlaneLift_reflection,trianglePlaneLift_smul]
      exact (map_ne_zero (starRingEnd ℂ)).mpr h₀
    · rw [trianglePlaneLift_reflection,trianglePlaneLift_smul]
      intro he
      apply h₁
      simpa only [map_one,Complex.conj_conj] using congrArg (starRingEnd ℂ) he

/-- The finite normalized coordinate has precisely the two marked ramification orders. -/
theorem triangleCoordinate_orders :
    curveMultiplicity upperAtlas ⟨complexCharts,by infer_instance⟩ (triangleCoordinate T) T.p₁ = m ∧
    curveMultiplicity upperAtlas ⟨complexCharts,by infer_instance⟩ (triangleCoordinate T) T.p₂ = n ∧
    ∀ z, triangleCoordinate T z ≠ 0 → triangleCoordinate T z ≠ 1 →
      curveMultiplicity upperAtlas ⟨complexCharts,by infer_instance⟩ (triangleCoordinate T) z = 1 := by
  refine ⟨(triangleCoordinate_vertex_orders T).1,(triangleCoordinate_vertex_orders T).2,?_⟩
  intro p h₀ h₁
  rw [triangleCoordinate_eq] at h₀ h₁ ⊢
  rw [triangleMultiplicity_upper]
  have hA := (UpperHalfPlane.mdifferentiable_iff.mp (trianglePlaneLift_mdifferentiable T)).analyticAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos)
  simpa only [Function.comp_def,UpperHalfPlane.ofComplex_apply] using
    hA.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (trianglePlaneLift_deriv_ne_zero T p h₀ h₁)


/-- Reciprocal three-point normalization has a simple zero at the ideal marked disc value. -/
theorem triangleDiscNormalization_reciprocal_germ :
    AnalyticAt ℂ (fun v => (triangleDiscNormalization T v)⁻¹) (triangleDiscCusp T) ∧
    (triangleDiscNormalization T (triangleDiscCusp T))⁻¹ = 0 ∧
    deriv (fun v => (triangleDiscNormalization T v)⁻¹) (triangleDiscCusp T) ≠ 0 := by
  let a := triangleDiscFirst T
  let b := triangleDiscSecond T
  let c := triangleDiscCusp T
  obtain ⟨_,_,_,hab,hac,hbc⟩ := triangleDisc_marks T
  have hba : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hca : c-a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hbc : b-c ≠ 0 := sub_ne_zero.mpr hbc
  have he : (fun v => (triangleDiscNormalization T v)⁻¹) =
      fun v : ℂ => (v-c)*(b-a)/((v-a)*(b-c)) := by
    funext v
    simp only [triangleDiscNormalization,RiemannSphere.MobiusCircle.crossRatio,inv_div,a,b,c]
  rw [he]
  refine ⟨((analyticAt_id.sub analyticAt_const).mul analyticAt_const).div
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const) (mul_ne_zero hca hbc),by simp [triangleDiscNormalization,RiemannSphere.MobiusCircle.crossRatio],?_⟩
  have hd := (((hasDerivAt_id c).sub_const c).mul_const (b-a)).div
    (((hasDerivAt_id c).sub_const a).mul_const (b-c)) (mul_ne_zero hca hbc)
  change deriv ((fun v : ℂ => (id v-c)*(b-a)) / (fun v : ℂ => (id v-a)*(b-c))) c ≠ 0
  rw [hd.deriv]
  simp only [id_eq,one_mul,sub_self,zero_mul,sub_zero]
  exact div_ne_zero (mul_ne_zero hba (mul_ne_zero hca hbc)) (pow_ne_zero _ (mul_ne_zero hca hbc))

/-- An analytic simple zero factors as the coordinate times an analytic nonvanishing unit on a small disc. -/
theorem triangle_simple_zero_factor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (hfd : deriv f 0 ≠ 0) :
    ∃ ε > 0, ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (Metric.ball (0 : ℂ) ε) ∧
      (∀ q ∈ Metric.ball (0 : ℂ) ε, u q ≠ 0) ∧
      ∀ q ∈ Metric.ball (0 : ℂ) ε, f q = q * u q := by
  have ho : analyticOrderAt f 0 = (1 : ℕ) := hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hf0 hfd
  obtain ⟨u,hu,hu0,he⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  have hn : ∀ᶠ q in 𝓝 (0 : ℂ), u q ≠ 0 := hu.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds hu0)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hu.eventually_analyticAt.and (hn.and he))
  refine ⟨ε,hε,u,fun q hq => (hsub hq).1,fun q hq => (hsub hq).2.1,?_⟩
  intro q hq
  simpa only [sub_zero,pow_one,smul_eq_mul] using (hsub hq).2.2

/-- A unit rotation converts the primitive exponential to the half-strip exponential. -/
theorem triangleCusp_phase :
    ∃ α : ℂ, ‖α‖ = 1 ∧ ∀ z : ℂ,
      RiemannBoundary.halfStripExp T.strip_left (1/(2*Real.pi)) z = α * Complex.exp (2*Real.pi*Complex.I*z) := by
  refine ⟨Complex.exp (-(2*Real.pi*Complex.I*(T.strip_left : ℂ))),?_,?_⟩
  · simp [Complex.norm_exp]
  · intro z
    rw [RiemannBoundary.halfStripExp,← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring

/-- The primitive exponential becomes uniformly small sufficiently high in the cusp. -/
theorem triangleCusp_exponential_small {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, T.height ≤ Y ∧ ∀ z : UpperHalfPlane, Y < (T.cusp z : ℂ).im →
      ‖triangleCuspExponential T z‖ < ε := by
  let Y := max T.height (-(Real.log ε)/(2*Real.pi))
  refine ⟨Y,le_max_left _ _,?_⟩
  intro z hz
  have hY : -(Real.log ε) ≤ Y*(2*Real.pi) := (div_le_iff₀ Real.two_pi_pos).mp (le_max_right _ _)
  have hnorm : ‖triangleCuspExponential T z‖ = Real.exp (-(2*Real.pi)*(T.cusp z : ℂ).im) := by
    rw [triangleCuspExponential,Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_sub,mul_one,add_zero,zero_add]
    norm_num
  rw [hnorm,← Real.lt_log_iff_exp_lt hε]
  nlinarith [mul_lt_mul_of_pos_right hz Real.two_pi_pos]

/-- The reciprocal coordinate has a primitive analytic unit expansion on a high part of the open chamber. -/
theorem triangleCoordinate_chamber_cusp_unit : ∃ ε Y : ℝ, 0 < ε ∧ T.height ≤ Y ∧
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (Metric.ball (0 : ℂ) ε) ∧
      (∀ q ∈ Metric.ball (0 : ℂ) ε, u q ≠ 0) ∧
      (∀ z, Y < (T.cusp z : ℂ).im → ‖triangleCuspExponential T z‖ < ε) ∧
      ∀ z ∈ T.chamber, Y < (T.cusp z : ℂ).im →
        triangleCoordinate T z * (triangleCuspExponential T z * u (triangleCuspExponential T z)) = 1 := by
  obtain ⟨r,hr,H,hH,he,_,_,hd,hdne,_⟩ := triangleCusp_conformal_extension T
  have hH0 : H 0 = triangleDiscCusp T :=
    (triangleClosedRiemannMap_eq_of_tendsto T (triangleClosedCusp T)
      (triangleCusp_riemannMap_tendsto T hr hH he)).symm
  obtain ⟨α,hα,hphase⟩ := triangleCusp_phase T
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα]; norm_num)
  let A : ℂ → ℂ := fun q => (triangleDiscNormalization T (H (α*q)))⁻¹
  have hHα : AnalyticAt ℂ (fun q => H (α*q)) 0 := by
    have hH' : AnalyticAt ℂ H (α*(0 : ℂ)) := by
      simpa only [mul_zero] using hH 0 (Metric.mem_ball_self hr)
    exact hH'.comp (f := fun q : ℂ => α*q) (analyticAt_const.mul analyticAt_id)
  have hK := triangleDiscNormalization_reciprocal_germ T
  have hA : AnalyticAt ℂ A 0 := by
    have hK' : AnalyticAt ℂ (fun v => (triangleDiscNormalization T v)⁻¹) (H (α*0)) := by
      simpa only [mul_zero,hH0] using hK.1
    exact hK'.comp (f := fun q : ℂ => H (α*q)) hHα
  have hA0 : A 0 = 0 := by simpa only [A,mul_zero,hH0] using hK.2.1
  have hHd : HasDerivAt (fun q => H (α*q)) (deriv H 0 * α) 0 := by
    have hd0 : HasDerivAt H (deriv H 0) (α*(0 : ℂ)) := by
      simpa only [mul_zero] using hd.hasDerivAt
    simpa only [Function.comp_def,mul_one] using hd0.comp (h := fun q : ℂ => α*q) (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).const_mul α)
  have hKd : HasDerivAt (fun v => (triangleDiscNormalization T v)⁻¹)
      (deriv (fun v => (triangleDiscNormalization T v)⁻¹) (triangleDiscCusp T)) (H (α*0)) := by
    simpa only [mul_zero,hH0] using hK.1.differentiableAt.hasDerivAt
  have hAd : deriv A 0 ≠ 0 := by
    change deriv ((fun v => (triangleDiscNormalization T v)⁻¹) ∘ (fun q => H (α*q))) 0 ≠ 0
    rw [(hKd.comp 0 hHd).deriv]
    exact mul_ne_zero hK.2.2 (mul_ne_zero hdne hα0)
  obtain ⟨δ,hδ,u,hu,hun,heq⟩ := triangle_simple_zero_factor hA hA0 hAd
  let ε := min δ r
  have hε : 0 < ε := lt_min hδ hr
  obtain ⟨Y,hY,hsmall⟩ := triangleCusp_exponential_small T hε
  refine ⟨ε,Y,hε,hY,u,hu.mono (Metric.ball_subset_ball (min_le_left _ _)),
    fun q hq => hun q (Metric.ball_subset_ball (min_le_left _ _) hq),hsmall,?_⟩
  intro z hz hzy
  have hqε : triangleCuspExponential T z ∈ Metric.ball (0 : ℂ) ε := by
    simpa only [Metric.mem_ball,dist_zero_right] using hsmall z hzy
  have hqδ := Metric.ball_subset_ball (min_le_left δ r) hqε
  have hq := heq (triangleCuspExponential T z) hqδ
  have hheight : T.height < (T.cusp z : ℂ).im := lt_of_le_of_lt hY hzy
  have hstrip := (T.strip z hheight).mp hz
  have hc : 0 < 1/(2*Real.pi) := by positivity
  have hwidth : (1/(2*Real.pi))*Real.pi = 1/2 := by field_simp
  have hs : (T.cusp z : ℂ).re ∈ Set.Ioo T.strip_left (T.strip_left+(1/(2*Real.pi))*Real.pi) := by
    simpa only [hwidth,Set.mem_Ioo] using hstrip
  have hαq : α*triangleCuspExponential T z ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball,dist_zero_right,norm_mul,hα,one_mul]
    exact lt_of_lt_of_le (hsmall z hzy) (min_le_right _ _)
  have hphasez : RiemannBoundary.halfStripExp T.strip_left (1/(2*Real.pi)) (T.cusp z : ℂ) =
      α*triangleCuspExponential T z := hphase _
  have hpos : 0 < (α*triangleCuspExponential T z).im := by
    rw [← hphasez]
    exact RiemannBoundary.halfStripExp_im_pos T.strip_left hc hs
  have hval := he ⟨hαq,hpos⟩
  change H (α*triangleCuspExponential T z) = triangleCuspRiemannMap T
    (RiemannBoundary.logHalfStrip T.strip_left (1/(2*Real.pi)) (α*triangleCuspExponential T z)) at hval
  have hlog : RiemannBoundary.logHalfStrip T.strip_left (1/(2*Real.pi))
      (α*triangleCuspExponential T z) = (T.cusp z : ℂ) := by
    rw [← hphasez,RiemannBoundary.logHalfStrip_halfStripExp T.strip_left hc hs]
  rw [hlog] at hval
  simp only [triangleCuspRiemannMap,UpperHalfPlane.ofComplex_apply,T.cusp.symm_apply_apply] at hval
  have hcoord : triangleCoordinate T z = triangleDiscNormalization T (triangleRiemannMap T z) := by
    rw [triangleCoordinate_eq,trianglePlaneLift_chamber T ⟨z,subset_closure hz⟩,
      triangleHalfPlaneHomeomorph_apply,triangleFiniteRiemannMap_eq T z hz]
  have hinv : (triangleCoordinate T z)⁻¹ = triangleCuspExponential T z * u (triangleCuspExponential T z) := by
    simpa only [A,hval,← hcoord] using hq
  have hn : triangleCuspExponential T z * u (triangleCuspExponential T z) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (hun _ hqδ)
  have hfn : triangleCoordinate T z ≠ 0 := by
    intro hzero
    rw [hzero,inv_zero] at hinv
    exact hn hinv.symm
  rw [← hinv,mul_inv_cancel₀ hfn]


/-- The reciprocal normalized coordinate has a primitive simple-pole expansion on the entire high cusp. -/
theorem triangleCoordinate_primitive_pole : ∃ ε Y : ℝ, 0 < ε ∧ T.height ≤ Y ∧
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (Metric.ball 0 ε) ∧ u 0 ≠ 0 ∧
      ∀ z, Y < (T.cusp z : ℂ).im → ‖triangleCuspExponential T z‖ < ε ∧
        (triangleCoordinate T z)⁻¹ = triangleCuspExponential T z * u (triangleCuspExponential T z) := by
  obtain ⟨ε,Y,hε,hY,u,hu,hun,hsmall,he⟩ := triangleCoordinate_chamber_cusp_unit T
  have hY0 : 0 < Y := lt_of_lt_of_le T.height_positive hY
  let q : ℂ → ℂ := fun w => Complex.exp (2*Real.pi*Complex.I*w)
  let f : ℂ → ℂ := fun w => triangleCoordinate T (T.cusp.symm (UpperHalfPlane.ofComplex w))
  let P : ℂ → ℂ := fun w => f w * (q w * u (q w))
  let U : Set ℂ := {w | Y < w.im}
  have hcoords (w : ℂ) (hw : w ∈ U) :
      (T.cusp (T.cusp.symm (UpperHalfPlane.ofComplex w)) : ℂ) = w := by
    rw [T.cusp.apply_symm_apply,UpperHalfPlane.ofComplex_apply_of_im_pos (lt_trans hY0 hw)]
  have hqsmall (w : ℂ) (hw : w ∈ U) : q w ∈ Metric.ball (0 : ℂ) ε := by
    have hz : Y < (T.cusp (T.cusp.symm (UpperHalfPlane.ofComplex w)) : ℂ).im := by rw [hcoords w hw]; exact hw
    have hn := hsmall (T.cusp.symm (UpperHalfPlane.ofComplex w)) hz
    simpa only [triangleCuspExponential,hcoords w hw,Metric.mem_ball,dist_zero_right,q] using hn
  have hhol : Hol upperAtlas.charts complexCharts (fun z : UpperHalfPlane => triangleCoordinate T (T.cusp.symm z)) :=
    (triangleCoordinate_holomorphic T).comp T.cusp_holomorphic.2
  have hdiff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp (hhol.mdifferentiable one_ne_zero)
  have hP : AnalyticOnNhd ℂ P U := by
    intro w hw
    have hfa : AnalyticAt ℂ f w := hdiff.analyticAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (lt_trans hY0 hw))
    have hqa : AnalyticAt ℂ q w := by dsimp only [q]; fun_prop
    exact hfa.mul (hqa.mul ((hu (q w) (hqsmall w hw)).comp hqa))
  let w₀ : ℂ := (T.strip_left+1/4 : ℝ) + (Y+1 : ℝ)*Complex.I
  have hw₀im : w₀.im = Y+1 := by simp [w₀]
  have hw₀re : w₀.re = T.strip_left+1/4 := by simp [w₀]
  have hw₀ : w₀ ∈ U := by change Y < w₀.im; rw [hw₀im]; linarith
  have hleft : T.strip_left < w₀.re := by rw [hw₀re]; linarith
  have hright : w₀.re < T.strip_left+1/2 := by rw [hw₀re]; linarith
  have hevent : P =ᶠ[𝓝 w₀] fun _ => (1 : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw₀,
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hleft,
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hright] with w hw hl hr
    let z := T.cusp.symm (UpperHalfPlane.ofComplex w)
    have hz : Y < (T.cusp z : ℂ).im := by rw [hcoords w hw]; exact hw
    have hch : z ∈ T.chamber := (T.strip z (lt_of_le_of_lt hY hz)).mpr (by
      rw [hcoords w hw]; exact ⟨hl,hr⟩)
    have hv := he z hch hz
    simpa only [P,f,q,z,triangleCuspExponential,hcoords w hw] using hv
  have hall : Set.EqOn P (fun _ => (1 : ℂ)) U := hP.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_halfSpace_im_gt Y).isPreconnected hw₀ hevent
  refine ⟨ε,Y,hε,hY,u,hu,hun 0 (Metric.mem_ball_self hε),?_⟩
  intro z hz
  refine ⟨hsmall z hz,?_⟩
  have hprod := hall hz
  have hprod' : triangleCoordinate T z * (triangleCuspExponential T z * u (triangleCuspExponential T z)) = 1 := by
    simpa only [P,f,q,UpperHalfPlane.ofComplex_apply,T.cusp.symm_apply_apply,triangleCuspExponential] using hprod
  have hf0 : triangleCoordinate T z ≠ 0 := by
    intro hzero
    rw [hzero,zero_mul] at hprod'
    exact zero_ne_one hprod'
  apply mul_left_cancel₀ hf0
  rw [mul_inv_cancel₀ hf0]
  exact hprod'.symm


/-- A holomorphic sphere homeomorphism fixing infinity induces an entire function on the finite chart. -/
theorem triangle_sphere_entire_coordinate (e : RiemannSphere ≃ₜ RiemannSphere)
    (he : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 e) (hInfinity : e OnePoint.infty = OnePoint.infty) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z : ℂ, (f z : RiemannSphere) = e (z : RiemannSphere) := by
  let f : ℂ → ℂ := fun z => (e (z : RiemannSphere)).elim 0 id
  have hfinite (z : ℂ) : e (z : RiemannSphere) ≠ OnePoint.infty := by
    intro h
    exact OnePoint.coe_ne_infty z (e.injective (h.trans hInfinity.symm))
  have hcoe (z : ℂ) : (f z : RiemannSphere) = e (z : RiemannSphere) := by
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp (hfinite z)
    dsimp only [f]
    rw [← hw]
    rfl
  refine ⟨f,?_,hcoe⟩
  let χ := (RiemannSphere.standardCharts.parametrization false).symm
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 RiemannSphere :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self false)
  have hcoehol : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 ((↑) : ℂ → RiemannSphere) :=
    (RiemannSphere.standardCharts.affineMap_holomorphic false).of_le (by norm_num)
  have hehol := he.comp hcoehol
  have hfun : (fun z : ℂ => χ (e (z : RiemannSphere))) = f := by
    funext z
    rw [← hcoe]
    exact RiemannSphere.standardCharts.parametrization_symm_apply false (f z)
  intro z
  have hmem : e (z : RiemannSphere) ∈ χ.source := by
    change e (z : RiemannSphere) ∈ (RiemannSphere.standardCharts.parametrization false).target
    rw [TwoAffineCharts.parametrization_target]
    exact ⟨f z,hcoe z⟩
  have hd := ((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt (χ.open_source.mem_nhds hmem)).comp z (hehol z)
  dsimp only [Function.comp_def] at hd
  rw [hfun] at hd
  exact (contMDiffAt_iff_contDiffAt.mp hd).differentiableAt one_ne_zero

/-- An entire function with an entire left inverse has nonzero derivative. -/
theorem triangle_entire_leftInverse_deriv_ne_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hgf : Function.LeftInverse g f) (z : ℂ) : deriv f z ≠ 0 := by
  have hd := (hg (f z)).hasDerivAt.comp z (hf z).hasDerivAt
  have he : g ∘ f = id := funext hgf
  rw [he] at hd
  have hp := hd.unique (hasDerivAt_id z)
  intro hz
  rw [hz,mul_zero] at hp
  exact zero_ne_one hp

/-- Entire reciprocal coordinates with a simple zero at infinity force a normalized finite coordinate to be the identity. -/
theorem triangle_entire_reciprocal_rigidity {f h : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hh : Differentiable ℂ h) (hh0 : h 0 = 0)
    (hhd : deriv h 0 ≠ 0) (hrel : ∀ z : ℂ, z ≠ 0 → h z⁻¹ = (f z)⁻¹) : f = id := by
  have hds : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr hf.differentiableOn)
  have hinv : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝 (0 : ℂ)) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  have hc : ContinuousAt (dslope h 0) 0 := continuousAt_dslope_same.mpr (hh 0)
  have hlim : Tendsto (fun z : ℂ => (dslope h 0 z⁻¹)⁻¹) (cocompact ℂ) (𝓝 ((deriv h 0)⁻¹)) := by
    simpa only [dslope_same,Function.comp_def] using (hc.tendsto.comp hinv).inv₀ (by simpa using hhd)
  have heq : dslope f 0 =ᶠ[cocompact ℂ] fun z : ℂ => (dslope h 0 z⁻¹)⁻¹ := by
    have hne : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
      rw [← Metric.cobounded_eq_cocompact]
      exact Bornology.eventually_ne_cobounded 0
    filter_upwards [hne] with z hz
    rw [dslope_of_ne f hz,dslope_of_ne h (inv_ne_zero hz),slope_def_field,slope_def_field,
      hf0,hh0,sub_zero,sub_zero,hrel z hz,inv_div]
    simp only [sub_zero,div_eq_mul_inv,inv_inv,mul_comm]
  have hconst := hds.eq_const_of_tendsto_cocompact (hlim.congr' heq.symm)
  have hunit : (deriv h 0)⁻¹ = 1 := by
    have hv := congrFun hconst 1
    simpa only [dslope_of_ne f one_ne_zero,slope_def_field,hf0,hf1,sub_zero,div_one,Function.const_apply] using hv.symm
  funext z
  have hv := sub_smul_dslope f 0 z
  rw [hconst,hunit,Function.const_apply,sub_zero,hf0,sub_zero,smul_eq_mul,mul_one] at hv
  exact hv.symm


/-- A biholomorphic self-map of the Riemann sphere fixing zero, one, and infinity is the identity. -/
theorem triangle_sphere_three_point_rigidity (e : RiemannSphere ≃ₜ RiemannSphere)
    (he : Bihol (inferInstance : ChartedSpace ℂ RiemannSphere) (inferInstance : ChartedSpace ℂ RiemannSphere) e)
    (h₀ : e (0 : ℂ) = (0 : ℂ)) (h₁ : e (1 : ℂ) = (1 : ℂ))
    (hInfinity : e OnePoint.infty = OnePoint.infty) : e = Homeomorph.refl RiemannSphere := by
  obtain ⟨f,hf,hfe⟩ := triangle_sphere_entire_coordinate e he.1 hInfinity
  have hf0 : f 0 = 0 := OnePoint.coe_injective ((hfe 0).trans h₀)
  have hf1 : f 1 = 1 := OnePoint.coe_injective ((hfe 1).trans h₁)
  have hfn (z : ℂ) (hz : z ≠ 0) : f z ≠ 0 := by
    intro h
    apply hz
    apply OnePoint.coe_injective
    apply e.injective
    rw [← hfe z,h,h₀]
  let R : RiemannSphere ≃ₜ RiemannSphere := RiemannSphere.reciprocalBiholomorph.toHomeomorph
  let H := R.trans (e.trans R)
  have hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 R :=
    RiemannSphere.reciprocal_holomorphic.of_le (by norm_num)
  have hH : Bihol (inferInstance : ChartedSpace ℂ RiemannSphere) (inferInstance : ChartedSpace ℂ RiemannSphere) H :=
    ⟨hr.comp (he.1.comp hr),hr.comp (he.2.comp hr)⟩
  have hHInfinity : H OnePoint.infty = OnePoint.infty := by
    change RiemannSphere.reciprocal (e ((0 : ℂ) : RiemannSphere)) = OnePoint.infty
    rw [h₀,RiemannSphere.reciprocal_coe,RiemannSphere.infinityParametrization_zero]
  have hH0 : H (0 : ℂ) = (0 : ℂ) := by
    change RiemannSphere.reciprocal (e (RiemannSphere.reciprocal ((0 : ℂ) : RiemannSphere))) = (0 : ℂ)
    rw [RiemannSphere.reciprocal_coe,RiemannSphere.infinityParametrization_zero,hInfinity]
    rfl
  have hHsInfinity : H.symm OnePoint.infty = OnePoint.infty := by
    apply H.injective
    rw [H.apply_symm_apply,hHInfinity]
  obtain ⟨h,hh,hhe⟩ := triangle_sphere_entire_coordinate H hH.1 hHInfinity
  obtain ⟨k,hk,hke⟩ := triangle_sphere_entire_coordinate H.symm hH.2 hHsInfinity
  have hh0 : h 0 = 0 := OnePoint.coe_injective ((hhe 0).trans hH0)
  have hleft : Function.LeftInverse k h := by
    intro z
    apply OnePoint.coe_injective
    rw [hke,hhe,H.symm_apply_apply]
  have hhd : deriv h 0 ≠ 0 := triangle_entire_leftInverse_deriv_ne_zero hh hk hleft 0
  have hrel (z : ℂ) (hz : z ≠ 0) : h z⁻¹ = (f z)⁻¹ := by
    apply OnePoint.coe_injective
    rw [hhe]
    change RiemannSphere.reciprocal (e (RiemannSphere.reciprocal ((z⁻¹ : ℂ) : RiemannSphere))) = _
    rw [RiemannSphere.reciprocal_coe,RiemannSphere.infinityParametrization_of_ne (inv_ne_zero hz),
      inv_inv,← hfe z,RiemannSphere.reciprocal_coe,RiemannSphere.infinityParametrization_of_ne (hfn z hz)]
  have hid : f = id := triangle_entire_reciprocal_rigidity hf hf0 hf1 hh hh0 hhd hrel
  apply Homeomorph.ext
  intro p
  induction p using OnePoint.rec with
  | infty => exact hInfinity
  | coe z => simpa only [hid,id_eq,Homeomorph.refl_apply] using (hfe z).symm

/-- The marked normalized sphere coordinate is the unique biholomorphic coordinate with those three values. -/
theorem triangleSphereCoordinate_unique (e : CompactifiedTriangleQuotient G ≃ₜ RiemannSphere)
    (he : Bihol (triangleCompactAtlas T).charts (inferInstance : ChartedSpace ℂ RiemannSphere) e)
    (h₁ : e (triangleOrbit G T.p₁) = (0:ℂ)) (h₂ : e (triangleOrbit G T.p₂) = (1:ℂ))
    (h_infty : e OnePoint.infty = OnePoint.infty) : e = triangleSphereCoordinate T := by
  letI := (triangleCompactAtlas T).charts
  let c := triangleSphereCoordinate T
  let b : RiemannSphere ≃ₜ RiemannSphere := c.symm.trans e
  have hc := triangleSphereCoordinate_biholomorphic T
  have hb : Bihol (inferInstance : ChartedSpace ℂ RiemannSphere) (inferInstance : ChartedSpace ℂ RiemannSphere) b :=
    ⟨he.1.comp hc.1.2,hc.1.1.comp he.2⟩
  have hb0 : b (0 : ℂ) = (0 : ℂ) := by
    change e (c.symm (0 : ℂ)) = (0 : ℂ)
    conv_lhs => rw [← hc.2.1]
    change e (c.symm (c (triangleOrbit G T.p₁))) = _
    rw [c.symm_apply_apply,h₁]
  have hb1 : b (1 : ℂ) = (1 : ℂ) := by
    change e (c.symm (1 : ℂ)) = (1 : ℂ)
    conv_lhs => rw [← hc.2.2.1]
    change e (c.symm (c (triangleOrbit G T.p₂))) = _
    rw [c.symm_apply_apply,h₂]
  have hbInfinity : b OnePoint.infty = OnePoint.infty := by
    change e (c.symm OnePoint.infty) = OnePoint.infty
    conv_lhs => rw [← hc.2.2.2]
    change e (c.symm (c OnePoint.infty)) = _
    rw [c.symm_apply_apply,h_infty]
  have hid := triangle_sphere_three_point_rigidity b hb hb0 hb1 hbInfinity
  apply Homeomorph.ext
  intro x
  have hx := congrArg (fun d : RiemannSphere ≃ₜ RiemannSphere => d (c x)) hid
  simpa only [b,Homeomorph.trans_apply,c.symm_apply_apply,Homeomorph.refl_apply,id_eq] using hx

end
end ComplexGeometry
end
