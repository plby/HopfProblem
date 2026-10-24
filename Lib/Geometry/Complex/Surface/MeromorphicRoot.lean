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


/-- Meromorphic functions in normal form with equal positive powers differ locally by a root of unity. -/
theorem curveRoot_equal_powers {r : ℕ} (hr : 0 < r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) {A B : ℂ → ℂ} {z : ℂ}
    (hA : MeromorphicNFAt A z) (hB : MeromorphicNFAt B z)
    (he : ∀ᶠ w in 𝓝 z, A w ^ r = B w ^ r) :
    ∃ j : Fin r, A =ᶠ[𝓝 z] fun w => ζ^j.val * B w := by
  have hf : ∃ᶠ w in 𝓝[≠] z, ∃ j : Fin r, A w = ζ^j.val * B w := by
    apply Filter.Eventually.frequently
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with w hw
    exact liftGerm_equal_powers hr hζ hw
  obtain ⟨j,hj⟩ := Filter.frequently_exists.mp hf
  have hz : ζ ^ j.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero hr.ne')
  have hBj : MeromorphicNFAt (fun w => ζ^j.val * B w) z :=
    (meromorphicNFAt_mul_iff_right analyticAt_const hz).mpr hB
  exact ⟨j,(hA.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hBj).mp
    ((MeromorphicAt.frequently_eq_iff_eventuallyEq hA.meromorphicAt hBj.meromorphicAt).mp hj)⟩

/-- Equality of curve functions near a point is equivalent to equality in its preferred coordinate. -/
theorem curveRoot_eventuallyEq_iff (f g : X → ℂ) (x : X) :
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

/-- Equality germs of two meromorphic curve functions form an open and closed set. -/
theorem curveRoot_equalGerm_clopen (f g : X → ℂ)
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
    apply (curveRoot_eventuallyEq_iff a f g x).mp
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

/-- Two meromorphic curve functions agreeing near one point agree everywhere. -/
theorem curveRoot_eq_of_germ (f g : X → ℂ) (hf : CurveMeromorphic a f)
    (hg : CurveMeromorphic a g) (x : X) (he : f =ᶠ[𝓝 x] g) : f = g := by
  have hU := (curveRoot_equalGerm_clopen a f g hf hg).eq_univ ⟨x,he⟩
  funext y
  have hy : y ∈ {x | f =ᶠ[𝓝 x] g} := by rw [hU]; trivial
  exact hy.self_of_nhds

/-- Meromorphic roots agreeing at a point with nonzero value agree everywhere. -/
theorem curveMeromorphic_root_based_unique (r : ℕ) (hr : 0 < r)
    (f g h : X → ℂ) (hg : CurveMeromorphic a g) (hh : CurveMeromorphic a h)
    (hgpow : ∀ x, g x ^ r = f x) (hhpow : ∀ x, h x ^ r = f x)
    (x₀ : X) (hf₀ : f x₀ ≠ 0) (hbase : g x₀ = h x₀) : g = h := by
  letI := a.charts
  let ζ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr.ne'
  obtain ⟨j,hj⟩ := curveRoot_equal_powers hr hζ (hg x₀) (hh x₀)
    (Filter.Eventually.of_forall fun z => (hgpow _).trans (hhpow _).symm)
  have he : g =ᶠ[𝓝 x₀] fun x => ζ^j.val * h x :=
    (curveRoot_eventuallyEq_iff a g (fun x => ζ^j.val * h x) x₀).mp hj
  have hh0 : h x₀ ≠ 0 := fun hz => hf₀ (by rw [← hhpow x₀,hz,zero_pow hr.ne'])
  have hz : ζ^j.val = 1 := (mul_right_cancel₀ hh0
    (he.self_of_nhds.symm.trans (hbase.trans (one_mul _).symm)))
  apply curveRoot_eq_of_germ a g h hg hh x₀
  simpa only [hz,one_mul] using he


/-- Composition with a holomorphic curve coordinate preserves normal-form meromorphy. -/
theorem curveRoot_comp_hol (F : ℂ → ℂ) (v : X → ℂ) (U : Set X) (hU : IsOpen U)
    (hv : HolOn a.charts complexCharts v U) (x : X) (hx : x ∈ U)
    (hF : MeromorphicNFAt F (v x)) :
    letI := a.charts
    MeromorphicNFAt (curveLocalFunction a (F ∘ v) x) (chartAt ℂ x x) := by
  letI := a.charts
  letI := a.manifold
  let e := chartAt ℂ x
  have hxs := mem_chart_source ℂ x
  have hi := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  have hsi := contMDiffAt_symm_of_mem_maximalAtlas hi (mem_chart_target ℂ x)
  have hva : AnalyticAt ℂ (v ∘ e.symm) (e x) := by
    apply liftGerm_contDiffAt_analytic
    apply contMDiffAt_iff_contDiffAt.mp
    apply ContMDiffAt.comp (e x) _ hsi
    change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 v (e.symm (e x))
    rw [e.left_inv hxs]
    exact hv.contMDiffAt (hU.mem_nhds hx)
  have hF' : MeromorphicNFAt F ((v ∘ e.symm) (e x)) := by
    simpa only [Function.comp_apply,e.left_inv hxs] using hF
  exact hF'.comp_analyticAt hva

/-- A divisible signed order gives a normal-form meromorphic root on a neighbourhood. -/
theorem curveRoot_local (r : ℕ) (hr : 0 < r) (f : X → ℂ)
    (hf : CurveMeromorphic a f) (x : X) (n : ℤ)
    (hn : curveMeromorphicOrder a f x = (r : ℤ) * n) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ g : X → ℂ,
      (∀ y ∈ U, letI := a.charts
        MeromorphicNFAt (curveLocalFunction a g y) (chartAt ℂ y y)) ∧
      ∀ y ∈ U, g y ^ r = f y := by
  letI := a.charts
  obtain ⟨c⟩ := centeredCurveChart_exists a x
  let F := f ∘ c.chart.symm
  have hF : MeromorphicNFAt F 0 := (curveMeromorphicNFAt_centered_iff a f x c).mpr (hf x)
  have horder : meromorphicOrderAt F 0 = ((r : ℤ) * n : ℤ) :=
    (curveMeromorphicOrder_chart a f hf x c).symm.trans hn
  obtain ⟨u,hu,hu0,he⟩ := (meromorphicOrderAt_eq_int_iff hF.meromorphicAt).mp horder
  have hE : MeromorphicNFAt (fun w : ℂ => w ^ ((r : ℤ) * n) * u w) 0 :=
    (meromorphicNFAt_mul_iff_left hu hu0).mpr analyticAt_id.meromorphicNFAt.zpow
  have he' : F =ᶠ[𝓝 (0 : ℂ)] fun w => w ^ ((r : ℤ) * n) * u w := by
    apply (hF.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hE).mp
    filter_upwards [he] with w hw
    simpa only [Pi.smul_apply',Pi.pow_apply,sub_zero,smul_eq_mul] using hw
  obtain ⟨δ,hδ,L,hL,hLu⟩ := liftGerm_analytic_unit_log hu hu0
  obtain ⟨η,hη,hηsub⟩ := Metric.mem_nhds_iff.mp he'
  let ε := min c.radius (min δ η)
  have hε : 0 < ε := lt_min c.positive (lt_min hδ hη)
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  let R : ℂ → ℂ := fun w => w^n * Complex.exp (L w / r)
  have hR (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) : MeromorphicNFAt R w := by
    exact (meromorphicNFAt_mul_iff_left
      (((hL w (Metric.ball_subset_ball hεδ hw)).div_const (c := (r : ℂ))).cexp)
      (Complex.exp_ne_zero _)).mpr analyticAt_id.meromorphicNFAt.zpow
  have hRp (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) : R w ^ r = F w := by
    have hroot := (liftGerm_log_root hL hLu r hr).2 w (Metric.ball_subset_ball hεδ hw)
    rw [hηsub (Metric.ball_subset_ball hεη hw)]
    dsimp only [R]
    rw [mul_pow,hroot,← zpow_natCast,← zpow_mul,mul_comm n (r : ℤ)]
  let U : Set X := c.chart.source ∩ c.chart ⁻¹' Metric.ball (0 : ℂ) ε
  have hU : IsOpen U := c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source Metric.isOpen_ball
  refine ⟨U,hU,⟨c.mem_source,?_⟩,R ∘ c.chart,?_,?_⟩
  · change c.chart x ∈ Metric.ball 0 ε
    rw [c.center]
    exact Metric.mem_ball_self hε
  · intro y hy
    exact curveRoot_comp_hol a R c.chart U hU
      (c.holomorphic.mono Set.inter_subset_left) y hy (hR _ hy.2)
  · intro y hy
    simpa only [Function.comp_apply,F,c.chart.left_inv hy.1] using hRp (c.chart y) hy.2


/-- Normal-form meromorphy of a curve function on a subset. -/
def curveRootNFOn (a : Atlas ℂ X) (g : X → ℂ) (U : Set X) : Prop :=
  letI := a.charts
  ∀ x ∈ U, MeromorphicNFAt (curveLocalFunction a g x) (chartAt ℂ x x)

variable (r : ℕ) (f : X → ℂ)

/-- A germ of a local normal-form meromorphic root. -/
def CurveRootGerm (x : X) :=
  {g : Filter.Germ (𝓝 x) ℂ // ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ φ : X → ℂ, g = Filter.Germ.ofFun φ ∧ curveRootNFOn a φ U ∧
      EqOn (fun x => φ x ^ r) f U}
def CurveRootSpace := (x : X) × CurveRootGerm a r f x
def curveRootProjection (z : CurveRootSpace a r f) : X := z.1
def curveRootEvaluation : CurveRootSpace a r f → ℂ :=
  fun z => z.2.val.value
instance curveRootTopology : TopologicalSpace (CurveRootSpace a r f) :=
  TopologicalSpace.generateFrom {U | ∃ V : Set X, IsOpen V ∧ ∃ φ : X → ℂ,
    curveRootNFOn a φ V ∧ EqOn (fun x => φ x ^ r) f V ∧
    U = {z | z.1 ∈ V ∧ z.2.val = Filter.Germ.ofFun φ}}
theorem curveRootEvaluation_germ (x : X) (g : CurveRootGerm a r f x)
    (φ : X → ℂ) (hg : g.val = Filter.Germ.ofFun φ) :
    curveRootEvaluation a r f ⟨x,g⟩ = φ x := by
  change g.val.value = φ x
  rw [hg]
  rfl

/-- Evaluation of a meromorphic root germ lies over its base value. -/
theorem curveRootEvaluation_over (z : CurveRootSpace a r f) :
    curveRootEvaluation a r f z ^ r = f (curveRootProjection a r f z) := by
  obtain ⟨V,hV,hx,φ,hg,_,hpf⟩ := z.2.property
  change z.2.val.value ^ r = f z.1
  rw [hg]
  exact hpf hx

/-- The open set of germs represented by a fixed local meromorphic root. -/
def curveRootBasic (V : Set X) (φ : X → ℂ) : Set (CurveRootSpace a r f) :=
  {z | z.1 ∈ V ∧ z.2.val = Filter.Germ.ofFun φ}

/-- A meromorphic root defines an open set of represented germs. -/
theorem curveRootBasic_isOpen (V : Set X) (hV : IsOpen V) (φ : X → ℂ)
    (hφ : curveRootNFOn a φ V) (hpf : EqOn (fun x => φ x ^ r) f V) :
    IsOpen (curveRootBasic a r f V φ) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨V,hV,φ,hφ,hpf,rfl⟩

/-- The projection of a space of local root germs is continuous. -/
theorem curveRootProjection_continuous : Continuous (curveRootProjection a r f) := by
  letI := a.charts
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  have ho := curveRootBasic_isOpen a r f (V ∩ U) (hV.inter hU) φ
    (fun y hy => hφ y hy.1) (hpf.mono Set.inter_subset_left)
  have hm : z ∈ curveRootBasic a r f (V ∩ U) φ := ⟨⟨hx,hz⟩,hg⟩
  exact mem_of_superset (ho.mem_nhds hm) fun w hw => hw.1.2

/-- The germ of a local meromorphic root defines a section over its open domain. -/
def curveRootSection (V : Set X) (hV : IsOpen V) (φ : X → ℂ)
    (hφ : curveRootNFOn a φ V) (hpf : EqOn (fun x => φ x ^ r) f V) (x : V) :
    CurveRootSpace a r f :=
  ⟨x.val,⟨Filter.Germ.ofFun φ,V,hV,x.property,φ,rfl,hφ,hpf⟩⟩

/-- A section of represented germs projects to its parameter. -/
theorem curveRootSection_projection (V : Set X) (hV : IsOpen V) (φ : X → ℂ)
    (hφ : curveRootNFOn a φ V) (hpf : EqOn (fun x => φ x ^ r) f V) (x : V) :
    curveRootProjection a r f (curveRootSection a r f V hV φ hφ hpf x) = x.val := rfl

/-- A section of represented germs evaluates to its representing lift. -/
theorem curveRootSection_evaluation (V : Set X) (hV : IsOpen V) (φ : X → ℂ)
    (hφ : curveRootNFOn a φ V) (hpf : EqOn (fun x => φ x ^ r) f V) (x : V) :
    curveRootEvaluation a r f (curveRootSection a r f V hV φ hφ hpf x) = φ x.val := rfl

/-- Sections of represented germs are continuous for the germ topology. -/
theorem curveRootSection_continuous (V : Set X) (hV : IsOpen V) (φ : X → ℂ)
    (hφ : curveRootNFOn a φ V) (hpf : EqOn (fun x => φ x ^ r) f V) :
    Continuous (curveRootSection a r f V hV φ hφ hpf) := by
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨W,hW,ψ,hψ,hpψ,rfl⟩
  exact (hW.inter (liftGerm_equal_isOpen φ ψ)).preimage continuous_subtype_val

/-- The projection identifies a basic germ set with its open base domain. -/
def curveRootBasicHomeomorph (V : Set X) (hV : IsOpen V) (φ : X → ℂ)
    (hφ : curveRootNFOn a φ V) (hpf : EqOn (fun x => φ x ^ r) f V) :
    curveRootBasic a r f V φ ≃ₜ V where
  toFun z := ⟨z.val.1,z.property.1⟩
  invFun x := ⟨curveRootSection a r f V hV φ hφ hpf x,x.property,rfl⟩
  left_inv z := by
    rcases z with ⟨⟨x,g⟩,hx,hg⟩
    apply Subtype.ext
    dsimp only [curveRootSection]
    congr 1
    exact Subtype.ext hg.symm
  right_inv _ := rfl
  continuous_toFun := ((curveRootProjection_continuous a r f).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (curveRootSection_continuous a r f V hV φ hφ hpf).subtype_mk _


/-- Every represented germ is the value of its representing local section. -/
theorem curveRootSection_eq (V : Set X) (hV : IsOpen V) (φ : X → ℂ)
    (hφ : curveRootNFOn a φ V) (hpf : EqOn (fun x => φ x ^ r) f V)
    (z : CurveRootSpace a r f) (hz : z ∈ curveRootBasic a r f V φ) :
    curveRootSection a r f V hV φ hφ hpf ⟨z.1,hz.1⟩ = z := by
  rcases z with ⟨x,g⟩
  dsimp only [curveRootSection]
  congr 1
  exact Subtype.ext hz.2.symm

/-- Projection is injective on each basic represented-germ set. -/
theorem curveRootProjection_injOn_basic (V : Set X) (φ : X → ℂ) :
    Set.InjOn (curveRootProjection a r f) (curveRootBasic a r f V φ) := by
  rintro ⟨x,g⟩ hx ⟨y,h⟩ hy he
  change x = y at he
  subst y
  congr 1
  exact Subtype.ext (hx.2.trans hy.2.symm)

/-- Projection sends open germ sets to open subsets of the base. -/
theorem curveRootProjection_isOpenMap : IsOpenMap (curveRootProjection a r f) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨z,hz,rfl⟩
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  let s := curveRootSection a r f V hV φ hφ hpf
  let W : Set X := Subtype.val '' (s ⁻¹' U)
  have hW : IsOpen W := hV.isOpenEmbedding_subtypeVal.isOpenMap _
    ((curveRootSection_continuous a r f V hV φ hφ hpf).isOpen_preimage U hU)
  have hs : s ⟨z.1,hx⟩ = z := curveRootSection_eq a r f V hV φ hφ hpf z ⟨hx,hg⟩
  have hm : curveRootProjection a r f z ∈ W :=
    ⟨⟨z.1,hx⟩,by change s ⟨z.1,hx⟩ ∈ U; rw [hs]; exact hz,rfl⟩
  apply mem_of_superset (hW.mem_nhds hm)
  rintro w ⟨v,hv,rfl⟩
  exact ⟨s v,hv,rfl⟩

/-- The projection of the root-germ space is a local homeomorphism. -/
theorem curveRootProjection_isLocalHomeomorph :
    IsLocalHomeomorph (curveRootProjection a r f) := by
  intro z
  letI : Nonempty (CurveRootSpace a r f) := ⟨z⟩
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  let S := curveRootBasic a r f V φ
  have hS := curveRootBasic_isOpen a r f V hV φ hφ hpf
  have hinj := curveRootProjection_injOn_basic a r f V φ
  let e := OpenPartialHomeomorph.ofContinuousOpen
    (hinj.toPartialEquiv (curveRootProjection a r f) S)
    (curveRootProjection_continuous a r f).continuousOn
    (curveRootProjection_isOpenMap a r f) hS
  exact ⟨e,⟨hx,hg⟩,rfl⟩


/-- A full set of distinct local root branches evenly covers its base neighbourhood. -/
theorem curveRoot_evenlyCovered_of_branches (x : X) (V : Set X) (hV : IsOpen V)
    (hx : x ∈ V) {I : Type*} [Nonempty I] (φ : I → X → ℂ)
    (hφ : ∀ i, curveRootNFOn a (φ i) V)
    (hpf : ∀ i, EqOn (fun x => φ i x ^ r) f V)
    (hex : ∀ y ∈ V, ∀ g : CurveRootGerm a r f y, ∃ i, g.val = Filter.Germ.ofFun (φ i))
    (huniq : ∀ y ∈ V, ∀ i j, (Filter.Germ.ofFun (φ i) : Filter.Germ (𝓝 y) ℂ) =
      Filter.Germ.ofFun (φ j) → i = j) :
    IsEvenlyCovered (curveRootProjection a r f) x
      ((curveRootProjection a r f) ⁻¹' {x}) := by
  classical
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  let i₀ : I := Classical.choice inferInstance
  let z₀ := curveRootSection a r f V hV (φ i₀) (hφ i₀) (hpf i₀) ⟨x,hx⟩
  letI : Nonempty (CurveRootSpace a r f) := ⟨z₀⟩
  let π := curveRootProjection a r f
  let S : I → Set (CurveRootSpace a r f) :=
    fun i => curveRootBasic a r f V (φ i)
  have hopen (i : I) : IsOpen (S i) := curveRootBasic_isOpen a r f V hV (φ i) (hφ i) (hpf i)
  have hsurj (i : I) : Set.SurjOn π (S i) V := by
    intro y hy
    exact ⟨curveRootSection a r f V hV (φ i) (hφ i) (hpf i) ⟨y,hy⟩,⟨hy,rfl⟩,rfl⟩
  have hopeniff (i : I) {W : Set X} (hWV : W ⊆ V) :
      IsOpen W ↔ IsOpen (π ⁻¹' W ∩ S i) := by
    constructor
    · intro hW
      exact (hW.preimage (curveRootProjection_continuous a r f)).inter (hopen i)
    · intro hW
      have he : π '' (π ⁻¹' W ∩ S i) = W := by
        apply Set.Subset.antisymm
        · rintro _ ⟨z,hz,rfl⟩
          exact hz.1
        · intro y hy
          obtain ⟨z,hz,he⟩ := hsurj i (hWV hy)
          exact ⟨z,⟨by change π z ∈ W; rwa [he],hz⟩,he⟩
      rw [← he]
      exact curveRootProjection_isOpenMap a r f _ hW
  have hdisj : Pairwise (Disjoint on S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    apply hij
    exact huniq z.1 hzi.1 i j (hzi.2.symm.trans hzj.2)
  have hcov : π ⁻¹' V ⊆ ⋃ i, S i := by
    intro z hz
    obtain ⟨i,hi⟩ := hex z.1 hz z.2
    exact Set.mem_iUnion.mpr ⟨i,hz,hi⟩
  let e := hV.trivializationDiscrete S V hopeniff
    (fun i => curveRootProjection_injOn_basic a r f V (φ i)) hsurj hdisj hcov
  exact (IsEvenlyCovered.of_trivialization (t := e) hx).to_isEvenlyCovered_preimage


/-- Local normal-form roots give a covering by their separated germs. -/
theorem curveRoot_covering (hr : 0 < r) (hf : CurveMeromorphic a f)
    (hnonzero : ∃ x, f x ≠ 0)
    (hdiv : ∀ x, ∃ n : ℤ, curveMeromorphicOrder a f x = (r : ℤ) * n) :
    IsCoveringMap (curveRootProjection a r f) ∧
      Function.Surjective (curveRootProjection a r f) := by
  letI := a.charts
  let ζ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr.ne'
  have hz : ζ ≠ 0 := hζ.ne_zero hr.ne'
  have hevery (x : X) : IsEvenlyCovered (curveRootProjection a r f) x
      ((curveRootProjection a r f) ⁻¹' {x}) ∧ Nonempty (CurveRootGerm a r f x) := by
    obtain ⟨n,hn⟩ := hdiv x
    obtain ⟨V,hV,hx,g,hg,hgp⟩ := curveRoot_local a r hr f hf x n hn
    letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
    let φ : Fin r → X → ℂ := fun j y => ζ^j.val * g y
    have hφ (j : Fin r) : curveRootNFOn a (φ j) V := by
      intro y hy
      exact (meromorphicNFAt_mul_iff_right analyticAt_const (pow_ne_zero _ hz)).mpr (hg y hy)
    have hφp (j : Fin r) : EqOn (fun y => φ j y ^ r) f V := by
      intro y hy
      dsimp only [φ]
      rw [mul_pow,← pow_mul,mul_comm j.val r,pow_mul,hζ.pow_eq_one,one_pow,one_mul,hgp y hy]
    refine ⟨?_,⟨⟨Filter.Germ.ofFun (φ ⟨0,hr⟩),V,hV,hx,φ ⟨0,hr⟩,rfl,hφ _,hφp _⟩⟩⟩
    apply curveRoot_evenlyCovered_of_branches a r f x V hV hx φ hφ hφp
    · intro y hy q
      obtain ⟨W,hW,hyW,k,hq,hk,hkp⟩ := q.property
      have hp : (fun z => k z ^ r) =ᶠ[𝓝 y] fun z => g z ^ r := by
        filter_upwards [hW.mem_nhds hyW,hV.mem_nhds hy] with z hzW hzV
        exact (hkp hzW).trans (hgp z hzV).symm
      have hc := (curveRoot_eventuallyEq_iff a (fun z => k z ^ r) (fun z => g z ^ r) y).mpr hp
      obtain ⟨j,hj⟩ := curveRoot_equal_powers hr hζ (hk y hyW) (hg y hy) hc
      refine ⟨j,hq.trans (Filter.Germ.coe_eq.mpr ?_)⟩
      exact (curveRoot_eventuallyEq_iff a k (φ j) y).mp hj
    · intro y hy i j he
      have hgn : ¬ curveLocalFunction a g y =ᶠ[𝓝 (chartAt ℂ y y)] fun _ => 0 := by
        intro hzero
        have hgzero : g =ᶠ[𝓝 y] fun _ => 0 := (curveRoot_eventuallyEq_iff a g (fun _ => 0) y).mp hzero
        apply curveMeromorphic_finite_order a f hf hnonzero y
        apply (curveMeromorphicOrder_top_iff a f hf y).mpr
        filter_upwards [hgzero,hV.mem_nhds hy] with z hz0 hzV
        rw [← hgp z hzV,hz0,zero_pow hr.ne']
      apply liftGerm_root_germ_injective hζ hgn i j
      exact (curveRoot_eventuallyEq_iff a (φ i) (φ j) y).mpr (Filter.Germ.coe_eq.mp he)
  refine ⟨fun x => (hevery x).1,?_⟩
  intro x
  obtain ⟨g⟩ := (hevery x).2
  exact ⟨⟨x,g⟩,rfl⟩

/-- A continuous section of the root-germ covering evaluates to a meromorphic function. -/
theorem curveRoot_section_meromorphic (s : X → CurveRootSpace a r f)
    (hs : Continuous s) (hπ : ∀ x, curveRootProjection a r f (s x) = x) :
    CurveMeromorphic a (curveRootEvaluation a r f ∘ s) := by
  letI := a.charts
  intro x
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := (s x).2.property
  have hxV : x ∈ V := hπ x ▸ hx
  have he : (curveRootEvaluation a r f ∘ s) =ᶠ[𝓝 x] φ := by
    have hB := (curveRootBasic_isOpen a r f V hV φ hφ hpf).mem_nhds
      (show s x ∈ curveRootBasic a r f V φ from ⟨hx,hg⟩)
    filter_upwards [hs.continuousAt hB] with w hw
    exact (curveRootEvaluation_germ a r f (s w).1 (s w).2 φ hw.2).trans (congrArg φ (hπ w))
  exact (meromorphicNFAt_congr ((curveRoot_eventuallyEq_iff a _ _ x).mpr he)).mpr (hφ x hxV)

/-- A nonzero meromorphic function on a simply connected curve has a meromorphic root when its orders are divisible by the root degree. -/
theorem curveMeromorphic_root [SimplyConnectedSpace X] (r : ℕ) (hr : 0 < r)
    (f : X → ℂ) (hf : CurveMeromorphic a f) (hnonzero : ∃ x, f x ≠ 0)
    (hdiv : ∀ x, ∃ n : ℤ, curveMeromorphicOrder a f x = (r : ℤ) * n) :
    ∃ g : X → ℂ, CurveMeromorphic a g ∧ (∀ x, g x ^ r = f x) ∧
      (∀ x, (r : WithTop ℤ) * curveMeromorphicOrder a g x = curveMeromorphicOrder a f x) ∧
      (∀ h : X → ℂ, CurveMeromorphic a h → (∀ x, h x ^ r = f x) →
        ∃ ζ : ℂ, ζ ^ r = 1 ∧ ∀ x, h x = ζ * g x) := by
  letI := a.charts
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  obtain ⟨hcov,hsurj⟩ := curveRoot_covering a r f hr hf hnonzero hdiv
  obtain ⟨x₀,hf₀⟩ := hnonzero
  obtain ⟨q₀,hq₀⟩ := hsurj x₀
  obtain ⟨s,hs,_⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ q₀ hq₀
  have hπ (x : X) : curveRootProjection a r f (s x) = x := congrFun hs.2 x
  let g : X → ℂ := curveRootEvaluation a r f ∘ s
  have hg : CurveMeromorphic a g := curveRoot_section_meromorphic a r f s s.continuous hπ
  have hgp (x : X) : g x ^ r = f x := (curveRootEvaluation_over a r f (s x)).trans (congrArg f (hπ x))
  refine ⟨g,hg,hgp,?_,?_⟩
  · intro x
    change (r : WithTop ℤ) * meromorphicOrderAt (curveLocalFunction a g x) (chartAt ℂ x x) = _
    rw [← meromorphicOrderAt_pow (hg x).meromorphicAt]
    exact congrArg (fun F : ℂ → ℂ => meromorphicOrderAt F (chartAt ℂ x x))
      (funext fun z => hgp ((chartAt ℂ x).symm z))
  · intro h hh hhp
    let ζ := Complex.exp (2 * Real.pi * Complex.I / r)
    have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr.ne'
    obtain ⟨j,hj⟩ := liftGerm_equal_powers hr hζ ((hhp x₀).trans (hgp x₀).symm)
    have hz : ζ^j.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero hr.ne')
    have hzr : (ζ^j.val)^r = 1 := by rw [← pow_mul,mul_comm j.val r,pow_mul,hζ.pow_eq_one,one_pow]
    have hmul : CurveMeromorphic a (fun x => ζ^j.val * g x) := fun x =>
      (meromorphicNFAt_mul_iff_right analyticAt_const hz).mpr (hg x)
    have hmulp (x : X) : (ζ^j.val * g x)^r = f x := by rw [mul_pow,hzr,one_mul,hgp x]
    have he := curveMeromorphic_root_based_unique a r hr f h (fun x => ζ^j.val * g x)
      hh hmul hhp hmulp x₀ hf₀ hj
    exact ⟨ζ^j.val,hzr,fun x => congrFun he x⟩

end
end ComplexGeometry
end
