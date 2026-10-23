/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uX uY uZ uI
section
variable {X : Type uX} [TopologicalSpace X] {Y : Type uY} [TopologicalSpace Y]
variable {Z : Type uZ} [TopologicalSpace Z]
variable (a : Atlas ℂ X) (b : Atlas ℂ Y) (c : Atlas ℂ Z)
structure BranchDisc (p : Y → Z) (z : Z) where
  target : CenteredCurveChart c z
  Index : Type uI
  sheet : Index → OpenPartialHomeomorph Y ℂ
  exponent : Index → ℕ
  positive : ∀ i, 0 < exponent i
  radius : Index → ℝ
  radius_positive : ∀ i, 0 < radius i
  radius_power : ∀ i, radius i ^ exponent i = target.radius
  sheet_target : ∀ i, (sheet i).target = Metric.ball 0 (radius i)
  disjoint : Pairwise (fun i j => Disjoint (sheet i).source (sheet j).source)
  covered : p ⁻¹' target.chart.source = ⋃ i, (sheet i).source
  mapsTo : ∀ i, MapsTo p (sheet i).source target.chart.source
  holomorphic : ∀ i, HolOn b.charts complexCharts (sheet i) (sheet i).source
  inverse_holomorphic : ∀ i, HolOn complexCharts b.charts (sheet i).symm (sheet i).target
  power : ∀ i y, y ∈ (sheet i).source → target.chart (p y) = (sheet i y) ^ exponent i
structure CurveBranchedCover where
  map : Y → Z
  holomorphic : Hol b.charts c.charts map
  surjective : Function.Surjective map
  branchValues : Set Z
  closed : IsClosed branchValues
  discrete : DiscreteTopology branchValues
  covering : IsCoveringMap (fun y : {y : Y // map y ∉ branchValues} =>
    (⟨map y,y.property⟩ : {z : Z // z ∉ branchValues}))
  branchDisc : ∀ z ∈ branchValues, BranchDisc.{uY,uZ,uI} b c map z
variable (p : CurveBranchedCover.{uY,uZ,uI} b c) (f : X → Z)
def LiftGerm (x : X) :=
  {g : Filter.Germ (𝓝 x) Y // ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ φ : X → Y, g = Filter.Germ.ofFun φ ∧ HolOn a.charts b.charts φ U ∧
      EqOn (p.map ∘ φ) f U}
def CompletedPullback := (x : X) × LiftGerm a b c p f x
def completedPullbackProjection (z : CompletedPullback a b c p f) : X := z.1
def completedPullbackEvaluation : CompletedPullback a b c p f → Y :=
  fun z => z.2.val.value
instance completedPullbackTopology : TopologicalSpace (CompletedPullback a b c p f) :=
  TopologicalSpace.generateFrom {U | ∃ V : Set X, IsOpen V ∧ ∃ φ : X → Y,
    HolOn a.charts b.charts φ V ∧ EqOn (p.map ∘ φ) f V ∧
    U = {z | z.1 ∈ V ∧ z.2.val = Filter.Germ.ofFun φ}}
theorem completedPullbackEvaluation_germ (x : X) (g : LiftGerm a b c p f x)
    (φ : X → Y) (hg : g.val = Filter.Germ.ofFun φ) :
    completedPullbackEvaluation a b c p f ⟨x,g⟩ = φ x := by
  change g.val.value = φ x
  rw [hg]
  rfl

/-- Evaluation of a holomorphic lift germ lies over its base value. -/
theorem completedPullbackEvaluation_over (z : CompletedPullback a b c p f) :
    p.map (completedPullbackEvaluation a b c p f z) = f (completedPullbackProjection a b c p f z) := by
  obtain ⟨V,hV,hx,φ,hg,_,hpf⟩ := z.2.property
  change p.map z.2.val.value = f z.1
  rw [hg]
  exact hpf hx

/-- The open set of germs represented by a fixed local holomorphic lift. -/
def completedPullbackBasic (V : Set X) (φ : X → Y) : Set (CompletedPullback a b c p f) :=
  {z | z.1 ∈ V ∧ z.2.val = Filter.Germ.ofFun φ}

/-- A holomorphic lift defines an open set of represented germs. -/
theorem completedPullbackBasic_isOpen (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) :
    IsOpen (completedPullbackBasic a b c p f V φ) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨V,hV,φ,hφ,hpf,rfl⟩

/-- The projection of a space of local lift germs is continuous. -/
theorem completedPullbackProjection_continuous : Continuous (completedPullbackProjection a b c p f) := by
  letI := a.charts
  letI := b.charts
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  have ho := completedPullbackBasic_isOpen a b c p f (V ∩ U) (hV.inter hU) φ
    (hφ.mono Set.inter_subset_left) (hpf.mono Set.inter_subset_left)
  have hm : z ∈ completedPullbackBasic a b c p f (V ∩ U) φ := ⟨⟨hx,hz⟩,hg⟩
  exact mem_of_superset (ho.mem_nhds hm) fun w hw => hw.1.2

/-- The germ of a local holomorphic lift defines a section over its open domain. -/
def completedPullbackSection (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) (x : V) :
    CompletedPullback a b c p f :=
  ⟨x.val,⟨Filter.Germ.ofFun φ,V,hV,x.property,φ,rfl,hφ,hpf⟩⟩

/-- A section of represented germs projects to its parameter. -/
theorem completedPullbackSection_projection (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) (x : V) :
    completedPullbackProjection a b c p f (completedPullbackSection a b c p f V hV φ hφ hpf x) = x.val := rfl

/-- A section of represented germs evaluates to its representing lift. -/
theorem completedPullbackSection_evaluation (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) (x : V) :
    completedPullbackEvaluation a b c p f (completedPullbackSection a b c p f V hV φ hφ hpf x) = φ x.val := rfl

/-- The points where two functions have equal germs form an open set. -/
theorem liftGerm_equal_isOpen (φ ψ : X → Y) :
    IsOpen {x : X | (Filter.Germ.ofFun φ : Filter.Germ (𝓝 x) Y) = Filter.Germ.ofFun ψ} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have he : φ =ᶠ[𝓝 x] ψ := Filter.Germ.coe_eq.mp hx
  exact he.eventually_nhds.mono fun y hy => Filter.Germ.coe_eq.mpr hy

/-- Sections of represented germs are continuous for the germ topology. -/
theorem completedPullbackSection_continuous (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) :
    Continuous (completedPullbackSection a b c p f V hV φ hφ hpf) := by
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨W,hW,ψ,hψ,hpψ,rfl⟩
  exact (hW.inter (liftGerm_equal_isOpen φ ψ)).preimage continuous_subtype_val

/-- The projection identifies a basic germ set with its open base domain. -/
def completedPullbackBasicHomeomorph (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) :
    completedPullbackBasic a b c p f V φ ≃ₜ V where
  toFun z := ⟨z.val.1,z.property.1⟩
  invFun x := ⟨completedPullbackSection a b c p f V hV φ hφ hpf x,x.property,rfl⟩
  left_inv z := by
    rcases z with ⟨⟨x,g⟩,hx,hg⟩
    apply Subtype.ext
    dsimp only [completedPullbackSection]
    congr 1
    exact Subtype.ext hg.symm
  right_inv _ := rfl
  continuous_toFun := ((completedPullbackProjection_continuous a b c p f).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (completedPullbackSection_continuous a b c p f V hV φ hφ hpf).subtype_mk _


/-- Every represented germ is the value of its representing local section. -/
theorem completedPullbackSection_eq (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V)
    (z : CompletedPullback a b c p f) (hz : z ∈ completedPullbackBasic a b c p f V φ) :
    completedPullbackSection a b c p f V hV φ hφ hpf ⟨z.1,hz.1⟩ = z := by
  rcases z with ⟨x,g⟩
  dsimp only [completedPullbackSection]
  congr 1
  exact Subtype.ext hz.2.symm

/-- Projection is injective on each basic represented-germ set. -/
theorem completedPullbackProjection_injOn_basic (V : Set X) (φ : X → Y) :
    Set.InjOn (completedPullbackProjection a b c p f) (completedPullbackBasic a b c p f V φ) := by
  rintro ⟨x,g⟩ hx ⟨y,h⟩ hy he
  change x = y at he
  subst y
  congr 1
  exact Subtype.ext (hx.2.trans hy.2.symm)

/-- Projection sends open germ sets to open subsets of the base. -/
theorem completedPullbackProjection_isOpenMap : IsOpenMap (completedPullbackProjection a b c p f) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨z,hz,rfl⟩
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  let s := completedPullbackSection a b c p f V hV φ hφ hpf
  let W : Set X := Subtype.val '' (s ⁻¹' U)
  have hW : IsOpen W := hV.isOpenEmbedding_subtypeVal.isOpenMap _
    ((completedPullbackSection_continuous a b c p f V hV φ hφ hpf).isOpen_preimage U hU)
  have hs : s ⟨z.1,hx⟩ = z := completedPullbackSection_eq a b c p f V hV φ hφ hpf z ⟨hx,hg⟩
  have hm : completedPullbackProjection a b c p f z ∈ W :=
    ⟨⟨z.1,hx⟩,by change s ⟨z.1,hx⟩ ∈ U; rw [hs]; exact hz,rfl⟩
  apply mem_of_superset (hW.mem_nhds hm)
  rintro w ⟨v,hv,rfl⟩
  exact ⟨s v,hv,rfl⟩

/-- The projection of the lift-germ space is a local homeomorphism. -/
theorem completedPullbackProjection_isLocalHomeomorph :
    IsLocalHomeomorph (completedPullbackProjection a b c p f) := by
  intro z
  letI : Nonempty (CompletedPullback a b c p f) := ⟨z⟩
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  let S := completedPullbackBasic a b c p f V φ
  have hS := completedPullbackBasic_isOpen a b c p f V hV φ hφ hpf
  have hinj := completedPullbackProjection_injOn_basic a b c p f V φ
  let e := OpenPartialHomeomorph.ofContinuousOpen
    (hinj.toPartialEquiv (completedPullbackProjection a b c p f) S)
    (completedPullbackProjection_continuous a b c p f).continuousOn
    (completedPullbackProjection_isOpenMap a b c p f) hS
  exact ⟨e,⟨hx,hg⟩,rfl⟩

/-- Evaluation of local holomorphic lift germs is continuous. -/
theorem completedPullbackEvaluation_continuous : Continuous (completedPullbackEvaluation a b c p f) := by
  letI := a.charts
  letI := b.charts
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  have hB := completedPullbackBasic_isOpen a b c p f V hV φ hφ hpf
  have hzB : z ∈ completedPullbackBasic a b c p f V φ := ⟨hx,hg⟩
  have hproj : Tendsto (completedPullbackProjection a b c p f) (𝓝 z) (𝓝[V] z.1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(completedPullbackProjection_continuous a b c p f).continuousAt.tendsto,?_⟩
    filter_upwards [hB.mem_nhds hzB] with w hw
    exact hw.1
  have hlim := (hφ.continuousOn z.1 hx).tendsto.comp hproj
  have heval : completedPullbackEvaluation a b c p f z = φ z.1 :=
    completedPullbackEvaluation_germ a b c p f z.1 z.2 φ hg
  change Tendsto (completedPullbackEvaluation a b c p f) (𝓝 z)
    (𝓝 (completedPullbackEvaluation a b c p f z))
  rw [heval]
  apply hlim.congr'
  filter_upwards [hB.mem_nhds hzB] with w hw
  exact (completedPullbackEvaluation_germ a b c p f w.1 w.2 φ hw.2).symm


/-- A nonvanishing analytic germ admits one analytic logarithm on a sufficiently small disc. -/
theorem liftGerm_analytic_unit_log {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) :
    ∃ ε > 0, ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (Metric.ball (0 : ℂ) ε) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) ε, Complex.exp (L w) = u w := by
  let L : ℂ → ℂ := fun w => Complex.log (u 0) + Complex.log (u w / u 0)
  have hL : AnalyticAt ℂ L 0 := analyticAt_const.add ((hu.div_const (c := u 0)).clog (by simp [hu0]))
  have hn : ∀ᶠ w in 𝓝 (0 : ℂ), u w ≠ 0 := hu.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds hu0)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hL.eventually_analyticAt.and hn)
  refine ⟨ε,hε,L,fun w hw => (hsub hw).1,?_⟩
  intro w hw
  dsimp only [L]
  rw [Complex.exp_add,Complex.exp_log hu0,Complex.exp_log (div_ne_zero (hsub hw).2 hu0)]
  field_simp

/-- A logarithm produces analytic roots of every positive integral order on the same domain. -/
theorem liftGerm_log_root {U : Set ℂ} {u L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (he : ∀ w ∈ U, Complex.exp (L w) = u w) (r : ℕ) (hr : 0 < r) :
    AnalyticOnNhd ℂ (fun w => Complex.exp (L w / r)) U ∧
      ∀ w ∈ U, Complex.exp (L w / r) ^ r = u w := by
  refine ⟨fun w hw => ((hL w hw).div_const (c := (r : ℂ))).cexp,?_⟩
  intro w hw
  rw [← Complex.exp_nat_mul]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [mul_div_cancel₀ _ hr0,he w hw]

/-- A finite-order analytic zero has simultaneous local power roots for all positive divisors of its order. -/
theorem liftGerm_divisible_power_roots {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (m : ℕ) (hm : analyticOrderAt F 0 = m) :
    ∃ ε > 0, ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (Metric.ball (0 : ℂ) ε) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε, F w = w^m * Complex.exp (L w)) ∧
      ∀ r : ℕ, 0 < r → r ∣ m →
        AnalyticOnNhd ℂ (fun w => w^(m/r) * Complex.exp (L w / r)) (Metric.ball (0 : ℂ) ε) ∧
          ∀ w ∈ Metric.ball (0 : ℂ) ε, (w^(m/r) * Complex.exp (L w / r))^r = F w := by
  obtain ⟨u,hu,hu0,he⟩ := hF.analyticOrderAt_eq_natCast.mp hm
  obtain ⟨δ,hδ,L,hL,hLu⟩ := liftGerm_analytic_unit_log hu hu0
  obtain ⟨η,hη,hηsub⟩ := Metric.mem_nhds_iff.mp he
  let ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  have hLε := hL.mono (Metric.ball_subset_ball (min_le_left δ η))
  have hFexpr (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) : F w = w^m * Complex.exp (L w) := by
    rw [hLu w (Metric.ball_subset_ball (min_le_left δ η) hw)]
    have hh := hηsub (Metric.ball_subset_ball (min_le_right δ η) hw)
    change F w = (w - 0)^m • u w at hh
    simpa only [sub_zero,smul_eq_mul] using hh
  refine ⟨ε,hε,L,hLε,hFexpr,?_⟩
  intro r hr hdiv
  have hroot := liftGerm_log_root hLε (fun _ _ => rfl) r hr
  refine ⟨fun w hw => (analyticAt_id.pow (m/r)).mul (hroot.1 w hw),?_⟩
  intro w hw
  rw [mul_pow,← pow_mul,Nat.div_mul_cancel hdiv,hroot.2 w hw,hFexpr w hw]

/-- Equal positive powers differ by a power of a primitive root of unity. -/
theorem liftGerm_equal_powers {r : ℕ} (hr : 0 < r) {ζ A B : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (he : A^r = B^r) :
    ∃ j : Fin r, A = ζ^j.val * B := by
  letI : NeZero r := ⟨hr.ne'⟩
  by_cases hB : B = 0
  · have hA : A = 0 := (pow_eq_zero_iff hr.ne').mp (by simpa [hB,hr.ne'] using he)
    exact ⟨⟨0,hr⟩,by simp [hA,hB]⟩
  · obtain ⟨j,hj,hpow⟩ := hζ.eq_pow_of_pow_eq_one (ξ := A/B)
      (by rw [div_pow,he,div_self (pow_ne_zero _ hB)])
    exact ⟨⟨j,hj⟩,by rw [hpow,div_mul_cancel₀ _ hB]⟩

/-- Analytic germs with equal positive powers differ by a constant root of unity. -/
theorem liftGerm_analytic_equal_powers {r : ℕ} (hr : 0 < r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) {A B : ℂ → ℂ} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hB : AnalyticAt ℂ B z)
    (he : ∀ᶠ w in 𝓝 z, A w ^ r = B w ^ r) :
    ∃ j : Fin r, A =ᶠ[𝓝 z] fun w => ζ^j.val * B w := by
  have hf : ∃ᶠ w in 𝓝[≠] z, ∃ j : Fin r, A w = ζ^j.val * B w := by
    apply Filter.Eventually.frequently
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with w hw
    exact liftGerm_equal_powers hr hζ hw
  obtain ⟨j,hj⟩ := Filter.frequently_exists.mp hf
  exact ⟨j,(hA.frequently_eq_iff_eventually_eq (analyticAt_const.mul hB)).mp hj⟩

/-- A positive power controls the radius of every root. -/
theorem liftGerm_root_mem_ball {r : ℕ} (hr : 0 < r) {ρ R : ℝ} (hρ : 0 < ρ)
    (hR : ρ^r = R) {A F : ℂ} (he : A^r = F) (hF : F ∈ Metric.ball 0 R) :
    A ∈ Metric.ball 0 ρ := by
  rw [Metric.mem_ball,dist_zero_right] at hF ⊢
  apply (pow_lt_pow_iff_left₀ (norm_nonneg A) hρ.le hr.ne').mp
  rw [← norm_pow,he,hR]
  exact hF

/-- An analytic zero of positive finite order is a power of a conformal analytic germ. -/
theorem liftGerm_analytic_power_normal_form {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (m : ℕ) (hm : 0 < m) (ho : analyticOrderAt F 0 = m) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ deriv G 0 ≠ 0 ∧
      F =ᶠ[𝓝 0] fun w => G w ^ m := by
  obtain ⟨ε,hε,L,hL,hFl,hroots⟩ := liftGerm_divisible_power_roots hF m ho
  let U : ℂ → ℂ := fun w => Complex.exp (L w / m)
  have hU : AnalyticAt ℂ U 0 := ((hL 0 (Metric.mem_ball_self hε)).div_const).cexp
  have hG : AnalyticAt ℂ (fun w => w * U w) 0 := analyticAt_id.mul hU
  refine ⟨fun w => w * U w,hG,by simp,?_,?_⟩
  · have hd := (hasDerivAt_id (0 : ℂ)).mul hU.differentiableAt.hasDerivAt
    have he : deriv (fun w => w * U w) 0 = U 0 := by
      change deriv (id * U) 0 = U 0
      simpa only [id_eq,one_mul,zero_mul,add_zero] using hd.deriv
    rw [he]
    exact Complex.exp_ne_zero _
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with w hw
    simpa only [Nat.div_self hm,pow_one] using ((hroots m hm (dvd_refl m)).2 w hw).symm

/-- A power of order greater than one is not injective on any neighbourhood of zero. -/
theorem liftGerm_power_not_inj {m : ℕ} (hm : 1 < m) {V : Set ℂ} (hV : V ∈ 𝓝 0) :
    ¬ Set.InjOn (fun w : ℂ => w^m) V := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
  let w : ℂ := (ε/2 : ℝ)
  have hw : ‖w‖ = ε/2 := by simp [w,abs_of_pos hε]
  have hwn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact (half_pos hε).ne')
  have hwV : w ∈ V := hsub (by simpa [Metric.mem_ball,dist_zero_right,hw] using half_lt_self hε)
  have hzwV : ζ*w ∈ V := hsub (by
    simpa [Metric.mem_ball,dist_zero_right,norm_mul,hζ.norm'_eq_one (by omega),hw] using half_lt_self hε)
  intro hinj
  have he : ζ*w = w := hinj hzwV hwV (by change (ζ*w)^m = w^m; rw [mul_pow,hζ.pow_eq_one,one_mul])
  exact hζ.ne_one hm ((mul_right_cancel₀ hwn) (he.trans (one_mul w).symm))

/-- An analytic function injective near zero has nonzero derivative there. -/
theorem liftGerm_injective_deriv_zero {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    {V : Set ℂ} (hV : V ∈ 𝓝 0) (hinj : Set.InjOn F V) : deriv F 0 ≠ 0 := by
  let H : ℂ → ℂ := fun w => F w - F 0
  have hH : AnalyticAt ℂ H 0 := hF.sub analyticAt_const
  have hH0 : H 0 = 0 := sub_self _
  have hn : analyticOrderAt H 0 ≠ ⊤ := by
    intro ht
    have he := analyticOrderAt_eq_top.mp ht
    have hid : (fun w : ℂ => w) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hV,he] with w hw hew
      apply hinj hw (mem_of_mem_nhds hV)
      exact sub_eq_zero.mp hew
    have hd := hid.deriv_eq
    simpa using hd
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hn
  have hmpos : 0 < m := by
    have hh := hH.analyticOrderAt_ne_zero.mpr hH0
    rw [← hm] at hh
    exact Nat.pos_of_ne_zero (by intro he; simp [he] at hh)
  obtain ⟨G,hG,hG0,hGd,hpow⟩ := liftGerm_analytic_power_normal_form hH m hmpos hm.symm
  have hm1 : m = 1 := by
    by_contra hm1
    have hmgt : 1 < m := by omega
    let W : Set ℂ := V ∩ {w | H w = G w ^ m}
    have hW : W ∈ 𝓝 (0 : ℂ) := inter_mem hV hpow
    have hGW : G '' W ∈ 𝓝 (0 : ℂ) := by
      rw [← hG0,← hG.hasStrictDerivAt.map_nhds_eq hGd]
      exact Filter.image_mem_map hW
    apply liftGerm_power_not_inj hmgt hGW
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    have heF : F x = F y := sub_left_injective (hx.2.trans (he.trans hy.2.symm))
    exact congrArg G (hinj hx.1 hy.1 heF)
  subst m
  have he : H =ᶠ[𝓝 0] G := by simpa using hpow
  have hd : deriv F 0 = deriv G 0 := by simpa only [H,deriv_sub_const] using he.deriv_eq
  exact hd ▸ hGd

/-- A locally injective analytic function has nonzero complex derivative. -/
theorem liftGerm_injective_deriv {F : ℂ → ℂ} {z : ℂ} (hF : AnalyticAt ℂ F z)
    {V : Set ℂ} (hV : V ∈ 𝓝 z) (hinj : Set.InjOn F V) : deriv F z ≠ 0 := by
  let G : ℂ → ℂ := fun w => F (w+z)
  have ha : AnalyticAt ℂ (fun w : ℂ => w+z) 0 := analyticAt_id.add analyticAt_const
  have hF' : AnalyticAt ℂ F (0+z) := by simpa using hF
  have hG : AnalyticAt ℂ G 0 := hF'.comp (f := fun w : ℂ => w+z) ha
  have hV0 : (fun w : ℂ => w+z) ⁻¹' V ∈ 𝓝 0 :=
    (by simpa using ha.continuousAt.tendsto : Tendsto (fun w : ℂ => w+z) (𝓝 0) (𝓝 z)) hV
  have hGi : Set.InjOn G ((fun w : ℂ => w+z) ⁻¹' V) := by
    intro x hx y hy he
    exact add_right_cancel (hinj hx hy he)
  have hd := liftGerm_injective_deriv_zero hG hV0 hGi
  have hc := hF'.differentiableAt.hasDerivAt.comp (h := fun w : ℂ => w+z) (0 : ℂ)
    ((hasDerivAt_id (0 : ℂ)).add_const z)
  have hde : deriv G 0 = deriv F z := by
    change deriv (F ∘ fun w : ℂ => w+z) 0 = deriv F z
    simpa only [zero_add,mul_one] using hc.deriv
  rwa [hde] at hd

/-- The inverse of a holomorphic open partial homeomorphism of the plane is holomorphic. -/
theorem liftGerm_analytic_inverse (e : OpenPartialHomeomorph ℂ ℂ)
    (he : AnalyticOnNhd ℂ e e.source) : AnalyticOnNhd ℂ e.symm e.target := by
  intro z hz
  let w := e.symm z
  have hw : w ∈ e.source := e.map_target hz
  have ha : AnalyticAt ℂ e w := he w hw
  have hd : deriv e w ≠ 0 := liftGerm_injective_deriv ha (e.open_source.mem_nhds hw) e.injOn
  have heq : (e.symm ∘ e) =ᶠ[𝓝 w] id := e.eventually_left_inverse hw
  have hc : AnalyticAt ℂ (e.symm ∘ e) w := analyticAt_id.congr heq.symm
  have hi := (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp hc
  simpa only [w,e.right_inv hz] using hi

/-- A holomorphic open partial homeomorphism of complex curves has holomorphic inverse. -/
theorem liftGerm_curve_inverse (e : OpenPartialHomeomorph X Y)
    (he : HolOn a.charts b.charts e e.source) :
    HolOn b.charts a.charts e.symm e.target := by
  letI := a.charts
  letI := b.charts
  letI := a.manifold
  letI := b.manifold
  intro y hy
  let i := chartAt ℂ (e.symm y)
  let j := chartAt ℂ y
  let t := (i.symm.trans e).trans j
  have hi := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) (e.symm y)
  have hj := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) y
  have ht : ContDiffOn ℂ 1 t t.source := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_of_mem_maximalAtlas hj).comp
      (he.comp ((contMDiffOn_symm_of_mem_maximalAtlas hi).mono (fun w hw => hw.1.1))
        (fun w hw => hw.1.2)) (fun w hw => hw.2)
  have hta : AnalyticOnNhd ℂ t t.source := fun w hw =>
    (ht.differentiableOn one_ne_zero).analyticAt (t.open_source.mem_nhds hw)
  have hyt : j y ∈ t.target := by
    change j y ∈ j.target ∧ j.symm (j y) ∈ (i.symm.trans e).target
    rw [j.left_inv (mem_chart_source ℂ y)]
    exact ⟨j.map_source (mem_chart_source ℂ y),hy,mem_chart_source ℂ (e.symm y)⟩
  have ha := liftGerm_analytic_inverse t hta (j y) hyt
  have ha' : ContDiffAt ℂ 1 (i ∘ e.symm ∘ j.symm) (j y) := by
    change ContDiffAt ℂ 1 t.symm (j y)
    exact ha.contDiffAt
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff]
  refine ⟨e.symm.continuousAt hy,?_⟩
  simpa only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,range_id,
    contDiffWithinAt_univ,Function.comp_apply,id_eq] using ha'

/-- The underlying map is a covering over the complement of its branch values. -/
theorem curveBranchedCover_regular_covering : IsCoveringMapOn p.map p.branchValuesᶜ := by
  letI := b.charts
  letI := c.charts
  exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage p.branchValuesᶜ p.closed.isOpen_compl
    (p.closed.isOpen_compl.preimage p.holomorphic.continuous) p.covering

/-- At a regular value, evaluation distinguishes local holomorphic lift germs. -/
theorem liftGerm_regular_injective (x : X) (hx : f x ∉ p.branchValues) :
    Function.Injective (fun g : LiftGerm a b c p f x => completedPullbackEvaluation a b c p f ⟨x,g⟩) := by
  letI := a.charts
  letI := b.charts
  intro g h he
  obtain ⟨V,hV,hxV,φ,hg,hφ,hpφ⟩ := g.property
  obtain ⟨W,hW,hxW,ψ,hh,hψ,hpψ⟩ := h.property
  have hval : φ x = ψ x := by
    change completedPullbackEvaluation a b c p f ⟨x,g⟩ =
      completedPullbackEvaluation a b c p f ⟨x,h⟩ at he
    rw [completedPullbackEvaluation_germ a b c p f x g φ hg,
      completedPullbackEvaluation_germ a b c p f x h ψ hh] at he
    exact he
  have hpreg : p.map (φ x) ∉ p.branchValues := by rw [show p.map (φ x) = f x from hpφ hxV]; exact hx
  obtain ⟨e,hxe,hpe⟩ := (curveBranchedCover_regular_covering b c p).isLocalHomeomorphOn (φ x) hpreg
  have hφn : ∀ᶠ w in 𝓝 x, φ w ∈ e.source :=
    (hφ.continuousOn.continuousAt (hV.mem_nhds hxV)) (e.open_source.mem_nhds hxe)
  have hψn : ∀ᶠ w in 𝓝 x, ψ w ∈ e.source :=
    (hψ.continuousOn.continuousAt (hW.mem_nhds hxW))
      (e.open_source.mem_nhds (hval ▸ hxe))
  apply Subtype.ext
  rw [hg,hh]
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hV.mem_nhds hxV,hW.mem_nhds hxW,hφn,hψn] with w hwV hwW hwφ hwψ
  apply e.injOn hwφ hwψ
  rw [← hpe]
  exact (hpφ hwV).trans (hpψ hwW).symm

/-- Every point over a regular value is the value of a local holomorphic lift germ. -/
theorem liftGerm_regular_surjective (hf : Hol a.charts c.charts f)
    (x : X) (hx : f x ∉ p.branchValues) (y : Y) (hy : p.map y = f x) :
    ∃ g : LiftGerm a b c p f x, completedPullbackEvaluation a b c p f ⟨x,g⟩ = y := by
  letI := a.charts
  letI := b.charts
  letI := c.charts
  have hpreg : p.map y ∉ p.branchValues := by rw [hy]; exact hx
  obtain ⟨e,hye,hpe⟩ := (curveBranchedCover_regular_covering b c p).isLocalHomeomorphOn y hpreg
  have heh : HolOn b.charts c.charts e e.source := by
    rw [← hpe]
    exact p.holomorphic.contMDiffOn
  have hehi := liftGerm_curve_inverse b c e heh
  let V := f ⁻¹' e.target
  have hV : IsOpen V := e.open_target.preimage hf.continuous
  have hxV : x ∈ V := by
    change f x ∈ e.target
    rw [← hy,hpe]
    exact e.map_source hye
  let φ : X → Y := e.symm ∘ f
  have hφ : HolOn a.charts b.charts φ V := hehi.comp hf.contMDiffOn (fun _ hw => hw)
  have hpφ : EqOn (p.map ∘ φ) f V := by
    intro w hw
    change p.map (e.symm (f w)) = f w
    rw [hpe,e.right_inv hw]
  let g : LiftGerm a b c p f x := ⟨Filter.Germ.ofFun φ,V,hV,hxV,φ,rfl,hφ,hpφ⟩
  refine ⟨g,?_⟩
  rw [completedPullbackEvaluation_germ a b c p f x g φ rfl]
  change e.symm (f x) = y
  rw [← hy,hpe,e.left_inv hye]

/-- The inverse of a centered chart sends zero to its center. -/
theorem liftGerm_chart_symm_zero (x : X) (d : CenteredCurveChart a x) : d.chart.symm 0 = x := by
  rw [← d.center,d.chart.left_inv d.mem_source]

/-- A continuously complex-differentiable germ is analytic. -/
theorem liftGerm_contDiffAt_analytic {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℂ 1 F z) :
    AnalyticAt ℂ F z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((hF.eventually (by norm_num)).mono fun _ hw => hw.differentiableAt one_ne_zero)

/-- A holomorphic curve map is analytic in any two centered coordinates. -/
theorem liftGerm_chartExpression_analytic (g : X → Y) (hg : Hol a.charts b.charts g)
    (x : X) (d : CenteredCurveChart a x) (e : CenteredCurveChart b (g x)) :
    AnalyticAt ℂ (e.chart ∘ g ∘ d.chart.symm) 0 := by
  letI := a.charts
  letI := b.charts
  have hd0 : (0 : ℂ) ∈ d.chart.target := d.center ▸ d.chart.map_source d.mem_source
  have hdi := d.inverse_holomorphic.contMDiffAt (d.chart.open_target.mem_nhds hd0)
  have he0 : g (d.chart.symm 0) ∈ e.chart.source := by
    rw [liftGerm_chart_symm_zero a x d]
    exact e.mem_source
  have hei := e.holomorphic.contMDiffAt (e.chart.open_source.mem_nhds he0)
  exact liftGerm_contDiffAt_analytic (contMDiffAt_iff_contDiffAt.mp
    (hei.comp 0 ((hg (d.chart.symm 0)).comp 0 hdi)))

/-- Transition from a centered coordinate to the preferred coordinate is conformal at the center. -/
theorem liftGerm_preferred_transition (x : X) (d : CenteredCurveChart a x) :
    letI := a.charts
    let t := d.chart.symm.trans (chartAt ℂ x)
    AnalyticAt ℂ t 0 ∧ deriv t 0 ≠ 0 ∧ t 0 = chartAt ℂ x x := by
  letI := a.charts
  letI := a.manifold
  let i := chartAt ℂ x
  let t := d.chart.symm.trans i
  have hd0 : (0 : ℂ) ∈ d.chart.target := d.center ▸ d.chart.map_source d.mem_source
  have ht0 : (0 : ℂ) ∈ t.source := by
    refine ⟨hd0,?_⟩
    change d.chart.symm 0 ∈ i.source
    rw [liftGerm_chart_symm_zero a x d]
    exact mem_chart_source ℂ x
  have hi := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) x
  have hhol : ContDiffOn ℂ 1 t t.source := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_of_mem_maximalAtlas hi).comp
      (d.inverse_holomorphic.mono (fun w hw => hw.1)) (fun w hw => hw.2)
  have ha : AnalyticAt ℂ t 0 :=
    (hhol.differentiableOn one_ne_zero).analyticAt (t.open_source.mem_nhds ht0)
  refine ⟨ha,liftGerm_injective_deriv ha (t.open_source.mem_nhds ht0) t.injOn,?_⟩
  change i (d.chart.symm 0) = i x
  rw [liftGerm_chart_symm_zero a x d]

/-- Local multiplicity is the analytic zero order in any pair of centered charts. -/
theorem liftGerm_multiplicity_chart (g : X → Y) (hg : Hol a.charts b.charts g)
    (x : X) (d : CenteredCurveChart a x) (e : CenteredCurveChart b (g x)) :
    curveMultiplicity a b g x = analyticOrderAt (e.chart ∘ g ∘ d.chart.symm) 0 := by
  letI := a.charts
  letI := b.charts
  let i := chartAt ℂ x
  let j := chartAt ℂ (g x)
  let Q := d.chart.symm.trans i
  let S := e.chart.symm.trans j
  let H : ℂ → ℂ := e.chart ∘ g ∘ d.chart.symm
  let F : ℂ → ℂ := fun w => j (g (i.symm w)) - j (g x)
  obtain ⟨hQ,hQd,hQ0⟩ := liftGerm_preferred_transition a x d
  obtain ⟨hS,hSd,hS0⟩ := liftGerm_preferred_transition b (g x) e
  have hH : AnalyticAt ℂ H 0 := liftGerm_chartExpression_analytic a b g hg x d e
  have hH0 : H 0 = 0 := by
    change e.chart (g (d.chart.symm 0)) = 0
    rw [liftGerm_chart_symm_zero a x d,e.center]
  have hd0 : (0 : ℂ) ∈ d.chart.target := d.center ▸ d.chart.map_source d.mem_source
  have hdi := d.chart.symm.continuousAt hd0
  have hgin := hg.continuous.continuousAt.comp hdi
  have hqn : ∀ᶠ w in 𝓝 (0 : ℂ), d.chart.symm w ∈ i.source := by
    apply hdi
    rw [liftGerm_chart_symm_zero a x d]
    exact i.open_source.mem_nhds (mem_chart_source ℂ x)
  have hsn : ∀ᶠ w in 𝓝 (0 : ℂ), g (d.chart.symm w) ∈ e.chart.source := by
    apply hgin
    change e.chart.source ∈ 𝓝 (g (d.chart.symm 0))
    rw [liftGerm_chart_symm_zero a x d]
    exact e.chart.open_source.mem_nhds e.mem_source
  have heq : (F ∘ Q) =ᶠ[𝓝 (0 : ℂ)] (fun w => S w - S 0) ∘ H := by
    filter_upwards [hqn,hsn] with w hwq hws
    change j (g (i.symm (i (d.chart.symm w)))) - j (g x) =
      j (e.chart.symm (e.chart (g (d.chart.symm w)))) - S 0
    rw [i.left_inv hwq,e.chart.left_inv hws]
    exact congrArg (fun z => j (g (d.chart.symm w)) - z) hS0.symm
  have hleft := analyticOrderAt_comp_of_deriv_ne_zero (f := F) hQ hQd
  have hshift : AnalyticAt ℂ (fun w => S w - S 0) (H 0) := by
    rw [hH0]
    exact hS.sub analyticAt_const
  have hright := hshift.analyticOrderAt_comp (g := H) hH
  have hSord := hS.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hSd
  have horder := analyticOrderAt_congr heq
  rw [hleft,hQ0] at horder
  rw [hright,hH0,hSord,one_mul] at horder
  change analyticOrderAt F (i x) = analyticOrderAt H 0
  simpa only [sub_zero] using horder

/-- The center of every branch disc lies in its sheet and maps to the branch value. -/
theorem liftGerm_branchDisc_center {z : Z} (B : BranchDisc b c p.map z) (i : B.Index) :
    (B.sheet i).symm 0 ∈ (B.sheet i).source ∧ p.map ((B.sheet i).symm 0) = z := by
  have h0 : (0 : ℂ) ∈ (B.sheet i).target := by
    rw [B.sheet_target]
    exact Metric.mem_ball_self (B.radius_positive i)
  have hs := (B.sheet i).map_target h0
  refine ⟨hs,B.target.chart.injOn (B.mapsTo i hs) B.target.mem_source ?_⟩
  rw [B.power i _ hs,(B.sheet i).right_inv h0,zero_pow (B.positive i).ne',B.target.center]

/-- The exponent of a branch-disc power chart equals the intrinsic local multiplicity. -/
theorem liftGerm_branchDisc_multiplicity {z : Z} (B : BranchDisc b c p.map z)
    (i : B.Index) (y : Y) (hy : y ∈ (B.sheet i).source) (hy0 : B.sheet i y = 0) :
    curveMultiplicity b c p.map y = B.exponent i := by
  let d : CenteredCurveChart b y :=
    { chart := B.sheet i
      mem_source := hy
      center := hy0
      radius := B.radius i
      positive := B.radius_positive i
      target := B.sheet_target i
      holomorphic := B.holomorphic i
      inverse_holomorphic := B.inverse_holomorphic i }
  let e : CenteredCurveChart c (p.map y) :=
    { chart := B.target.chart
      mem_source := B.mapsTo i hy
      center := by rw [B.power i y hy,hy0,zero_pow (B.positive i).ne']
      radius := B.target.radius
      positive := B.target.positive
      target := B.target.target
      holomorphic := B.target.holomorphic
      inverse_holomorphic := B.target.inverse_holomorphic }
  rw [liftGerm_multiplicity_chart b c p.map p.holomorphic y d e]
  have h0 : (0 : ℂ) ∈ (B.sheet i).target := by
    rw [B.sheet_target]
    exact Metric.mem_ball_self (B.radius_positive i)
  have he : (e.chart ∘ p.map ∘ d.chart.symm) =ᶠ[𝓝 (0 : ℂ)] fun w => w^(B.exponent i) := by
    filter_upwards [(B.sheet i).open_target.mem_nhds h0] with w hw
    change B.target.chart (p.map ((B.sheet i).symm w)) = w^(B.exponent i)
    rw [B.power i _ ((B.sheet i).map_target hw),(B.sheet i).right_inv hw]
  rw [analyticOrderAt_congr he]
  change analyticOrderAt ((id : ℂ → ℂ) ^ B.exponent i) 0 = ↑(B.exponent i)
  simpa using (analyticOrderAt_pow (z₀ := (0 : ℂ)) (f := id) analyticAt_id (n := B.exponent i))

/-- A power times a nonvanishing analytic unit is not the zero germ anywhere on its disc. -/
theorem liftGerm_power_unit_nonzero {F L : ℂ → ℂ} {ε : ℝ} {m : ℕ} (hm : 0 < m)
    (he : ∀ w ∈ Metric.ball (0 : ℂ) ε, F w = w^m * Complex.exp (L w))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) ε) : ¬ F =ᶠ[𝓝 z] fun _ => 0 := by
  intro hzero
  have hid : (fun w : ℂ => w) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hzero,Metric.isOpen_ball.mem_nhds hz] with w hw hwb
    have hew := he w hwb
    rw [hw] at hew
    exact (pow_eq_zero_iff hm.ne').mp ((mul_eq_zero.mp hew.symm).resolve_right (Complex.exp_ne_zero _))
  have hd := hid.deriv_eq
  simpa using hd

/-- Multiplication by a nonzero germ distinguishes powers of a primitive root of unity. -/
theorem liftGerm_root_germ_injective {r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    {R : ℂ → ℂ} {z : ℂ} (hR : ¬ R =ᶠ[𝓝 z] fun _ => 0) (i j : Fin r)
    (he : (fun w => ζ^i.val * R w) =ᶠ[𝓝 z] fun w => ζ^j.val * R w) : i = j := by
  by_contra hij
  apply hR
  filter_upwards [he] with w hw
  by_contra hwn
  apply hij
  exact Fin.ext (hζ.pow_inj i.isLt j.isLt (mul_right_cancel₀ hwn hw))

/-- A nonzero analytic power germ has exactly one root-of-unity index relative to a chosen root. -/
theorem liftGerm_analytic_root_unique {r : ℕ} (hr : 0 < r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) {F R A : ℂ → ℂ} {z : ℂ}
    (hF : ¬ F =ᶠ[𝓝 z] fun _ => 0) (hR : AnalyticAt ℂ R z) (hA : AnalyticAt ℂ A z)
    (hRp : (fun w => R w ^ r) =ᶠ[𝓝 z] F) (hAp : (fun w => A w ^ r) =ᶠ[𝓝 z] F) :
    ∃! j : Fin r, A =ᶠ[𝓝 z] fun w => ζ^j.val * R w := by
  have hRn : ¬ R =ᶠ[𝓝 z] fun _ => 0 := by
    intro hzero
    apply hF
    filter_upwards [hzero,hRp] with w hw hp
    simpa [hw,hr.ne'] using hp.symm
  obtain ⟨j,hj⟩ := liftGerm_analytic_equal_powers hr hζ hA hR (hAp.trans hRp.symm)
  exact ⟨j,hj,fun i hi => liftGerm_root_germ_injective hζ hRn i j (hi.symm.trans hj)⟩

/-- A local power root in a branch-disc coordinate gives a holomorphic lift on the base domain. -/
theorem liftGerm_branch_root_lift (x : X) (d : CenteredCurveChart a x)
    (B : BranchDisc b c p.map (f x)) (i : B.Index) (V : Set X) (U : Set ℂ) (R : ℂ → ℂ)
    (hV : V ⊆ d.chart.source) (hU : MapsTo d.chart V U) (hR : AnalyticOnNhd ℂ R U)
    (hRt : MapsTo R U (B.sheet i).target)
    (hRp : ∀ w ∈ U, R w ^ B.exponent i = B.target.chart (f (d.chart.symm w)))
    (hft : MapsTo f V B.target.chart.source) :
    HolOn a.charts b.charts ((B.sheet i).symm ∘ R ∘ d.chart) V ∧
    EqOn (p.map ∘ (B.sheet i).symm ∘ R ∘ d.chart) f V ∧
    MapsTo ((B.sheet i).symm ∘ R ∘ d.chart) V (B.sheet i).source := by
  letI := a.charts
  letI := b.charts
  have hRs : MapsTo ((B.sheet i).symm ∘ R ∘ d.chart) V (B.sheet i).source :=
    fun w hw => (B.sheet i).map_target (hRt (hU hw))
  have hRh : HolOn complexCharts complexCharts R U :=
    contMDiffOn_iff_contDiffOn.mpr (fun w hw => (hR w hw).contDiffAt.contDiffWithinAt)
  refine ⟨(B.inverse_holomorphic i).comp (hRh.comp (d.holomorphic.mono hV) hU)
    (fun w hw => hRt (hU hw)),?_,hRs⟩
  intro w hw
  apply B.target.chart.injOn (B.mapsTo i (hRs hw)) (hft hw)
  change B.target.chart (p.map ((B.sheet i).symm (R (d.chart w)))) = B.target.chart (f w)
  have hpow : B.target.chart (p.map ((B.sheet i).symm (R (d.chart w)))) =
      (B.sheet i ((B.sheet i).symm (R (d.chart w)))) ^ B.exponent i := B.power i _ (hRs hw)
  rw [hpow,(B.sheet i).right_inv (hRt (hU hw)),hRp _ (hU hw),d.chart.left_inv (hV hw)]

/-- A lift germ in one branch sheet becomes an analytic power root in base coordinates. -/
theorem liftGerm_branch_coordinates (x : X) (d : CenteredCurveChart a x)
    (B : BranchDisc b c p.map (f x)) (y : X) (hy : y ∈ d.chart.source)
    (g : LiftGerm a b c p f y) (i : B.Index)
    (hgi : completedPullbackEvaluation a b c p f ⟨y,g⟩ ∈ (B.sheet i).source) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A (d.chart y) ∧
      ((fun w => A w ^ B.exponent i) =ᶠ[𝓝 (d.chart y)] B.target.chart ∘ f ∘ d.chart.symm) ∧
      g.val = Filter.Germ.ofFun ((B.sheet i).symm ∘ A ∘ d.chart) := by
  letI := a.charts
  letI := b.charts
  obtain ⟨V,hV,hyV,ψ,hg,hψ,hpψ⟩ := g.property
  have hψi : ψ y ∈ (B.sheet i).source := by
    rwa [completedPullbackEvaluation_germ a b c p f y g ψ hg] at hgi
  have hq := d.chart.map_source hy
  have hback : d.chart.symm (d.chart y) = y := d.chart.left_inv hy
  have hdi := d.inverse_holomorphic.contMDiffAt (d.chart.open_target.mem_nhds hq)
  have hψy := hψ.contMDiffAt (hV.mem_nhds hyV)
  have hbi := (B.holomorphic i).contMDiffAt ((B.sheet i).open_source.mem_nhds hψi)
  let A : ℂ → ℂ := (B.sheet i) ∘ ψ ∘ d.chart.symm
  have ha : AnalyticAt ℂ A (d.chart y) := by
    apply liftGerm_contDiffAt_analytic
    apply contMDiffAt_iff_contDiffAt.mp
    have hh := (hbi.comp y hψy)
    rw [← hback] at hh
    exact hh.comp (d.chart y) hdi
  have hnψ : ∀ᶠ w in 𝓝 y, ψ w ∈ (B.sheet i).source :=
    hψy.continuousAt ((B.sheet i).open_source.mem_nhds hψi)
  have hdn : Tendsto d.chart.symm (𝓝 (d.chart y)) (𝓝 y) := by
    simpa only [hback] using (d.chart.symm.continuousAt hq).tendsto
  refine ⟨A,ha,?_,?_⟩
  · filter_upwards [hdn (hV.mem_nhds hyV),hdn hnψ] with w hwV hwi
    change (B.sheet i (ψ (d.chart.symm w))) ^ B.exponent i = B.target.chart (f (d.chart.symm w))
    rw [← B.power i _ hwi]
    exact congrArg B.target.chart (hpψ hwV)
  · rw [hg]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [d.chart.open_source.mem_nhds hy,hnψ] with w hwd hwi
    change ψ w = (B.sheet i).symm (B.sheet i (ψ (d.chart.symm (d.chart w))))
    rw [d.chart.left_inv hwd,(B.sheet i).left_inv hwi]

/-- Equality of sheet-valued root germs pulls back to equality of their scalar coordinate germs. -/
theorem liftGerm_root_coordinate_injective (x : X) (d : CenteredCurveChart a x)
    (B : BranchDisc b c p.map (f x)) (i : B.Index) (y : X) (hy : y ∈ d.chart.source)
    (R S : ℂ → ℂ)
    (hR : ∀ᶠ w in 𝓝 (d.chart y), R w ∈ (B.sheet i).target)
    (hS : ∀ᶠ w in 𝓝 (d.chart y), S w ∈ (B.sheet i).target)
    (he : ((B.sheet i).symm ∘ R ∘ d.chart) =ᶠ[𝓝 y] (B.sheet i).symm ∘ S ∘ d.chart) :
    R =ᶠ[𝓝 (d.chart y)] S := by
  have hq := d.chart.map_source hy
  have hdn : Tendsto d.chart.symm (𝓝 (d.chart y)) (𝓝 y) := by
    simpa only [d.chart.left_inv hy] using (d.chart.symm.continuousAt hq).tendsto
  filter_upwards [he.comp_tendsto hdn,hR,hS,d.chart.open_target.mem_nhds hq] with w hw hRw hSw hwd
  have h := congrArg (B.sheet i) hw
  change B.sheet i ((B.sheet i).symm (R (d.chart (d.chart.symm w)))) =
    B.sheet i ((B.sheet i).symm (S (d.chart (d.chart.symm w)))) at h
  rwa [d.chart.right_inv hwd,(B.sheet i).right_inv hRw,(B.sheet i).right_inv hSw] at h

/-- A local homeomorphism to a complex curve carries the pulled-back complex structure. -/
theorem liftGerm_localHomeomorph_atlas (q : Y → X) (hq : IsLocalHomeomorph q) :
    ∃ d : Atlas ℂ Y, Hol d.charts a.charts q := by
  classical
  letI := a.charts
  letI := a.manifold
  have hcont := hq.continuous
  choose e hmem heq using hq
  let k : Y → OpenPartialHomeomorph X ℂ := fun y => chartAt ℂ (q y)
  let C : Y → OpenPartialHomeomorph Y ℂ := fun y => (e y).trans (k y)
  have hC (y : Y) : y ∈ (C y).source := by
    refine ⟨hmem y,?_⟩
    change e y y ∈ (k y).source
    rw [← heq y]
    exact mem_chart_source ℂ (q y)
  have hcov : ∀ y, ∃ i, y ∈ (C i).source := fun y => ⟨y,hC y⟩
  have hinv (y : Y) (w : X) (hw : w ∈ (e y).target) : q ((e y).symm w) = w := by
    rw [heq y]
    exact (e y).right_inv hw
  have htrans (y z : Y) : ContDiffOn ℂ 1 ((C y).symm.trans (C z))
      ((C y).symm.trans (C z)).source := by
    have hky := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) (q y)
    have hkz := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) (q z)
    have hb : ContDiffOn ℂ 1 ((k y).symm.trans (k z)) ((k y).symm.trans (k z)).source := by
      apply contMDiffOn_iff_contDiffOn.mp
      exact (contMDiffOn_of_mem_maximalAtlas hkz).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hky).mono fun w hw => hw.1) (fun w hw => hw.2)
    have hsub : ((C y).symm.trans (C z)).source ⊆ ((k y).symm.trans (k z)).source := by
      intro w hw
      refine ⟨hw.1.1,?_⟩
      have hh := hw.2.2
      change e z ((e y).symm ((k y).symm w)) ∈ (k z).source at hh
      rw [← heq z,hinv y _ hw.1.2] at hh
      exact hh
    apply (hb.mono hsub).congr
    intro w hw
    change k z (e z ((e y).symm ((k y).symm w))) = k z ((k y).symm w)
    rw [← heq z,hinv y _ hw.1.2]
  let d : Atlas ℂ Y := ⟨ComplexManifold.coverAtlas C hcov,ComplexManifold.coverAtlas_isManifold C hcov htrans⟩
  refine ⟨d,?_⟩
  letI := d.charts
  letI := d.manifold
  intro y
  have hcy : C y ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 Y :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self y)
  have hky := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ)) (q y)
  apply (contMDiffAt_iff_of_mem_maximalAtlas hcy hky (hC y) (mem_chart_source ℂ (q y))).mpr
  refine ⟨hcont.continuousAt,?_⟩
  have he : (k y ∘ q ∘ (C y).symm) =ᶠ[𝓝 (C y y)] id := by
    filter_upwards [(C y).open_target.mem_nhds ((C y).map_source (hC y))] with w hw
    change k y (q ((e y).symm ((k y).symm w))) = w
    rw [hinv y _ hw.2,(k y).right_inv hw.1]
  have hc : ContDiffAt ℂ 1 (k y ∘ q ∘ (C y).symm) (C y y) :=
    contDiffAt_id.congr_of_eventuallyEq he
  simpa only [OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,
    range_id,contDiffWithinAt_univ] using hc

/-- The lift-germ space has a complex structure for which projection and evaluation are holomorphic. -/
theorem completedPullback_atlas : ∃ d : Atlas ℂ (CompletedPullback a b c p f),
    Hol d.charts a.charts (completedPullbackProjection a b c p f) ∧
    Hol d.charts b.charts (completedPullbackEvaluation a b c p f) := by
  obtain ⟨d,hd⟩ := liftGerm_localHomeomorph_atlas a (completedPullbackProjection a b c p f)
    (completedPullbackProjection_isLocalHomeomorph a b c p f)
  refine ⟨d,hd,?_⟩
  letI := a.charts
  letI := b.charts
  letI := d.charts
  intro z
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  have hcomp := (hφ.contMDiffAt (hV.mem_nhds hx)).comp z (hd z)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(completedPullbackBasic_isOpen a b c p f V hV φ hφ hpf).mem_nhds
    (show z ∈ completedPullbackBasic a b c p f V φ from ⟨hx,hg⟩)] with w hw
  exact completedPullbackEvaluation_germ a b c p f w.1 w.2 φ hw.2

/-- The sheet through a discrete fibre point of a covering trivialization. -/
def liftGerm_trivialization_sheet {J : Type*} [TopologicalSpace J] [DiscreteTopology J]
    (t : Bundle.Trivialization J p.map) (i : J) : OpenPartialHomeomorph Y Z :=
  t.toOpenPartialHomeomorph.trans
    { toFun := fun z => z.1
      invFun := fun z => (z,i)
      source := t.baseSet ×ˢ ({i} : Set J)
      target := t.baseSet
      open_source := t.open_baseSet.prod (isOpen_discrete _)
      open_target := t.open_baseSet
      map_source' := fun _ h => h.1
      map_target' := fun _ h => ⟨h,rfl⟩
      left_inv' := fun _ h => Prod.ext rfl h.2.symm
      right_inv' := fun _ _ => rfl
      continuousOn_toFun := continuousOn_fst
      continuousOn_invFun := continuous_id.prodMk continuous_const |>.continuousOn }

/-- Every discrete sheet has the same target as the covering trivialization. -/
theorem liftGerm_trivialization_sheet_target {J : Type*} [TopologicalSpace J] [DiscreteTopology J]
    (t : Bundle.Trivialization J p.map) (i : J) :
    (liftGerm_trivialization_sheet b c p t i).target = t.baseSet := by
  ext z
  change (z ∈ t.baseSet ∧ (z,i) ∈ t.target) ↔ z ∈ t.baseSet
  simp only [t.mem_target,Prod.fst, and_self]

/-- The projection on a discrete sheet agrees with the covering map. -/
theorem liftGerm_trivialization_sheet_map {J : Type*} [TopologicalSpace J] [DiscreteTopology J]
    (t : Bundle.Trivialization J p.map) (i : J) (y : Y)
    (hy : y ∈ (liftGerm_trivialization_sheet b c p t i).source) :
    liftGerm_trivialization_sheet b c p t i y = p.map y :=
  t.proj_toFun y hy.1

/-- The sheets of a covering trivialization cover the inverse image of its base set. -/
theorem liftGerm_trivialization_sheet_cover {J : Type*} [TopologicalSpace J] [DiscreteTopology J]
    (t : Bundle.Trivialization J p.map) (y : Y) (hy : p.map y ∈ t.baseSet) :
    y ∈ (liftGerm_trivialization_sheet b c p t (t y).2).source := by
  have hys := t.mem_source.mpr hy
  refine ⟨hys,?_,rfl⟩
  change (t y).1 ∈ t.baseSet
  rw [show (t y).1 = p.map y from t.proj_toFun y hys]
  exact hy

/-- Different sheets of a covering trivialization are disjoint. -/
theorem liftGerm_trivialization_sheet_disjoint {J : Type*} [TopologicalSpace J] [DiscreteTopology J]
    (t : Bundle.Trivialization J p.map) : Pairwise (fun i j =>
      Disjoint (liftGerm_trivialization_sheet b c p t i).source
        (liftGerm_trivialization_sheet b c p t j).source) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hyi hyj
  exact hij (hyi.2.2.symm.trans hyj.2.2)

/-- The inverse maps of discrete covering sheets are holomorphic. -/
theorem liftGerm_trivialization_sheet_holomorphic {J : Type*} [TopologicalSpace J] [DiscreteTopology J]
    (t : Bundle.Trivialization J p.map) (i : J) :
    HolOn c.charts b.charts (liftGerm_trivialization_sheet b c p t i).symm t.baseSet := by
  letI := b.charts
  letI := c.charts
  rw [← liftGerm_trivialization_sheet_target b c p t i]
  apply liftGerm_curve_inverse b c
  apply p.holomorphic.contMDiffOn.congr
  intro y hy
  exact liftGerm_trivialization_sheet_map b c p t i y hy

/-- A complete, pairwise distinct family of lift germs over an open set gives an even covering. -/
theorem completedPullback_evenlyCovered_of_branches (x : X) (V : Set X) (hV : IsOpen V)
    (hx : x ∈ V) {I : Type*} [Nonempty I] (φ : I → X → Y)
    (hφ : ∀ i, HolOn a.charts b.charts (φ i) V)
    (hpf : ∀ i, EqOn (p.map ∘ φ i) f V)
    (hex : ∀ y ∈ V, ∀ g : LiftGerm a b c p f y, ∃ i, g.val = Filter.Germ.ofFun (φ i))
    (huniq : ∀ y ∈ V, ∀ i j, (Filter.Germ.ofFun (φ i) : Filter.Germ (𝓝 y) Y) =
      Filter.Germ.ofFun (φ j) → i = j) :
    IsEvenlyCovered (completedPullbackProjection a b c p f) x
      ((completedPullbackProjection a b c p f) ⁻¹' {x}) := by
  classical
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  let i₀ : I := Classical.choice inferInstance
  let z₀ := completedPullbackSection a b c p f V hV (φ i₀) (hφ i₀) (hpf i₀) ⟨x,hx⟩
  letI : Nonempty (CompletedPullback a b c p f) := ⟨z₀⟩
  let π := completedPullbackProjection a b c p f
  let S : I → Set (CompletedPullback a b c p f) :=
    fun i => completedPullbackBasic a b c p f V (φ i)
  have hopen (i : I) : IsOpen (S i) := completedPullbackBasic_isOpen a b c p f V hV (φ i) (hφ i) (hpf i)
  have hsurj (i : I) : Set.SurjOn π (S i) V := by
    intro y hy
    exact ⟨completedPullbackSection a b c p f V hV (φ i) (hφ i) (hpf i) ⟨y,hy⟩,⟨hy,rfl⟩,rfl⟩
  have hopeniff (i : I) {W : Set X} (hWV : W ⊆ V) :
      IsOpen W ↔ IsOpen (π ⁻¹' W ∩ S i) := by
    constructor
    · intro hW
      exact (hW.preimage (completedPullbackProjection_continuous a b c p f)).inter (hopen i)
    · intro hW
      have he : π '' (π ⁻¹' W ∩ S i) = W := by
        apply Set.Subset.antisymm
        · rintro _ ⟨z,hz,rfl⟩
          exact hz.1
        · intro y hy
          obtain ⟨z,hz,he⟩ := hsurj i (hWV hy)
          exact ⟨z,⟨by change π z ∈ W; rwa [he],hz⟩,he⟩
      rw [← he]
      exact completedPullbackProjection_isOpenMap a b c p f _ hW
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
    (fun i => completedPullbackProjection_injOn_basic a b c p f V (φ i)) hsurj hdisj hcov
  exact (IsEvenlyCovered.of_trivialization (t := e) hx).to_isEvenlyCovered_preimage

/-- The lift-germ projection evenly covers every point whose image is a regular value. -/
theorem completedPullback_evenlyCovered_regular (hf : Hol a.charts c.charts f)
    (x : X) (hx : f x ∉ p.branchValues) :
    IsEvenlyCovered (completedPullbackProjection a b c p f) x
      ((completedPullbackProjection a b c p f) ⁻¹' {x}) := by
  classical
  letI := a.charts
  letI := b.charts
  letI := c.charts
  have hc := curveBranchedCover_regular_covering b c p (f x) hx
  obtain ⟨y,hy⟩ := p.surjective (f x)
  let J := p.map ⁻¹' {f x}
  letI : Nonempty J := ⟨⟨y,hy⟩⟩
  letI : DiscreteTopology J := hc.1
  let t : Bundle.Trivialization J p.map := hc.toTrivialization
  let V : Set X := f ⁻¹' t.baseSet ∩ f ⁻¹' p.branchValuesᶜ
  have hV : IsOpen V := (t.open_baseSet.preimage hf.continuous).inter
    (p.closed.isOpen_compl.preimage hf.continuous)
  have hxV : x ∈ V := ⟨hc.mem_toTrivialization_baseSet,hx⟩
  let e : J → OpenPartialHomeomorph Y Z := fun i => liftGerm_trivialization_sheet b c p t i
  let φ : J → X → Y := fun i => (e i).symm ∘ f
  have htarget (i : J) {w : X} (hw : w ∈ V) : f w ∈ (e i).target := by
    rw [liftGerm_trivialization_sheet_target b c p t i]
    exact hw.1
  have hsource (i : J) {w : X} (hw : w ∈ V) : φ i w ∈ (e i).source :=
    (e i).map_target (htarget i hw)
  have hφ (i : J) : HolOn a.charts b.charts (φ i) V :=
    (liftGerm_trivialization_sheet_holomorphic b c p t i).comp hf.contMDiffOn (fun _ hw => hw.1)
  have hpf (i : J) : EqOn (p.map ∘ φ i) f V := by
    intro w hw
    exact (liftGerm_trivialization_sheet_map b c p t i (φ i w) (hsource i hw)).symm.trans
      ((e i).right_inv (htarget i hw))
  apply completedPullback_evenlyCovered_of_branches a b c p f x V hV hxV φ hφ hpf
  · intro w hw g
    let v := completedPullbackEvaluation a b c p f ⟨w,g⟩
    have hpv : p.map v = f w := completedPullbackEvaluation_over a b c p f ⟨w,g⟩
    let i : J := (t v).2
    have hv : v ∈ (e i).source := liftGerm_trivialization_sheet_cover b c p t v (by rw [hpv]; exact hw.1)
    let g' : LiftGerm a b c p f w := ⟨Filter.Germ.ofFun (φ i),V,hV,hw,φ i,rfl,hφ i,hpf i⟩
    have he : completedPullbackEvaluation a b c p f ⟨w,g'⟩ = v := by
      rw [completedPullbackEvaluation_germ a b c p f w g' (φ i) rfl]
      change (e i).symm (f w) = v
      rw [← hpv,← liftGerm_trivialization_sheet_map b c p t i v hv]
      exact (e i).left_inv hv
    have hg : g' = g := liftGerm_regular_injective a b c p f w hw.2 he
    exact ⟨i,congrArg Subtype.val hg.symm⟩
  · intro w hw i j he
    by_contra hij
    have hval : φ i w = φ j w := congrArg Filter.Germ.value he
    exact Set.disjoint_left.mp (liftGerm_trivialization_sheet_disjoint b c p t hij)
      (hsource i hw) (hval.symm ▸ hsource j hw)

/-- Complete, distinct analytic roots on a common coordinate disc evenly cover its center. -/
theorem completedPullback_evenlyCovered_root_disc (x : X) (d : CenteredCurveChart a x)
    (B : BranchDisc b c p.map (f x)) (ε : ℝ) (hε : 0 < ε)
    (hd : Metric.ball (0 : ℂ) ε ⊆ d.chart.target)
    (hft : ∀ w ∈ Metric.ball (0 : ℂ) ε, f (d.chart.symm w) ∈ B.target.chart.source)
    (R : ∀ i : B.Index, Fin (B.exponent i) → ℂ → ℂ)
    (hRa : ∀ i j, AnalyticOnNhd ℂ (R i j) (Metric.ball (0 : ℂ) ε))
    (hRt : ∀ i j, MapsTo (R i j) (Metric.ball (0 : ℂ) ε) (B.sheet i).target)
    (hRp : ∀ i j w, w ∈ Metric.ball (0 : ℂ) ε →
      R i j w ^ B.exponent i = B.target.chart (f (d.chart.symm w)))
    (hex : ∀ i w, w ∈ Metric.ball (0 : ℂ) ε → ∀ A : ℂ → ℂ, AnalyticAt ℂ A w →
      ((fun v => A v ^ B.exponent i) =ᶠ[𝓝 w] B.target.chart ∘ f ∘ d.chart.symm) →
      ∃ j, A =ᶠ[𝓝 w] R i j)
    (huniq : ∀ i w, w ∈ Metric.ball (0 : ℂ) ε → ∀ j k,
      R i j =ᶠ[𝓝 w] R i k → j = k) :
    IsEvenlyCovered (completedPullbackProjection a b c p f) x
      ((completedPullbackProjection a b c p f) ⁻¹' {x}) ∧ Nonempty (LiftGerm a b c p f x) := by
  classical
  let V : Set X := d.chart.source ∩ d.chart ⁻¹' Metric.ball (0 : ℂ) ε
  have hV : IsOpen V := d.chart.continuousOn.isOpen_inter_preimage d.chart.open_source Metric.isOpen_ball
  have hx : x ∈ V := ⟨d.mem_source,by change d.chart x ∈ Metric.ball 0 ε; rw [d.center]; exact Metric.mem_ball_self hε⟩
  have hfv : MapsTo f V B.target.chart.source := by
    intro w hw
    have hh := hft (d.chart w) hw.2
    rwa [d.chart.left_inv hw.1] at hh
  let J := (i : B.Index) × Fin (B.exponent i)
  obtain ⟨y,hy⟩ := p.surjective (f x)
  have hyB : y ∈ ⋃ i, (B.sheet i).source := by
    rw [← B.covered]
    change p.map y ∈ B.target.chart.source
    rw [hy]
    exact B.target.mem_source
  obtain ⟨i₀,hi₀⟩ := Set.mem_iUnion.mp hyB
  letI : Nonempty J := ⟨⟨i₀,⟨0,B.positive i₀⟩⟩⟩
  let φ : J → X → Y := fun j => (B.sheet j.1).symm ∘ R j.1 j.2 ∘ d.chart
  have hφ (j : J) : HolOn a.charts b.charts (φ j) V ∧ EqOn (p.map ∘ φ j) f V ∧
      MapsTo (φ j) V (B.sheet j.1).source :=
    liftGerm_branch_root_lift a b c p f x d B j.1 V (Metric.ball (0 : ℂ) ε) (R j.1 j.2)
      (fun _ hw => hw.1) (fun _ hw => hw.2) (hRa j.1 j.2) (hRt j.1 j.2) (hRp j.1 j.2) hfv
  let j₀ : J := ⟨i₀,⟨0,B.positive i₀⟩⟩
  refine ⟨?_,⟨⟨Filter.Germ.ofFun (φ j₀),V,hV,hx,φ j₀,rfl,(hφ j₀).1,(hφ j₀).2.1⟩⟩⟩
  apply completedPullback_evenlyCovered_of_branches a b c p f x V hV hx φ
    (fun j => (hφ j).1) (fun j => (hφ j).2.1)
  · intro w hw g
    let y := completedPullbackEvaluation a b c p f ⟨w,g⟩
    have hyB : y ∈ ⋃ i, (B.sheet i).source := by
      rw [← B.covered]
      change p.map y ∈ B.target.chart.source
      rw [completedPullbackEvaluation_over a b c p f ⟨w,g⟩]
      exact hfv hw
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hyB
    obtain ⟨A,hAa,hAp,hAg⟩ := liftGerm_branch_coordinates a b c p f x d B w hw.1 g i hi
    obtain ⟨j,hAj⟩ := hex i (d.chart w) hw.2 A hAa hAp
    refine ⟨⟨i,j⟩,hAg.trans ?_⟩
    apply Filter.Germ.coe_eq.mpr
    exact (hAj.comp_tendsto (d.chart.continuousAt hw.1)).fun_comp (B.sheet i).symm
  · intro w hw j k he
    rcases j with ⟨i,j⟩
    rcases k with ⟨l,k⟩
    have hv : φ ⟨i,j⟩ w = φ ⟨l,k⟩ w := congrArg Filter.Germ.value he
    have hil : i = l := by
      by_contra hil
      exact Set.disjoint_left.mp (B.disjoint hil) ((hφ ⟨i,j⟩).2.2 hw)
        (hv.symm ▸ (hφ ⟨l,k⟩).2.2 hw)
    subst l
    have hcoords := liftGerm_root_coordinate_injective a b c p f x d B i w hw.1 (R i j) (R i k)
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw.2) (hRt i j))
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw.2) (hRt i k)) (Filter.Germ.coe_eq.mp he)
    have hjk := huniq i (d.chart w) hw.2 j k hcoords
    cases hjk
    rfl

/-- Divisibility of every sheet exponent gives an even covering above a branch value. -/
theorem completedPullback_evenlyCovered_power (hf : Hol a.charts c.charts f)
    (x : X) (d : CenteredCurveChart a x) (B : BranchDisc b c p.map (f x))
    (m : ℕ) (hm : 0 < m) (horder : curveMultiplicity a c f x = m)
    (hdiv : ∀ i, B.exponent i ∣ m) :
    IsEvenlyCovered (completedPullbackProjection a b c p f) x
      ((completedPullbackProjection a b c p f) ⁻¹' {x}) ∧ Nonempty (LiftGerm a b c p f x) := by
  letI := a.charts
  letI := c.charts
  let F : ℂ → ℂ := B.target.chart ∘ f ∘ d.chart.symm
  have hF := liftGerm_chartExpression_analytic a c f hf x d B.target
  have ho : analyticOrderAt F 0 = m := (liftGerm_multiplicity_chart a c f hf x d B.target).symm.trans horder
  obtain ⟨δ,hδ,L,hL,hFl,hroots⟩ := liftGerm_divisible_power_roots hF m ho
  have hd0 : (0 : ℂ) ∈ d.chart.target := d.center ▸ d.chart.map_source d.mem_source
  have hdn : Tendsto d.chart.symm (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [liftGerm_chart_symm_zero a x d] using (d.chart.symm.continuousAt hd0).tendsto
  have hfn := hf.continuous.continuousAt.tendsto.comp hdn
  have hdom := Filter.inter_mem (d.chart.open_target.mem_nhds hd0)
    (hfn (B.target.chart.open_source.mem_nhds B.target.mem_source))
  obtain ⟨η,hη,hηsub⟩ := Metric.mem_nhds_iff.mp hdom
  let ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  have hεδ : Metric.ball (0 : ℂ) ε ⊆ Metric.ball 0 δ := Metric.ball_subset_ball (min_le_left δ η)
  have hεη : Metric.ball (0 : ℂ) ε ⊆ Metric.ball 0 η := Metric.ball_subset_ball (min_le_right δ η)
  have hd : Metric.ball (0 : ℂ) ε ⊆ d.chart.target := fun w hw => (hηsub (hεη hw)).1
  have hft : ∀ w ∈ Metric.ball (0 : ℂ) ε, f (d.chart.symm w) ∈ B.target.chart.source :=
    fun w hw => (hηsub (hεη hw)).2
  let Q : B.Index → ℂ → ℂ := fun i w => w^(m / B.exponent i) * Complex.exp (L w / B.exponent i)
  let ζ : B.Index → ℂ := fun i => Complex.exp (2 * Real.pi * Complex.I / B.exponent i)
  have hζ (i : B.Index) : IsPrimitiveRoot (ζ i) (B.exponent i) :=
    Complex.isPrimitiveRoot_exp _ (B.positive i).ne'
  have hQa (i : B.Index) : AnalyticOnNhd ℂ (Q i) (Metric.ball (0 : ℂ) ε) :=
    (hroots (B.exponent i) (B.positive i) (hdiv i)).1.mono hεδ
  have hQp (i : B.Index) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) : Q i w ^ B.exponent i = F w :=
    (hroots (B.exponent i) (B.positive i) (hdiv i)).2 w (hεδ hw)
  let R : ∀ i : B.Index, Fin (B.exponent i) → ℂ → ℂ := fun i j w => ζ i ^ j.val * Q i w
  have hRa (i : B.Index) (j : Fin (B.exponent i)) : AnalyticOnNhd ℂ (R i j) (Metric.ball (0 : ℂ) ε) :=
    fun w hw => analyticAt_const.mul (hQa i w hw)
  have hRp (i : B.Index) (j : Fin (B.exponent i)) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) :
      R i j w ^ B.exponent i = F w := by
    change (ζ i ^ j.val * Q i w) ^ B.exponent i = F w
    rw [mul_pow,pow_right_comm,(hζ i).pow_eq_one,one_pow,one_mul,hQp i w hw]
  have hRt (i : B.Index) (j : Fin (B.exponent i)) :
      MapsTo (R i j) (Metric.ball (0 : ℂ) ε) (B.sheet i).target := by
    intro w hw
    rw [B.sheet_target]
    apply liftGerm_root_mem_ball (B.positive i) (B.radius_positive i) (B.radius_power i) (hRp i j w hw)
    rw [← B.target.target]
    exact B.target.chart.map_source (hft w hw)
  have hFn (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) : ¬ F =ᶠ[𝓝 w] fun _ => 0 :=
    liftGerm_power_unit_nonzero hm (fun z hz => hFl z (hεδ hz)) hw
  have hQpe (i : B.Index) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ε) :
      (fun z => Q i z ^ B.exponent i) =ᶠ[𝓝 w] F :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) (hQp i · ·)
  apply completedPullback_evenlyCovered_root_disc a b c p f x d B ε hε hd hft R hRa hRt hRp
  · intro i w hw A hAa hAp
    obtain ⟨j,hj,_⟩ := liftGerm_analytic_root_unique (B.positive i) (hζ i) (hFn w hw)
      (hQa i w hw) hAa (hQpe i w hw) hAp
    exact ⟨j,hj⟩
  · intro i w hw j k he
    have hRn : ¬ Q i =ᶠ[𝓝 w] fun _ => 0 := by
      intro hz
      apply hFn w hw
      filter_upwards [hz,hQpe i w hw] with v hv hp
      simpa [hv,(B.positive i).ne'] using hp.symm
    exact liftGerm_root_germ_injective (hζ i) hRn j k he

/-- Evaluation along a continuous section of the germ projection is holomorphic. -/
theorem completedPullback_section_holomorphic (s : X → CompletedPullback a b c p f)
    (hs : Continuous s) (hπ : ∀ x, completedPullbackProjection a b c p f (s x) = x) :
    Hol a.charts b.charts (completedPullbackEvaluation a b c p f ∘ s) := by
  letI := a.charts
  letI := b.charts
  intro x
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := (s x).2.property
  have hxV : x ∈ V := hπ x ▸ hx
  apply (hφ.contMDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq
  have hB := (completedPullbackBasic_isOpen a b c p f V hV φ hφ hpf).mem_nhds
    (show s x ∈ completedPullbackBasic a b c p f V φ from ⟨hx,hg⟩)
  filter_upwards [hs.continuousAt hB] with w hw
  change completedPullbackEvaluation a b c p f (s w) = φ w
  exact (completedPullbackEvaluation_germ a b c p f (s w).1 (s w).2 φ hw.2).trans
    (congrArg φ (hπ w))

/-- A covering of lift germs gives a unique holomorphic lift from a simply connected curve. -/
theorem completedPullback_based_lift_of_covering [SimplyConnectedSpace X]
    (hf : Hol a.charts c.charts f)
    (hcov : IsCoveringMap (completedPullbackProjection a b c p f))
    (x₀ : X) (hx₀ : f x₀ ∉ p.branchValues) (y₀ : Y) (hy₀ : p.map y₀ = f x₀) :
    ∃! g : X → Y, Hol a.charts b.charts g ∧ p.map ∘ g = f ∧ g x₀ = y₀ := by
  letI := a.charts
  letI := b.charts
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  obtain ⟨g₀,hg₀⟩ := liftGerm_regular_surjective a b c p f hf x₀ hx₀ y₀ hy₀
  obtain ⟨s,hs,_⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X)
    x₀ (⟨x₀,g₀⟩ : CompletedPullback a b c p f) rfl
  have hπ (x : X) : completedPullbackProjection a b c p f (s x) = x := congrFun hs.2 x
  let g : X → Y := completedPullbackEvaluation a b c p f ∘ s
  have hg : Hol a.charts b.charts g := completedPullback_section_holomorphic a b c p f s s.continuous hπ
  have hpg : p.map ∘ g = f := by
    funext x
    exact (completedPullbackEvaluation_over a b c p f (s x)).trans (congrArg f (hπ x))
  have hgx : g x₀ = y₀ := by
    change completedPullbackEvaluation a b c p f (s x₀) = y₀
    rw [hs.1]
    exact hg₀
  refine ⟨g,⟨hg,hpg,hgx⟩,?_⟩
  intro k hk
  have hpk : EqOn (p.map ∘ k) f Set.univ := fun _ _ => congrFun hk.2.1 _
  let σ : X → CompletedPullback a b c p f := fun x =>
    completedPullbackSection a b c p f Set.univ isOpen_univ k hk.1.contMDiffOn hpk ⟨x,mem_univ x⟩
  have hσ : Continuous σ :=
    (completedPullbackSection_continuous a b c p f Set.univ isOpen_univ k hk.1.contMDiffOn hpk).comp
      (continuous_id.subtype_mk fun x => mem_univ x)
  have hσeval (x : X) : completedPullbackEvaluation a b c p f (σ x) = k x := rfl
  have hbase : completedPullbackProjection a b c p f ∘ σ =
      completedPullbackProjection a b c p f ∘ s := by
    funext x
    exact (hπ x).symm
  have hinit : σ x₀ = s x₀ := by
    rw [hs.1]
    change (⟨x₀,(σ x₀).2⟩ : CompletedPullback a b c p f) = ⟨x₀,g₀⟩
    apply congrArg (fun h : LiftGerm a b c p f x₀ => (⟨x₀,h⟩ : CompletedPullback a b c p f))
    apply liftGerm_regular_injective a b c p f x₀ hx₀
    exact (hσeval x₀).trans (hk.2.2.trans hg₀.symm)
  have he := hcov.eq_of_comp_eq hσ s.continuous hbase x₀ hinit
  funext x
  rw [← hσeval x,he]
  rfl

/-- The divisibility condition makes the completed germ projection a surjective covering. -/
theorem completedPullback_covering_surjective (hf : Hol a.charts c.charts f)
    (divides : ∀ x, f x ∈ p.branchValues → ∀ y, p.map y = f x →
      ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ curveMultiplicity a c f x = m ∧
        curveMultiplicity b c p.map y = r ∧ r ∣ m) :
    IsCoveringMap (completedPullbackProjection a b c p f) ∧
    Function.Surjective (completedPullbackProjection a b c p f) := by
  classical
  have hlocal (x : X) : IsEvenlyCovered (completedPullbackProjection a b c p f) x
      ((completedPullbackProjection a b c p f) ⁻¹' {x}) ∧ Nonempty (LiftGerm a b c p f x) := by
    by_cases hx : f x ∈ p.branchValues
    · let B := p.branchDisc (f x) hx
      obtain ⟨y,hy⟩ := p.surjective (f x)
      obtain ⟨m,r,hm,hr,hmult,_,_⟩ := divides x hx y hy
      let d := Classical.choice (centeredCurveChart_exists a x)
      apply completedPullback_evenlyCovered_power a b c p f hf x d B m hm hmult
      intro i
      obtain ⟨hsource,hmap⟩ := liftGerm_branchDisc_center b c p B i
      obtain ⟨m',r',hm',hr',hmult',hrmult,hdiv⟩ := divides x hx ((B.sheet i).symm 0) hmap
      have h0 : (0 : ℂ) ∈ (B.sheet i).target := by
        rw [B.sheet_target]
        exact Metric.mem_ball_self (B.radius_positive i)
      have hsheet := liftGerm_branchDisc_multiplicity b c p B i ((B.sheet i).symm 0)
        hsource ((B.sheet i).right_inv h0)
      have hmeq : m' = m := Nat.cast_injective (R := ℕ∞) (hmult'.symm.trans hmult)
      have hreq : r' = B.exponent i := Nat.cast_injective (R := ℕ∞) (hrmult.symm.trans hsheet)
      rwa [hmeq,hreq] at hdiv
    · obtain ⟨y,hy⟩ := p.surjective (f x)
      obtain ⟨g,hg⟩ := liftGerm_regular_surjective a b c p f hf x hx y hy
      exact ⟨completedPullback_evenlyCovered_regular a b c p f hf x hx,⟨g⟩⟩
  exact ⟨fun x => (hlocal x).1,fun x => ⟨⟨x,Classical.choice (hlocal x).2⟩,rfl⟩⟩

variable [T2Space X] [T2Space Y] [T2Space Z]
variable [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology Z]
variable [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z]
variable (hf : Hol a.charts c.charts f)
variable (hD : IsClosed (f ⁻¹' p.branchValues)) (hDd : DiscreteTopology (f ⁻¹' p.branchValues))
variable (divides : ∀ x, f x ∈ p.branchValues → ∀ y, p.map y = f x →
  ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ curveMultiplicity a c f x = m ∧
    curveMultiplicity b c p.map y = r ∧ r ∣ m)
include hf hD hDd divides
/-- The completed pullback is a Hausdorff unbranched covering with holomorphic projection and evaluation. -/
theorem completedPullback_unbranched :
    IsCoveringMap (completedPullbackProjection a b c p f) ∧
    Function.Surjective (completedPullbackProjection a b c p f) ∧
    T2Space (CompletedPullback a b c p f) ∧
    ∃ d : Atlas ℂ (CompletedPullback a b c p f),
      Hol d.charts a.charts (completedPullbackProjection a b c p f) ∧
      Hol d.charts b.charts (completedPullbackEvaluation a b c p f) ∧
      p.map ∘ completedPullbackEvaluation a b c p f = f ∘ completedPullbackProjection a b c p f := by
  obtain ⟨hcov,hsurj⟩ := completedPullback_covering_surjective a b c p f hf divides
  refine ⟨hcov,hsurj,?_,?_⟩
  · refine ⟨fun z w hne => ?_⟩
    by_cases he : completedPullbackProjection a b c p f z = completedPullbackProjection a b c p f w
    · exact hcov.isSeparatedMap z w he hne
    · obtain ⟨U,V,hU,hV,hz,hw,hdisj⟩ := t2_separation he
      exact ⟨_,_,hU.preimage hcov.continuous,hV.preimage hcov.continuous,hz,hw,hdisj.preimage _⟩
  · obtain ⟨d,hπ,heval⟩ := completedPullback_atlas a b c p f
    exact ⟨d,hπ,heval,funext (completedPullbackEvaluation_over a b c p f)⟩

/-- Evaluation identifies the germs over a regular point with the corresponding fibre. -/
theorem completedPullback_regular_fibre (x : X) (hx : f x ∉ p.branchValues) :
    Function.Bijective (fun g : LiftGerm a b c p f x =>
      (⟨completedPullbackEvaluation a b c p f ⟨x,g⟩,
        completedPullbackEvaluation_over a b c p f ⟨x,g⟩⟩ : {y : Y // p.map y = f x})) := by
  constructor
  · intro g h he
    exact liftGerm_regular_injective a b c p f x hx (congrArg Subtype.val he)
  · intro y
    obtain ⟨g,hg⟩ := liftGerm_regular_surjective a b c p f hf x hx y.val y.property
    exact ⟨g,Subtype.ext hg⟩

/-- Distinct lift germs remain distinct points in the completed pullback. -/
theorem completedPullback_distinct_branches (x : X) (g h : LiftGerm a b c p f x)
    (hgh : g.val ≠ h.val) : (⟨x,g⟩ : CompletedPullback a b c p f) ≠ ⟨x,h⟩ := by
  intro he
  exact hgh (congrArg Subtype.val ((Sigma.mk.inj_iff.mp he).2.eq))

/-- A regular initial value determines a unique holomorphic lift through a branched covering. -/
theorem branchedCover_unique_based_lift [SimplyConnectedSpace X]
    (x₀ : X) (hx₀ : f x₀ ∉ p.branchValues) (y₀ : Y) (hy₀ : p.map y₀ = f x₀) :
    ∃! g : X → Y, Hol a.charts b.charts g ∧ p.map ∘ g = f ∧ g x₀ = y₀ :=
  completedPullback_based_lift_of_covering a b c p f hf
    (completedPullback_covering_surjective a b c p f hf divides).1 x₀ hx₀ y₀ hy₀

end
end ComplexGeometry
end
