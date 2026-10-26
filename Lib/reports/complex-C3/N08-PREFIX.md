# Checked completed-pullback proof prefix

Historical checkpoint: C3-N08 is now complete in `BranchedCover.lean`.
The original checkpoint below is retained as implementation history and is
not the current implementation.

C3-N08 remains unfinished. C3-N07 is complete at `dee35a33`. No mathematical
or interface return is established for N08.

Updated 2026-10-24: 65 checked declarations, including 35 of 37 frozen outputs.
The regular-fibre bijection and distinct-branch theorem are proved with the
exact frozen instance and included-hypothesis context. Their 35 types match
the re-freeze consumer. All 65 declaration axiom sets are permitted.

The additional analytic lemmas construct simultaneous power roots on one disc,
classify equal analytic powers by a constant root of unity, bound root radii,
and prove that a locally injective holomorphic curve map has holomorphic
inverse. Regular germs are therefore uniquely determined by their value,
and every point of a regular fibre gives a germ. The earlier topology lemmas
prove open basic sections, their homeomorphisms to open base subsets,
continuous projection and evaluation, and local-homeomorphism projection.

Source and axiom probe: exit 0; zero axioms outside
`[propext, Classical.choice, Quot.sound]`. This is not a completed boundary.
No registered hypothesis was added. Source SHA-256: `bf478a0e7042970dfdefcb7313089f7ad956da8b1bbfb9a9e60639023434befd`.

Restore this code block to `Lib/Geometry/Complex/Surface/BranchedCover.lean`.
Remaining: the full covering theorem, its atlas and Hausdorff property, and
the global based lift. For the branch construction, relate the coordinate
orders to `curveMultiplicity`, use the common analytic logarithm for every
sheet exponent, and show that the resulting branches biject with all germs
throughout one base disc. The generic covering criterion and the chart-order
comparison are being developed in the uncommitted working draft.

```lean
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

variable [T2Space X] [T2Space Y] [T2Space Z]
variable [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology Z]
variable [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z]
variable (hf : Hol a.charts c.charts f)
variable (hD : IsClosed (f ⁻¹' p.branchValues)) (hDd : DiscreteTopology (f ⁻¹' p.branchValues))
variable (divides : ∀ x, f x ∈ p.branchValues → ∀ y, p.map y = f x →
  ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ curveMultiplicity a c f x = m ∧
    curveMultiplicity b c p.map y = r ∧ r ∣ m)
include hf hD hDd divides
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

end
end ComplexGeometry
end
```
