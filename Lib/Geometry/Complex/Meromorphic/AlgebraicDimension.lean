/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.PeriodBasics
import Lib.Geometry.Manifold.Instances.RiemannSphere
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient

/-!
# Meromorphic functions and algebraic dimension

On a complex manifold `X` modelled on `E`, a meromorphic representative is a holomorphic function
on a dense open set which is locally a quotient `a / b` of holomorphic functions with `b` nowhere
locally zero. Representatives agreeing on their common domain define the same meromorphic function.
On a connected manifold the meromorphic functions form a field containing `ℂ`, and the algebraic
dimension is its transcendence degree over `ℂ`. A nonconstant holomorphic map `f : X → ℙ¹` gives the
meromorphic function `f` itself, transcendental over `ℂ`, so that `ℂ(t) → ℳ(X)`, `t ↦ f`, is an
embedding and the algebraic dimension is at least one.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff
set_option autoImplicit false
namespace ComplexGeometry.Meromorphic
universe uE uX
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {X : Type uX} [TopologicalSpace X] (A : Atlas E X)

/-- A function on an open subset is holomorphic for the restricted complex structure. -/
def HolomorphicOnOpen (U : TopologicalSpace.Opens X) (f : U → ℂ) : Prop :=
  letI := A.charts
  Hol (inferInstance : ChartedSpace E U) complexCharts f

/-- A meromorphic representative: a holomorphic function on a dense open set which is locally a
quotient of holomorphic functions with nowhere locally vanishing denominator. -/
structure Representative where
  domain : TopologicalSpace.Opens X
  dense : Dense (domain : Set X)
  value : domain → ℂ
  holomorphic : HolomorphicOnOpen A domain value
  local_fraction : ∀ x : X, ∃ U : TopologicalSpace.Opens X, x ∈ U ∧
    ∃ a b : U → ℂ, HolomorphicOnOpen A U a ∧ HolomorphicOnOpen A U b ∧
      (∀ y : U, ¬ (b =ᶠ[𝓝 y] fun _ => 0)) ∧
      ∀ (y : U) (hy : y.val ∈ domain), b y * value ⟨y.val,hy⟩=a y

/-- Two representatives agree on their common domain. -/
def Same (r s : Representative A) : Prop :=
  ∀ (x : X) (hr : x ∈ r.domain) (hs : x ∈ s.domain), r.value ⟨x,hr⟩=s.value ⟨x,hs⟩

omit [FiniteDimensional ℂ E] in
variable {A} in
private theorem HolomorphicOnOpen.continuous {U : TopologicalSpace.Opens X} {f : U → ℂ}
    (hf : HolomorphicOnOpen A U f) : Continuous f := by
  let _ := A.charts
  exact ContMDiff.continuous (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, ℂ)) hf

/-- Two continuous functions on open sets which agree on a dense subset of their common domain
agree on the whole common domain. -/
private theorem agree_of_dense {U V : TopologicalSpace.Opens X} {f : U → ℂ} {g : V → ℂ}
    (hf : Continuous f) (hg : Continuous g) (S : Set X) (hS : Dense S)
    (h : ∀ (x : X) (_ : x ∈ S) (hU : x ∈ U) (hV : x ∈ V), f ⟨x,hU⟩=g ⟨x,hV⟩)
    (x : X) (hU : x ∈ U) (hV : x ∈ V) : f ⟨x,hU⟩=g ⟨x,hV⟩ := by
  let O := U ⊓ V
  let F : O → ℂ := fun y => f ⟨y.val,y.property.1⟩
  let G : O → ℂ := fun y => g ⟨y.val,y.property.2⟩
  have hF : Continuous F := hf.comp (continuous_subtype_val.subtype_mk _)
  have hG : Continuous G := hg.comp (continuous_subtype_val.subtype_mk _)
  have hd : Dense (Subtype.val ⁻¹' S : Set O) := hS.preimage O.isOpen.isOpenMap_subtype_val
  have he : F=G := hF.ext_on hd hG fun y hy => h y.val hy y.property.1 y.property.2
  exact congrFun he ⟨x,hU,hV⟩

omit [FiniteDimensional ℂ E] in
/-- Agreement on the common domain is an equivalence relation. -/
private theorem same_trans {r s t : Representative A} (hrs : Same A r s) (hst : Same A s t) :
    Same A r t := fun x hr ht =>
  agree_of_dense r.holomorphic.continuous t.holomorphic.continuous _ s.dense
    (fun y hy hyr hyt => (hrs y hyr hy).trans (hst y hy hyt)) x hr ht

/-- Representatives modulo agreement on the common domain. -/
def representativeSetoid : Setoid (Representative A) where
  r := Same A
  iseqv := ⟨fun _ _ _ _ => rfl,fun h x hs hr => (h x hr hs).symm,same_trans A⟩

/-- The meromorphic functions. -/
def FunctionField := Quotient (representativeSetoid A)

/-- The meromorphic function of a representative. -/
def classOf (r : Representative A) : FunctionField A := Quotient.mk (representativeSetoid A) r

theorem classOf_eq_iff (r s : Representative A) : classOf A r=classOf A s ↔ Same A r s :=
  Quotient.eq

omit [FiniteDimensional ℂ E] in
variable {A} in
private theorem holomorphic_const (U : TopologicalSpace.Opens X) (z : ℂ) :
    HolomorphicOnOpen A U (fun _ => z) := by
  let _ := A.charts
  exact contMDiff_const

private theorem const_not_eventually_zero {U : TopologicalSpace.Opens X} (y : U) :
    ¬ ((fun _ : U => (1:ℂ)) =ᶠ[𝓝 y] fun _ => 0) := by
  intro h
  obtain ⟨w,hw⟩ := h.exists
  exact one_ne_zero hw

/-- The constant meromorphic function. -/
def constantRepresentative (z : ℂ) : Representative A where
  domain := ⊤
  dense := by simp
  value := fun _ => z
  holomorphic := holomorphic_const _ z
  local_fraction := fun x => ⟨⊤,trivial,fun _ => z,fun _ => 1,holomorphic_const _ z,
    holomorphic_const _ 1,fun y => const_not_eventually_zero y,fun _ _ => one_mul z⟩

/-- A meromorphic function is represented on an open set by a holomorphic function. -/
def RepresentsOn (m : FunctionField A) (U : TopologicalSpace.Opens X) (f : U → ℂ) : Prop :=
  HolomorphicOnOpen A U f ∧ ∃ r : Representative A, classOf A r=m ∧
    ∀ (x : U) (hx : x.val ∈ r.domain), r.value ⟨x.val,hx⟩=f x

/-! ### Restriction and arithmetic of local functions -/

/-- The restriction of a function on an open set to a smaller open set. -/
private def res {U V : TopologicalSpace.Opens X} (h : V ≤ U) (f : U → ℂ) : V → ℂ :=
  fun y => f ⟨y.val,h y.property⟩

omit [FiniteDimensional ℂ E] in
variable {A} in
private theorem HolomorphicOnOpen.res {U V : TopologicalSpace.Opens X} (h : V ≤ U) {f : U → ℂ}
    (hf : HolomorphicOnOpen A U f) : HolomorphicOnOpen A V (res h f) := by
  let _ := A.charts
  exact (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 f).comp (contMDiff_inclusion h)

omit [FiniteDimensional ℂ E] in
variable {A} in
private theorem HolomorphicOnOpen.add {U : TopologicalSpace.Opens X} {f g : U → ℂ}
    (hf : HolomorphicOnOpen A U f) (hg : HolomorphicOnOpen A U g) :
    HolomorphicOnOpen A U (fun y => f y+g y) := by
  let _ := A.charts
  have hf' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 f := hf
  have hg' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 g := hg
  exact hf'.add hg'

omit [FiniteDimensional ℂ E] in
variable {A} in
private theorem HolomorphicOnOpen.mul {U : TopologicalSpace.Opens X} {f g : U → ℂ}
    (hf : HolomorphicOnOpen A U f) (hg : HolomorphicOnOpen A U g) :
    HolomorphicOnOpen A U (fun y => f y*g y) := by
  let _ := A.charts
  have hf' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 f := hf
  have hg' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 g := hg
  exact hf'.mul hg'

omit [FiniteDimensional ℂ E] in
variable {A} in
private theorem HolomorphicOnOpen.neg {U : TopologicalSpace.Opens X} {f : U → ℂ}
    (hf : HolomorphicOnOpen A U f) : HolomorphicOnOpen A U (fun y => -f y) := by
  let _ := A.charts
  have hf' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 f := hf
  exact hf'.neg

/-- A function nowhere locally zero stays so on a smaller open set. -/
private theorem res_not_zero {U V : TopologicalSpace.Opens X} (h : V ≤ U) {b : U → ℂ}
    (hb : ∀ y : U, ¬ (b =ᶠ[𝓝 y] fun _ => 0)) (y : V) : ¬ (res h b =ᶠ[𝓝 y] fun _ => 0) := by
  intro hy
  have he : IsOpenEmbedding (TopologicalSpace.Opens.inclusion h) :=
    IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal V.isOpen.isOpenEmbedding_subtypeVal
  apply hb (TopologicalSpace.Opens.inclusion h y)
  rw [← he.map_nhds_eq]
  exact hy

/-- A product of continuous functions nowhere locally zero is nowhere locally zero. -/
private theorem mul_not_zero {U : TopologicalSpace.Opens X} {b c : U → ℂ}
    (hb : Continuous b) (hb0 : ∀ y : U, ¬ (b =ᶠ[𝓝 y] fun _ => 0))
    (hc0 : ∀ y : U, ¬ (c =ᶠ[𝓝 y] fun _ => 0)) (y : U) :
    ¬ ((fun w => b w*c w) =ᶠ[𝓝 y] fun _ => 0) := by
  intro h
  obtain ⟨N,hN,hNo,hyN⟩ := mem_nhds_iff.1 h
  obtain ⟨z,hz,hzN⟩ := ((Filter.not_eventually.1 (hb0 y)).and_eventually
    (hNo.mem_nhds hyN)).exists
  apply hc0 z
  filter_upwards [hNo.mem_nhds hzN,hb.continuousAt.eventually_ne hz] with w hw1 hw2
  exact (mul_eq_zero.1 (hN hw1)).resolve_left hw2

/-! ### Sums, products and negatives of representatives -/

private def addRep (r s : Representative A) : Representative A where
  domain := r.domain ⊓ s.domain
  dense := r.dense.inter_of_isOpen_left s.dense r.domain.isOpen
  value := fun x => r.value ⟨x.val,x.property.1⟩+s.value ⟨x.val,x.property.2⟩
  holomorphic := (r.holomorphic.res inf_le_left).add (s.holomorphic.res inf_le_right)
  local_fraction := by
    intro x
    obtain ⟨U₁,hx₁,a₁,b₁,ha₁,hb₁,hz₁,he₁⟩ := r.local_fraction x
    obtain ⟨U₂,hx₂,a₂,b₂,ha₂,hb₂,hz₂,he₂⟩ := s.local_fraction x
    refine ⟨U₁ ⊓ U₂,⟨hx₁,hx₂⟩,fun y => res inf_le_left a₁ y*res inf_le_right b₂ y+
      res inf_le_right a₂ y*res inf_le_left b₁ y,fun y => res inf_le_left b₁ y*res inf_le_right b₂ y,
      ((ha₁.res _).mul (hb₂.res _)).add ((ha₂.res _).mul (hb₁.res _)),(hb₁.res _).mul (hb₂.res _),
      mul_not_zero (hb₁.res _).continuous (res_not_zero _ hz₁) (res_not_zero _ hz₂),?_⟩
    intro y hy
    have h1 := he₁ ⟨y.val,y.property.1⟩ hy.1
    have h2 := he₂ ⟨y.val,y.property.2⟩ hy.2
    simp only [res] at h1 h2 ⊢
    rw [← h1,← h2]
    ring

private def mulRep (r s : Representative A) : Representative A where
  domain := r.domain ⊓ s.domain
  dense := r.dense.inter_of_isOpen_left s.dense r.domain.isOpen
  value := fun x => r.value ⟨x.val,x.property.1⟩*s.value ⟨x.val,x.property.2⟩
  holomorphic := (r.holomorphic.res inf_le_left).mul (s.holomorphic.res inf_le_right)
  local_fraction := by
    intro x
    obtain ⟨U₁,hx₁,a₁,b₁,ha₁,hb₁,hz₁,he₁⟩ := r.local_fraction x
    obtain ⟨U₂,hx₂,a₂,b₂,ha₂,hb₂,hz₂,he₂⟩ := s.local_fraction x
    refine ⟨U₁ ⊓ U₂,⟨hx₁,hx₂⟩,fun y => res inf_le_left a₁ y*res inf_le_right a₂ y,
      fun y => res inf_le_left b₁ y*res inf_le_right b₂ y,(ha₁.res _).mul (ha₂.res _),
      (hb₁.res _).mul (hb₂.res _),
      mul_not_zero (hb₁.res _).continuous (res_not_zero _ hz₁) (res_not_zero _ hz₂),?_⟩
    intro y hy
    have h1 := he₁ ⟨y.val,y.property.1⟩ hy.1
    have h2 := he₂ ⟨y.val,y.property.2⟩ hy.2
    simp only [res] at h1 h2 ⊢
    rw [← h1,← h2]
    ring

private def negRep (r : Representative A) : Representative A where
  domain := r.domain
  dense := r.dense
  value := fun x => -r.value x
  holomorphic := r.holomorphic.neg
  local_fraction := by
    intro x
    obtain ⟨U,hx,a,b,ha,hb,hz,he⟩ := r.local_fraction x
    refine ⟨U,hx,fun y => -a y,b,ha.neg,hb,hz,fun y hy => ?_⟩
    change b y * -r.value ⟨y.val,hy⟩ = -a y
    rw [mul_neg,he y hy]

/-! ### The identity theorem -/

omit [FiniteDimensional ℂ E] in
/-- A holomorphic function on a convex open set which vanishes near one point vanishes: restrict
to the complex line through that point. -/
private theorem convex_identity {s : Set E} (hs : IsOpen s) (hc : Convex ℝ s) {G : E → ℂ}
    (hG : DifferentiableOn ℂ G s) {z₀ : E} (hz₀ : z₀ ∈ s) (h0 : G =ᶠ[𝓝 z₀] 0) {z : E}
    (hz : z ∈ s) : G z=0 := by
  let L : ℂ → E := fun t => z₀+t • (z-z₀)
  have hLd : Differentiable ℂ L := (differentiable_const z₀).add (differentiable_id.smul_const _)
  have hL : Continuous L := hLd.continuous
  let T := L ⁻¹' s
  have hT : IsOpen T := hs.preimage hL
  have hTc : Convex ℝ T := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have hz' : z₀=a • z₀+b • z₀ := by rw [← add_smul,hab,one_smul]
    have h : L (a • t₁+b • t₂)=a • L t₁+b • L t₂ := by
      simp only [L,add_smul,smul_add,smul_assoc]
      nth_rewrite 1 [hz']
      abel
    show L (a • t₁+b • t₂) ∈ s
    rw [h]
    exact hc ht₁ ht₂ ha hb hab
  have hφ : AnalyticOnNhd ℂ (G ∘ L) T :=
    (hG.comp hLd.differentiableOn (mapsTo_preimage _ _)).analyticOnNhd hT
  have hL0 : L 0=z₀ := by simp [L]
  have h0' : (G ∘ L) =ᶠ[𝓝 0] 0 := by
    have h := hL.tendsto 0
    rw [hL0] at h
    exact h.eventually h0
  have hT0 : (0:ℂ) ∈ T := by show L 0 ∈ s; rwa [hL0]
  have hT1 : (1:ℂ) ∈ T := by show L 1 ∈ s; simpa [L] using hz
  have := hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hTc.isPreconnected hT0 h0' hT1
  simpa [L] using this

omit [FiniteDimensional ℂ E] in
/-- A holomorphic function which is locally zero at points arbitrarily close to a point of its
domain is locally zero there. -/
private theorem identity_at {U : TopologicalSpace.Opens X} {g : X → ℂ}
    (hg : letI := A.charts; ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 g U) {y : X} (hyU : y ∈ U)
    (hy : ∀ N ∈ 𝓝 y, ∃ z ∈ N, g =ᶠ[𝓝 z] 0) : g =ᶠ[𝓝 y] 0 := by
  let _ := A.charts
  have _ := A.manifold
  let c := chartAt E y
  let S := c.source ∩ (U : Set X)
  have hSsub : S ⊆ (extChartAt 𝓘(ℂ, E) y).source := by
    rw [extChartAt_source]; exact inter_subset_left
  have hd := (contMDiffOn_iff_of_subset_source' (x := y) (y := (0:ℂ)) hSsub
    (by simp only [extChartAt_source,chartAt_self_eq,OpenPartialHomeomorph.refl_source]; exact mapsTo_univ _ _)).1
    (hg.mono inter_subset_right)
  simp only [extChartAt_coe,extChartAt_coe_symm,chartAt_self_eq,OpenPartialHomeomorph.refl_apply,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,CompTriple.comp_eq] at hd
  have hT : IsOpen (c '' S) := c.isOpen_image_of_subset_source (c.open_source.inter U.isOpen)
    inter_subset_left
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.1 hT (c y) ⟨y,⟨mem_chart_source E y,hyU⟩,rfl⟩
  let N := c.source ∩ c ⁻¹' Metric.ball (c y) ε
  have hN : N ∈ 𝓝 y := (c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball).mem_nhds
    ⟨mem_chart_source E y,Metric.mem_ball_self hε⟩
  obtain ⟨z,hzN,hz⟩ := hy N hN
  have hG : DifferentiableOn ℂ (g ∘ c.symm) (Metric.ball (c y) ε) :=
    (hd.differentiableOn one_ne_zero).mono hB
  have hz0 : (g ∘ c.symm) =ᶠ[𝓝 (c z)] 0 := by
    have hcz : c.symm (c z)=z := c.left_inv hzN.1
    have ht : ContinuousAt c.symm (c z) := c.continuousAt_symm (c.map_source hzN.1)
    exact ht.eventually (by rwa [hcz])
  filter_upwards [hN] with w hw
  have := convex_identity Metric.isOpen_ball (convex_ball _ _) hG hzN.2 hz0 hw.2
  simpa [c.left_inv hw.1] using this

/-! ### Local functions as functions on `X` -/

/-- A function on an open set, extended by zero. -/
private def ext {U : TopologicalSpace.Opens X} (f : U → ℂ) : X → ℂ := by
  classical
  exact fun x => if h : x ∈ U then f ⟨x,h⟩ else 0

private theorem ext_apply {U : TopologicalSpace.Opens X} (f : U → ℂ) (x : U) : ext f x=f x := by
  unfold ext
  rw [dif_pos x.property]

omit [FiniteDimensional ℂ E] in
variable {A} in
private theorem ext_holomorphic {U : TopologicalSpace.Opens X} {f : U → ℂ}
    (hf : HolomorphicOnOpen A U f) : letI := A.charts; ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (ext f) U := by
  let _ := A.charts
  have _ := A.manifold
  have h : (fun x : U => ext f x)=f := funext (ext_apply f)
  exact (ComplexManifold.holomorphic_on_open_iff U (ext f)).2 (by rw [h]; exact hf)

private theorem ext_continuousOn {U : TopologicalSpace.Opens X} {f : U → ℂ} (hf : Continuous f) :
    ContinuousOn (ext f) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (U : Set X).domRestrict (ext f)=f := funext (ext_apply f)
  rw [h]; exact hf

private theorem ext_eventually {U : TopologicalSpace.Opens X} (f : U → ℂ) (y : U) :
    (f =ᶠ[𝓝 y] fun _ => 0) ↔ ext f =ᶠ[𝓝 y.val] 0 := by
  rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq,Filter.EventuallyEq,Filter.EventuallyEq,
    Filter.eventually_map]
  simp only [ext_apply,Pi.zero_apply]
  exact Iff.rfl

/-- A function continuous at a point which vanishes on a dense set near the point vanishes there. -/
private theorem zero_of_dense_zero {g : X → ℂ} {y : X} (hg : ContinuousAt g y) {S : Set X}
    (hS : Dense S) {O : Set X} (hO : IsOpen O) (hyO : y ∈ O) (h : ∀ w ∈ O, w ∈ S → g w=0) :
    g y=0 := by
  by_contra hne
  have h1 : ∀ᶠ w in 𝓝 y, w ∈ O := hO.mem_nhds hyO
  obtain ⟨w,hwS,hwO,hw⟩ := ((mem_closure_iff_frequently.1 (hS.closure_eq ▸ mem_univ y)).and_eventually
    (h1.and (hg.eventually_ne hne))).exists
  exact hw (h w hwO hwS)

/-! ### Representatives which do not vanish identically -/

omit [FiniteDimensional ℂ E] in
/-- On a connected manifold, a representative of a nonzero meromorphic function vanishes on no
neighbourhood of any point. -/
private theorem not_locally_zero [ConnectedSpace X] (r : Representative A)
    (hr : ¬ Same A r (constantRepresentative A 0)) (x : X) :
    ¬ ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ r.domain, r.value ⟨y,hy⟩=0 := by
  intro hx
  let W := {x : X | ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ r.domain, r.value ⟨y,hy⟩=0}
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun x hx => hx.eventually_nhds
  have hvc := ext_continuousOn r.holomorphic.continuous
  have hWc : IsClosed W := by
    refine closure_subset_iff_isClosed.1 fun x hx => ?_
    obtain ⟨U,hxU,a,b,ha,hb,hz,he⟩ := r.local_fraction x
    have hac := ext_continuousOn ha.continuous
    -- the numerator is locally zero at points of `W` in `U`, hence at `x`
    have ha0 : ext a =ᶠ[𝓝 x] 0 := by
      refine identity_at A (ext_holomorphic ha) hxU fun N hN => ?_
      obtain ⟨z,⟨hzN,hzU⟩,hzW⟩ := mem_closure_iff_nhds.1 hx (N ∩ U)
        (Filter.inter_mem hN (U.isOpen.mem_nhds hxU))
      obtain ⟨O,hOP,hOo,hzO⟩ := mem_nhds_iff.1 (Filter.inter_mem hzW (U.isOpen.mem_nhds hzU))
      refine ⟨z,hzN,Filter.eventually_of_mem (hOo.mem_nhds hzO) fun w hw => ?_⟩
      refine zero_of_dense_zero (hac.continuousAt (U.isOpen.mem_nhds (hOP hw).2)) r.dense hOo hw
        fun w' hw' hw'd => ?_
      have h1 := he ⟨w',(hOP hw').2⟩ hw'd
      rw [(hOP hw').1 hw'd,mul_zero] at h1
      rw [ext_apply a ⟨w',(hOP hw').2⟩]
      exact h1.symm
    obtain ⟨N,hNa,hNo,hxN⟩ := mem_nhds_iff.1 (Filter.inter_mem ha0 (U.isOpen.mem_nhds hxU))
    refine Filter.eventually_of_mem (hNo.mem_nhds hxN) fun y hy hyd => ?_
    by_contra hv
    -- where the value does not vanish the denominator vanishes
    let O := (r.domain : Set X) ∩ ext r.value ⁻¹' {0}ᶜ
    have hO : IsOpen (N ∩ O) := hNo.inter (hvc.isOpen_inter_preimage r.domain.isOpen isOpen_compl_singleton)
    have hyv : y ∈ ext r.value ⁻¹' {0}ᶜ := by
      simp only [mem_preimage,mem_compl_iff,mem_singleton_iff,ext_apply r.value ⟨y,hyd⟩]
      exact hv
    have hyO : y ∈ N ∩ O := ⟨hy,hyd,hyv⟩
    apply hz ⟨y,(hNa hy).2⟩
    rw [ext_eventually]
    refine Filter.eventually_of_mem (hO.mem_nhds hyO) fun w hw => ?_
    have hwU : w ∈ U := (hNa hw.1).2
    have h1 := he ⟨w,hwU⟩ hw.2.1
    have h2 : a ⟨w,hwU⟩=0 := by rw [← ext_apply a ⟨w,hwU⟩]; exact (hNa hw.1).1
    have h3 : r.value ⟨w,hw.2.1⟩ ≠ 0 := by
      have := hw.2.2
      simp only [mem_preimage,mem_compl_iff,mem_singleton_iff,ext_apply r.value ⟨w,hw.2.1⟩] at this
      exact this
    rw [h2] at h1
    rw [ext_apply b ⟨w,hwU⟩]
    exact (mul_eq_zero.1 h1).resolve_right h3
  have hW : W=univ := IsClopen.eq_univ ⟨hWc,hWo⟩ ⟨x,hx⟩
  apply hr
  intro y hy _
  have : y ∈ W := hW ▸ mem_univ y
  exact this.self_of_nhds hy

omit [FiniteDimensional ℂ E] in
/-- A representative of a nonzero meromorphic function is nonzero arbitrarily close to every point. -/
private theorem value_frequently_ne [ConnectedSpace X] (r : Representative A)
    (hr : ¬ Same A r (constantRepresentative A 0)) (x : X) :
    ∃ᶠ y in 𝓝 x, ∃ hy : y ∈ r.domain, r.value ⟨y,hy⟩ ≠ 0 := by
  intro h
  apply not_locally_zero A r hr x
  filter_upwards [h] with y hy hyd
  by_contra hne
  exact hy ⟨hyd,hne⟩

/-- The open set where a representative does not vanish. -/
private def invDomain (r : Representative A) : TopologicalSpace.Opens X :=
  ⟨{x | ∃ hx : x ∈ r.domain, r.value ⟨x,hx⟩ ≠ 0},by
    have h : {x | ∃ hx : x ∈ r.domain, r.value ⟨x,hx⟩ ≠ 0}=
        (r.domain : Set X) ∩ ext r.value ⁻¹' {0}ᶜ := by
      ext x
      constructor
      · rintro ⟨hx,hv⟩
        refine ⟨hx,?_⟩
        simp only [mem_preimage,mem_compl_iff,mem_singleton_iff,ext_apply r.value ⟨x,hx⟩]
        exact hv
      · rintro ⟨hx,hv⟩
        refine ⟨hx,?_⟩
        simpa only [mem_preimage,mem_compl_iff,mem_singleton_iff,ext_apply r.value ⟨x,hx⟩] using hv
    rw [h]
    exact (ext_continuousOn r.holomorphic.continuous).isOpen_inter_preimage r.domain.isOpen
      isOpen_compl_singleton⟩

omit [FiniteDimensional ℂ E] in
/-- Where the numerator of a local fraction vanishes and the value does not, the denominator
vanishes. -/
private theorem denominator_zero (r : Representative A) {U : TopologicalSpace.Opens X}
    {a b : U → ℂ} (he : ∀ (y : U) (hy : y.val ∈ r.domain), b y * r.value ⟨y.val,hy⟩=a y)
    {N : Set X} (hNo : IsOpen N) (hN : N ⊆ {x | ext a x=0} ∩ U) {w : X} (hwN : w ∈ N)
    (hwd : w ∈ r.domain) (hv : r.value ⟨w,hwd⟩ ≠ 0) : ext b =ᶠ[𝓝 w] 0 := by
  have hvc := ext_continuousOn r.holomorphic.continuous
  let O := N ∩ ((r.domain : Set X) ∩ ext r.value ⁻¹' {0}ᶜ)
  have hO : IsOpen O := hNo.inter (hvc.isOpen_inter_preimage r.domain.isOpen isOpen_compl_singleton)
  have hwv : w ∈ ext r.value ⁻¹' {0}ᶜ := by
    simp only [mem_preimage,mem_compl_iff,mem_singleton_iff,ext_apply r.value ⟨w,hwd⟩]
    exact hv
  refine Filter.eventually_of_mem (hO.mem_nhds ⟨hwN,hwd,hwv⟩) fun w' hw' => ?_
  have hwU : w' ∈ U := (hN hw'.1).2
  have h1 := he ⟨w',hwU⟩ hw'.2.1
  have h2 : a ⟨w',hwU⟩=0 := by rw [← ext_apply a ⟨w',hwU⟩]; exact (hN hw'.1).1
  have h3 : r.value ⟨w',hw'.2.1⟩ ≠ 0 := by
    have := hw'.2.2
    simp only [mem_preimage,mem_compl_iff,mem_singleton_iff,ext_apply r.value ⟨w',hw'.2.1⟩] at this
    exact this
  rw [h2] at h1
  rw [Pi.zero_apply,ext_apply b ⟨w',hwU⟩]
  exact (mul_eq_zero.1 h1).resolve_right h3

/-- The inverse of a representative of a nonzero meromorphic function. -/
private def invRep [ConnectedSpace X] (r : Representative A)
    (hr : ¬ Same A r (constantRepresentative A 0)) : Representative A where
  domain := invDomain A r
  dense := by
    refine dense_iff_inter_open.2 fun O hO ⟨x,hxO⟩ => ?_
    obtain ⟨y,hy,hyO⟩ := ((value_frequently_ne A r hr x).and_eventually (hO.mem_nhds hxO)).exists
    exact ⟨y,hyO,hy⟩
  value := fun x => (r.value ⟨x.val,x.property.fst⟩)⁻¹
  holomorphic := by
    have hle : invDomain A r ≤ r.domain := fun x hx => hx.fst
    have h1 := r.holomorphic.res hle
    let _ := A.charts
    have h1' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (res hle r.value) := h1
    exact h1'.inv₀ fun x => x.property.snd
  local_fraction := by
    intro x
    obtain ⟨U,hxU,a,b,ha,hb,hz,he⟩ := r.local_fraction x
    refine ⟨U,hxU,b,a,hb,ha,fun y hy0 => ?_,fun y hy => ?_⟩
    · apply not_locally_zero A r hr y.val
      rw [ext_eventually] at hy0
      obtain ⟨N,hN,hNo,hyN⟩ := mem_nhds_iff.1 (Filter.inter_mem hy0 (U.isOpen.mem_nhds y.property))
      filter_upwards [hNo.mem_nhds hyN] with w hw hwd
      by_contra hv
      apply hz ⟨w,(hN hw).2⟩
      rw [ext_eventually]
      exact denominator_zero A r he hNo hN hw hwd hv
    · change a y * (r.value ⟨y.val,hy.fst⟩)⁻¹=b y
      rw [← he y hy.fst,mul_assoc,mul_inv_cancel₀ hy.snd,mul_one]

/-! ### The field of meromorphic functions -/

private def fAdd : FunctionField A → FunctionField A → FunctionField A :=
  Quotient.map₂ (addRep A) fun _ _ hr _ _ hs x h h' => by
    change _+_=_+_
    rw [hr x h.1 h'.1,hs x h.2 h'.2]

private def fMul : FunctionField A → FunctionField A → FunctionField A :=
  Quotient.map₂ (mulRep A) fun _ _ hr _ _ hs x h h' => by
    change _*_=_*_
    rw [hr x h.1 h'.1,hs x h.2 h'.2]

private def fNeg : FunctionField A → FunctionField A :=
  Quotient.map (negRep A) fun _ _ hr x h h' => congrArg (fun z : ℂ => -z) (hr x h h')

open Classical in
private def fInv [ConnectedSpace X] : FunctionField A → FunctionField A :=
  Quotient.lift (fun r => if h : Same A r (constantRepresentative A 0) then
      classOf A (constantRepresentative A 0) else classOf A (invRep A r h)) fun r r' hrr' => by
    by_cases h : Same A r (constantRepresentative A 0)
    · have h' : Same A r' (constantRepresentative A 0) :=
        same_trans A (fun x hx hx' => (hrr' x hx' hx).symm) h
      simp only [dif_pos h,dif_pos h']
    · have h' : ¬ Same A r' (constantRepresentative A 0) := fun h' => h (same_trans A hrr' h')
      simp only [dif_neg h,dif_neg h']
      refine Quotient.sound fun x hx hx' => ?_
      change (r.value ⟨x,hx.fst⟩)⁻¹=(r'.value ⟨x,hx'.fst⟩)⁻¹
      rw [hrr' x hx.fst hx'.fst]

omit [FiniteDimensional ℂ E] in
private theorem fInv_mk [ConnectedSpace X] (r : Representative A)
    (h : ¬ Same A r (constantRepresentative A 0)) :
    fInv A (classOf A r)=classOf A (invRep A r h) := by
  classical
  change (if h : Same A r (constantRepresentative A 0) then _ else _)=_
  rw [dif_neg h]

/-- The meromorphic functions on a connected complex manifold form a field. -/
instance functionField [ConnectedSpace X] [FiniteDimensional ℂ E] : Field (FunctionField A) :=
  letI : Zero (FunctionField A) := ⟨classOf A (constantRepresentative A 0)⟩
  letI : One (FunctionField A) := ⟨classOf A (constantRepresentative A 1)⟩
  letI : Add (FunctionField A) := ⟨fAdd A⟩
  letI : Mul (FunctionField A) := ⟨fMul A⟩
  letI : Neg (FunctionField A) := ⟨fNeg A⟩
  letI : Inv (FunctionField A) := ⟨fInv A⟩
  { nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      exact Quotient.sound fun x _ _ => by change (_+_)+_=_+(_+_); ring
    zero_add := by
      rintro ⟨a⟩
      exact Quotient.sound fun x _ _ => by change (0:ℂ)+_=_; ring
    add_zero := by
      rintro ⟨a⟩
      exact Quotient.sound fun x _ _ => by change _+(0:ℂ)=_; ring
    add_comm := by
      rintro ⟨a⟩ ⟨b⟩
      exact Quotient.sound fun x _ _ => by change _+_=_+_; ring
    neg_add_cancel := by
      rintro ⟨a⟩
      exact Quotient.sound fun x _ _ => neg_add_cancel _
    mul_assoc := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      exact Quotient.sound fun x _ _ => by change (_*_)*_=_*(_*_); ring
    one_mul := by
      rintro ⟨a⟩
      exact Quotient.sound fun x _ _ => by change (1:ℂ)*_=_; ring
    mul_one := by
      rintro ⟨a⟩
      exact Quotient.sound fun x _ _ => by change _*(1:ℂ)=_; ring
    zero_mul := by
      rintro ⟨a⟩
      exact Quotient.sound fun x _ _ => by change (0:ℂ)*_=0; ring
    mul_zero := by
      rintro ⟨a⟩
      exact Quotient.sound fun x _ _ => by change _*(0:ℂ)=0; ring
    left_distrib := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      exact Quotient.sound fun x _ _ => by change _*(_+_)=_*_+_*_; ring
    right_distrib := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      exact Quotient.sound fun x _ _ => by change (_+_)*_=_*_+_*_; ring
    mul_comm := by
      rintro ⟨a⟩ ⟨b⟩
      exact Quotient.sound fun x _ _ => by change _*_=_*_; ring
    exists_pair_ne := by
      refine ⟨classOf A (constantRepresentative A 0),classOf A (constantRepresentative A 1),fun h => ?_⟩
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      have := (classOf_eq_iff A _ _).1 h x trivial trivial
      exact zero_ne_one this
    mul_inv_cancel := by
      rintro ⟨a⟩ ha
      have h : ¬ Same A a (constantRepresentative A 0) := fun h => ha (Quotient.sound h)
      change fMul A (classOf A a) (fInv A (classOf A a))=classOf A (constantRepresentative A 1)
      rw [fInv_mk A a h]
      exact Quotient.sound fun x hx _ => by
        change a.value ⟨x,hx.1⟩*(a.value ⟨x,hx.2.fst⟩)⁻¹=1
        exact mul_inv_cancel₀ hx.2.snd
    inv_zero := by
      change fInv A (classOf A (constantRepresentative A 0))=classOf A (constantRepresentative A 0)
      exact dif_pos fun _ _ _ => rfl
    nnqsmul := _
    qsmul := _ }

variable [ConnectedSpace X]

/-- The constants as meromorphic functions. -/
private def constantHom : ℂ →+* FunctionField A where
  toFun z := classOf A (constantRepresentative A z)
  map_one' := rfl
  map_mul' _ _ := Quotient.sound fun _ _ _ => rfl
  map_zero' := rfl
  map_add' _ _ := Quotient.sound fun _ _ _ => rfl

/-- The meromorphic functions form a `ℂ`-algebra through the constants. -/
instance functionFieldAlgebra : Algebra ℂ (FunctionField A) := (constantHom A).toAlgebra

theorem algebraMap_eq_constant (z : ℂ) :
    algebraMap ℂ (FunctionField A) z=classOf A (constantRepresentative A z) := rfl

theorem add_representation (r s : Representative A) :
    ∃ t : Representative A, t.domain=r.domain ⊓ s.domain ∧
      (∀ (x : X) (ht : x ∈ t.domain) (hr : x ∈ r.domain) (hs : x ∈ s.domain),
        t.value ⟨x,ht⟩=r.value ⟨x,hr⟩+s.value ⟨x,hs⟩) ∧
      classOf A t=classOf A r+classOf A s :=
  ⟨addRep A r s,rfl,fun _ _ _ _ => rfl,rfl⟩

theorem mul_representation (r s : Representative A) :
    ∃ t : Representative A, t.domain=r.domain ⊓ s.domain ∧
      (∀ (x : X) (ht : x ∈ t.domain) (hr : x ∈ r.domain) (hs : x ∈ s.domain),
        t.value ⟨x,ht⟩=r.value ⟨x,hr⟩*s.value ⟨x,hs⟩) ∧
      classOf A t=classOf A r*classOf A s :=
  ⟨mulRep A r s,rfl,fun _ _ _ _ => rfl,rfl⟩

theorem neg_representation (r : Representative A) :
    ∃ t : Representative A, t.domain=r.domain ∧
      (∀ (x : X) (ht : x ∈ t.domain) (hr : x ∈ r.domain),
        t.value ⟨x,ht⟩= -r.value ⟨x,hr⟩) ∧
      classOf A t= -classOf A r :=
  ⟨negRep A r,rfl,fun _ _ _ => rfl,rfl⟩

theorem inv_representation (r : Representative A) (hr : classOf A r ≠ 0) :
    ∃ t : Representative A,
      (t.domain : Set X)={x | ∃ hx : x ∈ r.domain, r.value ⟨x,hx⟩ ≠ 0} ∧
      (∀ (x : X) (ht : x ∈ t.domain) (hx : x ∈ r.domain),
        t.value ⟨x,ht⟩=(r.value ⟨x,hx⟩)⁻¹) ∧
      classOf A t=(classOf A r)⁻¹ := by
  have h : ¬ Same A r (constantRepresentative A 0) := fun h => hr (Quotient.sound h)
  exact ⟨invRep A r h,rfl,fun _ _ _ => rfl,(fInv_mk A r h).symm⟩

/-- The algebraic dimension: the transcendence degree of the meromorphic functions over `ℂ`. -/
def algebraicDimension : Cardinal := Algebra.trdeg ℂ (FunctionField A)

/-! ### The meromorphic function of a map to the sphere -/

/-- The finite chart of the sphere. -/
private abbrev finiteChart : OpenPartialHomeomorph RiemannSphere ℂ :=
  (RiemannSphere.standardCharts.parametrization false).symm

/-- The chart of the sphere at infinity. -/
private abbrev infinityChart : OpenPartialHomeomorph RiemannSphere ℂ :=
  (RiemannSphere.standardCharts.parametrization true).symm

private theorem finiteChart_maximal :
    finiteChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω RiemannSphere :=
  IsManifold.subset_maximalAtlas (Set.mem_range_self false)

private theorem infinityChart_maximal :
    infinityChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω RiemannSphere :=
  IsManifold.subset_maximalAtlas (Set.mem_range_self true)

private theorem finiteChart_coe (z : ℂ) : finiteChart (z : RiemannSphere)=z :=
  TwoAffineCharts.parametrization_symm_apply _ false z

private theorem finiteChart_source {w : RiemannSphere} (hw : w ≠ OnePoint.infty) :
    w ∈ finiteChart.source := by
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.1 hw
  rw [OpenPartialHomeomorph.symm_source,TwoAffineCharts.parametrization_target]
  exact ⟨z,rfl⟩

private theorem infinityChart_infty : infinityChart (OnePoint.infty : RiemannSphere)=0 := by
  have h : RiemannSphere.standardCharts.affineMap true 0=(OnePoint.infty : RiemannSphere) :=
    RiemannSphere.infinityParametrization_zero
  rw [← h]
  exact TwoAffineCharts.parametrization_symm_apply _ true 0

private theorem infinityChart_infty_mem : (OnePoint.infty : RiemannSphere) ∈ infinityChart.source := by
  rw [OpenPartialHomeomorph.symm_source,TwoAffineCharts.parametrization_target]
  exact ⟨0,RiemannSphere.infinityParametrization_zero⟩

private theorem infinityChart_coe {z : ℂ} (hz : (z : RiemannSphere) ∈ infinityChart.source) :
    z ≠ 0 ∧ infinityChart (z : RiemannSphere)=z⁻¹ := by
  rw [OpenPartialHomeomorph.symm_source,TwoAffineCharts.parametrization_target] at hz
  obtain ⟨w,hw⟩ := hz
  change RiemannSphere.infinityParametrization w=_ at hw
  by_cases hw0 : w=0
  · rw [hw0,RiemannSphere.infinityParametrization_zero] at hw
    exact absurd hw.symm (OnePoint.coe_ne_infty z)
  · rw [RiemannSphere.infinityParametrization_of_ne hw0] at hw
    have hz : z=w⁻¹ := (OnePoint.coe_injective hw).symm
    refine ⟨by rw [hz]; exact inv_ne_zero hw0,?_⟩
    have h : RiemannSphere.standardCharts.affineMap true w=(z : RiemannSphere) := by
      change RiemannSphere.infinityParametrization w=_
      rw [RiemannSphere.infinityParametrization_of_ne hw0,← hz]
    rw [← h,TwoAffineCharts.parametrization_symm_apply,hz,inv_inv]

private theorem infinityChart_eq_zero {w : RiemannSphere} (hw : w ∈ infinityChart.source)
    (h0 : infinityChart w=0) : w=OnePoint.infty := by
  rw [← infinityChart.left_inv hw,← infinityChart.left_inv infinityChart_infty_mem,h0,
    infinityChart_infty]

omit [FiniteDimensional ℂ E] [ConnectedSpace X] in
variable {A} in
private theorem chart_comp_holomorphic {f : X → RiemannSphere}
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    {c : OpenPartialHomeomorph RiemannSphere ℂ} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω RiemannSphere) :
    letI := A.charts; ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (fun x => c (f x)) (f ⁻¹' c.source) := by
  let _ := A.charts
  have hf' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) 1 f := hf
  exact ((contMDiffOn_of_mem_maximalAtlas hc).of_le le_top).comp hf'.contMDiffOn fun x hx => hx

omit [FiniteDimensional ℂ E] in
/-- A nonconstant holomorphic map to the sphere is infinite on no open set. -/
private theorem sphere_not_locally_infty {f : X → RiemannSphere}
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    (hn : ∃ x y, f x ≠ f y) (x : X) : ¬ ∀ᶠ y in 𝓝 x, f y=OnePoint.infty := by
  intro hx
  let _ := A.charts
  have hfc : Continuous f := ContMDiff.continuous (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) hf
  let W := {x : X | ∀ᶠ y in 𝓝 x, f y=OnePoint.infty}
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun x hx => hx.eventually_nhds
  have hinf : IsClosed {x : X | f x=OnePoint.infty} := isClosed_eq hfc continuous_const
  let U : TopologicalSpace.Opens X := ⟨f ⁻¹' infinityChart.source,
    infinityChart.open_source.preimage hfc⟩
  have hWc : IsClosed W := by
    refine closure_subset_iff_isClosed.1 fun x hx => ?_
    have hfx : f x=OnePoint.infty :=
      closure_minimal (fun y hy => hy.self_of_nhds) hinf hx
    have hxU : x ∈ U := by show f x ∈ infinityChart.source; rw [hfx]; exact infinityChart_infty_mem
    have hg := identity_at A (U := U) (chart_comp_holomorphic hf infinityChart_maximal) hxU
      fun N hN => by
        obtain ⟨z,hzN,hzW⟩ := mem_closure_iff_nhds.1 hx N hN
        exact ⟨z,hzN,hzW.mono fun y hy => by simp only [Pi.zero_apply,hy,infinityChart_infty]⟩
    filter_upwards [hg,U.isOpen.mem_nhds hxU] with y hy hyU
    exact infinityChart_eq_zero hyU hy
  have hW : W=univ := IsClopen.eq_univ ⟨hWc,hWo⟩ ⟨x,hx⟩
  obtain ⟨y₁,y₂,hy⟩ := hn
  have h₁ : f y₁=OnePoint.infty := (hW ▸ mem_univ y₁ : y₁ ∈ W).self_of_nhds
  have h₂ : f y₂=OnePoint.infty := (hW ▸ mem_univ y₂ : y₂ ∈ W).self_of_nhds
  exact hy (h₁.trans h₂.symm)

omit [FiniteDimensional ℂ E] [ConnectedSpace X] in
/-- The finite values of a holomorphic map to the sphere are holomorphic where finite. -/
private theorem finite_value_holomorphic {f : X → RiemannSphere}
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f) (hD : IsOpen {x | f x ≠ OnePoint.infty}) :
    HolomorphicOnOpen A ⟨{x | f x ≠ OnePoint.infty},hD⟩ (fun x => OnePoint.elim (f x.val) 0 id) := by
  let _ := A.charts
  have _ := A.manifold
  let D : TopologicalSpace.Opens X := ⟨{x | f x ≠ OnePoint.infty},hD⟩
  have hh : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (fun x => finiteChart (f x)) D :=
    (chart_comp_holomorphic hf finiteChart_maximal).mono fun x hx => finiteChart_source hx
  have he : (fun x : D => finiteChart (f x.val))=fun x => OnePoint.elim (f x.val) 0 id := by
    funext x
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.1 x.property
    rw [← hz,finiteChart_coe]
    rfl
  have := (ComplexManifold.holomorphic_on_open_iff D (fun x => finiteChart (f x))).1 hh
  rw [he] at this
  exact this

/-- The meromorphic function of a nonconstant holomorphic map to the sphere. -/
def sphereCoordinateRepresentative [ConnectedSpace X] [FiniteDimensional ℂ E] (f : X → RiemannSphere)
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    (hn : ∃ x y, f x ≠ f y) : Representative A where
  domain := ⟨{x | f x ≠ OnePoint.infty},by
    let _ := A.charts
    exact (isOpen_ne_fun (ContMDiff.continuous (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) hf) continuous_const)⟩
  dense := by
    refine dense_iff_inter_open.2 fun O hO ⟨x,hxO⟩ => ?_
    by_contra h
    apply sphere_not_locally_infty A hf hn x
    filter_upwards [hO.mem_nhds hxO] with y hy
    by_contra hy'
    exact h ⟨y,hy,hy'⟩
  value := fun x => OnePoint.elim (f x.val) 0 id
  holomorphic := finite_value_holomorphic A hf _
  local_fraction := by
    intro x
    let _ := A.charts
    have _ := A.manifold
    have hfc : Continuous f := ContMDiff.continuous (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) hf
    by_cases hx : f x=OnePoint.infty
    · let U : TopologicalSpace.Opens X := ⟨f ⁻¹' infinityChart.source,
        infinityChart.open_source.preimage hfc⟩
      have hxU : x ∈ U := by show f x ∈ infinityChart.source; rw [hx]; exact infinityChart_infty_mem
      have hg := chart_comp_holomorphic hf infinityChart_maximal
      refine ⟨U,hxU,fun _ => 1,fun y => infinityChart (f y.val),holomorphic_const _ 1,
        (ComplexManifold.holomorphic_on_open_iff U _).1 hg,fun y hy => ?_,fun y hy => ?_⟩
      · apply sphere_not_locally_infty A hf hn y.val
        rw [ext_eventually] at hy
        filter_upwards [hy,U.isOpen.mem_nhds y.property] with w hw hwU
        have h0 : infinityChart (f w)=0 := by
          rw [← ext_apply (fun y : U => infinityChart (f y.val)) ⟨w,hwU⟩]
          exact hw
        exact infinityChart_eq_zero hwU h0
      · obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.1 hy
        have hzs : (z : RiemannSphere) ∈ infinityChart.source := hz ▸ y.property
        obtain ⟨hz0,hzq⟩ := infinityChart_coe hzs
        change infinityChart (f y.val)*OnePoint.elim (f y.val) 0 id=1
        rw [← hz,hzq]
        exact inv_mul_cancel₀ hz0
    · refine ⟨⟨{x | f x ≠ OnePoint.infty},isOpen_ne_fun hfc continuous_const⟩,hx,
        fun y => OnePoint.elim (f y.val) 0 id,fun _ => 1,?_,holomorphic_const _ 1,
        fun y => const_not_eventually_zero y,fun y _ => one_mul _⟩
      exact finite_value_holomorphic A hf _

/-- The meromorphic function of a nonconstant holomorphic map to the sphere. -/
def sphereMeromorphicCoordinate (f : X → RiemannSphere)
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    (hn : ∃ x y, f x ≠ f y) : FunctionField A :=
  classOf A (sphereCoordinateRepresentative A f hf hn)

theorem sphereCoordinate_finite_value (f : X → RiemannSphere)
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    (hn : ∃ x y, f x ≠ f y) (x : X) (z : ℂ) (hx : f x=OnePoint.some z) :
    ∃ h : x ∈ (sphereCoordinateRepresentative A f hf hn).domain,
      (sphereCoordinateRepresentative A f hf hn).value ⟨x,h⟩=z := by
  refine ⟨by show f x ≠ OnePoint.infty; rw [hx]; exact OnePoint.coe_ne_infty z,?_⟩
  change OnePoint.elim (f x) 0 id=z
  rw [hx]
  rfl

omit [FiniteDimensional ℂ E] [ConnectedSpace X] in
/-- A continuous map into a finite set of a Hausdorff space on a connected space is constant. -/
private theorem constant_of_finite_values [ConnectedSpace X] {f : X → RiemannSphere}
    (hfc : Continuous f) {S : Set RiemannSphere} (hS : S.Finite) (hfS : ∀ x, f x ∈ S) (x y : X) :
    f x=f y := by
  let P := f ⁻¹' {f x}
  have hPc : IsClosed P := isClosed_singleton.preimage hfc
  have hPo : IsOpen P := by
    have h : Pᶜ=f ⁻¹' (S \ {f x}) := by
      ext w
      simp only [P,mem_compl_iff,mem_preimage,mem_singleton_iff,Set.mem_sdiff]
      exact ⟨fun h => ⟨hfS w,h⟩,fun h => h.2⟩
    rw [← isClosed_compl_iff,h]
    exact ((hS.subset sdiff_subset).isClosed).preimage hfc
  have hP : P=univ := IsClopen.eq_univ ⟨hPc,hPo⟩ ⟨x,rfl⟩
  exact ((hP ▸ mem_univ y : y ∈ P) : f y=f x).symm

theorem sphereCoordinate_nonconstant (f : X → RiemannSphere)
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    (hn : ∃ x y, f x ≠ f y) :
    ∀ z : ℂ, sphereMeromorphicCoordinate A f hf hn ≠ algebraMap ℂ (FunctionField A) z := by
  intro z h
  let _ := A.charts
  have hfc : Continuous f := ContMDiff.continuous (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) hf
  have hs := (classOf_eq_iff A _ _).1 (h.trans (algebraMap_eq_constant A z))
  let r := sphereCoordinateRepresentative A f hf hn
  have hval : ∀ x ∈ r.domain, f x=(z : RiemannSphere) := by
    intro x hx
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.1 hx
    have h1 := hs x hx trivial
    change OnePoint.elim (f x) 0 id=z at h1
    rw [← hw] at h1 ⊢
    exact congrArg _ h1
  have hall : ∀ x, f x=(z : RiemannSphere) := by
    have hcl : IsClosed {x | f x=(z : RiemannSphere)} := isClosed_eq hfc continuous_const
    intro x
    have := hcl.closure_subset_iff.2 hval (r.dense.closure_eq ▸ mem_univ x)
    exact this
  obtain ⟨x,y,hxy⟩ := hn
  exact hxy ((hall x).trans (hall y).symm)

omit [FiniteDimensional ℂ E] in
/-- Polynomial expressions in a meromorphic function are represented pointwise. -/
private theorem aeval_representation [FiniteDimensional ℂ E] (r : Representative A) (p : Polynomial ℂ) :
    ∃ t : Representative A, classOf A t=Polynomial.aeval (classOf A r) p ∧
      ∀ (x : X) (ht : x ∈ t.domain) (hr : x ∈ r.domain), t.value ⟨x,ht⟩=p.eval (r.value ⟨x,hr⟩) := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨constantRepresentative A a,?_,fun _ _ _ => by simp [constantRepresentative]⟩
    rw [Polynomial.aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨t₁,h₁,v₁⟩ := hp
    obtain ⟨t₂,h₂,v₂⟩ := hq
    refine ⟨addRep A t₁ t₂,?_,fun x ht hr => ?_⟩
    · change classOf A t₁+classOf A t₂=_
      rw [h₁,h₂,map_add]
    · change t₁.value ⟨x,ht.1⟩+t₂.value ⟨x,ht.2⟩=_
      rw [v₁ x ht.1 hr,v₂ x ht.2 hr,Polynomial.eval_add]
  | monomial n a hp =>
    obtain ⟨t,h,v⟩ := hp
    refine ⟨mulRep A t r,?_,fun x ht hr => ?_⟩
    · change classOf A t*classOf A r=_
      rw [h]
      simp only [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,pow_succ]
      ring
    · change t.value ⟨x,ht.1⟩*r.value ⟨x,ht.2⟩=_
      rw [v x ht.1 hr]
      simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,pow_succ]
      ring

theorem sphereCoordinate_transcendental (f : X → RiemannSphere)
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    (hn : ∃ x y, f x ≠ f y) : Transcendental ℂ (sphereMeromorphicCoordinate A f hf hn) := by
  rintro ⟨p,hp,h0⟩
  let _ := A.charts
  have hfc : Continuous f := ContMDiff.continuous (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) hf
  let r := sphereCoordinateRepresentative A f hf hn
  obtain ⟨t,ht,hv⟩ := aeval_representation A r p
  have hs := (classOf_eq_iff A t (constantRepresentative A 0)).1 (ht.trans h0)
  let S : Set RiemannSphere := insert OnePoint.infty
    ((fun z : ℂ => (z : RiemannSphere)) '' {z | p.IsRoot z})
  have hS : S.Finite := ((Polynomial.finite_setOfPred_isRoot hp).image _).insert _
  have hD : Dense ((t.domain : Set X) ∩ r.domain) :=
    t.dense.inter_of_isOpen_left r.dense t.domain.isOpen
  have hfS : ∀ x, f x ∈ S := by
    have hcl : IsClosed (f ⁻¹' S) := hS.isClosed.preimage hfc
    intro x
    refine hcl.closure_subset_iff.2 (fun y hy => ?_) (hD.closure_eq ▸ mem_univ x)
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.1 hy.2
    have h1 := hv y hy.1 hy.2
    rw [hs y hy.1 trivial] at h1
    change (0:ℂ)=p.eval (OnePoint.elim (f y) 0 id) at h1
    rw [← hw] at h1
    refine Or.inr ⟨w,h1.symm,hw⟩
  obtain ⟨x,y,hxy⟩ := hn
  exact hxy (constant_of_finite_values hfc hS hfS x y)

/-- The pullback of rational functions along a nonconstant map to the sphere. -/
def rationalPullback (f : X → RiemannSphere)
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    (hn : ∃ x y, f x ≠ f y) : RatFunc ℂ →ₐ[ℂ] FunctionField A :=
  RatFunc.liftAlgHom (Polynomial.aeval (sphereMeromorphicCoordinate A f hf hn))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.1 (sphereCoordinate_transcendental A f hf hn)))

theorem rationalPullback_X (f : X → RiemannSphere)
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    (hn : ∃ x y, f x ≠ f y) :
    rationalPullback A f hf hn RatFunc.X=sphereMeromorphicCoordinate A f hf hn := by
  rw [← RatFunc.algebraMap_X,← div_one (algebraMap _ (RatFunc ℂ) Polynomial.X),
    ← map_one (algebraMap (Polynomial ℂ) (RatFunc ℂ)),rationalPullback,RatFunc.liftAlgHom_apply_div,
    Polynomial.aeval_X,map_one,div_one]

theorem rationalPullback_injective (f : X → RiemannSphere)
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    (hn : ∃ x y, f x ≠ f y) : Function.Injective (rationalPullback A f hf hn) :=
  (rationalPullback A f hf hn).toRingHom.injective

theorem rationalPullback_fraction (f : X → RiemannSphere)
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    (hn : ∃ x y, f x ≠ f y) (p q : Polynomial ℂ) :
    rationalPullback A f hf hn
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q)=
      Polynomial.aeval (sphereMeromorphicCoordinate A f hf hn) p /
        Polynomial.aeval (sphereMeromorphicCoordinate A f hf hn) q :=
  RatFunc.liftAlgHom_apply_div _ _ p q

/-- A nonconstant holomorphic map from a compact connected complex manifold to the sphere gives a
transcendental meromorphic function; the algebraic dimension is at least one. -/
theorem sphere_map_meromorphic_consequence [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] (f : X → RiemannSphere)
    (hf : Hol A.charts (inferInstance : ChartedSpace ℂ RiemannSphere) f)
    (hn : ∃ x y, f x ≠ f y) :
    (∀ z : ℂ, sphereMeromorphicCoordinate A f hf hn ≠ algebraMap ℂ (FunctionField A) z) ∧
    Transcendental ℂ (sphereMeromorphicCoordinate A f hf hn) ∧
    Function.Injective (rationalPullback A f hf hn) ∧ 1 ≤ algebraicDimension A := by
  have hT := sphereCoordinate_transcendental A f hf hn
  have : Algebra.Transcendental ℂ (FunctionField A) := ⟨⟨_,hT⟩⟩
  exact ⟨sphereCoordinate_nonconstant A f hf hn,hT,rationalPullback_injective A f hf hn,
    Cardinal.one_le_iff_pos.2 (trdeg_pos ℂ (FunctionField A))⟩

end ComplexGeometry.Meromorphic
end
