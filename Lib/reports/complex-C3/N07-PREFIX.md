# Checked triangle quotient proof prefix

C3-N07 remains unfinished. C3-N49 is complete at `8655965f`; no new
mathematical or interface return is established for N07.

The code below implements the local-curve lemmas and P010 through a continuous
bijective parametrization of the finite orbit quotient by the complex plane.
It contains the chamber Riemann map, corner and side root charts, conformal
extensions, finite inverse boundary limits, cusp-height escape in the given
compactification, the closed-disc homeomorphism, three-point normalization to
a half-plane, reflection normalization of the group, and the doubled orbit map.
The final theorem is `trianglePlaneOrbit_equiv`.

The source check and its 150-declaration axiom probe exited 0 through the guarded
wrapper on cores 16–19. All axiom sets are contained in
`[propext, Classical.choice, Quot.sound]`. This is not a completed N07 focused
check. The continuous bijection's inverse has not yet been proved continuous or
holomorphic; no final quotient atlas or sphere coordinate has been declared.

Restore the code block to `Lib/Analysis/Complex/RiemannMapping/TriangleQuotient.lean`.
Next: use the finite power half-charts and reflected formulas to prove local
analyticity of the plane coordinate and continuity of its inverse. Then build
the exact frozen compact quotient atlas and normalized sphere coordinate, and
prove local orders, uniqueness, and the primitive cusp pole. The code follows
the P010 normalization and doubling construction; it does not yet complete N07.

The additional `DiscCompactification` import supplies a landed C1 inverse-limit
helper certified under coordinator ruling (f); all supplier certificates are
in the main receipt. No supplier source or frozen public type was changed.

Source SHA-256: `085ded873540abfab554ffb87a75b170a0bfec7ef41d4994e7d3ab69399fc99f`.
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

/-- The finite-boundary extension is continuous. -/
theorem triangleFiniteRiemannMap_continuous : Continuous (triangleFiniteRiemannMap T) :=
  (triangleChamber_denseInducing T).continuous_extend (triangleRiemannMap_dense_limit T)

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

/-- The closed-disc homeomorphism computes the continuous extension of the chamber Riemann map. -/
theorem triangleClosedDiscHomeomorph_apply (x : triangleClosedChamber T) :
    (triangleClosedDiscHomeomorph T x).val = triangleClosedRiemannMap T x := rfl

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
end
end ComplexGeometry
end
```
