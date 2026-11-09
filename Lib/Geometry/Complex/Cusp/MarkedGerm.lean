/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.PeriodicFan

/-!
# Germs of corrections and global period extensions

Two corrections have the same germ (`RealizationFunctor.PeriodGerm.SameGerm`) when their values
agree on a small disc; this is an equivalence relation, and corrections with the same germ agree
on the smaller of their two discs by the identity theorem (`sameGerm_values`).

A global period extension of a correction over a base `S` with a logarithmic cusp
`LogStrip h → S` (`Extension`) is a holomorphic period family whose planes over the cusp are the
kernels of the corrected period matrices `w ↦ (-ζB + C(e^{2πiζ})) z + y`. Over a connected base
two extensions of corrections with the same germ have the same planes (`extension_unique`): the
planes agree deep in the cusp, and agreement of two holomorphic plane families propagates, since
locally it is the vanishing of the holomorphic family `Q'_z (1 - s (Q_z s)⁻¹ Q_z)` built from
quotient frames `Q, Q'`. An extension transports to a correction with the same germ on a deeper
cusp (`extension_germ_transport`).
-/

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff
open scoped Matrix

universe u v w

namespace RealizationFunctor

namespace PeriodGerm

open ComplexGeometry ComplexGeometry.CuspFilling

/-- Two corrections have the same germ when their values agree on a small disc. -/
def SameGerm {g : ℕ} (C D : Correction g) : Prop :=
    ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧ r ≤ D.radius ∧
      ∀ q : ℂ, ‖q‖ < r → C.value q = D.value q

theorem sameGerm_equivalence {g : ℕ} : Equivalence (@SameGerm g) := by
  refine ⟨fun C => ⟨C.radius, C.positive, le_rfl, le_rfl, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro C D ⟨r, hr, hC, hD, h⟩
    exact ⟨r, hr, hD, hC, fun q hq => (h q hq).symm⟩
  · rintro C D E ⟨r, hr, hC, hD, h⟩ ⟨r', hr', hD', hE', h'⟩
    refine ⟨min r r', lt_min hr hr', (min_le_left _ _).trans hC, (min_le_right _ _).trans hE',
      fun q hq => (h q (lt_of_lt_of_le hq (min_le_left _ _))).trans
        (h' q (lt_of_lt_of_le hq (min_le_right _ _)))⟩

/-- A global period extension of a correction: a holomorphic period family whose planes over the
cusp are the kernels of the corrected period matrices. -/
structure Extension {g : ℕ} (hg : 0 < g)
    {S : Type u} [TopologicalSpace S] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {V W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (a : Atlas E S) (R : RealForm V W)
    (coord : W ≃L[ℂ] ((Fin g → ℂ) × (Fin g → ℂ)))
    (block : Matrix (Fin g) (Fin g) ℤ) (C : Correction g)
    (h : ℝ) (cusp : LogStrip h → S) where
  disc : ∀ ζ : LogStrip h, ‖Complex.exp (2*Real.pi*Complex.I*ζ.val)‖ < C.radius
  periods : HolomorphicPeriodFamily (Fin g → ℂ) a R
  matrix : ℂ → W →L[ℂ] (Fin g → ℂ)
  formula : ∀ ζ w, matrix ζ w =
    (-ζ • (block.map (Int.cast : ℤ → ℂ)) + C.value (Complex.exp (2*Real.pi*Complex.I*ζ))).mulVec (coord w).1 + (coord w).2
  cusp_kernel : ∀ ζ : LogStrip h, periods.plane (cusp ζ) = (matrix ζ.val).toLinearMap.ker

section Continuation

/-- A complex differentiable map on a ball vanishing near one point of the ball vanishes on the
ball: along the complex line through that point and any other point it is a holomorphic function
of one variable on a star-shaped domain. -/
private theorem eqOn_ball_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {c p : E} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hp : p ∈ Metric.ball c r)
    (h0 : f =ᶠ[𝓝 p] 0) : EqOn f 0 (Metric.ball c r) := by
  intro x hx
  let ℓ : ℂ → E := fun t => p + t • (x - p)
  have hℓ : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  set S : Set ℂ := ℓ ⁻¹' Metric.ball c r with hS
  have hSo : IsOpen S := Metric.isOpen_ball.preimage hℓ
  have h0S : (0 : ℂ) ∈ S := by simpa [S, ℓ] using hp
  have h1S : (1 : ℂ) ∈ S := by simpa [S, ℓ] using hx
  have hstar : StarConvex ℝ (0 : ℂ) S := by
    intro t ht a b ha hb hab
    change p + (a • (0 : ℂ) + b • t) • (x - p) ∈ Metric.ball c r
    have hconv := (convex_ball c r) hp ht ha hb hab
    have e1 : (a • (0 : ℂ) + b • t) = (b : ℂ) * t := by simp [Complex.real_smul]
    have : p + (a • (0 : ℂ) + b • t) • (x - p) = a • p + b • (p + t • (x - p)) := by
      rw [e1, smul_add, ← Complex.coe_smul b (t • (x - p)), smul_smul, ← add_assoc, ← add_smul,
        hab, one_smul]
    rw [this]
    exact hconv
  have hconn : IsPreconnected S := (hstar.isPathConnected h0S).isConnected.isPreconnected
  have hφ : DifferentiableOn ℂ (f ∘ ℓ) S := by
    refine hf.comp ?_ (fun t ht => ht)
    exact ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn
  have han := hφ.analyticOnNhd hSo
  have hev : (f ∘ ℓ) =ᶠ[𝓝 (0:ℂ)] 0 := by
    have ht : Filter.Tendsto ℓ (𝓝 0) (𝓝 p) := by
      have := hℓ.tendsto 0
      simpa [ℓ] using this
    exact ht.eventually h0
  have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn h0S hev h1S
  simp only [Function.comp_apply, Pi.zero_apply, ℓ, one_smul, add_sub_cancel] at this
  exact this

variable {S : Type u} [TopologicalSpace S] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {V W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {a : Atlas E S} {R : RealForm V W}

/-- The holomorphic family detecting agreement of two families of planes near a point. -/
private def agreementMap (P P' : HolomorphicPeriodFamily F a R) (z₀ : S) (s₀ : F →L[ℂ] W)
    (z : S) : W →L[ℂ] F :=
  ((frameAt P' z₀).matrix z).comp (ContinuousLinearMap.id ℂ W -
    s₀.comp ((Ring.inverse (((frameAt P z₀).matrix z).comp s₀)).comp ((frameAt P z₀).matrix z)))

private theorem agreementMap_eq_zero_iff (P P' : HolomorphicPeriodFamily F a R) (z₀ : S)
    (s₀ : F →L[ℂ] W) {z : S} (hz : z ∈ (frameAt P z₀).domain) (hz' : z ∈ (frameAt P' z₀).domain)
    (hu : IsUnit (((frameAt P z₀).matrix z).comp s₀)) :
    agreementMap P P' z₀ s₀ z = 0 ↔ P.plane z = P'.plane z := by
  have hPi : ∀ w, (frameAt P z₀).matrix z (w - s₀ (Ring.inverse (((frameAt P z₀).matrix z).comp s₀) ((frameAt P z₀).matrix z w))) = 0 := by
    intro w
    rw [map_sub]
    have := comp_ringInverse_apply hu ((frameAt P z₀).matrix z w)
    rw [ContinuousLinearMap.comp_apply] at this
    rw [this, sub_self]
  constructor
  · intro h
    have hle : P.plane z ≤ P'.plane z := by
      intro w hw
      have hw' : (frameAt P z₀).matrix z w = 0 := by
        rw [← (frameAt P z₀).kernel z hz] at hw; exact hw
      have := congrArg (fun T : W →L[ℂ] F => T w) h
      simp only [agreementMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, hw', map_zero, sub_zero, ContinuousLinearMap.zero_apply] at this
      change w ∈ P'.plane z
      rw [← (frameAt P' z₀).kernel z hz']
      exact this
    exact Submodule.eq_of_le_of_finrank_eq hle ((P.rank z).trans (P'.rank z).symm)
  · intro h
    ext w
    simp only [agreementMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply]
    have hmem : w - s₀ (Ring.inverse (((frameAt P z₀).matrix z).comp s₀) ((frameAt P z₀).matrix z w)) ∈ P'.plane z := by
      rw [← h, ← (frameAt P z₀).kernel z hz]
      exact hPi w
    rw [← (frameAt P' z₀).kernel z hz'] at hmem
    exact hmem

private theorem agreementMap_holOn (P P' : HolomorphicPeriodFamily F a R) (z₀ : S)
    (s₀ : F →L[ℂ] W) {D : Set S} (hD : IsOpen D)
    (hDsub : D ⊆ (frameAt P z₀).domain ∩ (frameAt P' z₀).domain)
    (hu : ∀ z ∈ D, IsUnit (((frameAt P z₀).matrix z).comp s₀)) :
    HolOn a.charts (inferInstance : ChartedSpace (W →L[ℂ] F) (W →L[ℂ] F))
      (agreementMap P P' z₀ s₀) D := by
  let _i := a.charts
  have hQ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 (frameAt P z₀).matrix D :=
    ((frameAt P z₀).holomorphic).mono fun z hz => (hDsub hz).1
  have hQ' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 (frameAt P' z₀).matrix D :=
    ((frameAt P' z₀).holomorphic).mono fun z hz => (hDsub hz).2
  have hT : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1
      (fun z => ((frameAt P z₀).matrix z).comp s₀) D :=
    hQ.clm_comp contMDiffOn_const
  have hinv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1
      (fun z => Ring.inverse (((frameAt P z₀).matrix z).comp s₀)) D :=
    holOn_ringInverse a hD hT hu
  have hPi : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] W) 1 (fun z => ContinuousLinearMap.id ℂ W -
      s₀.comp ((Ring.inverse (((frameAt P z₀).matrix z).comp s₀)).comp
        ((frameAt P z₀).matrix z))) D :=
    contMDiffOn_const.sub ((contMDiffOn_const (c := s₀)).clm_comp (hinv.clm_comp hQ))
  exact hQ'.clm_comp hPi

/-- Two holomorphic families of planes over a connected base which agree on a nonempty open
set agree everywhere. -/
private theorem plane_agreement [ConnectedSpace S] (P P' : HolomorphicPeriodFamily F a R)
    (U : Set S) (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ z ∈ U, P.plane z = P'.plane z) :
    P.plane = P'.plane := by
  letI := a.charts
  haveI := a.manifold
  haveI : CompleteSpace F := FiniteDimensional.complete ℂ F
  haveI : CompleteSpace W := FiniteDimensional.complete ℂ W
  set A : Set S := {z | ∀ᶠ y in 𝓝 z, P.plane y = P'.plane y} with hA
  have hAo : IsOpen A := isOpen_iff_mem_nhds.mpr fun x hx => hx.eventually_nhds
  have hAne : A.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, Filter.mem_of_superset (hU.mem_nhds hu) fun y hy => h y hy⟩
  have hAc : IsClosed A := by
    refine isClosed_of_closure_subset fun z₀ hz₀ => ?_
    set Q := frameAt P z₀
    set Q' := frameAt P' z₀
    have hz₀Q : z₀ ∈ Q.domain := mem_frameAt_domain P z₀
    have hz₀Q' : z₀ ∈ Q'.domain := mem_frameAt_domain P' z₀
    obtain ⟨ι₀, hι₀⟩ := LinearMap.exists_rightInverse_of_surjective (Q.matrix z₀).toLinearMap
      (LinearMap.range_eq_top.2 (Q.surjective z₀ hz₀Q))
    set s₀ : F →L[ℂ] W := LinearMap.toContinuousLinearMap ι₀
    have hs₀ : ∀ f, Q.matrix z₀ (s₀ f) = f := fun f => LinearMap.congr_fun hι₀ f
    have hQc : ContinuousOn Q.matrix Q.domain := Q.holomorphic.continuousOn
    set D : Set S := (Q.domain ∩ Q'.domain) ∩
      {z | z ∈ Q.domain → IsUnit ((Q.matrix z).comp s₀)} with hD
    have hDo : IsOpen D := by
      have hT : ContinuousOn (fun z => (Q.matrix z).comp s₀) Q.domain :=
        hQc.clm_comp continuousOn_const
      have h1 := hT.isOpen_inter_preimage Q.domain.isOpen (Units.isOpen (R := F →L[ℂ] F))
      have : D = (Q.domain : Set S) ∩ (fun z => (Q.matrix z).comp s₀) ⁻¹' {x | IsUnit x} ∩
          (Q'.domain : Set S) := by
        ext z
        simp only [hD, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3 h1⟩, h2⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, fun _ => h3⟩
      rw [this]
      exact h1.inter Q'.domain.isOpen
    have hz₀D : z₀ ∈ D := by
      refine ⟨⟨hz₀Q, hz₀Q'⟩, fun _ => ?_⟩
      have : (Q.matrix z₀).comp s₀ = 1 := by
        ext f
        exact hs₀ f
      rw [this]
      exact isUnit_one
    have hDsub : D ⊆ Q.domain ∩ Q'.domain := fun z hz => hz.1
    have hDu : ∀ z ∈ D, IsUnit ((Q.matrix z).comp s₀) := fun z hz => hz.2 hz.1.1
    have hH := agreementMap_holOn P P' z₀ s₀ hDo hDsub hDu
    -- the chart ball
    set φ := chartAt E z₀
    have hT : IsOpen (φ.target ∩ φ.symm ⁻¹' (D ∩ φ.source)) :=
      φ.isOpen_inter_preimage_symm (hDo.inter φ.open_source)
    have hxT : φ z₀ ∈ φ.target ∩ φ.symm ⁻¹' (D ∩ φ.source) := by
      refine ⟨φ.map_source (mem_chart_source _ z₀), ?_⟩
      rw [Set.mem_preimage, φ.left_inv (mem_chart_source _ z₀)]
      exact ⟨hz₀D, mem_chart_source _ z₀⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT (φ z₀) hxT
    have hOsub : D ∩ φ.source ⊆ (chartAt E z₀).source := fun y hy => hy.2
    have hmaps : MapsTo (agreementMap P P' z₀ s₀) (D ∩ φ.source)
        (chartAt (W →L[ℂ] F) (agreementMap P P' z₀ s₀ z₀)).source := fun _ _ => by
      rw [chartAt_self_eq, OpenPartialHomeomorph.refl_source]
      trivial
    have hrep := (contMDiffOn_iff_of_subset_source (x := z₀)
      (y := agreementMap P P' z₀ s₀ z₀) hOsub hmaps).mp (hH.mono Set.inter_subset_left)
    have himage : Metric.ball (φ z₀) r ⊆ extChartAt 𝓘(ℂ, E) z₀ '' (D ∩ φ.source) := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := hball hw
      refine ⟨φ.symm w, hw2, ?_⟩
      simp only [extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
        Function.comp_id]
      exact φ.right_inv hw1
    have hHd : DifferentiableOn ℂ (extChartAt 𝓘(ℂ, W →L[ℂ] F) (agreementMap P P' z₀ s₀ z₀) ∘
        agreementMap P P' z₀ s₀ ∘ (extChartAt 𝓘(ℂ, E) z₀).symm) (Metric.ball (φ z₀) r) :=
      (hrep.2.differentiableOn one_ne_zero).mono himage
    have hext : ∀ w, (extChartAt 𝓘(ℂ, W →L[ℂ] F) (agreementMap P P' z₀ s₀ z₀) ∘
        agreementMap P P' z₀ s₀ ∘ (extChartAt 𝓘(ℂ, E) z₀).symm) w =
          agreementMap P P' z₀ s₀ (φ.symm w) := by
      intro w
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, Function.comp_apply,
        chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq]
      rfl
    have hnhd : φ.symm '' Metric.ball (φ z₀) r ∈ 𝓝 z₀ := by
      have h1 : φ.symm '' Metric.ball (φ z₀) r = φ.source ∩ φ ⁻¹' Metric.ball (φ z₀) r := by
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hwT := (hball hw).1
          exact ⟨φ.map_target hwT, by rw [Set.mem_preimage, φ.right_inv hwT]; exact hw⟩
        · rintro ⟨hy1, hy2⟩
          exact ⟨φ y, hy2, φ.left_inv hy1⟩
      rw [h1]
      exact (φ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨mem_chart_source _ z₀, Metric.mem_ball_self hr⟩
    obtain ⟨y, hyN, hyA⟩ := mem_closure_iff_nhds.mp hz₀ _ hnhd
    obtain ⟨w₀, hw₀, rfl⟩ := hyN
    have hw₀T := (hball hw₀).1
    have hev : (extChartAt 𝓘(ℂ, W →L[ℂ] F) (agreementMap P P' z₀ s₀ z₀) ∘
        agreementMap P P' z₀ s₀ ∘ (extChartAt 𝓘(ℂ, E) z₀).symm) =ᶠ[𝓝 w₀] 0 := by
      have hc : ContinuousAt φ.symm w₀ := φ.continuousAt_symm hw₀T
      have hDn : ∀ᶠ w in 𝓝 w₀, w ∈ φ.target ∩ φ.symm ⁻¹' (D ∩ φ.source) :=
        hT.mem_nhds (hball hw₀)
      filter_upwards [hc.eventually hyA, hDn] with w hw hwD
      rw [hext, Pi.zero_apply]
      exact (agreementMap_eq_zero_iff P P' z₀ s₀ hwD.2.1.1.1 hwD.2.1.1.2
        (hDu _ hwD.2.1)).mpr hw
    have hzero := eqOn_ball_zero hHd hw₀ hev
    refine Filter.mem_of_superset hnhd ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hzero hw
    rw [hext, Pi.zero_apply] at h1
    have hwD := (hball hw).2.1
    exact (agreementMap_eq_zero_iff P P' z₀ s₀ hwD.1.1 hwD.1.2 (hDu _ hwD)).mp h1
  have hAuniv : A = Set.univ :=
    (isClopen_iff.mp ⟨hAc, hAo⟩).resolve_left hAne.ne_empty
  funext z
  have hz : z ∈ A := hAuniv ▸ Set.mem_univ z
  exact hz.self_of_nhds

end Continuation

theorem extension_unique {g : ℕ} (hg : 0 < g)
    {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {V W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (a : Atlas E S) (R : RealForm V W)
    (coord : W ≃L[ℂ] ((Fin g → ℂ) × (Fin g → ℂ)))
    (block : Matrix (Fin g) (Fin g) ℤ) (C D : Correction g)
    (h : ℝ) (cusp : LogStrip h → S) (hcusp : IsOpenEmbedding cusp)
    (e : Extension hg a R coord block C h cusp)
    (f : Extension hg a R coord block D h cusp) (heq : SameGerm C D) :
    e.periods.plane = f.periods.plane := by
  obtain ⟨r, hr, hrC, hrD, hval⟩ := heq
  set h' : ℝ := max h (-Real.log r / (2 * Real.pi)) + 1 with hh'
  have hpi : 0 < 2 * Real.pi := by positivity
  -- the deep part of the cusp
  set U : Set S := cusp '' {ζ : LogStrip h | h' < ζ.val.im} with hU
  have hUo : IsOpen U :=
    hcusp.isOpenMap _ (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val))
  have hdeep : ∀ ζ : ℂ, h' < ζ.im → ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < r := by
    intro ζ hζ
    have hnorm : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ = Real.exp (-(2 * Real.pi * ζ.im)) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.mul_im]
    rw [hnorm]
    have h1 : -Real.log r / (2 * Real.pi) < ζ.im := by
      have := le_max_right h (-Real.log r / (2 * Real.pi))
      linarith
    have h2 : -(2 * Real.pi * ζ.im) < Real.log r := by
      rw [div_lt_iff₀ hpi] at h1
      linarith
    calc Real.exp (-(2 * Real.pi * ζ.im)) < Real.exp (Real.log r) := Real.exp_lt_exp.mpr h2
      _ = r := Real.exp_log hr
  have hUne : U.Nonempty := by
    refine ⟨cusp ⟨(h' + 1 : ℝ) * Complex.I, ?_⟩, ⟨_, ?_, rfl⟩⟩
    · change h < (((h' + 1 : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      have := le_max_left h (-Real.log r / (2 * Real.pi))
      linarith
    · change h' < (((h' + 1 : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      linarith
  refine plane_agreement e.periods f.periods U hUo hUne ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [e.cusp_kernel, f.cusp_kernel]
  have hm : e.matrix ζ.val = f.matrix ζ.val := by
    ext w
    rw [e.formula, f.formula, hval _ (hdeep _ hζ)]
  rw [hm]

theorem extension_germ_transport {g : ℕ} (hg : 0 < g)
    {S : Type u} [TopologicalSpace S] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {V W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (a : Atlas E S) (R : RealForm V W)
    (coord : W ≃L[ℂ] ((Fin g → ℂ) × (Fin g → ℂ)))
    (block : Matrix (Fin g) (Fin g) ℤ) (C D : Correction g)
    (h : ℝ) (cusp : LogStrip h → S)
    (e : Extension hg a R coord block C h cusp) (heq : SameGerm C D) :
    ∃ h' : ℝ, ∃ hh : h ≤ h', ∃ f : Extension hg a R coord block D h'
      (fun ζ => cusp ⟨ζ.val,lt_of_le_of_lt hh ζ.property⟩),
      f.periods.plane = e.periods.plane := by
  obtain ⟨r, hr, hrC, hrD, hval⟩ := heq
  set h' : ℝ := max h (-Real.log r / (2 * Real.pi)) with hh'
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdeep : ∀ ζ : ℂ, h' < ζ.im → ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < r := by
    intro ζ hζ
    have hnorm : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ = Real.exp (-(2 * Real.pi * ζ.im)) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.mul_im]
    rw [hnorm]
    have h1 : -Real.log r / (2 * Real.pi) < ζ.im := lt_of_le_of_lt (le_max_right _ _) hζ
    have h2 : -(2 * Real.pi * ζ.im) < Real.log r := by
      rw [div_lt_iff₀ hpi] at h1
      linarith
    calc Real.exp (-(2 * Real.pi * ζ.im)) < Real.exp (Real.log r) := Real.exp_lt_exp.mpr h2
      _ = r := Real.exp_log hr
  exact ⟨h', le_max_left _ _,
    { disc := fun ζ => lt_of_lt_of_le (hdeep ζ.val ζ.property) hrD
      periods := e.periods
      matrix := fun ζ =>
        ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin (-ζ • (block.map (Int.cast : ℤ → ℂ)) +
            D.value (Complex.exp (2*Real.pi*Complex.I*ζ))))).comp
            (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (Fin g → ℂ)) +
          ContinuousLinearMap.snd ℂ (Fin g → ℂ) (Fin g → ℂ)).comp coord.toContinuousLinearMap
      formula := fun ζ w => rfl
      cusp_kernel := fun ζ => by
        rw [e.cusp_kernel]
        congr 1
        apply LinearMap.ext
        intro w
        change e.matrix ζ.val w = _
        rw [e.formula]
        change _ = (-ζ.val • (block.map (Int.cast : ℤ → ℂ)) +
            D.value (Complex.exp (2*Real.pi*Complex.I*ζ.val))).mulVec (coord w).1 + (coord w).2
        rw [hval _ (hdeep ζ.val ζ.property)] }, rfl⟩

theorem sameGerm_values {g : ℕ} (C D : Correction g) (h : SameGerm C D)
    (q : ℂ) (hqC : ‖q‖ < C.radius) (hqD : ‖q‖ < D.radius) : C.value q = D.value q := by
  obtain ⟨r, hr, hrC, hrD, hval⟩ := h
  set ρ := min C.radius D.radius
  have hball : q ∈ Metric.ball (0:ℂ) ρ := by
    rw [mem_ball_zero_iff]; exact lt_min hqC hqD
  ext i j
  have hC : AnalyticOnNhd ℂ (fun q => C.value q i j) (Metric.ball 0 ρ) :=
    (C.holomorphic i j).mono (Metric.ball_subset_ball (min_le_left _ _))
  have hD : AnalyticOnNhd ℂ (fun q => D.value q i j) (Metric.ball 0 ρ) :=
    (D.holomorphic i j).mono (Metric.ball_subset_ball (min_le_right _ _))
  have hρ : 0 < ρ := lt_min C.positive D.positive
  have hev : (fun q => C.value q i j) =ᶠ[𝓝 (0:ℂ)] (fun q => D.value q i j) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with q hq
    rw [mem_ball_zero_iff] at hq
    rw [hval q hq]
  exact hC.eqOn_of_preconnected_of_eventuallyEq hD (convex_ball 0 ρ).isPreconnected
    (Metric.mem_ball_self hρ) hev hball

end PeriodGerm

end RealizationFunctor
