/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.Complex.NaturalCusp
import Center.Native.Complex.CuspBase
import Center.Native.Complex.RelativeAttachment
import Lib.Geometry.Complex.Cusp.MarkedRigidity
import Lib.Geometry.Complex.Cusp.RadialObstruction

/-!
# The two native obstructions

No holomorphic map from a punctured natural cap to the open center lies over the specified
compactified base: through the cusp coordinate of the base it would make the radial exponential
`h ↦ e^{-2π/|h|} h/|h|` holomorphic. And no holomorphic change of frame turns the native period frame
into the pure frame `[1, -ζ B₀]` with the integral marking kept: the native correction does not
vanish, since its entry `μ` satisfies `μ(a₂ z) = 1 + μ(z)/τ(z)`.
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff

namespace Center.Native.Complex.CuspFilling
open ComplexGeometry ComplexGeometry.CuspFilling

/-- The punctured part `0 < |h| < ρ` of the natural cap. -/
def naturalPuncturedCap (ρ : ℝ) : TopologicalSpace.Opens Center.Native.ToricCap.Cap :=
  ⟨{x | 0 < ‖Center.Native.ToricCap.capHeight x‖ ∧ ‖Center.Native.ToricCap.capHeight x‖ < ρ},
    (isOpen_lt continuous_const Center.Native.ToricCap.continuous_capHeight.norm).inter
      (isOpen_lt Center.Native.ToricCap.continuous_capHeight.norm continuous_const)⟩

section Base
open Center.Native.ToricCap

/-- The point of the cap with toric coordinates `(h, 1, 1)` in the base chart. -/
private def capSection (h : ℂ) : Fin 3 → ℂ := fun i => if i=0 then h else 1

private theorem height_capSection (h : ℂ) : height (Center.Native.ToricCap.chart baseCone (capSection h))=h := by
  rw [height_chart]
  simp [capSection]

private theorem capSection_contDiff : ContDiff ℂ 1 capSection := by
  refine contDiff_pi.2 fun i => ?_
  by_cases hi : i=0
  · simp only [capSection,hi,if_true]
    exact contDiff_id
  · simp only [capSection,hi,if_false]
    exact contDiff_const

/-- On the punctured cap the cusp coordinate of the projection is the radial exponential of the
height. -/
private theorem cuspExponential_capProjection {h : ℂ} (hh : h ≠ 0) (hh1 : ‖h‖ < 1) :
    ∃ z : UpperHalfPlane, (Center.Native.toricCuspCap.capProjection
      (capMk ⟨Center.Native.ToricCap.chart baseCone (capSection h),by
        show ‖height _‖ < 1
        rwa [height_capSection]⟩) : Center.Native.CompactBase)=(Center.Native.baseMk z : Center.Native.CompactBase) ∧
      (cuspParameter z).im=1/‖h‖ ∧
      cuspExponential z=((Real.exp (-(2*Real.pi)/‖h‖)/‖h‖ : ℝ) : ℂ)*h := by
  set p := capMk ⟨Center.Native.ToricCap.chart baseCone (capSection h),by
    show ‖height _‖ < 1
    rwa [height_capSection]⟩
  have hp : capHeight p=h := height_capSection h
  have hp0 : capHeight p ≠ 0 := hp ▸ hh
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
  set s : ℝ := Complex.arg h/(2*Real.pi)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlog : Center.Native.ToricCap.logHeight s ‖h‖=Complex.log h := by
    rw [Center.Native.ToricCap.logHeight,Complex.log]
    simp only [s]
    push_cast
    field_simp
  have hangle : angle (capHeight p)=(s : Center.Native.Circle₁) := by
    rw [hp,← Complex.exp_log hh,← hlog,angle_exp_logHeight s hn]
  let t : Center.Native.Collar := ⟨‖h‖,hn,hh1⟩
  have hdepth : depth p=t := Subtype.ext (by rw [depth_val hp0,hp])
  refine ⟨Center.Native.horoPoint (1/2) one_half_pos s t,?_,?_,?_⟩
  · change capProjection (1/2) _ p=_
    rw [capProjection_of_ne _ hp0,hangle,hdepth]
    rfl
  · rw [cuspParameter,Center.Native.cuspCoord_horoPoint]
    simp
    field_simp
    show ‖h‖/‖h‖=1
    exact div_self hn.ne'
  · rw [cuspExponential,cuspParameter,Center.Native.cuspCoord_horoPoint]
    have hpar : 2*(((s/2:ℝ):ℂ)+((1/2/t:ℝ):ℂ)*Complex.I)=(s:ℂ)+((1/‖h‖:ℝ):ℂ)*Complex.I := by
      push_cast
      simp only [t]
      ring
    rw [hpar,mul_add,Complex.exp_add]
    have h1 : Complex.exp (2*Real.pi*Complex.I*(s:ℂ))=h/‖h‖ := by
      have := Complex.norm_mul_exp_arg_mul_I h
      have he : 2*Real.pi*Complex.I*(s:ℂ)=Complex.arg h*Complex.I := by
        simp only [s]
        push_cast
        field_simp
      rw [he,eq_div_iff (by exact_mod_cast hn.ne'),mul_comm]
      exact this
    have h2 : Complex.exp (2*Real.pi*Complex.I*(((1/‖h‖:ℝ):ℂ)*Complex.I))=
        (Real.exp (-(2*Real.pi)/‖h‖) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h1,h2]
    push_cast
    field_simp

/-- No holomorphic map from a punctured natural cap to the open center lies over the base. -/
theorem natural_cap_base_obstruction (c : ℂ) (hc : AdmissibleConstant c)
    (ρ : ℝ) (hρ : 0 < ρ) (hρone : ρ < 1) :
    ¬ ∃ f : naturalPuncturedCap ρ → Center.Native.OpenCenter,
      Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (naturalPuncturedCap ρ))
        (constructedOpenAtlas c hc).charts f ∧
      ∀ x, (Center.Native.baseProjection (f x) : Center.Native.CompactBase)=
        Center.Native.toricCuspCap.capProjection x.val := by
  rintro ⟨f,hf,hbase⟩
  obtain ⟨-,hsome,q,-,-,hqhol,-,Y,hY⟩ := compactBase_compatibility
  set s : ℝ := min (ρ/2) (1/(|Y|+1))
  have hs0 : 0 < s := lt_min (by linarith) (by positivity)
  have hsρ : s < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs1 : s < 1 := lt_of_lt_of_le hsρ hρone.le
  have hsY : ∀ t : ℝ, 0 < t → t < s → Y < 1/t := by
    intro t ht hts
    have h1 : t < 1/(|Y|+1) := lt_of_lt_of_le hts (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [lt_div_iff₀ ht]
    nlinarith [le_abs_self Y,abs_nonneg Y]
  let A : TopologicalSpace.Opens ℂ := ⟨{t : ℂ | s/2 < ‖t‖ ∧ ‖t‖ < s},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩
  have hA0 : ∀ h : A, (h : ℂ) ≠ 0 := fun h => norm_pos_iff.1 (lt_trans (by linarith) h.property.1)
  have hA1 : ∀ h : A, ‖(h : ℂ)‖ < 1 := fun h => lt_trans h.property.2 hs1
  -- the section of the height over the annulus
  let σt : A → Tube := fun h => ⟨Center.Native.ToricCap.chart baseCone (capSection h),by
    show ‖height _‖ < 1
    rw [height_capSection]
    exact hA1 h⟩
  let σ : A → naturalPuncturedCap ρ := fun h => ⟨capMk (σt h),by
    change 0 < ‖height _‖ ∧ ‖height _‖ < ρ
    rw [height_capSection]
    exact ⟨norm_pos_iff.2 (hA0 h),lt_trans h.property.2 hsρ⟩⟩
  have hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 σ := by
    have := native_natural_complex.1
    have := native_natural_complex.2.2.1
    refine (ComplexManifold.holomorphic_into_open_iff (naturalPuncturedCap ρ) σ).2 ?_
    have hcap := (native_natural_complex).2.2.2.2.2.1
    refine hcap.comp ?_
    refine (ComplexManifold.holomorphic_into_open_iff tubeOpens σt).2 ?_
    exact (nativeChart_holomorphic baseCone).comp
      (capSection_contDiff.contMDiff.comp contMDiff_subtype_val)
  -- the composite through the cusp coordinate of the base
  have hG : ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ) 1 fun h : A =>
      q ((Center.Native.baseProjection (f (σ h)) : Center.Native.CompactBase)) := by
    let _ := (constructedOpenAtlas c hc).charts
    let _ := coarseBaseAtlas.charts
    let _ := compactBaseAtlas.charts
    have h1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 f := hf
    have h2 : ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ) 1 Center.Native.baseProjection :=
      open_projection_holomorphic (constructedPeriodInput c hc)
    have h3 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1
        (OnePoint.some : Center.Native.BaseOrbifold → Center.Native.CompactBase) := hsome
    have h4 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ) 1 q q.source := hqhol
    refine h4.comp_contMDiff (h3.comp (h2.comp (h1.comp hσ))) fun h => ?_
    obtain ⟨z,hz,hzim,-⟩ := cuspExponential_capProjection (hA0 h) (hA1 h)
    change (Center.Native.baseProjection (f (σ h)) : Center.Native.CompactBase) ∈ q.source
    rw [hbase]
    change Center.Native.toricCuspCap.capProjection (capMk (σt h)) ∈ q.source
    rw [hz]
    refine (hY z ?_).1
    rw [hzim]
    exact hsY _ (norm_pos_iff.2 (hA0 h)) h.property.2
  -- it is the radial exponential
  have hval : ∀ h : A, q ((Center.Native.baseProjection (f (σ h)) : Center.Native.CompactBase))=
      ((Real.exp (-(2*Real.pi)/‖(h:ℂ)‖)/‖(h:ℂ)‖ : ℝ) : ℂ)*h := by
    intro h
    obtain ⟨z,hz,hzim,hze⟩ := cuspExponential_capProjection (hA0 h) (hA1 h)
    rw [hbase]
    change q (Center.Native.toricCuspCap.capProjection (capMk (σt h)))=_
    rw [hz,(hY z (by rw [hzim]; exact hsY _ (norm_pos_iff.2 (hA0 h)) h.property.2)).2,hze]
  have hR : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ) 1
      (fun t : ℂ => ((Real.exp (-(2*Real.pi)/‖t‖)/‖t‖ : ℝ) : ℂ)*t) A := by
    refine (ComplexManifold.holomorphic_on_open_iff A _).2 ?_
    have he : (fun h : A => ((Real.exp (-(2*Real.pi)/‖(h:ℂ)‖)/‖(h:ℂ)‖ : ℝ) : ℂ)*h)=
        fun h : A => q ((Center.Native.baseProjection (f (σ h)) : Center.Native.CompactBase)) :=
      funext fun h => (hval h).symm
    rw [he]
    exact hG
  have hRd := (contMDiffOn_iff_contDiffOn.1 hR).differentiableOn one_ne_zero
  exact radial_exponential_not_holomorphic (2*Real.pi) (s/2) s (by positivity) (by linarith)
    (by linarith) hRd

end Base

/-- The native correction does not vanish near the cusp. -/
theorem native_correction_nonzero (c : ℂ) (hc : AdmissibleConstant c) :
    ∀ ρ : ℝ, 0 < ρ → ρ < (nativeCuspData c).radius →
      ∃ q : ℂ, ‖q‖ < ρ ∧ nativeCuspCorrection c q ≠ 0 := by
  intro ρ hρ hρr
  by_contra hcon
  push Not at hcon
  -- the entry `μ` vanishes deep in the cusp
  have hm : ∀ z : UpperHalfPlane, ‖cuspExponential z‖ < ρ → firstAffineFunction z=0 := by
    intro z hz
    have h1 := ((nativeCuspData c).expansion z (hz.trans hρr)).2.1
    have h2 := congrFun (congrFun (hcon _ hz) 1) 1
    simp [nativeCuspCorrection] at h2
    rw [h1,h2]
  -- hence everywhere by the identity theorem
  let U : Set ℂ := {w | 0 < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let μc : ℂ → ℂ := fun w => firstAffineFunction (UpperHalfPlane.ofComplex w)
  have hμd : DifferentiableOn ℂ μc U :=
    UpperHalfPlane.mdifferentiable_iff.mp (firstAffineFunction_spec.1.mdifferentiable one_ne_zero)
  have hμa : AnalyticOnNhd ℂ μc U := hμd.analyticOnNhd hU
  -- a point deep in the cusp
  obtain ⟨T,hT⟩ : ∃ T : ℝ, 0 < T ∧ Real.exp (-2*Real.pi*T) < ρ := by
    set M := max 1 (-Real.log ρ/(2*Real.pi)+1) with hM
    refine ⟨M,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
    rw [← Real.exp_log hρ,Real.exp_lt_exp]
    have h1 := le_max_right 1 (-Real.log ρ/(2*Real.pi)+1)
    have hpi := Real.pi_pos
    have h2 : 2*Real.pi*(-Real.log ρ/(2*Real.pi))=-Real.log ρ := by field_simp
    have h3 : 2*Real.pi*(-Real.log ρ/(2*Real.pi)+1) ≤ 2*Real.pi*M :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  let z₀ : UpperHalfPlane := Center.Native.Complex.nativeCuspHomeomorph.symm
    ⟨Complex.I*T,by simp [hT.1]⟩
  have hz₀ : cuspParameter z₀=Complex.I*T := by
    rw [← (Center.Native.Complex.nativeCuspHomeomorph_apply z₀).1]
    exact congrArg (fun w : UpperHalfPlane => (w : ℂ))
      (Center.Native.Complex.nativeCuspHomeomorph.apply_symm_apply ⟨Complex.I*T,by simp [hT.1]⟩)
  have hexpc : Continuous fun z : UpperHalfPlane => cuspExponential z := by
    have : Continuous fun z : UpperHalfPlane => cuspParameter z := by
      have h := (UpperHalfPlane.continuous_coe).comp Center.Native.Complex.nativeCuspHomeomorph.continuous
      refine h.congr fun z => ?_
      exact (Center.Native.Complex.nativeCuspHomeomorph_apply z).1
    exact Complex.continuous_exp.comp (continuous_const.mul this)
  have hz₀small : ‖cuspExponential z₀‖ < ρ := by
    rw [cuspExponential,cuspExp_norm,hz₀]
    simpa using hT.2
  have h0 : μc =ᶠ[𝓝 (z₀ : ℂ)] 0 := by
    have hcz : ContinuousAt (fun w => cuspExponential (UpperHalfPlane.ofComplex w)) (z₀ : ℂ) := by
      refine hexpc.continuousAt.comp ?_
      exact (UpperHalfPlane.contMDiffAt_ofComplex (n := 1) z₀.im_pos).continuousAt
    have hev := hcz.eventually (isOpen_lt continuous_norm continuous_const |>.mem_nhds (by
      simpa [UpperHalfPlane.ofComplex_apply] using hz₀small))
    filter_upwards [hev] with w hw
    exact hm _ hw
  have hall : ∀ w ∈ U, μc w=0 := fun w hw =>
    hμa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc z₀.im_pos h0 hw
  have hμ0 : ∀ z : UpperHalfPlane, firstAffineFunction z=0 := fun z => by
    have := hall z z.im_pos
    simpa [μc,UpperHalfPlane.ofComplex_apply] using this
  have := firstAffineFunction_spec.2.2.2 z₀
  rw [hμ0,hμ0,zero_div,add_zero] at this
  exact zero_ne_one this

/-- No holomorphic change of frame keeping the integral marking makes the native periods pure. -/
theorem native_marked_period_obstruction (c : ℂ) (hc : AdmissibleConstant c) (Y : ℝ) :
    ¬ ∃ L : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      ∀ ζ : ℂ, Y < ζ.im →
        L ζ * Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℂ) (cuspGraphMatrix (nativeCuspPeriodData c hc) ζ)=
          Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℂ) (-ζ • Center.Native.B₀.map (Int.cast : ℤ → ℂ)) := by
  rintro ⟨L,hL⟩
  -- the correction vanishes on the punctured cusp disc
  have hzero : ∀ ζ : ℂ, Y < ζ.im → nativeCuspCorrection c (Complex.exp (2*Real.pi*Complex.I*ζ))=0 := by
    intro ζ hζ
    have h := (marked_period_rigidity _ _ _ (hL ζ hζ)).2
    change -ζ • Center.Native.B₀.map (Int.cast : ℤ → ℂ)+nativeCuspCorrection c _=_ at h
    exact add_eq_left.1 h
  set ρ : ℝ := min ((nativeCuspData c).radius/2) (Real.exp (-2*Real.pi*Y))
  have hρ : 0 < ρ := lt_min (half_pos (nativeCuspData c).positive) (Real.exp_pos _)
  have hρr : ρ < (nativeCuspData c).radius :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self (nativeCuspData c).positive)
  have hsmall : ∀ q : ℂ, q ≠ 0 → ‖q‖ < ρ → nativeCuspCorrection c q=0 := by
    intro q hq hqρ
    have hζ : Complex.exp (2*Real.pi*Complex.I*(Complex.log q/(2*Real.pi*Complex.I)))=q := by
      rw [mul_div_cancel₀ _ cuspPhase_ne_zero,Complex.exp_log hq]
    rw [← hζ]
    refine hzero _ ?_
    have h1 : ‖q‖ < Real.exp (-2*Real.pi*Y) := lt_of_lt_of_le hqρ (min_le_right _ _)
    have h2 : (Complex.log q/(2*Real.pi*Complex.I)).im=-Real.log ‖q‖/(2*Real.pi) := by
      rw [Complex.div_im]
      simp [Complex.log_re,Complex.normSq]
      field_simp
    rw [h2]
    have h3 : Real.log ‖q‖ < -2*Real.pi*Y := by
      rw [Real.log_lt_iff_lt_exp (norm_pos_iff.2 hq)]
      exact h1
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨q,hqρ,hq⟩ := native_correction_nonzero c hc ρ hρ hρr
  by_cases hq0 : q=0
  · -- at the centre by continuity
    subst hq0
    have hcont : ContinuousAt (nativeCuspCorrection c) 0 := by
      have hball : (0:ℂ) ∈ Metric.ball (0:ℂ) (nativeCuspData c).radius :=
        Metric.mem_ball_self (nativeCuspData c).positive
      refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
      exact (((nativeCuspPeriodData c hc).holomorphic i j) 0 hball).continuousAt
    have hN : {t : ℂ | nativeCuspCorrection c t ≠ 0} ∩ Metric.ball 0 ρ ∈ 𝓝 (0:ℂ) :=
      Filter.inter_mem (hcont.eventually_ne hq) (Metric.ball_mem_nhds 0 hρ)
    obtain ⟨ε,hε,hεN⟩ := Metric.mem_nhds_iff.1 hN
    have ht : ((ε/2:ℝ):ℂ) ∈ Metric.ball (0:ℂ) ε := by
      rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    obtain ⟨h1,h2⟩ := hεN ht
    refine h1 (hsmall _ ?_ ?_)
    · exact_mod_cast (half_pos hε).ne'
    · simpa [Metric.mem_ball,dist_zero_right] using h2
  · exact hq (hsmall q hq0 hqρ)

end Center.Native.Complex.CuspFilling
