/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FixedCarrierAtlas
import Center.Native.Complex.SignedAnnulus
import Center.Native.Complex.CuspScope
import Lib.Geometry.Complex.Real
import Lib.Geometry.Complex.RadialObstruction

/-!
# Native smooth criteria and obstructions

The complex structure carried by local analytic data `D` induces the preassigned real smooth
structure of the closed center exactly when `α` and `β` are real local diffeomorphisms into it.

The literal collar identification `e(m, r) ↦ f(m, r)` of the native end with the punctured small
cap is not holomorphic for the constructed open atlas and the natural cap atlas: along the
holomorphic section `w ↦ [(w, 0)]` of the open center its cap height is
`(1/(2 Im w)) e^{4πi Re w}`, which is not holomorphic, since multiplied by `e^{-4πiw}` it becomes
the real nonconstant function `e^{4π Im w}/(2 Im w)`.

The native cap height is real smooth. A map `F` from the small cap with `q ∘ F = φ ∘ t` near a
point of the central fibre, for the flat radial map `φ(t) = e^{-2π/|t|} t/|t|` and a function `q`
of surjective differential, is not a local diffeomorphism there: the differential of `φ` vanishes
at `0`. In particular a homeomorphism of the small cap onto the corrected filling which carries
`t` to the radial base change `φ(t)` of the filling height is not a diffeomorphism, at a point of
the divisor where the filling height has nonzero differential.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry

/-- The function `(κ/Im w) e^{iω Re w}` is not holomorphic on any half-plane `Y < Im w`: multiplied
by `e^{-iωw}` it is the real function `κ e^{ω Im w}/Im w`, which is not constant. -/
private theorem literal_not_differentiable (k a Y : ℝ) (hk : k ≠ 0) (ha : 0 < a) (hY : 0 ≤ Y) :
    ¬ DifferentiableOn ℂ (fun w : ℂ => ((k/w.im : ℝ) : ℂ) * Complex.exp (a*Complex.I*w.re))
      {w : ℂ | Y < w.im} := by
  intro hd
  set U : Set ℂ := {w : ℂ | Y < w.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsConnected U := by
    refine ⟨⟨(Y+1)*Complex.I, by simp [hU]⟩, ?_⟩
    exact (convex_halfSpace_im_gt Y).isPreconnected
  let h : ℂ → ℂ := fun w => ((k/w.im : ℝ) : ℂ) * Complex.exp (a*Complex.I*w.re) *
    Complex.exp (-(a*Complex.I*w))
  have hhd : DifferentiableOn ℂ h U :=
    hd.mul ((Complex.differentiable_exp.comp ((differentiable_id.const_mul _).neg)).differentiableOn)
  have hval : ∀ w ∈ U, h w = ((k/w.im * Real.exp (a*w.im) : ℝ) : ℂ) := by
    intro w _
    have he : (a:ℂ)*Complex.I*(w.re : ℂ) + -((a:ℂ)*Complex.I*w) = ((a*w.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    change ((k/w.im : ℝ) : ℂ) * Complex.exp ((a:ℂ)*Complex.I*(w.re : ℂ)) *
      Complex.exp (-((a:ℂ)*Complex.I*w)) = _
    rw [mul_assoc, ← Complex.exp_add, he, ← Complex.ofReal_exp]
    push_cast
    ring
  obtain ⟨c₀, hc₀⟩ := (hhd.analyticOnNhd hUo).eq_const_of_im_eq_const
    (c₀ := 0) (fun w hw => by rw [hval w hw, Complex.ofReal_im]) hUo hUc
  set T : ℝ := Y + 1 + 1/a with hT
  have hT0 : 0 < T := by positivity
  have haT : 1 < a*T := by
    rw [hT]
    have : a*(Y+1+1/a) = a*(Y+1) + 1 := by field_simp
    rw [this]
    nlinarith
  have hTY : Y < T := by
    rw [hT]
    have : 0 < 1/a := by positivity
    linarith
  have hm1 : (T:ℂ)*Complex.I ∈ U := by
    show Y < ((T:ℂ)*Complex.I).im
    simpa using hTY
  have hm2 : ((2*T : ℝ):ℂ)*Complex.I ∈ U := by
    show Y < (((2*T : ℝ):ℂ)*Complex.I).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero]
    linarith
  have h1 : h ((T:ℂ)*Complex.I) = h (((2*T : ℝ):ℂ)*Complex.I) := by
    rw [hc₀ _ hm1, hc₀ _ hm2]
  rw [hval _ hm1, hval _ hm2] at h1
  have h2 := Complex.ofReal_injective h1
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at h2
  -- `κ e^{ωT}/T = κ e^{2ωT}/(2T)` forces `e^{ωT} = 2`
  have h3 : Real.exp (a*T) = 2 := by
    have hE : Real.exp (a*(2*T)) = Real.exp (a*T) * Real.exp (a*T) := by
      rw [← Real.exp_add]; ring_nf
    have hkT : k/T ≠ 0 := div_ne_zero hk hT0.ne'
    have h5 : k/T * Real.exp (a*T) = k/T * (Real.exp (a*T) * Real.exp (a*T) / 2) := by
      rw [h2, hE]
      field_simp
    have h6 := mul_left_cancel₀ hkT h5
    have hexp : 0 < Real.exp (a*T) := Real.exp_pos _
    nlinarith
  have h4 : (2:ℝ) < Real.exp (a*T) := by
    have := Real.add_one_lt_exp (show a*T ≠ 0 by linarith)
    linarith
  linarith

/-- The literal cap height `((1/2)/Im w) e^{4πi Re w}` of the horocyclic parameter `w` is not
holomorphic on `Im w > 1/2`. -/
theorem native_literal_height_not_holomorphic :
    ¬ DifferentiableOn ℂ (fun w : ℂ => (((1/2:ℝ)/w.im : ℝ) : ℂ) *
      Complex.exp (4*Real.pi*Complex.I*w.re)) {w : ℂ | (1/2:ℝ) < w.im} := by
  have h := literal_not_differentiable (1/2) (4*Real.pi) (1/2) (by norm_num) (by positivity)
    (by norm_num)
  simpa using h

/-- The native cap height is real smooth. -/
theorem native_height_smooth :
    ContMDiff 𝓘(ℝ,Center.Native.ModelSpace) 𝓘(ℝ,ℂ) ∞ ToricCap.capHeight := by
  have := Center.Native.Complex.CuspFilling.native_natural_complex.2.2.1
  exact ComplexManifold.contMDiff_real_of_holomorphic
    Center.Native.Complex.CuspFilling.native_natural_complex.2.2.2.2.1

section RealLocalDiffeo
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]

/-- A holomorphic local diffeomorphism is a real smooth local diffeomorphism. -/
private theorem real_isLocalDiffeomorph {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 f) : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f := by
  intro x
  obtain ⟨Φ, hx, heq⟩ := hf x
  refine ⟨{ toPartialEquiv := Φ.toPartialEquiv
            open_source := Φ.open_source
            open_target := Φ.open_target
            contMDiffOn_toFun := fun y hy =>
              (ComplexManifold.contMDiffAt_real_of_holomorphic
                (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hy))).contMDiffWithinAt
            contMDiffOn_invFun := fun y hy =>
              (ComplexManifold.contMDiffAt_real_of_holomorphic
                (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy))).contMDiffWithinAt },
    hx, heq⟩

end RealLocalDiffeo

/-- The carried complex structure induces the smooth structure of the closed center exactly when
both parameterizations are real local diffeomorphisms into it. -/
theorem AnalyticCenterData.native_smooth_criterion (D : AnalyticCenterData) :
    (Smooth D.atlas closedCenter.chartedSpace id ∧ Smooth closedCenter.chartedSpace D.atlas id) ↔
    (letI := D.openAtlas.charts; letI := D.capAtlas.charts
     IsLocalDiffeomorph 𝓘(ℝ,E₃) 𝓘(ℝ,closedCenter.Model) ∞ D.alpha ∧
       IsLocalDiffeomorph 𝓘(ℝ,E₃) 𝓘(ℝ,closedCenter.Model) ∞ D.beta) := by
  let _ := D.openAtlas.charts
  have := D.openAtlas.manifold
  let _ := D.capAtlas.charts
  have := D.capAtlas.manifold
  have hP : IsManifold 𝓘(ℝ,E₃) ∞ OpenCenter := ComplexManifold.induced_real_isManifold
  have hQ : IsManifold 𝓘(ℝ,E₃) ∞ D.Cap := ComplexManifold.induced_real_isManifold
  have hc : letI := D.atlas; IsManifold 𝓘(ℝ,E₃) ∞ (closedCenter.Space 0) := by
    let _ := D.atlas
    have := D.manifold
    exact ComplexManifold.induced_real_isManifold
  obtain ⟨hla, hlb⟩ := D.localDiffeomorph
  have ha : letI := D.atlas; IsLocalDiffeomorph 𝓘(ℝ,E₃) 𝓘(ℝ,E₃) ∞ D.alpha := by
    let _ := D.atlas
    exact real_isLocalDiffeomorph hla
  have hb : letI := D.atlas; IsLocalDiffeomorph 𝓘(ℝ,E₃) 𝓘(ℝ,E₃) ∞ D.beta := by
    let _ := D.atlas
    exact real_isLocalDiffeomorph hlb
  exact ComplexManifold.smooth_identity_iff_on_two_parameterizations D.atlas
    closedCenter.chartedSpace hc closedCenter.isManifold D.alpha D.beta
    D.parameterizations.2.2.1 ha hb

/-- A map from the small cap whose composite with a function of surjective differential is the
flat radial map of the native height near a point of the central fibre is not a local
diffeomorphism there. -/
theorem native_height_rank_obstruction {Y : Type} [TopologicalSpace Y]
    [ChartedSpace E₃ Y] [IsManifold 𝓘(ℝ,E₃) ∞ Y]
    (δ : ℝ) (x : smallCap δ) (q : Y → ℂ) (F : smallCap δ → Y)
    (hx : ToricCap.capHeight x.val=0)
    (hq : MDifferentiableAt 𝓘(ℝ,E₃) 𝓘(ℝ,ℂ) q (F x))
    (hsur : Surjective (mfderiv 𝓘(ℝ,E₃) 𝓘(ℝ,ℂ) q (F x)))
    (hbase : (q ∘ F) =ᶠ[nhds x]
      (fun n : smallCap δ => ComplexManifold.flatRadial (2*Real.pi) (ToricCap.capHeight n.val))) :
    ¬ IsLocalDiffeomorphAt 𝓘(ℝ,Center.Native.ModelSpace) 𝓘(ℝ,E₃) 1 F x := by
  intro hF
  have : IsManifold 𝓘(ℝ,Center.Native.ModelSpace) 1 (smallCap δ) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ,E₃) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have ht : MDifferentiableAt 𝓘(ℝ,Center.Native.ModelSpace) 𝓘(ℝ,ℂ)
      (fun n : smallCap δ => ToricCap.capHeight n.val) x :=
    ((native_height_smooth.comp contMDiff_subtype_val) x).mdifferentiableAt (by simp)
  have hd0 : HasFDerivAt (ComplexManifold.flatRadial (2*Real.pi)) (0 : ℂ →L[ℝ] ℂ)
      (ToricCap.capHeight x.val) := by
    rw [hx]
    exact ComplexManifold.flatRadial_hasFDerivAt _ (by positivity)
  have hη : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (ComplexManifold.flatRadial (2*Real.pi))
      (ToricCap.capHeight x.val) := hd0.differentiableAt.mdifferentiableAt
  have hr : Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)
        (ComplexManifold.flatRadial (2*Real.pi)) (ToricCap.capHeight x.val)).toLinearMap) <
      Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ,E₃) 𝓘(ℝ,ℂ) q (F x)).toLinearMap) := by
    have h1 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (ComplexManifold.flatRadial (2*Real.pi))
        (ToricCap.capHeight x.val) = 0 := by
      rw [mfderiv_eq_fderiv]
      exact hd0.fderiv
    rw [h1, LinearMap.range_eq_top.mpr hsur, finrank_top]
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot]
    show 0 < Module.finrank ℝ ℂ
    rw [Complex.finrank_real_complex]
    norm_num
  exact ComplexManifold.no_localDiffeomorph_of_rank
    (fun n : smallCap δ => ToricCap.capHeight n.val) q (ComplexManifold.flatRadial (2*Real.pi))
    x (F x) ht hq hη hbase.eq_of_nhds hr ⟨F, rfl, hF, hbase⟩

/-- The literal collar identification of the native end with the punctured small cap is not
holomorphic for the constructed open atlas and the natural cap atlas. -/
theorem literal_collar_not_holomorphic (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    letI := (markedOpenAtlas c hc).charts
    letI := Center.Native.Complex.CuspFilling.naturalCapAtlas.charts
    ∀ f : Center.Native.Complex.CuspFilling.nativeEndOpen δ → smallCap δ,
      (∀ q : smallOverlap δ, ∃ hq, f ⟨smallEnd δ q,hq⟩=smallCollar δ q) →
      ¬ ContMDiff 𝓘(ℂ,E₃) 𝓘(ℂ,Fin 3 → ℂ) 1 f := by
  intro f hf hhol
  let _ := (markedOpenAtlas c hc).charts
  have := (markedOpenAtlas c hc).manifold
  let W := Center.Native.Complex.CuspFilling.nativeEndOpen δ
  -- the cap height of the identification is holomorphic on the end
  classical
  let K : OpenCenter → ℂ := fun o => if h : o ∈ W then ToricCap.capHeight (f ⟨o, h⟩).val else 0
  have hK : ContMDiffOn 𝓘(ℂ,E₃) 𝓘(ℂ) 1 K W := by
    have hcap := Center.Native.Complex.CuspFilling.native_natural_complex.2.2.2.2.1
    have h1 : ContMDiff 𝓘(ℂ,E₃) 𝓘(ℂ) 1 (fun o : W => ToricCap.capHeight (f o).val) :=
      hcap.comp (contMDiff_subtype_val.comp hhol)
    refine (ComplexManifold.holomorphic_on_open_iff W K).2 (h1.congr fun o => ?_)
    simp only [K, dif_pos o.2]
    rfl
  -- the holomorphic section `w ↦ [(z(w), 0)]` with `cuspParameter (z(w)) = w`
  let G : ℂ → OpenCenter := fun w => openCenterMk
    (Center.Native.Complex.nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex w), 0)
  have hG : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,E₃) 1 G {w : ℂ | 0 < w.im} := by
    have hsec : Hol Center.Native.Complex.baseAtlas.charts (markedOpenAtlas c hc).charts
        (fun z : UpperHalfPlane => openCenterMk (z, (0 : E 4))) :=
      hol_comp _ _ _
        ((vector_sections_fibres (Center.Native.Complex.constructedPeriodInput c hc).periods).1 0)
        (Center.Native.Complex.openCenterMk_holomorphic (Center.Native.Complex.constructedPeriodInput c hc))
    have hinv : Hol Center.Native.Complex.baseAtlas.charts Center.Native.Complex.baseAtlas.charts
        Center.Native.Complex.nativeCuspHomeomorph.symm :=
      Center.Native.Complex.nativeCuspHomeomorph_biholomorphic.2
    intro w hw
    have h1 := (UpperHalfPlane.contMDiffAt_ofComplex (n := 1) hw)
    exact ((hsec.comp hinv) (UpperHalfPlane.ofComplex w)).comp w h1 |>.contMDiffWithinAt
  -- on a deep half-plane the composite is the literal cap height
  set Y₀ : ℝ := max 1 (1/δ) with hY₀
  have hY1 : (1:ℝ) ≤ Y₀ := le_max_left _ _
  have hYδ : 1/δ ≤ Y₀ := le_max_right _ _
  have hpar : ∀ w : ℂ, 0 < w.im → Center.Native.Complex.cuspParameter
      (Center.Native.Complex.nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex w)) = w := by
    intro w hw
    rw [← (Center.Native.Complex.nativeCuspHomeomorph_apply _).1, Homeomorph.apply_symm_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hmem : ∀ w : ℂ, Y₀ < w.im → G w ∈ W := by
    intro w hw
    refine Center.Native.Complex.CuspFilling.nativeEndOpen_mk_mem δ hδ hδ1 _ 0 ?_
    rw [hpar w (by linarith)]
    linarith
  have hval : ∀ w : ℂ, Y₀ < w.im →
      K (G w) = ((1/w.im : ℝ) : ℂ) * Complex.exp (((2*Real.pi : ℝ) : ℂ)*Complex.I*w.re) := by
    intro w hw
    have hw0 : 0 < w.im := by linarith
    let t : Collar := ⟨1/w.im, by positivity, by rw [div_lt_one hw0]; linarith⟩
    have htδ : (t : ℝ) < δ := by
      change 1/w.im < δ
      rw [div_lt_iff₀ hw0]
      have := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt hYδ hw)
      linarith
    have hz : Center.Native.Complex.nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex w) =
        horoPoint (1/2) (by norm_num) w.re t := by
      apply cuspCoord.injective
      apply UpperHalfPlane.ext
      have h1 := hpar w hw0
      rw [Center.Native.Complex.cuspParameter] at h1
      rw [cuspCoord_horoPoint]
      apply Complex.ext
      · have := congrArg Complex.re h1
        simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at this
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
        linarith
      · have := congrArg Complex.im h1
        simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at this
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
        have ht : (t:ℝ) = 1/w.im := rfl
        rw [ht, add_zero]
        field_simp
        linarith
    have hG' : G w = toricCuspCap.cuspEnd (Center.Native.Complex.nativeBoundaryMk w.re 0, t) := by
      change openCenterMk (Center.Native.Complex.nativeCuspHomeomorph.symm
        (UpperHalfPlane.ofComplex w), 0) = _
      rw [hz, cuspEnd_boundaryMk]
    let q : smallOverlap δ := ⟨(Center.Native.Complex.nativeBoundaryMk w.re 0, t), htδ⟩
    obtain ⟨hq, hfq⟩ := hf q
    have hGW : G w ∈ W := hmem w hw
    have hK1 : K (G w) = ToricCap.capHeight (f ⟨smallEnd δ q, hq⟩).val := by
      simp only [K, dif_pos hGW]
      congr 3
      exact Subtype.ext hG'
    rw [hK1, hfq]
    change ToricCap.capHeight (toricCuspCap.shearedCollar 0 q.val) = _
    rw [shearedCollar_zero]
    change ToricCap.capHeight (ToricCap.collar (Quotient.mk'' (toTorus 0, w.re), t)) = _
    rw [ToricCap.capHeight_collar_mk, ToricCap.logHeight, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log t.2.1]
    have ht : ((t:ℝ):ℂ) = ((1/w.im : ℝ) : ℂ) := rfl
    rw [ht]
    push_cast
    ring_nf
  -- the literal cap height would be holomorphic on the half-plane
  have hcomp : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 (K ∘ G) {w : ℂ | Y₀ < w.im} :=
    hK.comp (hG.mono fun w hw => by
      change Y₀ < w.im at hw
      change 0 < w.im
      linarith) fun w hw => hmem w hw
  have hdiff := (contMDiffOn_iff_contDiffOn.1 hcomp).differentiableOn one_ne_zero
  refine literal_not_differentiable 1 (2*Real.pi) Y₀ one_ne_zero (by positivity) (by linarith)
    (hdiff.congr fun w hw => ?_)
  rw [Function.comp_apply, hval w hw]

/-- The radial base change of horocyclic radius `1/2` is the flat radial map. -/
private theorem nativeRadialBaseChange_half (t : ℂ) :
    Center.Native.Complex.nativeRadialBaseChange (1/2) t = ComplexManifold.flatRadial (2*Real.pi) t := by
  unfold Center.Native.Complex.nativeRadialBaseChange ComplexManifold.flatRadial
  split_ifs with h
  · simp [h]
  · rw [Complex.real_smul]
    congr 4
    ring

section Stratum
open Center.Native.Complex.CuspFilling
attribute [local instance] Center.Native.Complex.C5CorrectedFilling.topology

/-- The corrected filling has a point of its divisor where the height has surjective real
differential: perturb the coordinates of a divisor point in a normal-crossing chart so that
exactly one of them vanishes. -/
private theorem filling_submersion_point {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (A : Center.Native.Complex.C5CorrectedFilling c hc) (hA : ∃ x : A.Space, (A.height x).val = 0) :
    letI := A.atlas.charts
    ∃ y : A.Space, (A.height y).val = 0 ∧
      MDifferentiableAt 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,ℂ) (fun y => (A.height y).val) y ∧
      Surjective (mfderiv 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,ℂ) (fun y => (A.height y).val) y) := by
  classical
  let _ := A.atlas.charts
  have := A.atlas.manifold
  obtain ⟨y0, hy0⟩ := hA
  obtain ⟨φ, hy0φ, -, hφs, hprod⟩ := A.height_charts y0
  have hw0 : ∏ i, φ y0 i = 0 := (hprod y0 hy0φ) ▸ hy0
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hw0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ y0) (φ.map_source hy0φ)
  -- the perturbed coordinates
  let w : Fin 3 → ℂ := fun i => if i = j then 0 else if φ y0 i = 0 then ((ε/2 : ℝ) : ℂ) else φ y0 i
  have hwball : w ∈ Metric.ball (φ y0) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    by_cases hi : i = j
    · subst hi
      have h1 : w i = 0 := by simp [w]
      rw [h1, hj, dist_self]
      exact hε
    · by_cases h0 : φ y0 i = 0
      · have h1 : w i = ((ε/2:ℝ):ℂ) := by simp [w, hi, h0]
        rw [h1, h0, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · have h1 : w i = φ y0 i := by simp [w, hi, h0]
        rw [h1, dist_self]
        exact hε
  have hw : w ∈ φ.target := hball hwball
  have hwj : w j = 0 := by simp [w]
  have hwi : ∀ i, i ≠ j → w i ≠ 0 := by
    intro i hi
    simp only [w, if_neg hi]
    split_ifs with h0
    · exact_mod_cast (half_pos hε).ne'
    · exact h0
  set cst : ℂ := ∏ i ∈ Finset.univ \ {j}, w i with hcst
  have hc0 : cst ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => hwi i (by simpa using hi)
  -- the line through `w` in the direction of the vanishing coordinate
  let γ : ℂ → (Fin 3 → ℂ) := fun s => Function.update w j s
  have hγ0 : γ 0 = w := by
    simp only [γ, ← hwj, Function.update_eq_self]
  have hγc : Continuous γ := continuous_const.update j continuous_id
  have hev : ∀ᶠ s in 𝓝 (0:ℂ), γ s ∈ φ.target :=
    hγc.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact φ.open_target.mem_nhds hw)
  have hval : (fun s => (A.height (φ.symm (γ s))).val) =ᶠ[𝓝 (0:ℂ)] (fun s => s * cst) := by
    filter_upwards [hev] with s hs
    rw [hprod _ (φ.map_target hs), φ.right_inv hs]
    simp only [γ]
    rw [Finset.prod_update_of_mem (Finset.mem_univ j)]
  -- the point of the divisor
  have hγw : γ 0 ∈ φ.target := by rw [hγ0]; exact hw
  have hyS : (φ.symm ∘ γ) 0 ∈ φ.source := φ.map_target hγw
  have hy0' : (A.height ((φ.symm ∘ γ) 0)).val = 0 := by
    rw [hprod _ hyS, Function.comp_apply, φ.right_inv hγw, hγ0]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hwj
  -- differentiability
  have hhol : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ) 1 (fun y => (A.height y).val) := A.holomorphic_height
  have hq : MDifferentiableAt 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,ℂ) (fun y => (A.height y).val) ((φ.symm ∘ γ) 0) :=
    (ComplexManifold.contMDiffAt_real_of_holomorphic (hhol _)).mdifferentiableAt (by simp)
  have hγd : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 γ := by
    apply ContDiff.contMDiff
    exact contDiff_update 1 w j
  have hsymm : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 φ.symm (γ 0) :=
    (hφs : ContMDiffOn _ _ 1 φ.symm φ.target).contMDiffAt (φ.open_target.mem_nhds hγw)
  have hg : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℂ) (φ.symm ∘ γ) 0 :=
    (ComplexManifold.contMDiffAt_real_of_holomorphic (hsymm.comp 0 (hγd 0))).mdifferentiableAt
      (by simp)
  have hchain := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,Fin 3 → ℂ)) (I'' := 𝓘(ℝ,ℂ)) 0 hq hg
  -- the derivative of the composite is multiplication by `cst`
  let L : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.id ℂ ℂ).smulRight cst).restrictScalars ℝ
  have hL : ∀ s, L s = s * cst := fun s => by simp [L]
  have hcomp : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ((fun y => (A.height y).val) ∘ (φ.symm ∘ γ)) 0 = L := by
    have hev' : ((fun y => (A.height y).val) ∘ (φ.symm ∘ γ)) =ᶠ[𝓝 (0:ℂ)] ⇑L :=
      hval.trans (Filter.Eventually.of_forall fun s => (hL s).symm)
    rw [hev'.mfderiv_eq, mfderiv_eq_fderiv]
    exact L.fderiv
  have key : ∀ v : ℂ, (mfderiv 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,ℂ) (fun y => (A.height y).val) ((φ.symm ∘ γ) 0))
      ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℂ) (φ.symm ∘ γ) 0) v) = L v := fun v => by
    have := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) (hchain.symm.trans hcomp)
    exact this
  refine ⟨(φ.symm ∘ γ) 0, hy0', hq, fun z => ?_⟩
  let z' : ℂ := z
  refine ⟨(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℂ) (φ.symm ∘ γ) 0) (z' / cst), ?_⟩
  rw [key, hL, div_mul_cancel₀ z' hc0]

end Stratum

/-- A homeomorphism of the small cap onto the corrected filling which carries the native height to
the radial base change of the filling height and identifies the divisor strata is not a
diffeomorphism. -/
theorem native_stratum_comparison_obstruction {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    letI := C.attachment.filling.topology
    ∀ F : smallCap C.attachment.radius ≃ₜ C.attachment.filling.Space,
      (∀ x, (C.attachment.filling.height (F x)).val=
        Center.Native.Complex.nativeRadialBaseChange (1/2) (ToricCap.capHeight x.val)) →
      (∀ x k, ComplexGeometry.CuspFilling.CrossingAt Center.Native.Complex.CuspFilling.naturalCapAtlas
        ToricCap.capHeight x.val k ↔ ComplexGeometry.CuspFilling.CrossingAt C.attachment.filling.atlas
          (fun y => (C.attachment.filling.height y).val) (F x) k) →
      ¬ (Smooth (inferInstance : ChartedSpace Center.Native.ModelSpace (smallCap C.attachment.radius))
          C.attachment.filling.atlas.charts F ∧
        Smooth C.attachment.filling.atlas.charts
          (inferInstance : ChartedSpace Center.Native.ModelSpace (smallCap C.attachment.radius)) F.symm) := by
  intro F hrad _ hsm
  let A := C.attachment.filling
  let _ := A.topology
  let _ := A.atlas.charts
  have := A.atlas.manifold
  have : IsManifold 𝓘(ℝ,Fin 3 → ℂ) ∞ A.Space := ComplexManifold.induced_real_isManifold
  have : IsManifold 𝓘(ℝ,Fin 3 → ℂ) 1 A.Space := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ,Center.Native.ModelSpace) 1 (smallCap C.attachment.radius) :=
    IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨hs1, hs2⟩ := hsm
  obtain ⟨y, hy0, hq, hsur⟩ := filling_submersion_point A C.attachment.nonempty_divisor
  set x := F.symm y with hx
  have hFx : F x = y := F.apply_symm_apply y
  -- the native height vanishes at `x`
  have hx0 : ToricCap.capHeight x.val = 0 := by
    have h := hrad x
    rw [hFx, hy0, nativeRadialBaseChange_half] at h
    by_contra hne
    have hn := h.symm
    unfold ComplexManifold.flatRadial at hn
    rw [if_neg hne] at hn
    have : (Real.exp (-(2*Real.pi)/‖ToricCap.capHeight x.val‖)/‖ToricCap.capHeight x.val‖ : ℝ) ≠ 0 :=
      div_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hne)
    exact hne ((smul_eq_zero.mp hn).resolve_left this)
  -- `F` is a local diffeomorphism at `x`
  let Φ : Diffeomorph 𝓘(ℝ,Center.Native.ModelSpace) 𝓘(ℝ,Fin 3 → ℂ) (smallCap C.attachment.radius)
      A.Space 1 :=
    { toEquiv := F.toEquiv
      contMDiff_toFun := (hs1 : ContMDiff _ _ ∞ F).of_le (by simp)
      contMDiff_invFun := (hs2 : ContMDiff _ _ ∞ F.symm).of_le (by simp) }
  have hF : IsLocalDiffeomorphAt 𝓘(ℝ,Center.Native.ModelSpace) 𝓘(ℝ,Fin 3 → ℂ) 1 F x :=
    Φ.isLocalDiffeomorph x
  have ht : MDifferentiableAt 𝓘(ℝ,Center.Native.ModelSpace) 𝓘(ℝ,ℂ)
      (fun n : smallCap C.attachment.radius => ToricCap.capHeight n.val) x :=
    ((native_height_smooth.comp contMDiff_subtype_val) x).mdifferentiableAt (by simp)
  have hd0 : HasFDerivAt (ComplexManifold.flatRadial (2*Real.pi)) (0 : ℂ →L[ℝ] ℂ)
      (ToricCap.capHeight x.val) := by
    rw [hx0]
    exact ComplexManifold.flatRadial_hasFDerivAt _ (by positivity)
  have hη : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (ComplexManifold.flatRadial (2*Real.pi))
      (ToricCap.capHeight x.val) := hd0.differentiableAt.mdifferentiableAt
  have hbase : (A.height (F x)).val =
      ComplexManifold.flatRadial (2*Real.pi) (ToricCap.capHeight x.val) := by
    rw [hrad x, nativeRadialBaseChange_half]
  have hr : Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)
        (ComplexManifold.flatRadial (2*Real.pi)) (ToricCap.capHeight x.val)).toLinearMap) <
      Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,ℂ)
        (fun y => (A.height y).val) (F x)).toLinearMap) := by
    have h1 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (ComplexManifold.flatRadial (2*Real.pi))
        (ToricCap.capHeight x.val) = 0 := by
      rw [mfderiv_eq_fderiv]
      exact hd0.fderiv
    rw [h1, hFx, LinearMap.range_eq_top.mpr hsur, finrank_top]
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot]
    show 0 < Module.finrank ℝ ℂ
    rw [Complex.finrank_real_complex]
    norm_num
  exact ComplexManifold.no_localDiffeomorph_of_rank
    (fun n : smallCap C.attachment.radius => ToricCap.capHeight n.val) (fun y => (A.height y).val)
    (ComplexManifold.flatRadial (2*Real.pi)) x (F x) ht (hFx ▸ hq) hη hbase hr
    ⟨F, rfl, hF, Filter.Eventually.of_forall fun n => by
      simp only [Function.comp_apply]
      rw [hrad n, nativeRadialBaseChange_half]⟩

end Center.Native.Complex.FixedCarrier
end
