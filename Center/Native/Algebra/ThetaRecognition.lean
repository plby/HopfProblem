/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.ScalarLift
import Lib.Geometry.Complex.Surface.AutomorphicVanishing
import Lib.Analysis.SpecialFunctions.JacobiTheta.Product
import Center.Native.Complex.SecondExtension
import Center.Native.Complex.PeriodPlane
import Lib.Geometry.Complex.Surface.DifferentialRatio
import Mathlib.Analysis.Meromorphic.Order
import Lib.Geometry.Complex.Surface.CyclicDescent
import Lib.Analysis.SpecialFunctions.JacobiTheta.Modular
import Lib.Geometry.Complex.Surface.Compact
import Lib.Analysis.SpecialFunctions.Elliptic.WeierstrassDegeneration
import Lib.Analysis.SpecialFunctions.Elliptic.WeierstrassVariation
import Lib.Analysis.Complex.Mobius
import Lib.Geometry.Complex.Cusp.Minimum
import Lib.Analysis.Complex.ExponentialCover
import Lib.LinearAlgebra.ColumnKernel
import Center.Native.Algebra.PeriodConvention

/-!
# Theta recognition of the native period functions

The native base `ℍ` modulo the native triangle group is an analytic sphere quotient with coarse
coordinate `H`, and the selected period functions are the scalar lift `t` (in the lower
half-plane), the first affine function `u` and the shifted second affine functions
`v_c = v₀ + c`. This file identifies them with theta and Weierstrass functions.

* The derivative ratio `G = H²(H-1) dt/dH` has weight `-2`, divisor `4, 2` at the elliptic points
  and a double pole at the cusp; weight-two functions have orders `≡ 2` modulo `3` and `4`.
* The theta expression `Φ_c = e^{-2πiv_c} ϑ(u; -t)^{12} / ϑ'(0; -t)^4` is invariant, descends to
  the coarse sphere and is therefore constant; its value at the cusp is
  `Ψ(c) = 186624 π⁻⁴ e^{-2πic}`, and `u` avoids the lattice `ℤ + tℤ`.
* The Weierstrass function `W = ℘(u; t)` has weight two, and automorphic vanishing of `G W`
  gives `℘(u; t) = 0`.
* The real discriminant `d_c` is invariant, attains its minimum `d_min`, and `d_c > 0` exactly
  for `Im c > -d_min`; on this half-plane `Ψ` is a universal covering of
  `{|Ψ| > C_* e^{-2πd_min}}` with fibres `c + ℤ` and logarithmic parameter `ℓ = -2πic`, and the
  fixed normalized period plane recovers `c`.
* In the converted coordinates `(T, U, B)` of the period convention dictionary,
  `℘(U; T) = 0`, `e^{2πiB} = Ψ(c) ϑ'(0; T)^4 / ϑ(U; T)^{12}` and the converted discriminant is
  negative.
-/

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition
open Center.Native.Complex
open ComplexGeometry

/-- The selected scalar period function. -/
abbrev period := scalarLift
/-- The normalized coarse coordinate. -/
abbrev coarse := nativeCoarseCoordinate
/-- Holomorphy on the native base. -/
abbrev NativeHol (f : UpperHalfPlane → ℂ) := Hol baseAtlas.charts complexCharts f

private theorem coarse_surjective : Function.Surjective coarse := by
  intro w
  obtain ⟨z, hz⟩ := Quotient.exists_rep ((trianglePlaneEquiv nativeTriangle).symm w)
  refine ⟨z, ?_⟩
  change triangleCoordinate nativeTriangle z = w
  rw [triangleCoordinate_eq]
  change trianglePlaneEquiv nativeTriangle (Quotient.mk _ z) = w
  rw [hz, Equiv.apply_symm_apply]

private theorem coarse_orbits (x y : UpperHalfPlane) :
    coarse x = coarse y ↔ ∃ g : Center.Native.Γ, g • x = y := by
  change triangleCoordinate nativeTriangle x = triangleCoordinate nativeTriangle y ↔ _
  rw [triangleCoordinate_orbits]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h.symm
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact (Quotient.sound (s := MulAction.orbitRel Center.Native.Γ UpperHalfPlane) (a := y) (b := x)
      ⟨g, hg⟩).symm

/-- A holomorphic function of the ambient coordinate with nonzero derivative at a point of the
upper half-plane is a centered chart there, with analytic ambient inverse. -/
private theorem upper_chart (p : UpperHalfPlane) (φ : ℂ → ℂ) (hφ : AnalyticAt ℂ φ p)
    (h0 : φ p = 0) (hd : deriv φ p ≠ 0) (U : Set ℂ) (hU : U ∈ 𝓝 (p : ℂ)) :
    ∃ c : CenteredCurveChart baseAtlas p, ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = p ∧
      (∀ z ∈ c.chart.source, c.chart z = φ z ∧ (z : ℂ) ∈ U) ∧
      (∀ w ∈ c.chart.target, (c.chart.symm w : ℂ) = ψ w) := by
  have hH : {w : ℂ | 0 < w.im} ∈ 𝓝 (p : ℂ) :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hφ.eventually_analyticAt.and (Filter.inter_mem hU hH)))
  set D := Metric.ball (p : ℂ) r
  have hDa : AnalyticOnNhd ℂ φ D := fun w hw => (hball hw).1
  have hf : ContDiffOn ℂ 1 φ D := hDa.contDiffOn Metric.isOpen_ball.uniqueDiffOn
  obtain ⟨ψ₀, hψ₀, hp₀, hsub, hinv⟩ := holomorphic_inverse_chart Metric.isOpen_ball hf
    (Metric.mem_ball_self hr) hd
  let e₀ : OpenPartialHomeomorph UpperHalfPlane ℂ :=
    UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph _
  let e := e₀.trans ψ₀
  have hpe : p ∈ e.source := ⟨trivial, hp₀⟩
  have hep : e p = 0 := by
    change ψ₀ (p : ℂ) = 0
    rw [hψ₀]; exact h0
  have h0t : (0 : ℂ) ∈ e.target := hep ▸ e.map_source hpe
  obtain ⟨ρ, hρ, hρb⟩ := Metric.isOpen_iff.1 e.open_target 0 h0t
  let d := (e.symm.restrOpen (Metric.ball 0 ρ) Metric.isOpen_ball).symm
  have hdsrc : ∀ z ∈ d.source, z ∈ e.source := fun z hz => hz.1
  have hdapp : ∀ z, d z = φ z := fun z => by
    change ψ₀ (z : ℂ) = φ z
    rw [hψ₀]
  have hDH : ∀ w ∈ D, 0 < w.im := fun w hw => (hball hw).2.2
  have hhol : HolOn baseAtlas.charts complexCharts d d.source := by
    change ContMDiffOn _ _ 1 d d.source
    have hc : ContMDiffOn (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1
        (fun z : UpperHalfPlane => φ (z : ℂ)) {z | (z : ℂ) ∈ D} :=
      hf.contMDiffOn.comp UpperHalfPlane.contMDiff_coe.contMDiffOn (fun z hz => hz)
    refine (hc.mono fun z hz => ?_).congr fun z _ => hdapp z
    exact hsub (hdsrc z hz).2
  refine ⟨{ chart := d
            mem_source := ⟨hpe, by change e p ∈ Metric.ball (0 : ℂ) ρ; rw [hep]; exact Metric.mem_ball_self hρ⟩
            center := by rw [hdapp, h0]
            radius := ρ
            positive := hρ
            target := Set.inter_eq_right.mpr hρb
            holomorphic := hhol
            inverse_holomorphic := liftGerm_curve_inverse baseAtlas
              ⟨complexCharts, by infer_instance⟩ d hhol }, ψ₀.symm, ?_, ?_, ?_, ?_⟩
  · have hdiff : DifferentiableOn ℂ ψ₀.symm ψ₀.target := hinv.differentiableOn one_ne_zero
    have h0' : (0 : ℂ) ∈ ψ₀.target := h0t.1
    exact hdiff.analyticAt (ψ₀.open_target.mem_nhds h0')
  · have : ψ₀ (p : ℂ) = 0 := by rw [hψ₀]; exact h0
    rw [← this, ψ₀.left_inv hp₀]
  · intro z hz
    refine ⟨hdapp z, ?_⟩
    exact (hball (hsub (hdsrc z hz).2)).2.1
  · intro w hw
    have hwt : w ∈ e.target := hρb (by simpa [d] using hw.2)
    change ((e₀.symm (ψ₀.symm w) : UpperHalfPlane) : ℂ) = ψ₀.symm w
    have hm : ψ₀.symm w ∈ Set.range ((↑) : UpperHalfPlane → ℂ) := by
      have h1 : ψ₀.symm w ∈ ψ₀.source := ψ₀.map_target hwt.1
      exact ⟨⟨ψ₀.symm w, hDH _ (hsub h1)⟩, rfl⟩
    exact UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_right_inv _ hm

private theorem coarse_analytic (z : UpperHalfPlane) :
    AnalyticAt ℂ (fun w : ℂ => coarse (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp
    (nativeCoarseCoordinate_holomorphic.mdifferentiable one_ne_zero)).analyticAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

/-- At a point where the coarse coordinate has local order `m` and a group element fixes the
point with primitive derivative `ξ`, there is a centered chart in which the coarse coordinate is
`w ↦ w^m` and the element is the rotation `w ↦ ξ w`. -/
private theorem power_chart (p : UpperHalfPlane) (m : ℕ) (hm : 0 < m) (s : Center.Native.Γ)
    (hs : s • p = p) (A : ℂ → ℂ) (hA : ∀ z : UpperHalfPlane, ((s • z : UpperHalfPlane) : ℂ) = A z)
    (hAa : AnalyticAt ℂ A p) (ξ : ℂ) (hAd : deriv A p = ξ)
    (hord : analyticOrderAt (fun w : ℂ => coarse (UpperHalfPlane.ofComplex w) - coarse p) p = m) :
    ∃ c : CenteredCurveChart baseAtlas p,
      (fun w => coarse (c.chart.symm w) - coarse p) =ᶠ[𝓝 (0 : ℂ)] (fun w => w^m) ∧
      (fun w => c.chart (s • c.chart.symm w)) =ᶠ[𝓝 (0 : ℂ)] (fun w => ξ * w) ∧
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = p ∧
        ∀ w ∈ c.chart.target, (c.chart.symm w : ℂ) = ψ w := by
  set F : ℂ → ℂ := fun w => coarse (UpperHalfPlane.ofComplex ((p : ℂ) + w)) - coarse p
  have hsh : AnalyticAt ℂ (fun w : ℂ => (p : ℂ) + w) 0 := analyticAt_const.add analyticAt_id
  have hshd : deriv (fun w : ℂ => (p : ℂ) + w) 0 ≠ 0 := by
    rw [deriv_const_add, deriv_id'']; exact one_ne_zero
  have hFa : AnalyticAt ℂ F 0 := by
    have := (coarse_analytic p).sub (analyticAt_const (v := coarse p))
    exact this.comp_of_eq hsh (by simp)
  have hFo : analyticOrderAt F 0 = m := by
    have := analyticOrderAt_comp_of_deriv_ne_zero
      (f := fun w : ℂ => coarse (UpperHalfPlane.ofComplex w) - coarse p) hsh hshd
    rw [add_zero] at this
    rw [← hord, ← this]
    rfl
  obtain ⟨G, hGa, hG0, hGd, hFG⟩ := liftGerm_analytic_power_normal_form hFa m hm hFo
  set φ : ℂ → ℂ := fun z => G (z - p)
  have hsub : AnalyticAt ℂ (fun z : ℂ => z - p) p := analyticAt_id.sub analyticAt_const
  have hφa : AnalyticAt ℂ φ p := hGa.comp_of_eq hsub (by simp)
  have hφ0 : φ p = 0 := by simp [φ, hG0]
  have hφd : deriv φ p ≠ 0 := by
    change deriv (fun z => G (z - p)) p ≠ 0
    rw [deriv_comp_sub_const, sub_self]; exact hGd
  have hT : Tendsto (fun z : ℂ => z - p) (𝓝 (p : ℂ)) (𝓝 0) := by
    simpa using (continuous_sub_right (p : ℂ)).tendsto (p : ℂ)
  set U' : Set ℂ := {z | F (z - p) = G (z - p)^m}
  have hU' : U' ∈ 𝓝 (p : ℂ) := hT.eventually hFG
  have hAT : Tendsto A (𝓝 (p : ℂ)) (𝓝 (p : ℂ)) := by
    have := hAa.continuousAt.tendsto
    rwa [show A p = p by rw [← hA p, hs]] at this
  obtain ⟨c, ψ, hψa, hψ0, hcφ, hcψ⟩ := upper_chart p φ hφa hφ0 hφd (U' ∩ A ⁻¹' U')
    (Filter.inter_mem hU' (hAT hU'))
  have htgt : c.chart.target ∈ 𝓝 (0 : ℂ) := by
    rw [c.target]; exact Metric.ball_mem_nhds 0 c.positive
  have hsymm0 : c.chart.symm 0 = p := by
    rw [← c.center, c.chart.left_inv c.mem_source]
  have hcoarse (y : UpperHalfPlane) : F ((y : ℂ) - p) = coarse y - coarse p := by
    simp [F, UpperHalfPlane.ofComplex_apply]
  -- the power identity
  have hpow : ∀ w ∈ c.chart.target, coarse (c.chart.symm w) - coarse p = w^m := by
    intro w hw
    have hy := c.chart.map_target hw
    obtain ⟨hcy, hyU⟩ := hcφ _ hy
    rw [← hcoarse, hyU.1]
    change φ (c.chart.symm w : ℂ) ^ m = w ^ m
    rw [← hcy, c.chart.right_inv hw]
  refine ⟨c, Filter.eventually_of_mem htgt hpow, ?_, ψ, hψa, hψ0, hcψ⟩
  -- the rotation
  have hcont : ContinuousAt (fun w => s • c.chart.symm w) 0 :=
    (continuous_const_smul s).continuousAt.comp
      (c.chart.continuousAt_symm (by rw [c.target]; exact Metric.mem_ball_self c.positive))
  have hsrc : ∀ᶠ w in 𝓝 (0 : ℂ), s • c.chart.symm w ∈ c.chart.source := by
    apply hcont.preimage_mem_nhds
    simp only [hsymm0, hs]
    exact c.chart.open_source.mem_nhds c.mem_source
  set ρ : ℂ → ℂ := fun w => φ (A (ψ w))
  have hρa : AnalyticAt ℂ ρ 0 := by
    have h1 : AnalyticAt ℂ A (ψ 0) := by rw [hψ0]; exact hAa
    have h2 : AnalyticAt ℂ φ (A (ψ 0)) := by rw [hψ0, ← hA p, hs]; exact hφa
    exact h2.comp (f := A ∘ ψ) (h1.comp hψa)
  have hρeq : (fun w => c.chart (s • c.chart.symm w)) =ᶠ[𝓝 (0 : ℂ)] ρ := by
    filter_upwards [hsrc, htgt] with w hw hwt
    rw [(hcφ _ hw).1, hA, hcψ w hwt]
  have hρpow : ∀ᶠ w in 𝓝 (0 : ℂ), ρ w ^ m = (id w) ^ m := by
    filter_upwards [hsrc, htgt] with w hw hwt
    have hy := c.chart.map_target hwt
    obtain ⟨_, hyU⟩ := hcφ _ hy
    have hAU : A (c.chart.symm w : ℂ) ∈ U' := hyU.2
    change G (A (ψ w) - p)^m = w^m
    rw [← hcψ w hwt, ← hAU, ← hA, hcoarse]
    change nativeCoarseCoordinate (s • _) - nativeCoarseCoordinate p = _
    rw [nativeCoarseCoordinate_invariant]
    exact hpow w hwt
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  obtain ⟨j, hj⟩ := liftGerm_analytic_equal_powers hm hζ hρa analyticAt_id hρpow
  -- identify the root through the derivative
  have hφψ : (φ ∘ ψ) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [htgt] with w hwt
    have hy := c.chart.map_target hwt
    change φ (ψ w) = w
    rw [← hcψ w hwt, ← (hcφ _ hy).1, c.chart.right_inv hwt]
  have hφd' : DifferentiableAt ℂ φ (ψ 0) := by rw [hψ0]; exact hφa.differentiableAt
  have hprod : deriv φ (ψ 0) * deriv ψ 0 = 1 := by
    have := (hφd'.hasDerivAt.comp 0 hψa.differentiableAt.hasDerivAt).deriv
    rw [← this, hφψ.deriv_eq, deriv_id]
  have hdρ : deriv ρ 0 = ξ := by
    have hAd' : DifferentiableAt ℂ A (ψ 0) := by rw [hψ0]; exact hAa.differentiableAt
    have hφd'' : DifferentiableAt ℂ φ (A (ψ 0)) := by
      rw [hψ0, ← hA p, hs]; exact hφa.differentiableAt
    have h := (hφd''.hasDerivAt.comp 0 (hAd'.hasDerivAt.comp 0 hψa.differentiableAt.hasDerivAt)).deriv
    change deriv (φ ∘ A ∘ ψ) 0 = ξ
    rw [h]
    have hAψ : A (ψ 0) = ψ 0 := by rw [hψ0, ← hA p, hs]
    rw [hAψ, hψ0, hAd] at *
    rw [hψ0] at hprod
    linear_combination ξ * hprod
  have hdj : deriv ρ 0 = Complex.exp (2 * Real.pi * Complex.I / m) ^ (j : ℕ) := by
    rw [hj.deriv_eq]
    have := ((hasDerivAt_id (0 : ℂ)).const_mul
      (Complex.exp (2 * Real.pi * Complex.I / m) ^ (j : ℕ))).deriv
    simp only [mul_one] at this
    exact this
  rw [hdρ] at hdj
  filter_upwards [hρeq, hj] with w h1 h2
  rw [h1, h2, ← hdj]
  rfl

/-- Transport of a centered chart by an element of the group. -/
private theorem transport_chart (p : UpperHalfPlane) (g : Center.Native.Γ)
    (c : CenteredCurveChart baseAtlas p) :
    ∃ c' : CenteredCurveChart baseAtlas (g • p),
      (∀ w, c'.chart.symm w = g • c.chart.symm w) ∧ ∀ z, c'.chart z = c.chart (g⁻¹ • z) := by
  have hhol (h : Center.Native.Γ) :
      Hol baseAtlas.charts baseAtlas.charts (Center.Native.baseAction h) :=
    nativeTriangle.holomorphic h
  let e := (Center.Native.baseAction g⁻¹).toOpenPartialHomeomorph.trans c.chart
  have hsymm : ∀ w, e.symm w = g • c.chart.symm w := by
    intro w
    change (Center.Native.baseAction g⁻¹).symm (c.chart.symm w) = _
    rw [map_inv]
    rfl
  have he : HolOn baseAtlas.charts complexCharts e e.source := by
    change ContMDiffOn _ _ 1 (c.chart ∘ Center.Native.baseAction g⁻¹) e.source
    exact (c.holomorphic : ContMDiffOn _ _ 1 c.chart c.chart.source).comp
      ((hhol g⁻¹).contMDiffOn) (fun z hz => hz.2)
  refine ⟨{ chart := e
            mem_source := ⟨trivial, by
              change (g⁻¹ • g • p) ∈ c.chart.source
              rw [inv_smul_smul]; exact c.mem_source⟩
            center := by
              change c.chart (g⁻¹ • g • p) = 0
              rw [inv_smul_smul]; exact c.center
            radius := c.radius
            positive := c.positive
            target := by
              rw [← c.target]
              ext w
              simp [e]
            holomorphic := he
            inverse_holomorphic := liftGerm_curve_inverse baseAtlas
              ⟨complexCharts, by infer_instance⟩ e he }, hsymm, fun z => rfl⟩

private theorem first_chart : ∃ c : CenteredCurveChart baseAtlas nativeFirstPoint,
    (fun w => coarse (c.chart.symm w) - coarse nativeFirstPoint) =ᶠ[𝓝 (0 : ℂ)] (fun w => w^3) ∧
    (fun w => c.chart (Center.Native.a₁ • c.chart.symm w)) =ᶠ[𝓝 (0 : ℂ)]
      (fun w => Complex.exp (2*Real.pi*Complex.I/3) * w) ∧
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = nativeFirstPoint ∧
        ∀ w ∈ c.chart.target, (c.chart.symm w : ℂ) = ψ w := by
  have hd := Center.Native.c₁_sub_coe_ne nativeFirstPoint
  simp only [Center.Native.c₁, Complex.ofReal_add, Complex.ofReal_one] at hd
  have hA : AnalyticAt ℂ nativeFirstMobius nativeFirstPoint :=
    (analyticAt_const.mul (analyticAt_id.add analyticAt_const)).div
      (analyticAt_const.sub analyticAt_id) hd
  have hord := (nativeCoarseCoordinate_elliptic_orders nativeFirstPoint).1
    nativeCoarseCoordinate_values.1
  change analyticOrderAt (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w) -
    nativeCoarseCoordinate nativeFirstPoint) (nativeFirstPoint : ℂ) = 3 at hord
  exact power_chart nativeFirstPoint 3 (by norm_num) Center.Native.a₁
    native_fixed_point_characters.1 nativeFirstMobius (fun z => (native_generator_formulas z).1)
    hA _ native_fixed_point_characters.2.2.1 (by exact_mod_cast hord)

private theorem second_chart : ∃ c : CenteredCurveChart baseAtlas nativeSecondPoint,
    (fun w => coarse (c.chart.symm w) - coarse nativeSecondPoint) =ᶠ[𝓝 (0 : ℂ)] (fun w => w^4) ∧
    (fun w => c.chart (Center.Native.a₂ • c.chart.symm w)) =ᶠ[𝓝 (0 : ℂ)]
      (fun w => Complex.I * w) ∧
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = nativeSecondPoint ∧
        ∀ w ∈ c.chart.target, (c.chart.symm w : ℂ) = ψ w := by
  have hd := Center.Native.one_sub_coe_ne nativeSecondPoint
  have hA : AnalyticAt ℂ nativeSecondMobius nativeSecondPoint :=
    (analyticAt_id.add analyticAt_const).div (analyticAt_const.sub analyticAt_id) hd
  have hord := (nativeCoarseCoordinate_elliptic_orders nativeSecondPoint).2
    nativeCoarseCoordinate_values.2
  change analyticOrderAt (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w) -
    nativeCoarseCoordinate nativeSecondPoint) (nativeSecondPoint : ℂ) = 4 at hord
  exact power_chart nativeSecondPoint 4 (by norm_num) Center.Native.a₂
    native_fixed_point_characters.2.1 nativeSecondMobius (fun z => (native_generator_formulas z).2.1)
    hA _ native_fixed_point_characters.2.2.2 (by exact_mod_cast hord)

private theorem regular_chart (x : UpperHalfPlane) (h0 : coarse x ≠ 0) (h1 : coarse x ≠ 1) :
    ∃ c : CenteredCurveChart baseAtlas x,
    (fun w => coarse (c.chart.symm w) - coarse x) =ᶠ[𝓝 (0 : ℂ)] (fun w => w^1) ∧
    (fun w => c.chart ((1 : Center.Native.Γ) • c.chart.symm w)) =ᶠ[𝓝 (0 : ℂ)]
      (fun w => 1 * w) ∧
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = x ∧
        ∀ w ∈ c.chart.target, (c.chart.symm w : ℂ) = ψ w := by
  have hord := (triangleCoordinate_orders nativeTriangle).2.2 x h0 h1
  change analyticOrderAt (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w) -
    nativeCoarseCoordinate x) (x : ℂ) = 1 at hord
  exact power_chart x 1 one_pos 1 (one_smul _ _) id (fun z => by simp) analyticAt_id 1
    (deriv_id _) (by exact_mod_cast hord)

private theorem local_power_at (x : UpperHalfPlane) : ∃ (c : CenteredCurveChart baseAtlas x) (m : ℕ),
    0 < m ∧ (coarse x ∉ ({0,1} : Finset ℂ) → m = 1) ∧
    (fun w => coarse (c.chart.symm w)-coarse x) =ᶠ[𝓝 (0 : ℂ)] (fun w => w^m) ∧
    ∃ ξ : ℂ, IsPrimitiveRoot ξ m ∧ ∃ g : Center.Native.Γ, g • x = x ∧
      (fun w => c.chart (g • c.chart.symm w)) =ᶠ[𝓝 (0 : ℂ)] (fun w => ξ*w) := by
  by_cases h0 : coarse x = 0
  · obtain ⟨g, rfl⟩ := (coarse_orbits nativeFirstPoint x).mp
      (nativeCoarseCoordinate_values.1.trans h0.symm)
    obtain ⟨c, hpow, hrot, -⟩ := first_chart
    obtain ⟨c', hc's, hc'⟩ := transport_chart nativeFirstPoint g c
    refine ⟨c', 3, by norm_num, fun h => absurd (by simp [h0]) h, ?_,
      Complex.exp (2*Real.pi*Complex.I/3), by exact_mod_cast Complex.isPrimitiveRoot_exp 3 (by norm_num),
      g * Center.Native.a₁ * g⁻¹, ?_, ?_⟩
    · filter_upwards [hpow] with w hw
      rw [hc's]
      change nativeCoarseCoordinate (g • _) - nativeCoarseCoordinate (g • _) = _
      rw [nativeCoarseCoordinate_invariant, nativeCoarseCoordinate_invariant]
      exact hw
    · rw [mul_smul, mul_smul, inv_smul_smul, native_fixed_point_characters.1]
    · filter_upwards [hrot] with w hw
      rw [hc's, hc', mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
      exact hw
  by_cases h1 : coarse x = 1
  · obtain ⟨g, rfl⟩ := (coarse_orbits nativeSecondPoint x).mp
      (nativeCoarseCoordinate_values.2.trans h1.symm)
    obtain ⟨c, hpow, hrot, -⟩ := second_chart
    obtain ⟨c', hc's, hc'⟩ := transport_chart nativeSecondPoint g c
    refine ⟨c', 4, by norm_num, fun h => absurd (by simp [h1]) h, ?_,
      Complex.I, Complex.isPrimitiveRoot_I, g * Center.Native.a₂ * g⁻¹, ?_, ?_⟩
    · filter_upwards [hpow] with w hw
      rw [hc's]
      change nativeCoarseCoordinate (g • _) - nativeCoarseCoordinate (g • _) = _
      rw [nativeCoarseCoordinate_invariant, nativeCoarseCoordinate_invariant]
      exact hw
    · rw [mul_smul, mul_smul, inv_smul_smul, native_fixed_point_characters.2.1]
    · filter_upwards [hrot] with w hw
      rw [hc's, hc', mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
      exact hw
  obtain ⟨c, hpow, hrot, -⟩ := regular_chart x h0 h1
  exact ⟨c, 1, one_pos, fun _ => rfl, hpow, 1, IsPrimitiveRoot.one, 1, one_smul _ _, hrot⟩

/-- The native base is an analytic quotient over the plane: the coarse coordinate identifies the
orbit space with `ℂ`, and has power charts at every point. -/
def nativeQuotient : ComplexGeometry.AnalyticSphereQuotient UpperHalfPlane baseAtlas Center.Native.Γ := by
  exact { coordinate := coarse
          holomorphic := nativeCoarseCoordinate_holomorphic
          punctures := ∅
          range_coordinate := by
            rw [Finset.coe_empty, Set.compl_empty]
            exact coarse_surjective.range_eq
          orbits := coarse_orbits
          action_holomorphic := fun g => nativeTriangle.holomorphic g
          branchValues := {0,1}
          local_power := local_power_at }

/-- The coordinate of the native quotient is the coarse coordinate. -/
theorem nativeQuotient_coordinate : nativeQuotient.coordinate = coarse := rfl

/-- The native quotient has no finite punctures, branch values `0` and `1`, attained at the two
elliptic points. -/
theorem nativeQuotient_marking : nativeQuotient.punctures = ∅ ∧ nativeQuotient.branchValues = {0,1} ∧
    coarse nativeFirstPoint = 0 ∧ coarse nativeSecondPoint = 1 :=
  ⟨rfl, rfl, nativeCoarseCoordinate_values.1, nativeCoarseCoordinate_values.2⟩

/-- The scalar period satisfies the scalar lift condition. -/
theorem scalar_input : ScalarLiftCondition period := scalarLift_spec

private theorem period_regular_multiplicity (z : UpperHalfPlane) (h0 : coarse z ≠ 0)
    (h1 : coarse z ≠ 1) :
    curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ period z = 1 := by
  let f : UpperHalfPlane → LowerHalfPlane := fun w => ⟨scalarLift w,scalarLift_spec.2.1 w⟩
  have hf := hol_lowerHalfPlane_of_im_neg scalarLift scalarLift_spec.1 scalarLift_spec.2.1
  have hc : modularCoordinate ∘ f = nativeCoarseCoordinate :=
    funext fun w => scalarLift_spec.2.2.1 w _
  have hmul := curveMultiplicity_comp baseAtlas lowerAtlas ⟨complexCharts,by infer_instance⟩
    f modularCoordinate hf modularCoordinate_holomorphic z
  rw [hc,lowerAtlas_curveMultiplicity] at hmul
  change curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ nativeCoarseCoordinate z =
    curveMultiplicity lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate (f z) *
      curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ scalarLift z at hmul
  have hc0 : modularCoordinate (f z) ≠ 0 := fun h => h0 ((congrFun hc z).symm.trans h)
  have hc1 : modularCoordinate (f z) ≠ 1 := fun h => h1 ((congrFun hc z).symm.trans h)
  have hmod : curveMultiplicity lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate
      (f z) = 1 := by
    change curveMultiplicity lowerAtlas _
      (fun w => triangleCoordinate modularTriangle (lowerToUpper w)) (f z) = 1
    rw [modularMultiplicity_neg]
    exact (triangleCoordinate_orders modularTriangle).2.2 _ hc0 hc1
  have hnat : curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩
      nativeCoarseCoordinate z = 1 := (triangleCoordinate_orders nativeTriangle).2.2 z h0 h1
  rw [hnat,hmod,one_mul] at hmul
  exact hmul.symm

/-- Values and local orders of the scalar period and of the coarse coordinate at the elliptic
points, and their unramifiedness elsewhere. -/
theorem scalar_finite_input :
    period nativeFirstPoint = (1-Complex.I*Real.sqrt 3)/2 ∧ period nativeSecondPoint = -Complex.I ∧
    curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ period nativeFirstPoint = 1 ∧
    curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ period nativeSecondPoint = 2 ∧
    curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ coarse nativeFirstPoint = 3 ∧
    curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ coarse nativeSecondPoint = 4 ∧
    ∀ z, coarse z ≠ 0 → coarse z ≠ 1 →
      curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ period z = 1 ∧
      curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ coarse z = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := scalarLift_finite_marking
  refine ⟨by rw [period, h1]; rfl, h2, h3, h4,
    (nativeCoarseCoordinate_elliptic_orders nativeFirstPoint).1 nativeCoarseCoordinate_values.1,
    (nativeCoarseCoordinate_elliptic_orders nativeSecondPoint).2 nativeCoarseCoordinate_values.2,
    fun z h0 h1 => ⟨period_regular_multiplicity z h0 h1,
      (triangleCoordinate_orders nativeTriangle).2.2 z h0 h1⟩⟩

/-- Expansion data of the coarse coordinate and of the scalar period at the cusp. -/
structure ScalarCuspData where
  radius : ℝ
  radius_pos : 0 < radius
  height : ℝ
  leading : ℂ
  leading_ne_zero : leading ≠ 0
  h : ℂ → ℂ
  tail : ℂ → ℂ
  unit : ℂ → ℂ
  h_analytic : AnalyticOnNhd ℂ h (Metric.ball 0 radius)
  tail_analytic : AnalyticOnNhd ℂ tail (Metric.ball 0 radius)
  unit_analytic : AnalyticOnNhd ℂ unit (Metric.ball 0 radius)
  unit_ne_zero : unit 0 ≠ 0
  expansion : ∀ z, height < (cuspParameter z).im →
    ‖cuspExponential z‖ < radius ∧
    coarse z = leading / cuspExponential z + tail (cuspExponential z) ∧
    period z = -cuspParameter z+h (cuspExponential z) ∧
    JacobiTheta.nome (-period z) = cuspExponential z*unit (cuspExponential z)

/-- Cusp expansion data exist. -/
theorem scalarCuspData_exists : Nonempty ScalarCuspData := by
  obtain ⟨εu,Yu,hεu,_,u,hu,hu0,hH⟩ := triangleCoordinate_primitive_pole nativeTriangle
  obtain ⟨εh,Yh,hεh,h,v,hh,hv,hv0,hτ⟩ := scalarLift_cusp
  have huA : AnalyticAt ℂ u 0 := hu 0 (by simpa using hεu)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.mp
    (huA.eventually_analyticAt.and (huA.continuousAt.eventually_ne hu0))
  set r := min δ εh
  have hr : 0 < r := lt_min hδ hεh
  obtain ⟨Yr, -, hYr⟩ := triangleCusp_exponential_small nativeTriangle hr
  set T : ℂ → ℂ := dslope (fun q => (u q)⁻¹) 0
  have hinvd : DifferentiableOn ℂ (fun q => (u q)⁻¹) (Metric.ball 0 r) := fun q hq =>
    ((hδb q (Metric.ball_subset_ball (min_le_left _ _) hq)).1.differentiableAt.inv
      (hδb q (Metric.ball_subset_ball (min_le_left _ _) hq)).2).differentiableWithinAt
  have hT : AnalyticOnNhd ℂ T (Metric.ball 0 r) :=
    ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 hr)).mpr hinvd).analyticOnNhd
      Metric.isOpen_ball
  refine ⟨{ radius := r
            radius_pos := hr
            height := max Yu (max Yh Yr)
            leading := (u 0)⁻¹
            leading_ne_zero := inv_ne_zero hu0
            h := h
            tail := T
            unit := v
            h_analytic := hh.mono (Metric.ball_subset_ball (min_le_right _ _))
            tail_analytic := hT
            unit_analytic := hv.mono (Metric.ball_subset_ball (min_le_right _ _))
            unit_ne_zero := hv0
            expansion := ?_ }⟩
  intro z hz
  have hzu : Yu < (cuspParameter z).im := (le_max_left _ _).trans_lt hz
  have hzh : Yh < (cuspParameter z).im := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hz
  have hzr : Yr < (cuspParameter z).im := (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hz
  have hq : cuspExponential z ≠ 0 := Complex.exp_ne_zero _
  have hqr : ‖cuspExponential z‖ < r := hYr z hzr
  obtain ⟨-, hτ1, hτ2⟩ := hτ z hzh
  refine ⟨hqr, ?_, hτ1, ?_⟩
  · have he := (hH z hzu).2
    change (nativeCoarseCoordinate z)⁻¹ = cuspExponential z * u (cuspExponential z) at he
    have hun : u (cuspExponential z) ≠ 0 :=
      (hδb _ (by simpa using hqr.trans_le (min_le_left _ _))).2
    have hTq : T (cuspExponential z) =
        ((u (cuspExponential z))⁻¹ - (u 0)⁻¹) / cuspExponential z := by
      simp only [T, dslope_of_ne _ hq, slope, sub_zero, vsub_eq_sub, smul_eq_mul]
      ring
    change nativeCoarseCoordinate z = _
    rw [hTq, ← inv_inv (nativeCoarseCoordinate z), he]
    field_simp
    ring
  · change Complex.exp (2*Real.pi*Complex.I*(-scalarLift z)) = _
    rw [← hτ2]
    congr 1
    ring

/-- A chosen expansion of the coarse coordinate and the scalar period at the cusp. -/
def scalarCuspData : ScalarCuspData := Classical.choice scalarCuspData_exists

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition
open Center.Native.Complex
open ComplexGeometry

/-- The selected first affine function. -/
abbrev firstAffine := firstAffineFunction
/-- The selected normalized second affine function. -/
abbrev secondAffine := secondAffineFunction
/-- The second affine function shifted by a constant. -/
def shifted (c : ℂ) (z : UpperHalfPlane) : ℂ := secondAffine z+c

/-- The selected affine functions satisfy their defining conditions. -/
theorem affine_input : FirstAffineCondition firstAffine ∧ NormalizedSecondAffineCondition secondAffine :=
  ⟨firstAffineFunction_spec, secondAffineFunction_spec⟩

/-- The transformation laws of the two affine functions under the generators. -/
theorem affine_laws (z : UpperHalfPlane) :
    firstAffine (Center.Native.a₁ • z) = (1-firstAffine z)/period z ∧
    firstAffine (Center.Native.a₂ • z) = 1+firstAffine z/period z ∧
    secondAffine (Center.Native.a₁ • z) = secondAffine z+2-6*(1-firstAffine z)^2/period z ∧
    secondAffine (Center.Native.a₂ • z) = secondAffine z-3-6*firstAffine z^2/period z := by
  have h1 := secondAffineFunction_spec.1.2.2.1 z
  have h2 := secondAffineFunction_spec.1.2.2.2 z
  exact ⟨firstAffineFunction_spec.2.2.1 z, firstAffineFunction_spec.2.2.2 z,
    by linear_combination h1, by linear_combination h2⟩

/-- The solutions of the second affine problem are exactly the shifts of the normalized one. -/
theorem selected_family (f : UpperHalfPlane → ℂ) :
    SecondAffineCondition f ↔ ∃! c : ℂ, f = shifted c := by
  rw [secondAffine_constant_freedom]
  refine existsUnique_congr fun c => ?_
  rw [funext_iff]
  rfl

/-- Cusp expansion data together with the cusp germs of the two affine functions. -/
structure AffineCuspData extends ScalarCuspData where
  m : ℂ → ℂ
  b : ℂ → ℂ
  m_analytic : AnalyticOnNhd ℂ m (Metric.ball 0 radius)
  b_analytic : AnalyticOnNhd ℂ b (Metric.ball 0 radius)
  b_zero : b 0 = 0
  affine_expansion : ∀ z, height < (cuspParameter z).im →
    firstAffine z = m (cuspExponential z) ∧
    secondAffine z+period z = b (cuspExponential z)

/-- Cusp expansion data of the period and of the affine functions exist. -/
theorem affineCuspData_exists : Nonempty AffineCuspData := by
  obtain ⟨εm, Ym, hεm, m, hm, hmz⟩ := firstAffineFunction_spec.2.1
  obtain ⟨εb, Yb, hεb, b, hb, hb0, hbz⟩ := secondAffineFunction_spec.2
  let D := scalarCuspData
  set r := min D.radius (min εm εb)
  have hr : 0 < r := lt_min D.radius_pos (lt_min hεm hεb)
  have hrD : r ≤ D.radius := min_le_left _ _
  have hrm : r ≤ εm := (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ εb := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Yr, -, hYr⟩ := triangleCusp_exponential_small nativeTriangle hr
  refine ⟨{ radius := r
            radius_pos := hr
            height := max D.height (max (max Ym Yb) Yr)
            leading := D.leading
            leading_ne_zero := D.leading_ne_zero
            h := D.h
            tail := D.tail
            unit := D.unit
            h_analytic := D.h_analytic.mono (Metric.ball_subset_ball hrD)
            tail_analytic := D.tail_analytic.mono (Metric.ball_subset_ball hrD)
            unit_analytic := D.unit_analytic.mono (Metric.ball_subset_ball hrD)
            unit_ne_zero := D.unit_ne_zero
            expansion := ?_
            m := m
            b := b
            m_analytic := hm.mono (Metric.ball_subset_ball hrm)
            b_analytic := hb.mono (Metric.ball_subset_ball hrb)
            b_zero := hb0
            affine_expansion := ?_ }⟩
  · intro z hz
    have hzD : D.height < (cuspParameter z).im := (le_max_left _ _).trans_lt hz
    have hzr : Yr < (cuspParameter z).im :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hz
    exact ⟨hYr z hzr, (D.expansion z hzD).2⟩
  · intro z hz
    have hzm : Ym < (cuspParameter z).im :=
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)).trans_lt hz
    have hzb : Yb < (cuspParameter z).im :=
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)).trans_lt hz
    exact ⟨(hmz z hzm).2, (hbz z hzb).2⟩

/-- A chosen cusp expansion of the period and affine functions. -/
def cuspData : AffineCuspData := Classical.choice affineCuspData_exists
end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition
open Center.Native.Complex
/-- The normalized native period matrix `[Z_c, I₂]`. -/
def periodMatrix (c : ℂ) (z : UpperHalfPlane) : Matrix (Fin 2) (Fin 4) ℂ :=
  !![6*firstAffine z, period z, 1, 0; shifted c z, firstAffine z, 0, 1]
/-- The normalized period plane, the kernel of the period matrix. -/
def periodPlane (c : ℂ) (z : UpperHalfPlane) : Submodule ℂ (Fin 4 → ℂ) :=
  (periodMatrix c z).toLin'.ker
/-- The period plane is the kernel plane of the native graph convention. -/
theorem periodPlane_eq_supplier (c : ℂ) (z : UpperHalfPlane) :
    periodPlane c z = nativeGraphPlane (period z) (firstAffine z) (shifted c z) := rfl
end Center.Native.ThetaRecognition
namespace Center.Native.ThetaRecognition
/-- For an admissible constant the period plane is the selected native period plane. -/
theorem selected_plane (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) (z : UpperHalfPlane) :
    periodPlane c z = (Center.Native.Complex.constructedPeriodInput c hc).periods.plane z := by
  rw [Center.Native.Complex.constructedPeriodInput_kernel, periodPlane_eq_supplier]
  rfl
end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition
open Center.Native.Complex

private theorem period_ne_zero (z : UpperHalfPlane) : period z ≠ 0 := by
  intro h
  have hi := scalarLift_spec.2.1 z
  rw [show scalarLift z = 0 from h, Complex.zero_im] at hi
  exact lt_irrefl _ hi

private theorem peripheral_product (c : ℂ) (z : UpperHalfPlane) :
    period ((Center.Native.a₁ * Center.Native.a₂) • z) = period z+1 ∧
    firstAffine ((Center.Native.a₁ * Center.Native.a₂) • z) = firstAffine z ∧
    shifted c ((Center.Native.a₁ * Center.Native.a₂) • z) = shifted c z-1 := by
  have ht := period_ne_zero z
  obtain ⟨u1, u2, v1, v2⟩ := affine_laws (Center.Native.a₂ • z)
  obtain ⟨u1', u2', v1', v2'⟩ := affine_laws z
  have t1 := scalarLift_spec.2.2.2.1 (Center.Native.a₂ • z)
  have t2 := scalarLift_spec.2.2.2.2 z
  rw [mul_smul]
  refine ⟨?_, ?_, ?_⟩
  · change scalarLift _ = scalarLift z + 1
    rw [t1, t2]; field_simp; ring
  · rw [u1, u2']
    change (1 - (1 + firstAffine z / scalarLift z)) / scalarLift (Center.Native.a₂ • z) = _
    rw [t2]; field_simp; ring
  · simp only [shifted]
    rw [v1, v2', u2']
    change _ + 2 - 6 * (1 - (1 + firstAffine z / scalarLift z))^2 /
      scalarLift (Center.Native.a₂ • z) + c = _
    rw [t2]; field_simp; ring

/-- The positive peripheral element translates the scalar period by `-1` and the second affine
function by `+1`. -/
theorem native_peripheral (c : ℂ) (z : UpperHalfPlane) :
    period (Center.Native.a₀ • z) = period z-1 ∧
    firstAffine (Center.Native.a₀ • z) = firstAffine z ∧
    shifted c (Center.Native.a₀ • z) = shifted c z+1 := by
  obtain ⟨h1, h2, h3⟩ := peripheral_product c (Center.Native.a₀ • z)
  have hz : (Center.Native.a₁ * Center.Native.a₂) • Center.Native.a₀ • z = z := by
    rw [← mul_smul, Center.Native.a₀, mul_inv_cancel, one_smul]
  rw [hz] at h1 h2 h3
  exact ⟨by linear_combination -h1, h2.symm, by linear_combination -h3⟩

/-- The composite of the two generator transformations is the unit translation. -/
theorem native_composition (t u v : ℂ) (ht : t.im ≠ 0) :
    let f := secondTransform t u v
    firstTransform f.1 f.2.1 f.2.2 = (t+1,u,v-1) := by
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  simp only [secondTransform, firstTransform, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition
open Center.Native.Complex
open ComplexGeometry

private theorem period_meromorphic : CurveMeromorphic baseAtlas period := by
  have hcoe : Hol complexCharts sphereAtlas.charts ((↑) : ℂ → RiemannSphere) :=
    (RiemannSphere.standardCharts.affineMap_holomorphic false).of_le (by simp)
  exact sphereMap_meromorphic_coordinate baseAtlas (fun z => (scalarLift z : RiemannSphere))
    (hcoe.comp scalarLift_spec.1)

private theorem coarse_meromorphic : CurveMeromorphic baseAtlas coarse := by
  have hcoe : Hol complexCharts sphereAtlas.charts ((↑) : ℂ → RiemannSphere) :=
    (RiemannSphere.standardCharts.affineMap_holomorphic false).of_le (by simp)
  exact sphereMap_meromorphic_coordinate baseAtlas
    (fun z => (nativeCoarseCoordinate z : RiemannSphere)) (hcoe.comp nativeCoarseCoordinate_holomorphic)

/-- The ratio of differentials `dt/dH` of the scalar period and the coarse coordinate exists. -/
theorem derivativeRatio_exists : ∃ K : UpperHalfPlane → ℂ,
    DifferentialRatio baseAtlas period coarse K :=
  (differentialRatio_exists_unique baseAtlas period coarse period_meromorphic
    coarse_meromorphic).exists

/-- The ratio of differentials `dt/dH`. -/
def derivativeRatio : UpperHalfPlane → ℂ := Classical.choose derivativeRatio_exists
/-- The auxiliary weight-minus-two function `H²(H-1) dt/dH`. -/
def auxiliary (z : UpperHalfPlane) : ℂ := coarse z^2*(coarse z-1)*derivativeRatio z

private theorem derivativeRatio_eq : derivativeRatio = nativeDerivativeRatio :=
  (differentialRatio_exists_unique baseAtlas period coarse period_meromorphic
    coarse_meromorphic).unique (Classical.choose_spec derivativeRatio_exists)
    (differentialRatio_spec baseAtlas scalarLift nativeCoarseCoordinate _ _)

private theorem auxiliary_eq : auxiliary = nativeAuxiliaryG := by
  funext z
  simp only [auxiliary, nativeAuxiliaryG, derivativeRatio_eq]

/-- The auxiliary function is holomorphic. -/
theorem auxiliary_holomorphic : NativeHol auxiliary := by
  rw [auxiliary_eq]; exact nativeAuxiliaryG_holomorphic

/-- The auxiliary function transforms with weight minus two under both generators. -/
theorem auxiliary_generator_laws (z : UpperHalfPlane) :
    auxiliary (Center.Native.a₁ • z) = period z^(-2 : ℤ)*auxiliary z ∧
    auxiliary (Center.Native.a₂ • z) = period z^(-2 : ℤ)*auxiliary z := by
  rw [auxiliary_eq, (nativeAuxiliaryG_automorphy z).1, (nativeAuxiliaryG_automorphy z).2]
  constructor <;> rw [zpow_neg, zpow_ofNat, div_eq_inv_mul]

private theorem hol_analytic (f : UpperHalfPlane → ℂ) (hf : NativeHol f) (z : UpperHalfPlane) :
    AnalyticAt ℂ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp (hf.mdifferentiable one_ne_zero)).analyticAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

/-- The divisor of the auxiliary function: orders four and two at the elliptic points, no other
zeros. -/
theorem auxiliary_divisor :
    curveMeromorphicOrder baseAtlas auxiliary nativeFirstPoint = 4 ∧
    curveMeromorphicOrder baseAtlas auxiliary nativeSecondPoint = 2 ∧
    (∀ z, coarse z ≠ 0 → coarse z ≠ 1 → auxiliary z ≠ 0) ∧
    ∃ z, auxiliary z ≠ 0 := by
  have hreg : ∀ z, coarse z ≠ 0 → coarse z ≠ 1 → auxiliary z ≠ 0 := by
    intro z h0 h1
    have ho := nativeAuxiliaryG_orders z
    rw [if_neg h0, if_neg h1, ← auxiliary_eq] at ho
    have ha := hol_analytic auxiliary auxiliary_holomorphic z
    change meromorphicOrderAt (fun w : ℂ => auxiliary (UpperHalfPlane.ofComplex w)) (z : ℂ) = 0 at ho
    have := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp ho
    simpa only [UpperHalfPlane.ofComplex_apply] using this
  refine ⟨?_, ?_, hreg, ?_⟩
  · rw [auxiliary_eq, nativeAuxiliaryG_orders, if_pos nativeCoarseCoordinate_values.1]
  · rw [auxiliary_eq, nativeAuxiliaryG_orders, if_neg (by rw [nativeCoarseCoordinate_values.2]; exact one_ne_zero),
      if_pos nativeCoarseCoordinate_values.2]
  · obtain ⟨z, hz⟩ := coarse_surjective (1/2)
    exact ⟨z, hreg z (by rw [hz]; norm_num) (by rw [hz]; norm_num)⟩

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition
open Center.Native.Complex
/-- The auxiliary function expressed in the cusp coordinate `q`. -/
def cuspAuxiliary (D : ScalarCuspData) (q : ℂ) : ℂ :=
  (D.leading/q+D.tail q)^2*(D.leading/q+D.tail q-1)*
    ((-1/(2*Real.pi*Complex.I*q)+deriv D.h q)/deriv (fun w => D.leading/w+D.tail w) q)

private theorem cusp_hasDerivs (D : ScalarCuspData) (s : ℂ)
    (hs : ‖Complex.exp (2*Real.pi*Complex.I*s)‖ < D.radius) :
    HasDerivAt (fun w : ℂ => -w+D.h (Complex.exp (2*Real.pi*Complex.I*w)))
      (-1+2*Real.pi*Complex.I*Complex.exp (2*Real.pi*Complex.I*s)*
        deriv D.h (Complex.exp (2*Real.pi*Complex.I*s))) s ∧
    HasDerivAt (fun w : ℂ => D.leading/Complex.exp (2*Real.pi*Complex.I*w)+
      D.tail (Complex.exp (2*Real.pi*Complex.I*w)))
      (-2*Real.pi*Complex.I*D.leading/Complex.exp (2*Real.pi*Complex.I*s)+
        2*Real.pi*Complex.I*Complex.exp (2*Real.pi*Complex.I*s)*
          deriv D.tail (Complex.exp (2*Real.pi*Complex.I*s))) s := by
  set q := Complex.exp (2*Real.pi*Complex.I*s)
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hmem : q ∈ Metric.ball (0 : ℂ) D.radius := by simpa using hs
  have hE : HasDerivAt (fun w : ℂ => Complex.exp (2*Real.pi*Complex.I*w))
      (q * (2*Real.pi*Complex.I)) s := by
    have := ((hasDerivAt_id s).const_mul (2*Real.pi*Complex.I)).cexp
    simpa using this
  have hh : HasDerivAt D.h (deriv D.h q) q :=
    (D.h_analytic q hmem).differentiableAt.hasDerivAt
  have hT : HasDerivAt D.tail (deriv D.tail q) q :=
    (D.tail_analytic q hmem).differentiableAt.hasDerivAt
  constructor
  · have := (hasDerivAt_id s).neg.add (hh.comp s hE)
    exact this.congr_deriv (by ring)
  · have h1 := (hasDerivAt_const s D.leading).div hE hq
    have := h1.add (hT.comp s hE)
    exact this.congr_deriv (by field_simp; ring)

/-- The derivatives in the cusp parameter of the expansions of the scalar period and of the
coarse coordinate. -/
theorem cusp_parameter_derivatives (D : ScalarCuspData) (s : ℂ)
    (hs : ‖Complex.exp (2*Real.pi*Complex.I*s)‖ < D.radius) :
    let q := Complex.exp (2*Real.pi*Complex.I*s)
    deriv (fun w : ℂ => -w+D.h (Complex.exp (2*Real.pi*Complex.I*w))) s =
      -1+2*Real.pi*Complex.I*q*deriv D.h q ∧
    deriv (fun w : ℂ => D.leading/Complex.exp (2*Real.pi*Complex.I*w)+
      D.tail (Complex.exp (2*Real.pi*Complex.I*w))) s =
      -2*Real.pi*Complex.I*D.leading/q+2*Real.pi*Complex.I*q*deriv D.tail q :=
  ⟨(cusp_hasDerivs D s hs).1.deriv, (cusp_hasDerivs D s hs).2.deriv⟩

/-- The auxiliary function is invariant under the positive peripheral element. -/
theorem auxiliary_peripheral (z : UpperHalfPlane) : auxiliary (Center.Native.a₀ • z) = auxiliary z := by
  have hz : (Center.Native.a₁ * Center.Native.a₂) • Center.Native.a₀ • z = z := by
    rw [← mul_smul, Center.Native.a₀, mul_inv_cancel, one_smul]
  set y := Center.Native.a₀ • z
  have ht := period_ne_zero y
  have h := (auxiliary_generator_laws (Center.Native.a₂ • y)).1
  rw [(auxiliary_generator_laws y).2, ← mul_smul, hz,
    show period (Center.Native.a₂ • y) = -1/period y from scalarLift_spec.2.2.2.2 y] at h
  rw [h]
  rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  field_simp

private theorem derivativeRatio_value (z : UpperHalfPlane)
    (hH : deriv (fun w : ℂ => coarse (UpperHalfPlane.ofComplex w)) (z : ℂ) ≠ 0) :
    derivativeRatio z = deriv (fun w : ℂ => period (UpperHalfPlane.ofComplex w)) (z : ℂ) /
      deriv (fun w : ℂ => coarse (UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  obtain ⟨c, ψ, -, -, hcφ, -⟩ := upper_chart z (fun w => w - z)
    (analyticAt_id.sub analyticAt_const) (sub_self _) (by simp) Set.univ Filter.univ_mem
  have hsymm : ∀ w ∈ c.chart.target, c.chart.symm w = UpperHalfPlane.ofComplex (w + z) := by
    intro w hw
    have hy := c.chart.map_target hw
    have h1 := (hcφ _ hy).1
    rw [c.chart.right_inv hw] at h1
    have h2 : (c.chart.symm w : ℂ) = w + z := by linear_combination -h1
    rw [← h2, UpperHalfPlane.ofComplex_apply]
  have htgt : c.chart.target ∈ 𝓝 (0 : ℂ) := by
    rw [c.target]; exact Metric.ball_mem_nhds 0 c.positive
  have hder (f : UpperHalfPlane → ℂ) : ∀ w ∈ c.chart.target,
      deriv (f ∘ c.chart.symm) w = deriv (fun v : ℂ => f (UpperHalfPlane.ofComplex v)) (w + z) := by
    intro w hw
    have he : (f ∘ c.chart.symm) =ᶠ[𝓝 w] (fun v => f (UpperHalfPlane.ofComplex (v + z))) :=
      Filter.eventually_of_mem (c.chart.open_target.mem_nhds hw) fun v hv => by
        simp only [Function.comp_apply, hsymm v hv]
    rw [he.deriv_eq]
    exact deriv_comp_add_const (fun v : ℂ => f (UpperHalfPlane.ofComplex v)) (z : ℂ) w
  have hK := (Classical.choose_spec derivativeRatio_exists).2 z c
  set R : ℂ → ℂ := fun v => deriv (fun w : ℂ => period (UpperHalfPlane.ofComplex w)) v /
    deriv (fun w : ℂ => coarse (UpperHalfPlane.ofComplex w)) v
  have h0 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), derivativeRatio (UpperHalfPlane.ofComplex (w + z)) = R (w + z) := by
    filter_upwards [hK, nhdsWithin_le_nhds htgt] with w hw hwt
    have := hw
    simp only [Function.comp_apply] at this
    rw [hsymm w hwt, hder period w hwt, hder coarse w hwt] at this
    exact this
  have hT : Tendsto (fun v : ℂ => v - z) (𝓝[≠] (z : ℂ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := ((continuous_sub_right (z : ℂ)).tendsto (z : ℂ))
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun v hv => sub_ne_zero.mpr hv
  have h1 : (fun v : ℂ => derivativeRatio (UpperHalfPlane.ofComplex v)) =ᶠ[𝓝[≠] (z : ℂ)] R := by
    filter_upwards [hT.eventually h0] with v hv
    simpa using hv
  have hKm := (Classical.choose_spec derivativeRatio_exists).1 z
  change MeromorphicNFAt (fun w : ℂ => derivativeRatio (UpperHalfPlane.ofComplex w)) (z : ℂ) at hKm
  have hR : AnalyticAt ℂ R (z : ℂ) :=
    (hol_analytic period scalarLift_spec.1 z).deriv.div
      (hol_analytic coarse nativeCoarseCoordinate_holomorphic z).deriv hH
  have h2 := ((MeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hKm
    hR.meromorphicNFAt).mp h1).eq_of_nhds
  simpa only [UpperHalfPlane.ofComplex_apply] using h2

private theorem cusp_analytic (z : UpperHalfPlane) :
    AnalyticAt ℂ (fun w : ℂ => cuspParameter (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp (cuspParameter_holomorphic.mdifferentiable one_ne_zero)).analyticAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

private theorem cusp_deriv_ne_zero (z : UpperHalfPlane) :
    deriv (fun w : ℂ => cuspParameter (UpperHalfPlane.ofComplex w)) (z : ℂ) ≠ 0 := by
  apply ComplexGeometry.liftGerm_injective_deriv (cusp_analytic z)
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  intro w hw v hv he
  have hpoint : nativeCuspHomeomorph (UpperHalfPlane.ofComplex w) =
      nativeCuspHomeomorph (UpperHalfPlane.ofComplex v) :=
    UpperHalfPlane.ext he
  have hpre := congrArg (fun z : UpperHalfPlane => (z : ℂ)) (nativeCuspHomeomorph.injective hpoint)
  simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    UpperHalfPlane.ofComplex_apply_of_im_pos hv] using hpre

/-- The auxiliary function at the cusp: it is the cusp expression of the expansion data, with a
pole of exact order two and leading coefficient `a²/(2πi)`. -/
theorem auxiliary_cusp (D : ScalarCuspData) :
    (∃ Y : ℝ, ∀ z, Y < (cuspParameter z).im → auxiliary z = cuspAuxiliary D (cuspExponential z)) ∧
    MeromorphicAt (cuspAuxiliary D) 0 ∧ meromorphicOrderAt (cuspAuxiliary D) 0 = -2 ∧
    ∃ e : ℂ → ℂ, AnalyticAt ℂ e 0 ∧ e 0 = 1 ∧
      cuspAuxiliary D =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun q => D.leading^2/(2*Real.pi*Complex.I)*q^(-2 : ℤ)*e q) := by
  have ha := D.leading_ne_zero
  have hπ : (2*Real.pi*Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) D.radius := Metric.mem_ball_self D.radius_pos
  have hTa : AnalyticAt ℂ D.tail 0 := D.tail_analytic 0 h0
  have hha : AnalyticAt ℂ D.h 0 := D.h_analytic 0 h0
  set N : ℂ → ℂ := fun q => -D.leading + q^2*deriv D.tail q
  have hNa : AnalyticAt ℂ N 0 := analyticAt_const.add ((analyticAt_id.pow 2).mul hTa.deriv)
  have hN0 : N 0 ≠ 0 := by simpa [N] using ha
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hNa.continuousAt.eventually_ne hN0).and (Metric.ball_mem_nhds 0 D.radius_pos))
  -- the derivative of the coarse expansion in `q`
  have hHq : ∀ q, q ≠ 0 → q ∈ Metric.ball (0 : ℂ) D.radius →
      deriv (fun w => D.leading/w+D.tail w) q = -D.leading/q^2+deriv D.tail q := by
    intro q hq hqr
    have : HasDerivAt (fun w => D.leading/w+D.tail w)
        ((0 * q - D.leading * 1) / q^2 + deriv D.tail q) q :=
      ((hasDerivAt_const q D.leading).div (hasDerivAt_id q) hq).add
        (D.tail_analytic q hqr).differentiableAt.hasDerivAt
    rw [this.deriv]
    ring
  set e : ℂ → ℂ := fun q => (D.leading+q*D.tail q)^2*(D.leading+q*D.tail q-q)*
    (-1+2*Real.pi*Complex.I*q*deriv D.h q)/(D.leading^2*N q)
  have hea : AnalyticAt ℂ e 0 := by
    apply AnalyticAt.div
    · exact (((analyticAt_const.add (analyticAt_id.mul hTa)).pow 2).mul
        ((analyticAt_const.add (analyticAt_id.mul hTa)).sub analyticAt_id)).mul
        (analyticAt_const.add ((analyticAt_const.mul analyticAt_id).mul hha.deriv))
    · exact analyticAt_const.mul hNa
    · exact mul_ne_zero (pow_ne_zero 2 ha) hN0
  have he0 : e 0 = 1 := by
    simp only [e, N, zero_mul, add_zero, sub_zero, mul_zero]
    rw [div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero 2 ha) (by simpa using ha))]
    ring
  have hloc : cuspAuxiliary D =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun q => D.leading^2/(2*Real.pi*Complex.I)*q^(-2 : ℤ)*e q) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin]
      with q hq hq0
    have hq0' : q ≠ 0 := hq0
    obtain ⟨hNq, hqr⟩ := hδb q hq
    change N q ≠ 0 at hNq
    simp only [N] at hNq
    rw [cuspAuxiliary, hHq q hq0' hqr]
    simp only [e, N, zpow_neg, zpow_ofNat]
    have hd : -D.leading/q^2+deriv D.tail q ≠ 0 := by
      intro h
      apply hNq
      field_simp at h
      linear_combination h
    field_simp [hq0', hd, hπ, ha, hNq]
  have hfm : MeromorphicAt (fun q : ℂ => D.leading^2/(2*Real.pi*Complex.I)*q^(-2 : ℤ)*e q) 0 :=
    ((MeromorphicAt.const _ _).mul (MeromorphicAt.zpow (MeromorphicAt.id 0) _)).mul
      hea.meromorphicAt
  have hm : MeromorphicAt (cuspAuxiliary D) 0 := hfm.congr hloc.symm
  refine ⟨?_, hm, ?_, e, hea, he0, hloc⟩
  · obtain ⟨Yδ, -, hYδ⟩ := ComplexGeometry.triangleCusp_exponential_small nativeTriangle hδ
    refine ⟨max D.height Yδ, fun z hz => ?_⟩
    have hzD : D.height < (cuspParameter z).im := (le_max_left _ _).trans_lt hz
    have hzδ : ‖cuspExponential z‖ < δ := hYδ z ((le_max_right _ _).trans_lt hz)
    obtain ⟨-, hHz, -, -⟩ := D.expansion z hzD
    set q := cuspExponential z
    have hq : q ≠ 0 := Complex.exp_ne_zero _
    obtain ⟨hNq, hqr⟩ := hδb q (by simpa using hzδ)
    set P : ℂ → ℂ := fun w => cuspParameter (UpperHalfPlane.ofComplex w)
    have hP := cusp_analytic z
    have hPz : P (z : ℂ) = cuspParameter z := by simp [P, UpperHalfPlane.ofComplex_apply]
    have hPd := cusp_deriv_ne_zero z
    have hnear : ∀ᶠ w in 𝓝 (z : ℂ), D.height < (P w).im := by
      have hc := Complex.continuous_im.continuousAt.comp hP.continuousAt
      exact hc.tendsto.eventually (isOpen_Ioi.mem_nhds (by simpa [hPz] using hzD))
    have hs : ‖Complex.exp (2*Real.pi*Complex.I*P (z : ℂ))‖ < D.radius := by
      rw [hPz]; change ‖q‖ < D.radius; simpa using hqr
    obtain ⟨hdt, hdH⟩ := cusp_hasDerivs D (P (z : ℂ)) hs
    have het : (fun w : ℂ => period (UpperHalfPlane.ofComplex w)) =ᶠ[𝓝 (z : ℂ)]
        (fun w : ℂ => -w+D.h (Complex.exp (2*Real.pi*Complex.I*w))) ∘ P := by
      filter_upwards [hnear] with w hw
      exact (D.expansion _ hw).2.2.1
    have heH : (fun w : ℂ => coarse (UpperHalfPlane.ofComplex w)) =ᶠ[𝓝 (z : ℂ)]
        (fun w : ℂ => D.leading/Complex.exp (2*Real.pi*Complex.I*w)+
          D.tail (Complex.exp (2*Real.pi*Complex.I*w))) ∘ P := by
      filter_upwards [hnear] with w hw
      exact (D.expansion _ hw).2.1
    have hqP : Complex.exp (2*Real.pi*Complex.I*P (z : ℂ)) = q := by rw [hPz]; rfl
    rw [hqP] at hdt hdH
    have hdt' := (hdt.comp (z : ℂ) hP.differentiableAt.hasDerivAt).congr_of_eventuallyEq het
    have hdH' := (hdH.comp (z : ℂ) hP.differentiableAt.hasDerivAt).congr_of_eventuallyEq heH
    have hNq' : -D.leading+q^2*deriv D.tail q ≠ 0 := hNq
    have hfac : -2*Real.pi*Complex.I*D.leading/q+2*Real.pi*Complex.I*q*deriv D.tail q ≠ 0 := by
      have he : -2*Real.pi*Complex.I*D.leading/q+2*Real.pi*Complex.I*q*deriv D.tail q =
          (2*Real.pi*Complex.I/q) * (-D.leading+q^2*deriv D.tail q) := by field_simp
      rw [he]; exact mul_ne_zero (div_ne_zero hπ hq) hNq'
    have hHne : deriv (fun w : ℂ => coarse (UpperHalfPlane.ofComplex w)) (z : ℂ) ≠ 0 := by
      rw [hdH'.deriv]; exact mul_ne_zero hfac hPd
    have hd : -D.leading/q^2+deriv D.tail q ≠ 0 := by
      intro h
      apply hNq'
      field_simp at h
      linear_combination h
    rw [auxiliary, derivativeRatio_value z hHne, hdt'.deriv, hdH'.deriv, cuspAuxiliary,
      hHq q hq hqr, hHz]
    field_simp
  · rw [show (-2 : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) by rfl, meromorphicOrderAt_eq_int_iff hm]
    refine ⟨fun q => D.leading^2/(2*Real.pi*Complex.I)*e q, analyticAt_const.mul hea,
      by simp [he0, ha, hπ], ?_⟩
    filter_upwards [hloc] with q hq
    rw [hq, sub_zero, smul_eq_mul]
    ring

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition
open Center.Native.Complex
open ComplexGeometry

private theorem hol_curveMeromorphic (f : UpperHalfPlane → ℂ) (hf : NativeHol f) :
    CurveMeromorphic baseAtlas f := by
  intro x
  have := hol_analytic f hf x
  exact this.meromorphicNFAt

private theorem weight_two_order_at (W : UpperHalfPlane → ℂ) (hW : NativeHol W)
    (p : UpperHalfPlane) (s : Center.Native.Γ) (hs : s • p = p) (ξ : ℂ) (hξ : ξ ≠ 0)
    (hsW : ∀ z, W (s • z) = period z^2*W z) (c : CenteredCurveChart baseAtlas p)
    (hrot : (fun w => c.chart (s • c.chart.symm w)) =ᶠ[𝓝 (0 : ℂ)] (fun w => ξ * w))
    (ψ : ℂ → ℂ) (hψa : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = p)
    (hcψ : ∀ w ∈ c.chart.target, (c.chart.symm w : ℂ) = ψ w) (hne : ¬ ∀ z, W z = 0) :
    ∃ n : ℕ, curveMeromorphicOrder baseAtlas W p = (n : ℤ) ∧ ξ^n = period p ^ 2 := by
  have htgt : c.chart.target ∈ 𝓝 (0 : ℂ) := by
    rw [c.target]; exact Metric.ball_mem_nhds 0 c.positive
  have hsymm (w : ℂ) (hw : w ∈ c.chart.target) :
      c.chart.symm w = UpperHalfPlane.ofComplex (ψ w) := by
    rw [← hcψ w hw, UpperHalfPlane.ofComplex_apply]
  have hcomp (g : UpperHalfPlane → ℂ) (hg : NativeHol g) :
      AnalyticAt ℂ (g ∘ c.chart.symm) 0 := by
    have h1 : AnalyticAt ℂ (fun v : ℂ => g (UpperHalfPlane.ofComplex v)) (ψ 0) := by
      rw [hψ0]; exact hol_analytic g hg p
    refine (h1.comp hψa).congr ?_
    filter_upwards [htgt] with w hw
    simp only [Function.comp_apply, hsymm w hw]
  set f := W ∘ c.chart.symm
  have hf : AnalyticAt ℂ f 0 := hcomp W hW
  have hsymm0 : c.chart.symm 0 = p := by rw [← c.center, c.chart.left_inv c.mem_source]
  have hfin : analyticOrderAt f 0 ≠ ⊤ := by
    intro htop
    apply hne
    have hz := analyticOrderAt_eq_top.mp htop
    apply holomorphic_zero_germ baseAtlas W hW p
    have hcT : Tendsto c.chart (𝓝 p) (𝓝 0) := by
      have := (c.chart.continuousAt c.mem_source).tendsto
      rwa [c.center] at this
    filter_upwards [c.chart.open_source.mem_nhds c.mem_source, hcT.eventually hz] with y hy hyz
    have : f (c.chart y) = W y := by
      simp only [f, Function.comp_apply, c.chart.left_inv hy]
    rw [← this]; exact hyz
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨n, ?_, ?_⟩
  · rw [curveMeromorphicOrder_chart baseAtlas W (hol_curveMeromorphic W hW) p c,
      hf.meromorphicOrderAt_eq, ← hn]
    rfl
  · have ha : AnalyticAt ℂ (fun w => period (c.chart.symm w)^2) 0 :=
      (hcomp period scalarLift_spec.1).pow 2
    have hcont : ContinuousAt (fun w => s • c.chart.symm w) 0 :=
      (continuous_const_smul s).continuousAt.comp
        (c.chart.continuousAt_symm (by rw [c.target]; exact Metric.mem_ball_self c.positive))
    have heq : (fun w => f (ξ * w)) =ᶠ[𝓝 (0 : ℂ)] (fun w => period (c.chart.symm w)^2 * f w) := by
      have hsrc : ∀ᶠ w in 𝓝 (0 : ℂ), s • c.chart.symm w ∈ c.chart.source := by
        apply hcont.preimage_mem_nhds
        simp only [hsymm0]
        rw [hs]
        exact c.chart.open_source.mem_nhds c.mem_source
      filter_upwards [hrot, hsrc] with w hw hws
      simp only [f, Function.comp_apply]
      rw [← hw, c.chart.left_inv hws, hsW]
    have hv := varying_character_order f (fun w => period (c.chart.symm w)^2) hf ha
      (by simp only [hsymm0]; exact pow_ne_zero 2 (period_ne_zero p)) ξ hξ n hn.symm heq
    simpa only [hsymm0] using hv

private theorem mod_of_pow_eq {ξ : ℂ} {m : ℕ} (hξ : IsPrimitiveRoot ξ m) (hm : 2 < m) (n : ℕ)
    (h : ξ^n = ξ^2) : n % m = 2 := by
  have hm0 : 0 < m := by omega
  apply hξ.pow_inj (Nat.mod_lt n hm0) hm
  calc ξ^(n % m) = ξ^n := by
        conv_rhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, hξ.pow_eq_one]
        simp
    _ = ξ^2 := h

/-- A holomorphic function of weight two for the generators vanishes identically or has orders
congruent to two modulo three and four at the two elliptic points. -/
theorem native_weight_two_orders (W : UpperHalfPlane → ℂ) (hW : NativeHol W)
    (h1 : ∀ z, W (Center.Native.a₁ • z) = period z^2*W z)
    (h2 : ∀ z, W (Center.Native.a₂ • z) = period z^2*W z) :
    (∀ z, W z = 0) ∨ ∃ n₁ n₂ : ℕ,
      curveMeromorphicOrder baseAtlas W nativeFirstPoint = (n₁ : ℤ) ∧
      curveMeromorphicOrder baseAtlas W nativeSecondPoint = (n₂ : ℤ) ∧
      n₁ % 3 = 2 ∧ n₂ % 4 = 2 ∧ 2 ≤ n₁ ∧ 2 ≤ n₂ := by
  by_cases hall : ∀ z, W z = 0
  · exact Or.inl hall
  right
  have hξ₁ : IsPrimitiveRoot (Complex.exp (2*Real.pi*Complex.I/3)) 3 := by
    exact_mod_cast Complex.isPrimitiveRoot_exp 3 (by norm_num)
  obtain ⟨c₁, -, hrot₁, ψ₁, hψa₁, hψ0₁, hcψ₁⟩ := first_chart
  obtain ⟨c₂, -, hrot₂, ψ₂, hψa₂, hψ0₂, hcψ₂⟩ := second_chart
  obtain ⟨n₁, ho₁, hp₁⟩ := weight_two_order_at W hW nativeFirstPoint Center.Native.a₁
    native_fixed_point_characters.1 _ (Complex.exp_ne_zero _) h1 c₁ hrot₁ ψ₁ hψa₁ hψ0₁ hcψ₁ hall
  obtain ⟨n₂, ho₂, hp₂⟩ := weight_two_order_at W hW nativeSecondPoint Center.Native.a₂
    native_fixed_point_characters.2.1 _ Complex.I_ne_zero h2 c₂ hrot₂ ψ₂ hψa₂ hψ0₂ hcψ₂ hall
  have hv₁ : period nativeFirstPoint ^ 2 = Complex.exp (2*Real.pi*Complex.I/3) ^ 2 := by
    rw [scalar_finite_input.1, exp_two_pi_mul_I_div_three]
    ring
  have hv₂ : period nativeSecondPoint ^ 2 = Complex.I ^ 2 := by
    rw [scalar_finite_input.2.1]; ring
  have hm₁ := mod_of_pow_eq hξ₁ (by norm_num) n₁ (hp₁.trans hv₁)
  have hm₂ := mod_of_pow_eq Complex.isPrimitiveRoot_I (by norm_num) n₂ (hp₂.trans hv₂)
  exact ⟨n₁, n₂, ho₁, ho₂, hm₁, hm₂, by omega, by omega⟩

end Center.Native.ThetaRecognition
end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The theta expression `Φ_c = e^{-2πi v_c} ϑ(u; -t)^{12} / ϑ'(0; -t)^4` of the native
period functions. -/
def phi (c : ℂ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp (-2*Real.pi*Complex.I*shifted c z)*JacobiTheta.quotient (firstAffine z) (-period z)

private theorem neg_period_im_pos (z : UpperHalfPlane) : 0 < (-period z).im := by
  rw [Complex.neg_im, neg_pos]; exact Center.Native.Complex.scalarLift_spec.2.1 z

/-- The theta expression is holomorphic on the native base. -/
theorem phi_holomorphic (c : ℂ) : NativeHol (phi c) := by
  have hu : ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 firstAffine :=
    Center.Native.Complex.firstAffineFunction_spec.1
  have ht : ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 period := Center.Native.Complex.scalarLift_spec.1
  have hv : ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 secondAffine :=
    Center.Native.Complex.secondAffineFunction_spec.1.1
  change ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 (phi c)
  intro z
  have hq : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => JacobiTheta.quotient p.1 p.2)
      (firstAffine z, -period z) :=
    (JacobiTheta.quotient_analytic _ (neg_period_im_pos z)).contDiffAt
  have hpair : ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ (ℂ × ℂ)) 1 (fun z => (firstAffine z, -period z)) z :=
    (hu z).prodMk_space (ht z).neg
  have h1 : ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1
      ((fun p : ℂ × ℂ => JacobiTheta.quotient p.1 p.2) ∘ (fun z => (firstAffine z, -period z))) z :=
    ContDiffAt.comp_contMDiffAt (f := fun z => (firstAffine z, -period z)) (x := z) hq hpair
  have hs : ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 (fun z => -2*Real.pi*Complex.I*shifted c z) z :=
    contMDiffAt_const.mul ((hv z).add contMDiffAt_const)
  have h2 := Complex.contDiff_exp.contDiffAt.comp_contMDiffAt hs
  exact h2.mul h1

private theorem exp_shift_int (w : ℂ) (n : ℤ) :
    Complex.exp (-2*Real.pi*Complex.I*(w+n)) = Complex.exp (-2*Real.pi*Complex.I*w) := by
  rw [show -2*Real.pi*Complex.I*(w+n) = -2*Real.pi*Complex.I*w + (-n : ℤ)*(2*Real.pi*Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem phi_first (c : ℂ) (z : UpperHalfPlane) :
    phi c (Center.Native.a₁ • z) = phi c z := by
  obtain ⟨hu1, -, hv1, -⟩ := affine_laws z
  have ht1 : period (Center.Native.a₁ • z) = (period z-1)/period z :=
    Center.Native.Complex.scalarLift_spec.2.2.2.1 z
  have ht := Center.Native.Complex.scalarLift_spec.2.1 z
  have ht0 : period z ≠ 0 := period_ne_zero z
  set t := period z
  set u := firstAffine z
  set T := -t with hT
  have hTim : 0 < T.im := by rw [hT, Complex.neg_im, neg_pos]; exact ht
  have hT0 : T ≠ 0 := neg_ne_zero.mpr ht0
  -- the theta factor
  have hS : 0 < (-1/T).im := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hTim (Complex.normSq_pos.mpr hT0)
  have hq : JacobiTheta.quotient (firstAffine (Center.Native.a₁ • z))
      (-period (Center.Native.a₁ • z)) =
      Complex.exp (-12*Real.pi*Complex.I*(1-u)^2/t) * JacobiTheta.quotient u T := by
    have e1 : -period (Center.Native.a₁ • z) = -1/T - 1 := by
      rw [ht1, hT]; field_simp; ring
    have e2 : firstAffine (Center.Native.a₁ • z) = (u-1)/T := by
      rw [hu1, hT]; field_simp; ring
    have hS1 : 0 < (-1/T - 1).im := by simpa using hS
    have h1 := (JacobiTheta.quotient_laws ((u-1)/T) (-1/T - 1) hS1).1
    rw [sub_add_cancel] at h1
    have h3 := (JacobiTheta.quotient_laws (u-1) T hTim).2.2.1
    rw [sub_add_cancel] at h3
    rw [e1, e2, ← h1, (JacobiTheta.quotient_laws (u-1) T hTim).2.2.2, ← h3]
    congr 1
    rw [hT]; congr 1; field_simp; try ring
  -- the exponential factor
  have he : Complex.exp (-2*Real.pi*Complex.I*shifted c (Center.Native.a₁ • z)) =
      Complex.exp (-2*Real.pi*Complex.I*shifted c z) * Complex.exp (12*Real.pi*Complex.I*(1-u)^2/t) := by
    simp only [shifted]
    rw [hv1, show secondAffine z + 2 - 6*(1-u)^2/t + c = (secondAffine z + c - 6*(1-u)^2/t) + (2 : ℤ) by
      push_cast; ring, exp_shift_int, ← Complex.exp_add]
    congr 1; ring
  rw [phi, phi, hq, he]
  have hinv : Complex.exp (12*Real.pi*Complex.I*(1-u)^2/t) *
      Complex.exp (-12*Real.pi*Complex.I*(1-u)^2/t) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  linear_combination (Complex.exp (-2*Real.pi*Complex.I*shifted c z) * JacobiTheta.quotient u T) * hinv

private theorem phi_second (c : ℂ) (z : UpperHalfPlane) :
    phi c (Center.Native.a₂ • z) = phi c z := by
  obtain ⟨-, hu2, -, hv2⟩ := affine_laws z
  have ht2 : period (Center.Native.a₂ • z) = -1/period z :=
    Center.Native.Complex.scalarLift_spec.2.2.2.2 z
  have ht := Center.Native.Complex.scalarLift_spec.2.1 z
  have ht0 : period z ≠ 0 := period_ne_zero z
  set t := period z
  set u := firstAffine z
  set T := -t with hT
  have hTim : 0 < T.im := by rw [hT, Complex.neg_im, neg_pos]; exact ht
  have hT0 : T ≠ 0 := neg_ne_zero.mpr ht0
  have hq : JacobiTheta.quotient (firstAffine (Center.Native.a₂ • z))
      (-period (Center.Native.a₂ • z)) =
      Complex.exp (-12*Real.pi*Complex.I*u^2/t) * JacobiTheta.quotient u T := by
    have e1 : -period (Center.Native.a₂ • z) = -1/T := by rw [ht2, hT]; field_simp
    have e2 : firstAffine (Center.Native.a₂ • z) = -(u/T) + 1 := by
      rw [hu2, hT]; field_simp; ring
    have hS : 0 < (-1/T).im := by
      rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hTim (Complex.normSq_pos.mpr hT0)
    rw [e1, e2, (JacobiTheta.quotient_laws _ _ hS).2.2.1, (JacobiTheta.quotient_laws _ _ hS).2.1,
      (JacobiTheta.quotient_laws u T hTim).2.2.2]
    congr 1
    rw [hT]; congr 1; field_simp; try ring
  have he : Complex.exp (-2*Real.pi*Complex.I*shifted c (Center.Native.a₂ • z)) =
      Complex.exp (-2*Real.pi*Complex.I*shifted c z) * Complex.exp (12*Real.pi*Complex.I*u^2/t) := by
    simp only [shifted]
    rw [hv2, show secondAffine z - 3 - 6*u^2/t + c = (secondAffine z + c - 6*u^2/t) + (-3 : ℤ) by
      push_cast; ring, exp_shift_int, ← Complex.exp_add]
    congr 1; ring
  rw [phi, phi, hq, he]
  have hinv : Complex.exp (12*Real.pi*Complex.I*u^2/t) *
      Complex.exp (-12*Real.pi*Complex.I*u^2/t) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  linear_combination (Complex.exp (-2*Real.pi*Complex.I*shifted c z) * JacobiTheta.quotient u T) * hinv

/-- The theta expression is invariant under the native triangle group. -/
theorem phi_invariant (c : ℂ) (g : Center.Native.Γ) (z : UpperHalfPlane) : phi c (g • z) = phi c z := by
  induction g using Center.Native.gamma_induction generalizing z with
  | h1 => rw [one_smul]
  | ha₁ => exact phi_first c z
  | ha₂ => exact phi_second c z
  | hmul x y hx hy => rw [mul_smul, hx, hy]

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition
open Center.Native.Complex
open ComplexGeometry

/-- The cusp expansion `256 π^{-4} e^{-2πi(b(q)+c)} sin^{12}(π m(q)) A(m(q), Q)^{12} / B(Q)^4`,
`Q = q u(q)`, of the theta expression. -/
def cuspPhi (D : AffineCuspData) (c q : ℂ) : ℂ :=
  256/(Real.pi : ℂ)^4*Complex.exp (-2*Real.pi*Complex.I*(D.b q+c))*
    Complex.sin (Real.pi*D.m q)^12 * JacobiTheta.normalizedProduct (D.m q) (q*D.unit q)^12 /
      JacobiTheta.derivativeProduct (q*D.unit q)^4

/-- The theta expression has a holomorphic expansion in the cusp exponential. -/
theorem phi_cusp (D : AffineCuspData) (c : ℂ) : AnalyticAt ℂ (cuspPhi D c) 0 ∧
    ∃ Y : ℝ, ∀ z, Y < (cuspParameter z).im → phi c z = cuspPhi D c (cuspExponential z) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) D.radius := Metric.mem_ball_self D.radius_pos
  have hb : AnalyticAt ℂ D.b 0 := D.b_analytic 0 h0
  have hm : AnalyticAt ℂ D.m 0 := D.m_analytic 0 h0
  have hu : AnalyticAt ℂ D.unit 0 := D.unit_analytic 0 h0
  have hQ : AnalyticAt ℂ (fun q : ℂ => q*D.unit q) 0 := analyticAt_id.mul hu
  refine ⟨?_, ?_⟩
  · have hN : AnalyticAt ℂ (fun q : ℂ => JacobiTheta.normalizedProduct (D.m q) (q*D.unit q)) 0 := by
      have hg : AnalyticAt ℂ (fun p : ℂ × ℂ => JacobiTheta.normalizedProduct p.1 p.2)
          (D.m 0, 0*D.unit 0) := JacobiTheta.normalizedProduct_analytic _ (by simp)
      exact hg.comp (f := fun q : ℂ => (D.m q, q*D.unit q)) (hm.prod hQ)
    have hB : AnalyticAt ℂ (fun q : ℂ => JacobiTheta.derivativeProduct (q*D.unit q)) 0 := by
      have hg : AnalyticAt ℂ JacobiTheta.derivativeProduct (0*D.unit 0) :=
        JacobiTheta.derivativeProduct_analytic _ (by simp)
      exact hg.comp (f := fun q : ℂ => q*D.unit q) hQ
    have hE : AnalyticAt ℂ (fun q : ℂ => Complex.exp (-2*Real.pi*Complex.I*(D.b q+c))) 0 :=
      analyticAt_cexp.comp (analyticAt_const.mul (hb.add analyticAt_const))
    have hS : AnalyticAt ℂ (fun q : ℂ => Complex.sin (Real.pi*D.m q)) 0 :=
      Complex.analyticAt_sin.comp (analyticAt_const.mul hm)
    have hB0 : JacobiTheta.derivativeProduct (0*D.unit 0)^4 ≠ 0 := by
      rw [zero_mul, JacobiTheta.derivativeProduct_zero]; norm_num
    exact (((analyticAt_const.mul hE).mul (hS.pow 12)).mul (hN.pow 12)).div (hB.pow 4) hB0
  · refine ⟨D.height, fun z hz => ?_⟩
    obtain ⟨-, -, ht, hnome⟩ := D.expansion z hz
    obtain ⟨hmz, hbz⟩ := D.affine_expansion z hz
    set q := cuspExponential z
    have hT : 0 < (-period z).im := by
      rw [Complex.neg_im, neg_pos]; exact Center.Native.Complex.scalarLift_spec.2.1 z
    rw [phi, JacobiTheta.quotient_product _ _ hT, cuspPhi]
    have hsec : shifted c z = D.b q - period z + c := by
      simp only [shifted]; rw [← hbz]; ring
    have key : Complex.exp (-2*Real.pi*Complex.I*shifted c z) * JacobiTheta.nome (-period z) =
        Complex.exp (-2*Real.pi*Complex.I*(D.b q+c)) := by
      rw [JacobiTheta.nome, ← Complex.exp_add, hsec]; congr 1; ring
    rw [show JacobiTheta.normalizedProduct (firstAffine z) (JacobiTheta.nome (-period z)) =
        JacobiTheta.normalizedProduct (D.m q) (q*D.unit q) by rw [hmz, hnome],
      show JacobiTheta.derivativeProduct (JacobiTheta.nome (-period z)) =
        JacobiTheta.derivativeProduct (q*D.unit q) by rw [hnome], hmz]
    linear_combination (256/(Real.pi : ℂ)^4 * Complex.sin (Real.pi*D.m q)^12 *
      JacobiTheta.normalizedProduct (D.m q) (q*D.unit q)^12 /
        JacobiTheta.derivativeProduct (q*D.unit q)^4) * key

private theorem theta_sphere_at_of_affine (b : Bool) (z : ℂ) (f : RiemannSphere → ℂ)
    (hf : AnalyticAt ℂ (f ∘ RiemannSphere.standardCharts.affineMap b) z) :
    ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 f
      (RiemannSphere.standardCharts.affineMap b z) := by
  let c := RiemannSphere.standardCharts.parametrization b
  have hm : c.symm ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℂ ℂ) 1 RiemannSphere :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self b)
  have hz : z ∈ c.source := Set.mem_univ z
  have hi := contMDiffAt_of_mem_maximalAtlas hm (c.map_source hz)
  have hh : ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1
      (f ∘ RiemannSphere.standardCharts.affineMap b) (c.symm (c z)) := by
    rw [c.left_inv hz]
    exact hf.contDiffAt.contMDiffAt
  apply (hh.comp (c z) hi).congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds (c.map_source hz)] with x hx
  exact (congrArg f (c.right_inv hx)).symm

private theorem theta_sphere_at_infinity {f : RiemannSphere → ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (h0 : f OnePoint.infty = g 0)
    (he : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), f (RiemannSphere.infinityParametrization ξ) = g ξ) :
    ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 f OnePoint.infty := by
  have he' : (f ∘ RiemannSphere.infinityParametrization) =ᶠ[𝓝 (0 : ℂ)] g := by
    rw [Filter.EventuallyEq,← nhdsNE_sup_pure 0, Filter.eventually_sup]
    exact ⟨he,by simpa using h0⟩
  have hh := theta_sphere_at_of_affine true 0 f (hg.congr he'.symm)
  simpa only [TwoAffineCharts.affineMap,RiemannSphere.standardCharts,↓reduceIte,
    RiemannSphere.infinityParametrization_zero] using hh

/-- The function of the coarse coordinate induced by the theta expression. -/
private def descendedPhi (c : ℂ) (w : ℂ) : ℂ := phi c (Classical.choose (coarse_surjective w))

private theorem descendedPhi_coarse (c : ℂ) (z : UpperHalfPlane) :
    descendedPhi c (coarse z) = phi c z := by
  have hz := Classical.choose_spec (coarse_surjective (coarse z))
  obtain ⟨g, hg⟩ := (coarse_orbits _ z).mp hz
  show phi c (Classical.choose (coarse_surjective (coarse z))) = phi c z
  conv_rhs => rw [← hg]
  rw [phi_invariant]

private theorem norm_cuspExponential (z : UpperHalfPlane) :
    ‖cuspExponential z‖ = Real.exp (-(2*Real.pi)*(cuspParameter z).im) := by
  rw [cuspExponential, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The descended theta expression tends to the cusp value at infinity. -/
private theorem descendedPhi_tendsto (c : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ V : TopologicalSpace.Opens RiemannSphere, OnePoint.infty ∈ V ∧
      ∀ w : ℂ, (w : RiemannSphere) ∈ V → dist (descendedPhi c w) (cuspPhi cuspData c 0) < ε := by
  obtain ⟨hA, Y₀, hY₀⟩ := phi_cusp cuspData c
  obtain ⟨δ, hδ, hδe⟩ := Metric.continuousAt_iff.mp hA.continuousAt ε hε
  set Y := max Y₀ (-(Real.log δ)/(2*Real.pi))
  obtain ⟨V, hV, hVw⟩ := nativeCoarseCusp_neighborhood Y
  refine ⟨V, hV, fun w hw => ?_⟩
  obtain ⟨z, rfl⟩ := coarse_surjective w
  obtain ⟨z', hz', hcz⟩ := hVw z hw
  have hcz' : coarse z' = coarse z := hcz
  rw [← hcz', descendedPhi_coarse, hY₀ z' ((le_max_left _ _).trans_lt hz')]
  apply hδe
  rw [dist_zero_right, norm_cuspExponential]
  have h1 : -(Real.log δ) < (cuspParameter z').im * (2*Real.pi) :=
    (div_lt_iff₀ Real.two_pi_pos).mp ((le_max_right _ _).trans_lt hz')
  calc Real.exp (-(2*Real.pi)*(cuspParameter z').im) < Real.exp (Real.log δ) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

/-- The theta expression is a holomorphic function of the coarse coordinate on the Riemann
sphere. -/
theorem phi_sphere_extension (c : ℂ) : ∃ F : RiemannSphere → ℂ,
    Hol sphereAtlas.charts complexCharts F ∧
      ∀ z, F (coarse z : RiemannSphere) = phi c z := by
  set L := cuspPhi cuspData c 0
  have hfin : ∀ a : ℂ, AnalyticAt ℂ (descendedPhi c) a := fun a => by
    obtain ⟨x, rfl⟩ := coarse_surjective a
    have h := ComplexGeometry.descended_analytic baseAtlas Center.Native.Γ nativeQuotient (phi c)
      (phi_holomorphic c) (descendedPhi c)
      (fun z => by rw [nativeQuotient_coordinate]; exact descendedPhi_coarse c z) x
    rwa [nativeQuotient_coordinate] at h
  let F : RiemannSphere → ℂ := fun x => x.elim L (descendedPhi c)
  have hFc : ∀ w : ℂ, F (w : RiemannSphere) = descendedPhi c w := fun w => rfl
  refine ⟨F, ?_, fun z => by rw [hFc, descendedPhi_coarse]⟩
  change ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 F
  intro x
  induction x using OnePoint.rec with
  | infty =>
    let g : ℂ → ℂ := Function.update (fun ξ => descendedPhi c ξ⁻¹) 0 L
    have hg : AnalyticAt ℂ g 0 := by
      apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      · filter_upwards [self_mem_nhdsWithin] with ξ hξ
        have he : g =ᶠ[𝓝 ξ] fun ξ => descendedPhi c ξ⁻¹ := by
          filter_upwards [isOpen_ne.mem_nhds hξ] with η hη
          exact Function.update_of_ne hη _ _
        exact ((hfin ξ⁻¹).differentiableAt.comp ξ (differentiableAt_inv hξ)).congr_of_eventuallyEq he
      · rw [Metric.continuousAt_iff']
        intro ε hε
        obtain ⟨V, hV, hVe⟩ := descendedPhi_tendsto c ε hε
        have hcont := RiemannSphere.infinityParametrization_continuous.continuousAt (x := 0)
        rw [ContinuousAt, RiemannSphere.infinityParametrization_zero] at hcont
        filter_upwards [hcont (V.isOpen.mem_nhds hV)] with ξ hξ
        by_cases h0 : ξ = 0
        · subst h0; simpa [g] using hε
        · rw [Set.mem_preimage, RiemannSphere.infinityParametrization_of_ne h0] at hξ
          simp only [g, Function.update_of_ne h0, Function.update_self]
          exact hVe _ hξ
    refine theta_sphere_at_infinity hg (by simp [g, F, L]) ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    rw [RiemannSphere.infinityParametrization_of_ne hξ, hFc]
    simp only [g, Function.update_of_ne hξ]
  | coe a =>
    have h := theta_sphere_at_of_affine false a F (by
      have : F ∘ RiemannSphere.standardCharts.affineMap false = descendedPhi c := by
        funext w
        simp [TwoAffineCharts.affineMap, RiemannSphere.standardCharts, F]
      rw [this]; exact hfin a)
    simpa [TwoAffineCharts.affineMap, RiemannSphere.standardCharts] using h

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The theta expression is constant on the native base. -/
theorem phi_constant (c : ℂ) (z w : UpperHalfPlane) : phi c z = phi c w := by
  obtain ⟨F, hF, hFz⟩ := phi_sphere_extension c
  obtain ⟨k, hk⟩ := ComplexGeometry.compact_holomorphic_constancy ComplexGeometry.sphereAtlas F hF
  rw [← hFz, ← hFz, hk, hk]

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition
open Center.Native.Complex

/-- At the second elliptic point the first affine function takes the value `(1+i)/2`, which is
not a lattice point of `ℤ + iℤ`. -/
theorem affine_square_point : firstAffine nativeSecondPoint = (1+Complex.I)/2 ∧
    (1+Complex.I)/2 ∉ JacobiTheta.unitLattice Complex.I := by
  refine ⟨?_, ?_⟩
  · have hfix := nativeVertices_fixed.2
    have hlaw := (affine_laws nativeSecondPoint).2.1
    rw [hfix, scalar_finite_input.2.1, div_neg, Complex.div_I, neg_neg] at hlaw
    linear_combination ((1+Complex.I)/2) * hlaw +
      (firstAffine nativeSecondPoint/2) * Complex.I_sq
  · rintro ⟨m, n, h⟩
    have hre := congrArg Complex.re h
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, Complex.I_re,
      Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_im] at hre
    have h2 : (2 * m : ℝ) = 1 := by linarith
    have h3 : (2 * m : ℤ) = 1 := by exact_mod_cast h2
    omega

/-- The theta expression vanishes nowhere. -/
theorem phi_ne_zero (c : ℂ) (z : UpperHalfPlane) : phi c z ≠ 0 := by
  rw [phi_constant c z nativeSecondPoint, phi, affine_square_point.1, scalar_finite_input.2.1,
    neg_neg]
  have hI : (0 : ℝ) < Complex.I.im := by simp
  refine mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (pow_ne_zero _ ?_)
    (pow_ne_zero _ (JacobiTheta.oddDerivative_ne_zero _ hI)))
  exact fun h => affine_square_point.2 ((JacobiTheta.odd_zero_iff _ _ hI).mp h)

/-- The first affine function avoids the period lattice, so the theta numerator and the theta
derivative do not vanish along the native base. -/
theorem native_lattice_avoidance (z : UpperHalfPlane) :
    firstAffine z ∉ JacobiTheta.unitLattice (period z) ∧
    JacobiTheta.odd (firstAffine z) (-period z) ≠ 0 ∧ JacobiTheta.oddDerivative (-period z) ≠ 0 := by
  have hT : 0 < (-period z).im := by
    rw [Complex.neg_im, neg_pos]; exact scalarLift_spec.2.1 z
  have hodd : JacobiTheta.odd (firstAffine z) (-period z) ≠ 0 := by
    intro h
    apply phi_ne_zero 0 z
    rw [phi, JacobiTheta.quotient, h]
    simp
  refine ⟨fun ⟨m, n, h⟩ => hodd ((JacobiTheta.odd_zero_iff _ _ hT).mpr ⟨m, -n, ?_⟩), hodd,
    JacobiTheta.oddDerivative_ne_zero _ hT⟩
  rw [h]; push_cast; ring

/-- The cusp value of the first affine function has nonzero sine. -/
theorem cusp_sine_ne_zero (D : AffineCuspData) : Complex.sin (Real.pi*D.m 0) ≠ 0 := by
  obtain ⟨hA, Y, hY⟩ := phi_cusp D 0
  set K := phi 0 nativeSecondPoint
  have hK : K ≠ 0 := phi_ne_zero 0 nativeSecondPoint
  -- points of the cusp on the imaginary axis of the cusp parameter
  have hval : ∀ y : ℝ, max Y 1 < y →
      cuspPhi D 0 (Complex.exp (-2*Real.pi*y)) = K := by
    intro y hy
    have hy0 : 0 < (Complex.I * y).im := by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith [le_max_right Y 1]
    set s : UpperHalfPlane := ⟨Complex.I * y, hy0⟩
    set z := nativeCuspHomeomorph.symm s
    have hcz : cuspParameter z = Complex.I * y := by
      rw [← (nativeCuspHomeomorph_apply z).1, Homeomorph.apply_symm_apply]
    have hz : Y < (cuspParameter z).im := by
      rw [hcz]; simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]; linarith [le_max_left Y 1]
    have hq : cuspExponential z = Complex.exp (-2*Real.pi*y) := by
      rw [cuspExponential, hcz]; congr 1; ring_nf; rw [Complex.I_sq]; ring
    rw [← hq, ← hY z hz]
    exact phi_constant 0 z nativeSecondPoint
  have htend : Tendsto (fun y : ℝ => Complex.exp (-2*Real.pi*y)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => Real.exp (-2*Real.pi*y)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      exact tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    simp only [Complex.ofReal_zero] at h2
    refine h2.congr fun y => ?_
    simp [Complex.ofReal_exp]
  have hlim := (hA.continuousAt.tendsto.comp htend)
  have hev : ∀ᶠ y in atTop, (cuspPhi D 0 ∘ fun y : ℝ => Complex.exp (-2*Real.pi*y)) y = K :=
    Filter.eventually_atTop.mpr ⟨max Y 1 + 1, fun y hy => hval y (by linarith)⟩
  have h0 : cuspPhi D 0 0 = K := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono
    fun _ h => h.symm))
  intro hs
  apply hK
  rw [← h0, cuspPhi, hs]
  simp

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The Weierstrass function of the native lattice `ℤ + t ℤ` evaluated at the first affine
function. -/
def weightTwo (z : UpperHalfPlane) : ℂ := Elliptic.unitWeierstrass (firstAffine z) (period z)

/-- A function on the upper half-plane whose composite with `ofComplex` is analytic at every
point is holomorphic for the native atlas. -/
private theorem hol_of_analytic (f : UpperHalfPlane → ℂ)
    (hf : ∀ z : UpperHalfPlane, AnalyticAt ℂ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    NativeHol f := fun z => UpperHalfPlane.contMDiffAt_iff.mpr (hf z).contDiffAt

/-- The pair `(1, T)` is linearly independent over `ℝ` when `T` is not real. -/
private theorem independent_one (T : ℂ) (hT : T.im ≠ 0) : Elliptic.independentPeriods (1, T) := by
  change LinearIndependent ℝ ![(1 : ℂ), T]
  rw [LinearIndependent.pair_iff]
  intro s r h
  have him := congrArg Complex.im h
  simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_im, Complex.one_re, Complex.zero_im, mul_zero, zero_mul,
    add_zero, zero_add] at him
  have hr : r = 0 := by
    rcases mul_eq_zero.mp him with h' | h'
    · exact h'
    · exact absurd h' hT
  subst hr
  simp only [zero_smul, add_zero, Complex.real_smul, mul_one] at h
  exact ⟨by exact_mod_cast h, rfl⟩

/-- Rescaling the variable and changing the lattice basis by an integral equivalence. -/
private theorem weierstrass_reindex (ω ω' : ℂ × ℂ) (a x : ℂ) (e : ℤ × ℤ ≃ ℤ × ℤ)
    (he : ∀ n, Elliptic.latticePoint ω' n = a * Elliptic.latticePoint ω (e n)) :
    Elliptic.weierstrass ω' (a*x) = a^(-2 : ℤ) * Elliptic.weierstrass ω x := by
  unfold Elliptic.weierstrass
  rw [← e.tsum_eq (Elliptic.summand ω x), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Elliptic.summand, he n]
  rw [← mul_sub]
  simp only [one_div, mul_pow, mul_inv, zpow_neg, zpow_ofNat]
  ring

private def reindexA : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (-n.2, n.1+n.2)
  invFun n := (n.1+n.2, -n.1)
  left_inv n := by ext <;> simp
  right_inv n := by ext <;> simp

private def reindexB : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (-n.2, n.1)
  invFun n := (n.2, -n.1)
  left_inv n := by ext <;> simp
  right_inv n := by ext <;> simp

private def reindexShift (k : ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (n.1+k*n.2, n.2)
  invFun n := (n.1-k*n.2, n.2)
  left_inv n := by ext <;> simp
  right_inv n := by ext <;> simp

private def reindexNeg : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (n.1, -n.2)
  invFun n := (n.1, -n.2)
  left_inv n := by ext <;> simp
  right_inv n := by ext <;> simp

/-- The unit Weierstrass function depends on the period only through its lattice: it is
unchanged under `T ↦ T + k`. -/
private theorem unitWeierstrass_add_int (x T : ℂ) (k : ℤ) :
    Elliptic.unitWeierstrass x (T + k) = Elliptic.unitWeierstrass x T := by
  have h := weierstrass_reindex (1, T) (1, T + k) 1 x (reindexShift k) fun n => by
    simp only [Elliptic.latticePoint, reindexShift, Equiv.coe_fn_mk]; push_cast; ring
  simpa [Elliptic.unitWeierstrass] using h

/-- The unit Weierstrass function is unchanged under `T ↦ -T`. -/
private theorem unitWeierstrass_neg_period (x T : ℂ) :
    Elliptic.unitWeierstrass x (-T) = Elliptic.unitWeierstrass x T := by
  have h := weierstrass_reindex (1, T) (1, -T) 1 x reindexNeg fun n => by
    simp only [Elliptic.latticePoint, reindexNeg, Equiv.coe_fn_mk]; push_cast; ring
  simpa [Elliptic.unitWeierstrass] using h

/-- The unit Weierstrass function is even. -/
private theorem unitWeierstrass_neg (x T : ℂ) :
    Elliptic.unitWeierstrass (-x) T = Elliptic.unitWeierstrass x T := by
  have h := weierstrass_reindex (1, T) (1, T) (-1) x (Equiv.neg (ℤ × ℤ)) fun n => by
    simp only [Elliptic.latticePoint, Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg]; push_cast; ring
  simpa [Elliptic.unitWeierstrass] using h

private theorem mem_lattice_iff (T : ℂ) (hT : T.im ≠ 0) (x : ℂ) :
    x ∈ (⟨1, T, independent_one T hT⟩ : PeriodPair).lattice ↔ x ∈ JacobiTheta.unitLattice T := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← h]; ring⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [h]; ring⟩

/-- Off the lattice, the unit Weierstrass function is periodic under the two periods. -/
private theorem unitWeierstrass_periodic (x T : ℂ) (hT : T.im ≠ 0)
    (hx : x ∉ JacobiTheta.unitLattice T) (m n : ℤ) :
    Elliptic.unitWeierstrass (x + (m + n*T)) T = Elliptic.unitWeierstrass x T := by
  set L : PeriodPair := ⟨1, T, independent_one T hT⟩
  have hxL : x ∉ L.lattice := fun h => hx ((mem_lattice_iff T hT x).mp h)
  have hl : (m : ℂ) + n*T ∈ L.lattice := (mem_lattice_iff T hT _).mpr ⟨m, n, rfl⟩
  have hxl : x + (m + n*T) ∉ L.lattice := by
    intro h
    apply hxL
    have := L.lattice.sub_mem h hl
    simpa using this
  have e1 := Elliptic.weierstrass_eq L x hxL
  have e2 := Elliptic.weierstrass_eq L (x + (m + n*T)) hxl
  have hp := Elliptic.weierstrass_periodic L x hxL ⟨_, hl⟩
  unfold Elliptic.unitWeierstrass
  change Elliptic.weierstrass (L.ω₁, L.ω₂) _ = Elliptic.weierstrass (L.ω₁, L.ω₂) _
  rw [e1, e2]
  exact hp

/-- The native weight-two function is holomorphic. -/
theorem weightTwo_holomorphic : NativeHol weightTwo := by
  apply hol_of_analytic
  intro z
  have ht := hol_analytic period scalar_input.1 z
  have hu := hol_analytic firstAffine affine_input.1.1 z
  have hreg : (((1 : ℂ), period z), firstAffine z) ∈ Elliptic.regularPairs := by
    refine ⟨independent_one _ (scalar_input.2.1 z).ne, fun n h => ?_⟩
    apply (native_lattice_avoidance z).1
    exact ⟨n.1, n.2, by simp only at h; rw [h]; simp [Elliptic.latticePoint]⟩
  have hΦ := Elliptic.weierstrass_joint_analytic _ hreg
  have hγ : AnalyticAt ℂ (fun w : ℂ => (((1 : ℂ), period (UpperHalfPlane.ofComplex w)),
      firstAffine (UpperHalfPlane.ofComplex w))) (z : ℂ) :=
    (analyticAt_const.prod ht).prod hu
  have hγz : (((1 : ℂ), period (UpperHalfPlane.ofComplex (z : ℂ))),
      firstAffine (UpperHalfPlane.ofComplex (z : ℂ))) = (((1 : ℂ), period z), firstAffine z) := by
    rw [UpperHalfPlane.ofComplex_apply]
  have hc := AnalyticAt.comp_of_eq hΦ hγ hγz
  exact hc

/-- Weight-two transformation of the native Weierstrass function under the two generators. -/
theorem weightTwo_generator_laws (z : UpperHalfPlane) :
    weightTwo (Center.Native.a₁ • z) = period z^2*weightTwo z ∧
    weightTwo (Center.Native.a₂ • z) = period z^2*weightTwo z := by
  have ht0 : period z ≠ 0 := period_ne_zero z
  have him : (period z).im ≠ 0 := (scalar_input.2.1 z).ne
  have hx := (native_lattice_avoidance z).1
  have hlaw := affine_laws z
  have hinv : ((period z)⁻¹)^(-2 : ℤ) = period z^2 := by
    rw [zpow_neg, inv_zpow, inv_inv, zpow_ofNat]
  constructor
  · unfold weightTwo
    rw [hlaw.1, scalar_input.2.2.2.1 z]
    have e := weierstrass_reindex (1, period z) (1, (period z - 1)/period z) (period z)⁻¹
      (1 - firstAffine z) reindexA fun n => by
        simp only [Elliptic.latticePoint, reindexA, Equiv.coe_fn_mk]; push_cast; field_simp; ring
    unfold Elliptic.unitWeierstrass at *
    rw [show (1 - firstAffine z)/period z = (period z)⁻¹ * (1 - firstAffine z) by ring, e, hinv]
    congr 1
    have h1 := unitWeierstrass_neg (1 - firstAffine z) (period z)
    have h2 := unitWeierstrass_periodic (firstAffine z + (-1 : ℤ)) (period z) him (by
      intro hm; apply hx
      obtain ⟨m, n, hmn⟩ := hm
      exact ⟨m+1, n, by push_cast at hmn ⊢; linear_combination hmn⟩) 1 0
    unfold Elliptic.unitWeierstrass at h1 h2
    rw [← h1]
    push_cast at h2
    rw [show -(1 - firstAffine z) = firstAffine z + -1 by ring, ← h2]
    congr 1; ring
  · unfold weightTwo
    rw [hlaw.2.1, scalar_input.2.2.2.2 z]
    have e := weierstrass_reindex (1, period z) (1, -1/period z) (period z)⁻¹
      (period z + firstAffine z) reindexB fun n => by
        simp only [Elliptic.latticePoint, reindexB, Equiv.coe_fn_mk]; push_cast; field_simp; ring
    unfold Elliptic.unitWeierstrass at *
    rw [show 1 + firstAffine z/period z = (period z)⁻¹ * (period z + firstAffine z) by
      field_simp, e, hinv]
    congr 1
    have h2 := unitWeierstrass_periodic (firstAffine z) (period z) him hx 0 1
    unfold Elliptic.unitWeierstrass at h2
    push_cast at h2
    rw [← h2]
    congr 1; ring

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition
open Center.Native.Complex

/-- The native weight-two function is invariant under the positive peripheral generator. -/
theorem weightTwo_peripheral (z : UpperHalfPlane) : weightTwo (Center.Native.a₀ • z) = weightTwo z := by
  obtain ⟨h1, h2, -⟩ := native_peripheral 0 z
  unfold weightTwo
  rw [h1, h2]
  have := unitWeierstrass_add_int (firstAffine z) (period z) (-1)
  push_cast at this
  rw [← this, sub_eq_add_neg]

private theorem qParam_one_add (s : ℂ) :
    Function.Periodic.qParam 1 (s + 1) = Function.Periodic.qParam 1 s := by
  unfold Function.Periodic.qParam
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (s + 1) / ((1 : ℝ) : ℂ) =
    2 * Real.pi * Complex.I * s / ((1 : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem qParam_one_eq (s : ℂ) :
    Function.Periodic.qParam 1 s = Complex.exp (2*Real.pi*Complex.I*s) := by
  unfold Function.Periodic.qParam; push_cast; rw [div_one]

/-- The native weight-two function is an analytic function of the cusp exponential near the
cusp, with value `π² / sin² (π m(0)) - π² / 3` at the cusp. -/
theorem weightTwo_cusp (D : AffineCuspData) : ∃ W : ℂ → ℂ, AnalyticAt ℂ W 0 ∧
    W 0 = (Real.pi : ℂ)^2/Complex.sin (Real.pi*D.m 0)^2-(Real.pi : ℂ)^2/3 ∧
    ∃ Y : ℝ, ∀ z, Y < (cuspParameter z).im → weightTwo z = W (cuspExponential z) := by
  set 𝕢 := Function.Periodic.qParam 1 with h𝕢
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) D.radius := Metric.mem_ball_self D.radius_pos
  have hmA : AnalyticAt ℂ D.m 0 := D.m_analytic 0 h0
  have hhA : AnalyticAt ℂ D.h 0 := D.h_analytic 0 h0
  have hs0 := cusp_sine_ne_zero D
  -- a compact neighbourhood of `m(0)` without integers
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.mp
    (((Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
      (x := D.m 0)).eventually_ne hs0)
  set K := Metric.closedBall (D.m 0) (ε/2)
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKs : ∀ x ∈ K, Complex.sin (Real.pi*x) ≠ 0 := fun x hx =>
    hεs x (Metric.closedBall_subset_ball (by linarith) hx)
  have hKZ : ∀ x ∈ K, ∀ n : ℤ, x ≠ n := by
    intro x hx n hn
    apply hKs x hx
    rw [hn, mul_comm]
    exact Complex.sin_int_mul_pi n
  obtain ⟨⟨Y₁, hY₁⟩, hconv, ⟨Y₂, C, hbd⟩⟩ := Elliptic.weierstrass_uniform_degeneration K hKc hKZ
  -- the cusp germs are in range near the cusp
  obtain ⟨ρ₁, hρ₁, hρ₁m⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hmA.continuousAt.eventually (Metric.closedBall_mem_nhds (D.m 0) (by linarith : (0:ℝ) < ε/2))).and
      ((hhA.continuousAt.eventually (Metric.ball_mem_nhds (D.h 0) one_pos)).and
        (Metric.ball_mem_nhds (0 : ℂ) D.radius_pos)))
  set B := ‖D.h 0‖ + 1
  set f : ℂ → ℂ := fun s => Elliptic.unitWeierstrass (D.m (𝕢 s)) (s - D.h (𝕢 s)) with hf
  have hper : Function.Periodic f 1 := by
    intro s
    simp only [hf]
    have hq1 : 𝕢 (s+1) = 𝕢 s := by rw [h𝕢]; exact qParam_one_add s
    rw [hq1, show s + 1 - D.h (𝕢 s) = (s - D.h (𝕢 s)) + ((1 : ℤ) : ℂ) by
      push_cast; ring, unitWeierstrass_add_int]
  -- eventually near the cusp
  have hq : Tendsto 𝕢 (comap Complex.im atTop) (𝓝 0) :=
    (Function.Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds
  have hsmall : ∀ᶠ s in comap Complex.im atTop, 𝕢 s ∈ Metric.ball (0 : ℂ) ρ₁ :=
    hq.eventually (Metric.ball_mem_nhds 0 hρ₁)
  have hhigh : ∀ A : ℝ, ∀ᶠ s in comap Complex.im atTop, A < s.im := fun A =>
    Filter.tendsto_comap.eventually (eventually_gt_atTop A)
  have hTim : ∀ s : ℂ, 𝕢 s ∈ Metric.ball (0 : ℂ) ρ₁ → s.im - B ≤ (s - D.h (𝕢 s)).im := by
    intro s hs
    have h1 := (hρ₁m _ hs).2.1
    rw [dist_eq_norm] at h1
    have : (D.h (𝕢 s)).im ≤ B := by
      calc (D.h (𝕢 s)).im ≤ ‖D.h (𝕢 s)‖ := Complex.im_le_norm _
        _ ≤ ‖D.h (𝕢 s) - D.h 0‖ + ‖D.h 0‖ := norm_le_norm_sub_add _ _
        _ ≤ B := by simp only [B]; linarith
    simp only [Complex.sub_im]; linarith
  have hhol : ∀ᶠ s in comap Complex.im atTop, DifferentiableAt ℂ f s := by
    filter_upwards [hsmall, hhigh (max Y₁ 0 + B)] with s hs hsY
    have hT := hTim s hs
    have hTpos : max Y₁ 0 < (s - D.h (𝕢 s)).im := by linarith
    have hmK : D.m (𝕢 s) ∈ K := (hρ₁m _ hs).1
    have hreg : (((1 : ℂ), s - D.h (𝕢 s)), D.m (𝕢 s)) ∈ Elliptic.regularPairs := by
      refine ⟨independent_one _ (by linarith [le_max_right Y₁ 0]), fun n hn => ?_⟩
      apply hY₁ _ (lt_of_le_of_lt (le_max_left _ _) hTpos) _ hmK
      exact ⟨n.1, n.2, by simp only at hn; rw [hn]; simp [Elliptic.latticePoint]⟩
    have hqA : AnalyticAt ℂ 𝕢 s := by
      rw [h𝕢]; unfold Function.Periodic.qParam; fun_prop
    have hball := (hρ₁m _ hs).2.2
    have hmA' : AnalyticAt ℂ (fun s => D.m (𝕢 s)) s :=
      (D.m_analytic _ hball).comp hqA
    have hhA' : AnalyticAt ℂ (fun s => D.h (𝕢 s)) s :=
      (D.h_analytic _ hball).comp hqA
    have hγ : AnalyticAt ℂ (fun s : ℂ => (((1 : ℂ), s - D.h (𝕢 s)), D.m (𝕢 s))) s :=
      (analyticAt_const.prod (analyticAt_id.sub hhA')).prod hmA'
    exact (AnalyticAt.comp_of_eq (Elliptic.weierstrass_joint_analytic _ hreg) hγ rfl).differentiableAt
  have hbdd : BoundedAtFilter (comap Complex.im atTop) f := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hsmall, hhigh (Y₂ + B)] with s hs hsY
    have hT := hTim s hs
    have := hbd _ (by linarith) _ (hρ₁m _ hs).1
    simpa [f] using this
  set W := Function.Periodic.cuspFunction 1 f
  have hW0 : DifferentiableAt ℂ W 0 :=
    Function.Periodic.differentiableAt_cuspFunction_zero one_pos hper hhol hbdd
  have hWne := Function.Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero one_pos
    hper hhol
  have hWa : AnalyticAt ℂ W 0 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp hWne] with q hq
    by_cases hq0 : q = 0
    · rw [hq0]; exact hW0
    · exact hq hq0
  refine ⟨W, hWa, ?_, D.height, fun z hz => ?_⟩
  · -- the value at the cusp
    have hlim := Function.Periodic.tendsto_at_I_inf one_pos hper hhol hbdd
    have hne : (comap Complex.im atTop).NeBot :=
      Filter.NeBot.comap_of_surj atTop_neBot fun r => ⟨r * Complex.I, by simp⟩
    set g : ℂ → ℂ := fun x => (Real.pi : ℂ)^2/Complex.sin (Real.pi*x)^2-(Real.pi : ℂ)^2/3
    have hgc : ContinuousAt g (D.m 0) := by
      have hs : ContinuousAt (fun x : ℂ => Complex.sin (Real.pi*x)) (D.m 0) := by fun_prop
      exact ((continuousAt_const.div (hs.pow 2) (pow_ne_zero 2 hs0)).sub continuousAt_const)
    have hgm : Tendsto (fun s => g (D.m (𝕢 s))) (comap Complex.im atTop) (𝓝 (g (D.m 0))) :=
      hgc.tendsto.comp (hmA.continuousAt.tendsto.comp hq)
    have hdiff : Tendsto (fun s => f s - g (D.m (𝕢 s))) (comap Complex.im atTop) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨Y, hY⟩ := hconv δ hδ
      filter_upwards [hsmall, hhigh (Y + B)] with s hs hsY
      have hT := hTim s hs
      rw [dist_zero_right]
      exact hY _ (by linarith) _ (hρ₁m _ hs).1
    have hf' : Tendsto f (comap Complex.im atTop) (𝓝 (g (D.m 0))) := by
      have := hdiff.add hgm
      simpa using this
    exact tendsto_nhds_unique hlim hf'
  · -- the identity near the cusp
    obtain ⟨-, -, hper', -⟩ := D.expansion z hz
    obtain ⟨hm', -⟩ := D.affine_expansion z hz
    have hc : cuspExponential z = 𝕢 (cuspParameter z) := by
      rw [h𝕢, qParam_one_eq]; rfl
    have heq : W (𝕢 (cuspParameter z)) = f (cuspParameter z) :=
      Function.Periodic.eq_cuspFunction one_ne_zero hper _
    rw [hc, heq]
    simp only [f]
    unfold weightTwo
    rw [hm', ← hc, hper', ← unitWeierstrass_neg_period]
    congr 1
    ring

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The product of the auxiliary function and the weight-two function is holomorphic. -/
private theorem product_holomorphic : NativeHol (fun z => auxiliary z*weightTwo z) :=
  (auxiliary_holomorphic : ContMDiff _ _ 1 auxiliary).mul
    (weightTwo_holomorphic : ContMDiff _ _ 1 weightTwo)

/-- The product of the auxiliary function and the weight-two function is invariant under the
generators. -/
private theorem product_invariant_aux (g : Center.Native.Γ) (z : UpperHalfPlane) :
    auxiliary (g • z)*weightTwo (g • z) = auxiliary z*weightTwo z := by
  have hgen : ∀ (s : Center.Native.Γ) (z : UpperHalfPlane), (s = Center.Native.a₁ ∨ s = Center.Native.a₂) →
      auxiliary (s • z)*weightTwo (s • z) = auxiliary z*weightTwo z := by
    intro s z hs
    have ht := period_ne_zero z
    rcases hs with rfl | rfl
    · rw [(auxiliary_generator_laws z).1, (weightTwo_generator_laws z).1, zpow_neg, zpow_ofNat]
      field_simp
    · rw [(auxiliary_generator_laws z).2, (weightTwo_generator_laws z).2, zpow_neg, zpow_ofNat]
      field_simp
  have hg : g ∈ Subgroup.closure {Center.Native.a₁, Center.Native.a₂} := by
    rw [Center.Native.Complex.nativeTriangle_generators]; trivial
  induction hg using Subgroup.closure_induction generalizing z with
  | mem s hs => exact hgen s z hs
  | one => simp
  | mul a b _ _ ha hb => rw [mul_smul, ha, hb]
  | inv a _ ha =>
    have := ha (a⁻¹ • z)
    rw [smul_inv_smul] at this
    exact this.symm

/-- A holomorphic function on the native base is analytic in a centered chart. -/
private theorem chart_analytic (f : UpperHalfPlane → ℂ) (hf : NativeHol f) (x : UpperHalfPlane)
    (c : ComplexGeometry.CenteredCurveChart Center.Native.Complex.baseAtlas x) :
    AnalyticAt ℂ (f ∘ c.chart.symm) 0 :=
  ComplexGeometry.centered_analytic _ f hf x c

/-- A function on the plane whose pullback by the coarse coordinate is a holomorphic function
on the native base is analytic. -/
private theorem descent_analytic (P : UpperHalfPlane → ℂ) (hP : NativeHol P)
    (F : ℂ → ℂ) (hF : ∀ x, F (coarse x) = P x) (x : UpperHalfPlane) :
    AnalyticAt ℂ F (coarse x) := by
  have h := ComplexGeometry.descended_analytic Center.Native.Complex.baseAtlas Center.Native.Γ
    nativeQuotient P hP F (fun z => by rw [nativeQuotient_coordinate]; exact hF z) x
  rwa [nativeQuotient_coordinate] at h

/-- The meromorphic order of a product of holomorphic functions on the native base. -/
private theorem curveOrder_product (f g : UpperHalfPlane → ℂ) (hf : NativeHol f) (hg : NativeHol g)
    (x : UpperHalfPlane) :
    ComplexGeometry.curveMeromorphicOrder Center.Native.Complex.baseAtlas (fun z => f z*g z) x =
      ComplexGeometry.curveMeromorphicOrder Center.Native.Complex.baseAtlas f x +
      ComplexGeometry.curveMeromorphicOrder Center.Native.Complex.baseAtlas g x := by
  unfold ComplexGeometry.curveMeromorphicOrder
  exact meromorphicOrderAt_mul (hol_curveMeromorphic f hf x).meromorphicAt
    (hol_curveMeromorphic g hg x).meromorphicAt

/-- The orders of the product at the two elliptic points. -/
private theorem product_orders_aux (hne : ∃ z, weightTwo z ≠ 0) :
    6 ≤ ComplexGeometry.curveMeromorphicOrder Center.Native.Complex.baseAtlas
      (fun z => auxiliary z*weightTwo z) Center.Native.Complex.nativeFirstPoint ∧
    4 ≤ ComplexGeometry.curveMeromorphicOrder Center.Native.Complex.baseAtlas
      (fun z => auxiliary z*weightTwo z) Center.Native.Complex.nativeSecondPoint := by
  rcases native_weight_two_orders weightTwo weightTwo_holomorphic
    (fun z => (weightTwo_generator_laws z).1) (fun z => (weightTwo_generator_laws z).2) with
    hall | ⟨n₁, n₂, ho₁, ho₂, -, -, h₁, h₂⟩
  · obtain ⟨z, hz⟩ := hne; exact absurd (hall z) hz
  obtain ⟨ha₁, ha₂, -⟩ := auxiliary_divisor
  rw [curveOrder_product _ _ auxiliary_holomorphic weightTwo_holomorphic,
    curveOrder_product _ _ auxiliary_holomorphic weightTwo_holomorphic, ha₁, ha₂, ho₁, ho₂]
  constructor
  · have : ((6 : ℤ) : WithTop ℤ) ≤ ((4 : ℤ) : WithTop ℤ) + ((n₁ : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
    simpa using this
  · have : ((4 : ℤ) : WithTop ℤ) ≤ ((2 : ℤ) : WithTop ℤ) + ((n₂ : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
    simpa using this

/-- The order of the descended product at an elliptic value, from a power chart. -/
private theorem descended_order (F : ℂ → ℂ) (hFa : AnalyticOnNhd ℂ F Set.univ)
    (hF : ∀ x, F (coarse x) = auxiliary x*weightTwo x) (p : UpperHalfPlane) (m k : ℕ) (hm : 0 < m)
    (c : ComplexGeometry.CenteredCurveChart Center.Native.Complex.baseAtlas p)
    (hpow : (fun w => coarse (c.chart.symm w) - coarse p) =ᶠ[𝓝 (0 : ℂ)] (fun w => w^m))
    (hk : ((m*k : ℕ) : WithTop ℤ) ≤ ComplexGeometry.curveMeromorphicOrder
      Center.Native.Complex.baseAtlas (fun z => auxiliary z*weightTwo z) p) :
    (k : ℕ∞) ≤ analyticOrderAt F (coarse p) := by
  have hP := product_holomorphic
  set u := coarse p
  have hφ := chart_analytic _ hP p c
  have hφF : ((fun z => auxiliary z*weightTwo z) ∘ c.chart.symm) =ᶠ[𝓝 (0 : ℂ)]
      F ∘ (fun w => u + w^m) := by
    filter_upwards [hpow] with w hw
    simp only [Function.comp_apply, ← hF]
    congr 1; rw [← hw]; ring
  rw [ComplexGeometry.curveMeromorphicOrder_chart _ _ (hol_curveMeromorphic _ hP) p c,
    hφ.meromorphicOrderAt_eq, analyticOrderAt_congr hφF] at hk
  have hg : AnalyticAt ℂ (fun w : ℂ => u + w^m) 0 := by fun_prop
  have hcomp := AnalyticAt.analyticOrderAt_comp (f := F) (g := fun w : ℂ => u + w^m) (z₀ := 0)
    (by simpa [zero_pow hm.ne'] using hFa u (Set.mem_univ _)) hg
  rw [hcomp] at hk
  have hord : analyticOrderAt (fun w : ℂ => (u + w^m) - (u + 0^m)) 0 = m := by
    have : (fun w : ℂ => (u + w^m) - (u + 0^m)) = (id : ℂ → ℂ)^m := by
      funext w; simp [zero_pow hm.ne']
    rw [this, analyticOrderAt_pow analyticAt_id, analyticOrderAt_id]
    simp
  rw [hord] at hk
  simp only [zero_pow hm.ne', add_zero] at hk
  cases hF0 : analyticOrderAt F u with
  | top => exact le_top
  | coe n =>
    rw [hF0] at hk
    norm_cast at hk
    rw [ENat.map_natCast] at hk
    have h2' := WithTop.coe_le_coe.mp hk
    have h2 : m*k ≤ n*m := by exact_mod_cast h2'
    have : k ≤ n := by
      by_contra h
      push Not at h
      have : n * m < k * m := Nat.mul_lt_mul_of_pos_right h hm
      linarith [Nat.mul_comm m k]
    exact_mod_cast this

/-- Every point of a small punctured disc is the cusp exponential of a point arbitrarily high
in the cusp. -/
private theorem cusp_point (Y : ℝ) (q : ℂ) (hq : q ≠ 0) (hY : 0 ≤ Y)
    (hqY : ‖q‖ < Real.exp (-2*Real.pi*Y)) :
    ∃ z : UpperHalfPlane, Y < (Center.Native.Complex.cuspParameter z).im ∧
      Center.Native.Complex.cuspExponential z = q := by
  set s := Function.Periodic.invQParam 1 q
  have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hlog : Real.log ‖q‖ < -2*Real.pi*Y := (Real.log_lt_iff_lt_exp hn).mpr hqY
  have him : Y < s.im := by
    rw [Function.Periodic.im_invQParam]
    have hπ := Real.pi_pos
    rw [show -(1 : ℝ) / (2*Real.pi) * Real.log ‖q‖ = -Real.log ‖q‖ / (2*Real.pi) by ring,
      lt_div_iff₀ (by positivity)]
    linarith
  have hs : 0 < s.im := lt_of_le_of_lt hY him
  refine ⟨Center.Native.Complex.nativeTriangleCusp.symm ⟨s, hs⟩, ?_, ?_⟩
  · change Y < ((Center.Native.Complex.nativeTriangleCusp
      (Center.Native.Complex.nativeTriangleCusp.symm ⟨s, hs⟩) : UpperHalfPlane) : ℂ).im
    rw [Homeomorph.apply_symm_apply]; exact him
  · change Complex.exp (2*Real.pi*Complex.I*((Center.Native.Complex.nativeTriangleCusp
      (Center.Native.Complex.nativeTriangleCusp.symm ⟨s, hs⟩) : UpperHalfPlane) : ℂ)) = q
    rw [Homeomorph.apply_symm_apply, ← qParam_one_eq]
    exact Function.Periodic.qParam_right_inv one_ne_zero hq

/-- The descended product has a pole of order at most two at infinity. -/
private theorem infinity_bound (F : ℂ → ℂ) (hF : ∀ x, F (coarse x) = auxiliary x*weightTwo x) :
    MeromorphicAt (fun z : ℂ => F z⁻¹) 0 ∧ (-2 : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => F z⁻¹) 0 := by
  set D := cuspData
  obtain ⟨⟨Ya, hYa⟩, hmer, hord, -⟩ := auxiliary_cusp D.toScalarCuspData
  obtain ⟨Wc, hWa, -, Yw, hYw⟩ := weightTwo_cusp D
  set φ : ℂ → ℂ := fun q => cuspAuxiliary D.toScalarCuspData q * Wc q
  have hφm : MeromorphicAt φ 0 := hmer.mul hWa.meromorphicAt
  have hφo : (-2 : ℤ) ≤ meromorphicOrderAt φ 0 := by
    have h0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt Wc 0 := by
      rw [hWa.meromorphicOrderAt_eq]
      cases analyticOrderAt Wc 0 with
      | top => simp
      | coe n => simp
    have : meromorphicOrderAt φ 0 = meromorphicOrderAt (cuspAuxiliary D.toScalarCuspData) 0 +
        meromorphicOrderAt Wc 0 := meromorphicOrderAt_mul hmer hWa.meromorphicAt
    rw [this, hord]
    exact le_add_of_nonneg_right h0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) D.radius := Metric.mem_ball_self D.radius_pos
  have hTa : AnalyticAt ℂ D.tail 0 := D.tail_analytic 0 h0
  set κ : ℂ → ℂ := fun q => q * (D.leading + q*D.tail q)⁻¹
  have hden : D.leading + 0*D.tail 0 ≠ 0 := by simpa using D.leading_ne_zero
  have hga : AnalyticAt ℂ (fun q => (D.leading + q*D.tail q)⁻¹) 0 :=
    (analyticAt_const.add (analyticAt_id.mul hTa)).inv hden
  have hκa : AnalyticAt ℂ κ 0 := analyticAt_id.mul hga
  have hκ0 : κ 0 = 0 := by simp [κ]
  have hκ' : deriv κ 0 ≠ 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).mul hga.differentiableAt.hasDerivAt
    have h' : HasDerivAt κ _ 0 := h
    rw [h'.deriv]
    simpa using D.leading_ne_zero
  set Y₀ := max (max Ya Yw) (max D.height 0)
  have hY₀ : 0 ≤ Y₀ := le_max_of_le_right (le_max_right _ _)
  have heq : ((fun u : ℂ => F u⁻¹) ∘ κ) =ᶠ[𝓝[≠] (0 : ℂ)] φ := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
      (Real.exp_pos (-2*Real.pi*Y₀))), self_mem_nhdsWithin] with q hq hq0
    rw [Metric.mem_ball, dist_zero_right] at hq
    obtain ⟨z, hz, hzq⟩ := cusp_point Y₀ q hq0 hY₀ hq
    have hza : Ya < (Center.Native.Complex.cuspParameter z).im :=
      lt_of_le_of_lt (le_max_of_le_left (le_max_left _ _)) hz
    have hzw : Yw < (Center.Native.Complex.cuspParameter z).im :=
      lt_of_le_of_lt (le_max_of_le_left (le_max_right _ _)) hz
    have hzh : D.height < (Center.Native.Complex.cuspParameter z).im :=
      lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hz
    have hcoarse := (D.expansion z hzh).2.1
    have hinv : (κ q)⁻¹ = D.leading / q + D.tail q := by
      simp only [κ, mul_inv, inv_inv]
      rw [mul_comm, ← div_eq_mul_inv, add_div, mul_div_cancel_left₀ _ hq0]
    simp only [Function.comp_apply, φ, hinv]
    rw [← hzq, ← hcoarse, hF, hYa z hza, hYw z hzw]
  have hcm : MeromorphicAt ((fun u : ℂ => F u⁻¹) ∘ κ) 0 := hφm.congr heq.symm
  have hfm : MeromorphicAt (fun u : ℂ => F u⁻¹) 0 := by
    have := (meromorphicAt_comp_iff_of_deriv_ne_zero hκa hκ').mp hcm
    rwa [hκ0] at this
  refine ⟨hfm, ?_⟩
  have := meromorphicOrderAt_comp_of_deriv_ne_zero (f := fun u : ℂ => F u⁻¹) hκa hκ'
  rw [hκ0, meromorphicOrderAt_congr heq] at this
  rw [← this]
  exact hφo

/-- The data of the automorphic vanishing argument for the native product of the auxiliary
function and the weight-two function: holomorphic descent to the plane, zeros of order at least
two and one at the elliptic values, and pole order at most two at infinity. -/
theorem native_vanishing_hypotheses (hne : ∃ z, weightTwo z ≠ 0) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧
      (∀ z, F (coarse z) = auxiliary z*weightTwo z) ∧
      2 ≤ analyticOrderAt F 0 ∧ 1 ≤ analyticOrderAt F 1 ∧
      MeromorphicAt (fun z : ℂ => F z⁻¹) 0 ∧
      (-2 : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => F z⁻¹) 0 := by
  set F : ℂ → ℂ := fun H => auxiliary (Classical.choose (coarse_surjective H)) *
    weightTwo (Classical.choose (coarse_surjective H)) with hFdef
  have hF : ∀ z, F (coarse z) = auxiliary z*weightTwo z := by
    intro z
    have hc := Classical.choose_spec (coarse_surjective (coarse z))
    obtain ⟨g, hg⟩ := (coarse_orbits z _).mp hc.symm
    simp only [hFdef, ← hg]
    exact product_invariant_aux g z
  have hFa : AnalyticOnNhd ℂ F Set.univ := by
    intro H _
    obtain ⟨x, rfl⟩ := coarse_surjective H
    exact descent_analytic _ product_holomorphic F hF x
  obtain ⟨h6, h4⟩ := product_orders_aux hne
  obtain ⟨c₁, hpow₁, -⟩ := first_chart
  obtain ⟨c₂, hpow₂, -⟩ := second_chart
  have hv := nativeQuotient_marking
  have o₁ := descended_order F hFa hF Center.Native.Complex.nativeFirstPoint 3 2 (by norm_num) c₁ hpow₁
    (by exact_mod_cast h6)
  have o₂ := descended_order F hFa hF Center.Native.Complex.nativeSecondPoint 4 1 (by norm_num) c₂ hpow₂
    (by exact_mod_cast h4)
  rw [hv.2.2.1] at o₁
  rw [hv.2.2.2] at o₂
  refine ⟨F, hFa, hF, by exact_mod_cast o₁, by exact_mod_cast o₂, ?_⟩
  exact infinity_bound F hF

end Center.Native.ThetaRecognition
namespace Center.Native.ThetaRecognition
open Center.Native.Complex
open ComplexGeometry

/-- The product of the auxiliary function and the native weight-two function is invariant under
the native triangle group. -/
theorem native_product_invariant (g : Center.Native.Γ) (z : UpperHalfPlane) :
    auxiliary (g • z)*weightTwo (g • z) = auxiliary z*weightTwo z :=
  product_invariant_aux g z

/-- If the weight-two function is not identically zero, the product has orders at least six and
four at the two elliptic points. -/
theorem native_product_orders (hne : ∃ z, weightTwo z ≠ 0) :
    6 ≤ curveMeromorphicOrder baseAtlas (fun z => auxiliary z*weightTwo z) nativeFirstPoint ∧
    4 ≤ curveMeromorphicOrder baseAtlas (fun z => auxiliary z*weightTwo z) nativeSecondPoint :=
  product_orders_aux hne

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The native Weierstrass zero: the first affine function avoids the lattice of the scalar
period and is a zero of its Weierstrass function. -/
theorem native_weierstrass_zero (z : UpperHalfPlane) :
    firstAffine z ∉ JacobiTheta.unitLattice (period z) ∧
      Elliptic.unitWeierstrass (firstAffine z) (period z) = 0 := by
  refine ⟨(native_lattice_avoidance z).1, ?_⟩
  by_contra h
  have hne : ∃ z, weightTwo z ≠ 0 := ⟨z, h⟩
  obtain ⟨F, -, hF, h0, h1, hm, ho⟩ := native_vanishing_hypotheses hne
  have hv := ComplexGeometry.invariant_product_vanishing Center.Native.Complex.baseAtlas
    Center.Native.Γ nativeQuotient auxiliary weightTwo auxiliary_holomorphic weightTwo_holomorphic
    native_product_invariant F hF (by simp [nativeQuotient_marking.1]) 2 hm (by exact_mod_cast ho)
    {0, 1} (fun w => if w = 0 then 2 else 1) (by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simpa using h0
      · rw [Finset.mem_singleton.mp hw]; simpa using h1)
    (by rw [Finset.sum_pair (by norm_num)]; norm_num) auxiliary_divisor.2.2.2 z
  exact h hv

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The theta scalar `C_* = 186624 / π⁴`. -/
def scalarFactor : ℝ := 186624/Real.pi^4
/-- The native theta scalar `Ψ(c)`, the constant value of the theta expression `Φ_c`. -/
def psi (c : ℂ) : ℂ := phi c Center.Native.Complex.nativeSecondPoint

/-- A function continuous at the origin of the cusp disc that takes a constant value at all cusp
exponentials of large height takes this value at the origin. -/
private theorem cusp_value (F : ℂ → ℂ) (hF : ContinuousAt F 0) (v : ℂ) (Y : ℝ)
    (hY : ∀ z, Y < (Center.Native.Complex.cuspParameter z).im →
      F (Center.Native.Complex.cuspExponential z) = v) : F 0 = v := by
  set Y' := max Y 0
  have hev : ∀ᶠ q in 𝓝[≠] (0 : ℂ), F q = v := by
    have hball : Metric.ball (0 : ℂ) (Real.exp (-2*Real.pi*Y')) ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (Real.exp_pos _))
    filter_upwards [hball, self_mem_nhdsWithin] with q hq hq0
    rw [Metric.mem_ball, dist_zero_right] at hq
    obtain ⟨z, hz, rfl⟩ := cusp_point Y' q hq0 (le_max_right _ _) hq
    exact hY z (lt_of_le_of_lt (le_max_left _ _) hz)
  have h1 : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) := hF.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 v) := tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact tendsto_nhds_unique h1 h2

/-- At the cusp the theta argument satisfies `sin²(π m(0)) = 3`. -/
theorem cusp_sine_square (D : AffineCuspData) : Complex.sin (Real.pi*D.m 0)^2 = 3 := by
  obtain ⟨W, hW, hW0, Y, hY⟩ := weightTwo_cusp D
  have hzero : W 0 = 0 := cusp_value W hW.continuousAt 0 Y fun z hz => by
    rw [← hY z hz]; exact (native_weierstrass_zero z).2
  rw [hW0] at hzero
  have hs : Complex.sin (Real.pi*D.m 0)^2 ≠ 0 := pow_ne_zero _ (cusp_sine_ne_zero D)
  have hπ : (Real.pi : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h1 : (Real.pi : ℂ)^2 / Complex.sin (Real.pi*D.m 0)^2 = (Real.pi : ℂ)^2 / 3 :=
    sub_eq_zero.mp hzero
  rw [div_eq_div_iff hs (by norm_num)] at h1
  exact (mul_left_cancel₀ hπ h1).symm

/-- The theta scalar in the form `256 · 3⁶ / π⁴`. -/
theorem scalarFactor_value : (scalarFactor : ℂ) = 256*3^6/(Real.pi : ℂ)^4 := by
  rw [scalarFactor]; push_cast; norm_num

/-- The theta scalar is positive. -/
theorem scalarFactor_pos : 0 < scalarFactor :=
  div_pos (by norm_num) (pow_pos Real.pi_pos 4)

/-- The native theta scalar is `Ψ(c) = 186624 π⁻⁴ e^{-2πic}`. -/
theorem psi_formula (c : ℂ) : psi c = scalarFactor*Complex.exp (-2*Real.pi*Complex.I*c) := by
  obtain ⟨hA, Y, hY⟩ := phi_cusp cuspData c
  have hval : cuspPhi cuspData c 0 = psi c := cusp_value _ hA.continuousAt (psi c) Y
    fun z hz => by rw [← hY z hz, psi, phi_constant]
  rw [← hval, cuspPhi, cuspData.b_zero, zero_mul, JacobiTheta.normalizedProduct_zero,
    JacobiTheta.derivativeProduct_zero, zero_add, scalarFactor_value,
    show Complex.sin (Real.pi*cuspData.m 0)^12 = (Complex.sin (Real.pi*cuspData.m 0)^2)^6 by ring,
    cusp_sine_square]
  ring

/-- The native theta identity `e^{-2πi v_c} = Ψ(c) odd'(0; -t)^4 / odd(u; -t)^12`. -/
theorem native_theta_identity (c : ℂ) (z : UpperHalfPlane) :
    Complex.exp (-2*Real.pi*Complex.I*shifted c z) =
      psi c * JacobiTheta.oddDerivative (-period z)^4 / JacobiTheta.odd (firstAffine z) (-period z)^12 := by
  obtain ⟨-, ho, hd⟩ := native_lattice_avoidance z
  have h : phi c z = psi c := phi_constant c z _
  rw [phi, JacobiTheta.quotient] at h
  rw [← h]
  field_simp

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The real discriminant `Im v_c - 6 (Im u)² / Im t` of the shifted native period functions. -/
def discriminant (c : ℂ) (z : UpperHalfPlane) : ℝ :=
  (shifted c z).im-6*(firstAffine z).im^2/(period z).im

/-- Shifting the constant adds its imaginary part to the discriminant. -/
theorem discriminant_shift (c : ℂ) (z : UpperHalfPlane) : discriminant c z = discriminant 0 z+c.im := by
  rw [discriminant, discriminant, shifted, shifted, Complex.add_im, Complex.add_im, Complex.zero_im]
  ring

private theorem discriminant_zero_eq (z : UpperHalfPlane) :
    discriminant 0 z = Center.Native.Complex.nativeDiscriminant z := by
  simp only [discriminant, shifted, Center.Native.Complex.nativeDiscriminant,
    Center.Native.Complex.discriminant, add_zero, period, firstAffine, secondAffine]

/-- The discriminant is invariant under the native triangle group. -/
theorem discriminant_invariant (c : ℂ) (g : Center.Native.Γ) (z : UpperHalfPlane) :
    discriminant c (g • z) = discriminant c z := by
  rw [discriminant_shift, discriminant_shift c z, discriminant_zero_eq, discriminant_zero_eq,
    Center.Native.Complex.nativeDiscriminant_invariant]

/-- The discriminant descends to a continuous function on the coarse base. -/
theorem discriminant_coarse : ∃ d : Center.Native.BaseOrbifold → ℝ,
    Continuous d ∧ ∀ z, d (Center.Native.baseMk z) = discriminant 0 z :=
  ⟨Center.Native.Complex.coarseDiscriminant, Center.Native.Complex.coarseDiscriminant_continuous,
    fun z => by rw [Center.Native.Complex.coarseDiscriminant_mk, discriminant_zero_eq]⟩

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition
open Center.Native.Complex

/-- The discriminant tends to `+∞` uniformly at the cusp. -/
theorem discriminant_cusp : ∀ A : ℝ, ∃ Y : ℝ, ∀ z,
    Y < (cuspParameter z).im → A < discriminant 0 z := by
  intro A
  obtain ⟨Y, hY⟩ := nativeDiscriminant_uniform_divergence A
  exact ⟨Y, fun z hz => by rw [discriminant_zero_eq]; exact hY z hz⟩

/-- The discriminant attains a global minimum. -/
theorem minimum_exists : ∃ z : UpperHalfPlane, ∀ w, discriminant 0 z ≤ discriminant 0 w := by
  obtain ⟨z, hz⟩ := nativeDiscriminant_minimum_exists
  exact ⟨z, fun w => by rw [discriminant_zero_eq, discriminant_zero_eq]; exact hz w⟩

/-- The minimum value of the discriminant. -/
def minimum : ℝ := discriminant 0 (Classical.choose minimum_exists)

private theorem minimum_le (w : UpperHalfPlane) : minimum ≤ discriminant 0 w :=
  Classical.choose_spec minimum_exists w

/-- The shifted discriminant is everywhere positive exactly on the half-plane `Im c > -d_min`. -/
theorem admissible_iff (c : ℂ) : (∀ z, 0 < discriminant c z) ↔ -minimum < c.im := by
  constructor
  · intro h
    have := h (Classical.choose minimum_exists)
    rw [discriminant_shift] at this
    change 0 < minimum + c.im at this
    linarith
  · intro h z
    rw [discriminant_shift]
    have := minimum_le z
    linarith

/-- The admissible constants of the selected family are the half-plane `Im c > -d_min`. -/
theorem admissible_supplier_iff (c : ℂ) : AdmissibleConstant c ↔ -minimum < c.im := by
  have heq : minimum = nativeDiscriminantMinimum := by
    apply le_antisymm
    · have := minimum_le (Classical.choose nativeDiscriminant_minimum_exists)
      rw [discriminant_zero_eq] at this
      exact this
    · change nativeDiscriminant (Classical.choose nativeDiscriminant_minimum_exists) ≤
        discriminant 0 (Classical.choose minimum_exists)
      rw [discriminant_zero_eq]
      exact Classical.choose_spec nativeDiscriminant_minimum_exists _
  rw [heq]
  rfl

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The scalar region `{|Ψ| > C_* e^{-2π d_min}}` of the admissible constants. -/
def scalarRegion : Set ℂ := {w | scalarFactor*Real.exp (-2*Real.pi*minimum) < ‖w‖}
/-- The logarithmic parameter `ℓ = -2πic` of a constant. -/
def logarithmicLift (c : ℂ) : ℂ := -2*Real.pi*Complex.I*c

private theorem psi_eq_exterior (c : ℂ) :
    ComplexGeometry.exteriorExponential scalarFactor c = psi c := by
  rw [psi_formula, ComplexGeometry.exteriorExponential]

private theorem scalarRegion_iff (w : ℂ) :
    w ∈ scalarRegion ↔ scalarFactor*Real.exp (2*Real.pi*(-minimum)) < ‖w‖ := by
  rw [scalarRegion, Set.mem_ofPred_eq, show 2*Real.pi*(-minimum) = -2*Real.pi*minimum by ring]

/-- The image of the admissible half-plane under the theta scalar is the scalar region. -/
theorem scalar_image : psi '' {c | -minimum < c.im} = scalarRegion := by
  ext w
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [scalarRegion_iff, ← psi_eq_exterior,
      ComplexGeometry.exteriorExponential_norm scalarFactor scalarFactor_pos]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, hc.out]))
      scalarFactor_pos
  · intro hw
    obtain ⟨c, hc⟩ := (ComplexGeometry.exteriorCover_universal scalarFactor (-minimum)
      scalarFactor_pos).2.1 ⟨w, (scalarRegion_iff w).mp hw⟩
    refine ⟨c.val, c.property, ?_⟩
    have := congrArg Subtype.val hc
    rw [← psi_eq_exterior]
    exact this

/-- The theta scalar identifies exactly the constants differing by an integer. -/
theorem scalar_fibres (c d : ℂ) : psi c = psi d ↔ ∃ n : ℤ, d = c+n := by
  rw [← psi_eq_exterior, ← psi_eq_exterior]
  exact ComplexGeometry.exteriorExponential_fibres scalarFactor scalarFactor_pos c d

/-- The logarithmic parameters over a point of the scalar region are the `ℓ = -2πic` of its
admissible constants `c = iℓ/(2π)`. -/
theorem logarithmic_dictionary (w ℓ : ℂ) :
    (Complex.exp ℓ = w/scalarFactor ∧ -2*Real.pi*minimum < ℓ.re) ↔
    ∃ c : ℂ, -minimum < c.im ∧ psi c = w ∧ logarithmicLift c = ℓ ∧ c = Complex.I*ℓ/(2*Real.pi) := by
  have h := ComplexGeometry.exteriorCover_logarithm scalarFactor (-minimum) scalarFactor_pos w ℓ
  rw [show 2*Real.pi*(-minimum) = -2*Real.pi*minimum by ring, psi_eq_exterior] at h
  rw [h]
  have hπ : (2*Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hlift : logarithmicLift (Complex.I*ℓ/(2*Real.pi)) = ℓ := by
    rw [logarithmicLift]
    field_simp
    rw [Complex.I_sq]
    ring
  constructor
  · rintro ⟨hw, him⟩
    exact ⟨_, him, hw, hlift, rfl⟩
  · rintro ⟨c, hc, hw, -, rfl⟩
    exact ⟨hw, hc⟩

/-- An integer translate of the constant changes the logarithmic parameter by `-2πin`. -/
theorem logarithmic_integer (c : ℂ) (n : ℤ) :
    logarithmicLift (c+n) = logarithmicLift c-2*Real.pi*Complex.I*n := by
  rw [logarithmicLift, logarithmicLift]; ring

/-- No continuous choice of an admissible constant over the scalar region. -/
theorem scalar_no_section : ¬ ∃ s : scalarRegion → ℂ, Continuous s ∧
    ∀ w, -minimum < (s w).im ∧ psi (s w) = w.val := by
  rintro ⟨s, hs, hsw⟩
  apply ComplexGeometry.exterior_no_section scalarFactor (-minimum) scalarFactor_pos
  let t : ComplexGeometry.exteriorRegion scalarFactor (-minimum) → scalarRegion :=
    fun w => ⟨w.val, (scalarRegion_iff w.val).mpr w.property⟩
  have ht : Continuous t := continuous_subtype_val.subtype_mk _
  refine ⟨fun w => ⟨s (t w), (hsw (t w)).1⟩, (hs.comp ht).subtype_mk _, fun w => ?_⟩
  apply Subtype.ext
  change ComplexGeometry.exteriorExponential scalarFactor (s (t w)) = w.val
  rw [psi_eq_exterior]
  exact (hsw (t w)).2

/-- The theta scalar on the admissible half-plane is a universal covering of the scalar region. -/
theorem scalar_universal_cover :
    IsCoveringMap (ComplexGeometry.exteriorCover scalarFactor (-minimum) scalarFactor_pos) ∧
    Function.Surjective (ComplexGeometry.exteriorCover scalarFactor (-minimum) scalarFactor_pos) ∧
    SimplyConnectedSpace (ComplexGeometry.upperRegion (-minimum)) ∧
    (∀ c, ComplexGeometry.exteriorExponential scalarFactor c = psi c) := by
  obtain ⟨h1, h2, h3⟩ := ComplexGeometry.exteriorCover_universal scalarFactor (-minimum)
    scalarFactor_pos
  exact ⟨h1, h2, h3, psi_eq_exterior⟩

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The `2 × 2` block `Z_c(z)` of the normalized period matrix `[Z_c(z), I_2]`. -/
private def graphBlock (c : ℂ) (z : UpperHalfPlane) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![6*firstAffine z, period z; shifted c z, firstAffine z]

/-- The splitting `(Fin 2 → ℂ) × (Fin 2 → ℂ) → (Fin 4 → ℂ)` into first and last two
coordinates. -/
private def splitting : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun p := ![p.1 0, p.1 1, p.2 0, p.2 1]
  map_add' p q := by funext i; fin_cases i <;> simp
  map_smul' a p := by funext i; fin_cases i <;> simp

/-- In the fixed splitting the normalized period matrix is `[Z_c(z), I_2]`. -/
private theorem periodMatrix_splitting (c : ℂ) (z : UpperHalfPlane) :
    (periodMatrix c z).toLin' ∘ₗ splitting = (graphBlock c z).toLin'.coprod LinearMap.id := by
  refine LinearMap.ext fun p => funext fun i => ?_
  fin_cases i <;>
    simp [splitting, periodMatrix, graphBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two]

private theorem graphBlock_kernel (c : ℂ) (z : UpperHalfPlane) :
    ((graphBlock c z).toLin'.coprod LinearMap.id).ker = (periodPlane c z).comap splitting := by
  rw [← periodMatrix_splitting, LinearMap.ker_comp]; rfl

/-- The fixed-frame normalized period plane determines the constant. -/
theorem periodPlane_injective (z : UpperHalfPlane) (c d : ℂ) : periodPlane c z = periodPlane d z ↔ c = d := by
  constructor
  · intro h
    have hZ : graphBlock c z = graphBlock d z := LinearMap.normalized_matrix_kernel_injective
      (show ((graphBlock c z).toLin'.coprod LinearMap.id).ker =
        ((graphBlock d z).toLin'.coprod LinearMap.id).ker by
          rw [graphBlock_kernel, graphBlock_kernel, h])
    have h10 := congrFun (congrFun hZ 1) 0
    simp [graphBlock, shifted] at h10
    exact h10
  · rintro rfl; rfl

/-- The cusp value of the normalized germ `v_c + t` is the constant `c`. -/
theorem cusp_constant_recovery (D : AffineCuspData) (c : ℂ) : D.b 0+c = c := by
  rw [D.b_zero, zero_add]

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The converted period coordinates `(T, U, B) = (1/t, 1 + (u-1)/t, -v_c - 6 + 6(1-u)²/t)`. -/
def converted (c : ℂ) (z : UpperHalfPlane) : ℂ × ℂ × ℂ :=
  (1/period z, 1+(firstAffine z-1)/period z, -shifted c z-6+6*(1-firstAffine z)^2/period z)

/-- The converted period lies in the upper half-plane and the converted discriminant is the
negative of the native one. -/
theorem converted_sign (c : ℂ) (z : UpperHalfPlane) :
    0 < (converted c z).1.im ∧
    (converted c z).2.2.im-6*(converted c z).2.1.im^2/(converted c z).1.im = -discriminant c z := by
  have ht : (period z).im < 0 := scalar_input.2.1 z
  have ht0 : (period z).im ≠ 0 := ht.ne
  have hn : 0 < Complex.normSq (period z) := Complex.normSq_pos.mpr (period_ne_zero z)
  have hT : (1/period z).im = -((period z).im / Complex.normSq (period z)) := by
    rw [one_div, Complex.inv_im, neg_div]
  have hid := ComplexGeometry.imaginary_square_div (period z) (1-firstAffine z) ht0
  have hU : (1+(firstAffine z-1)/period z).im = -((1-firstAffine z)/period z).im := by
    rw [Complex.add_im, Complex.one_im, zero_add, show firstAffine z - 1 = -(1-firstAffine z) by ring,
      neg_div, Complex.neg_im]
  have hB : (-shifted c z-6+6*(1-firstAffine z)^2/period z).im =
      -(shifted c z).im + 6*((1-firstAffine z)^2/period z).im := by
    have h6 : ∀ w : ℂ, (6*w).im = 6*w.im := fun w => by simp [Complex.mul_im]
    have h6' : (6 : ℂ).im = 0 := by norm_num
    rw [Complex.add_im, Complex.sub_im, Complex.neg_im, mul_div_assoc, h6, h6']
    ring
  have h1u : (1-firstAffine z).im = -(firstAffine z).im := by simp
  refine ⟨?_, ?_⟩
  · show 0 < (1/period z).im
    rw [hT, neg_pos]
    exact div_neg_of_neg_of_pos ht hn
  · change (-shifted c z-6+6*(1-firstAffine z)^2/period z).im -
      6*(1+(firstAffine z-1)/period z).im^2/(1/period z).im = -discriminant c z
    rw [hB, hU, hT, discriminant]
    rw [h1u, neg_sq] at hid
    have hq : (period z).im / Complex.normSq (period z) ≠ 0 := div_ne_zero ht0 hn.ne'
    rw [neg_sq, div_neg]
    linear_combination 6 * hid

/-- The converted argument avoids the converted lattice, and the converted Weierstrass value is
`t² ℘(u; t) = 0`. -/
theorem converted_weierstrass (c : ℂ) (z : UpperHalfPlane) :
    (converted c z).2.1 ∉ JacobiTheta.unitLattice (converted c z).1 ∧
      Elliptic.unitWeierstrass (converted c z).2.1 (converted c z).1 =
        period z^2*weightTwo z ∧ Elliptic.unitWeierstrass (converted c z).2.1 (converted c z).1 = 0 := by
  have ht0 : period z ≠ 0 := period_ne_zero z
  have him : (period z).im ≠ 0 := (scalar_input.2.1 z).ne
  have hx := (native_lattice_avoidance z).1
  have hscale : Elliptic.unitWeierstrass (converted c z).2.1 (converted c z).1 =
      period z^2*weightTwo z := by
    have e := weierstrass_reindex (1, period z) (1, 1/period z) (period z)⁻¹
      (period z + firstAffine z - 1) (Equiv.prodComm ℤ ℤ) fun n => by
        simp only [Elliptic.latticePoint, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        field_simp
        ring
    have hinv : ((period z)⁻¹)^(-2 : ℤ) = period z^2 := by
      rw [zpow_neg, inv_zpow, inv_inv, zpow_ofNat]
    have h2 := unitWeierstrass_periodic (firstAffine z) (period z) him hx (-1) 1
    unfold Elliptic.unitWeierstrass at h2
    push_cast at h2
    unfold weightTwo Elliptic.unitWeierstrass
    change Elliptic.weierstrass (1, 1/period z) (1+(firstAffine z-1)/period z) = _
    rw [show 1+(firstAffine z-1)/period z = (period z)⁻¹ * (period z + firstAffine z - 1) by
      field_simp; ring, e, hinv, ← h2]
    congr 2; ring
  refine ⟨?_, hscale, ?_⟩
  · rintro ⟨m, n, hmn⟩
    apply hx
    refine ⟨n+1, m-1, ?_⟩
    change 1+(firstAffine z-1)/period z = m + n*(1/period z) at hmn
    have : firstAffine z = (n : ℂ) + 1 + ((m : ℂ) - 1)*period z := by
      field_simp at hmn
      linear_combination hmn
    rw [this]; push_cast; ring
  · have : weightTwo z = 0 := (native_weierstrass_zero z).2
    rw [hscale, this, mul_zero]

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The converted theta identity with the same scalar: the converted theta numerator is nonzero,
the converted reciprocal quotient is `e^{12πi(1-u)²/t}` times the native one, and
`e^{2πiB} = Ψ(c) odd'(0;T)^4/odd(U;T)^12`. -/
theorem converted_theta (c : ℂ) (z : UpperHalfPlane) :
    JacobiTheta.odd (converted c z).2.1 (converted c z).1 ≠ 0 ∧
    JacobiTheta.reciprocal (converted c z).2.1 (converted c z).1 =
      Complex.exp (12*Real.pi*Complex.I*(1-firstAffine z)^2/period z)*
        JacobiTheta.reciprocal (firstAffine z) (-period z) ∧
    Complex.exp (2*Real.pi*Complex.I*(converted c z).2.2) =
      psi c*JacobiTheta.reciprocal (converted c z).2.1 (converted c z).1 := by
  have ht0 : period z ≠ 0 := period_ne_zero z
  have hT0 : 0 < (-period z).im := neg_period_im_pos z
  have hTpos : 0 < (converted c z).1.im := (converted_sign c z).1
  obtain ⟨-, hodd, -⟩ := native_lattice_avoidance z
  have hnz : JacobiTheta.odd (converted c z).2.1 (converted c z).1 ≠ 0 := fun h =>
    (converted_weierstrass c z).1 ((JacobiTheta.odd_zero_iff _ _ hTpos).mp h)
  -- the converted coordinates in terms of `x = 1 - u` and `T₀ = -t`
  have hT : (converted c z).1 = -1/(-period z) := by
    change 1/period z = -1/(-period z); rw [neg_div_neg_eq]
  have hU : (converted c z).2.1 = (1-firstAffine z)/(-period z) + 1 := by
    change 1+(firstAffine z-1)/period z = _
    rw [div_neg, ← neg_div, neg_sub]; ring
  -- the native reciprocal quotient at `1 - u`
  have hx : JacobiTheta.odd (1-firstAffine z) (-period z) ≠ 0 := by
    have h1 := JacobiTheta.odd_neg (firstAffine z - 1) (-period z) hT0
    have h2 := JacobiTheta.odd_add_one (firstAffine z - 1) (-period z) hT0
    rw [neg_sub] at h1
    rw [sub_add_cancel] at h2
    rw [h1, neg_ne_zero]
    intro h; apply hodd; rw [h2, h, neg_zero]
  have hrec_x : JacobiTheta.reciprocal (1-firstAffine z) (-period z) =
      JacobiTheta.reciprocal (firstAffine z) (-period z) := by
    have hx' : JacobiTheta.odd (firstAffine z - 1) (-period z) ≠ 0 := by
      have h1 := JacobiTheta.odd_neg (firstAffine z - 1) (-period z) hT0
      rw [neg_sub] at h1
      rw [h1] at hx; exact neg_ne_zero.mp hx
    have l1 := (JacobiTheta.reciprocal_laws (firstAffine z - 1) (-period z) hT0 hx').2.1
    have l2 := (JacobiTheta.reciprocal_laws (firstAffine z - 1) (-period z) hT0 hx').2.2.1
    rw [neg_sub] at l1
    rw [sub_add_cancel] at l2
    rw [l1, l2]
  -- the inversion and the translation in the converted parameter
  have hinv := (JacobiTheta.reciprocal_laws (1-firstAffine z) (-period z) hT0 hx).2.2.2
  have hoddinv : JacobiTheta.odd ((1-firstAffine z)/(-period z)) (-1/(-period z)) ≠ 0 := by
    have hpos' : 0 < (-1/(-period z)).im := by rw [← hT]; exact hTpos
    have h := JacobiTheta.odd_add_one ((1-firstAffine z)/(-period z)) (-1/(-period z)) hpos'
    intro h0; apply hnz; rw [hU, hT, h, h0, neg_zero]
  have htrans := (JacobiTheta.reciprocal_laws ((1-firstAffine z)/(-period z)) (-1/(-period z))
    (by rw [← hT]; exact hTpos) hoddinv).2.2.1
  have hrec : JacobiTheta.reciprocal (converted c z).2.1 (converted c z).1 =
      Complex.exp (12*Real.pi*Complex.I*(1-firstAffine z)^2/period z)*
        JacobiTheta.reciprocal (firstAffine z) (-period z) := by
    rw [hU, hT, htrans, hinv, hrec_x]
    congr 2
    rw [div_neg]; ring
  refine ⟨hnz, hrec, ?_⟩
  -- the exponential of the converted third coordinate
  have hB : Complex.exp (2*Real.pi*Complex.I*(converted c z).2.2) =
      Complex.exp (-2*Real.pi*Complex.I*shifted c z) *
        Complex.exp (12*Real.pi*Complex.I*(1-firstAffine z)^2/period z) := by
    change Complex.exp (2*Real.pi*Complex.I*(-shifted c z-6+6*(1-firstAffine z)^2/period z)) = _
    rw [← Complex.exp_add]
    have : 2*Real.pi*Complex.I*(-shifted c z-6+6*(1-firstAffine z)^2/period z) =
        (-2*Real.pi*Complex.I*shifted c z + 12*Real.pi*Complex.I*(1-firstAffine z)^2/period z) +
          ((-6 : ℤ) : ℂ) * (2*Real.pi*Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add _ (((-6 : ℤ) : ℂ) * (2*Real.pi*Complex.I)),
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hB, native_theta_identity, hrec, JacobiTheta.reciprocal]
  ring

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The converted coordinates are the change of marking of the period dictionary. -/
theorem converted_eq_dictionary (c : ℂ) (z : UpperHalfPlane) :
    converted c z = Center.Native.PeriodConvention.conversion (period z, firstAffine z, shifted c z) := rfl

/-- The period convention dictionary for an admissible constant. -/
theorem marking_dictionary (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    Center.Native.PeriodConvention.Dictionary c hc :=
  Center.Native.PeriodConvention.nativePeriodConventionDictionary c hc

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- In the converted marking of the period dictionary, for an admissible constant:
`℘(U; T) = 0`, `e^{2πiB} = Ψ(c) odd'(0;T)^4/odd(U;T)^12` and the converted discriminant is
negative. -/
theorem converted_marked_identities (c : ℂ) (hc : -minimum < c.im) (z : UpperHalfPlane) :
    let p := Center.Native.PeriodConvention.conversion (period z, firstAffine z, shifted c z)
    Elliptic.unitWeierstrass p.2.1 p.1 = 0 ∧
    Complex.exp (2*Real.pi*Complex.I*p.2.2) = psi c*JacobiTheta.reciprocal p.2.1 p.1 ∧
    p.2.2.im-6*p.2.1.im^2/p.1.im < 0 := by
  intro p
  have hp : p = converted c z := (converted_eq_dictionary c z).symm
  rw [hp, (converted_sign c z).2]
  exact ⟨(converted_weierstrass c z).2.2, (converted_theta c z).2.2,
    neg_neg_iff_pos.mpr ((admissible_iff c).mpr hc z)⟩

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The complete scalar dictionary of the selected marked native period datum: lattice
avoidance, the Weierstrass zero and the theta scalar `C_* e^{-2πic}`; the admissible
half-plane; the scalar region with its fibres, logarithmic parameter and universal covering;
the recovery of the constant from the fixed normalized plane; the period convention dictionary;
and the converted identities. -/
theorem selected_marked_period_receipt :
    (∀ c z, firstAffine z ∉ JacobiTheta.unitLattice (period z) ∧
      JacobiTheta.odd (firstAffine z) (-period z) ≠ 0 ∧ JacobiTheta.oddDerivative (-period z) ≠ 0 ∧
      Elliptic.unitWeierstrass (firstAffine z) (period z) = 0 ∧
      phi c z = scalarFactor*Complex.exp (-2*Real.pi*Complex.I*c)) ∧
    (∀ c, (∀ z, 0 < discriminant c z) ↔ -minimum < c.im) ∧
    psi '' {c | -minimum < c.im} = scalarRegion ∧
    (∀ c d, psi c = psi d ↔ ∃ n : ℤ, d = c+n) ∧
    (∀ w ℓ, (Complex.exp ℓ = w/scalarFactor ∧ -2*Real.pi*minimum < ℓ.re) ↔
      ∃ c, -minimum < c.im ∧ psi c = w ∧ logarithmicLift c = ℓ ∧ c = Complex.I*ℓ/(2*Real.pi)) ∧
    (∀ z c d, periodPlane c z = periodPlane d z ↔ c = d) ∧
    (∀ c, psi c ≠ 0) ∧
    IsCoveringMap (ComplexGeometry.exteriorCover scalarFactor (-minimum) scalarFactor_pos) ∧
    Function.Surjective (ComplexGeometry.exteriorCover scalarFactor (-minimum) scalarFactor_pos) ∧
    SimplyConnectedSpace (ComplexGeometry.upperRegion (-minimum)) ∧
    (¬ ∃ s : scalarRegion → ℂ, Continuous s ∧ ∀ w, -minimum < (s w).im ∧ psi (s w) = w.val) ∧
    (∀ c n, logarithmicLift (c+(n : ℤ)) = logarithmicLift c-2*Real.pi*Complex.I*n) ∧
    (∀ c (hc : Center.Native.Complex.AdmissibleConstant c), Center.Native.PeriodConvention.Dictionary c hc) ∧
    (∀ c, -minimum < c.im → ∀ z,
      Elliptic.unitWeierstrass (converted c z).2.1 (converted c z).1 = 0 ∧
      Complex.exp (2*Real.pi*Complex.I*(converted c z).2.2) =
        psi c*JacobiTheta.reciprocal (converted c z).2.1 (converted c z).1 ∧
      (converted c z).2.2.im-6*(converted c z).2.1.im^2/(converted c z).1.im < 0) := by
  obtain ⟨hcov, hsurj, hsc, -⟩ := scalar_universal_cover
  refine ⟨fun c z => ⟨(native_lattice_avoidance z).1, (native_lattice_avoidance z).2.1,
      (native_lattice_avoidance z).2.2, (native_weierstrass_zero z).2, ?_⟩,
    admissible_iff, scalar_image, scalar_fibres, logarithmic_dictionary,
    fun z c d => periodPlane_injective z c d, fun c => ?_, hcov, hsurj, hsc, scalar_no_section,
    logarithmic_integer, marking_dictionary, fun c hc z => ?_⟩
  · rw [phi_constant c z Center.Native.Complex.nativeSecondPoint]
    exact psi_formula c
  · exact phi_ne_zero c Center.Native.Complex.nativeSecondPoint
  · have h := converted_marked_identities c hc z
    simp only [← converted_eq_dictionary] at h
    exact h

end Center.Native.ThetaRecognition

end

noncomputable section
open Set Filter Topology
open scoped BigOperators Matrix
set_option autoImplicit false
namespace Center.Native.ThetaRecognition

/-- The period-function clause of the analytic interface for an admissible constant:
`℘(u; t) = 0`, `e^{-2πiv_c} = Ψ(c) odd'(0;-t)^4/odd(u;-t)^12` and `d_c > 0`. -/
theorem period_function_interface (c : ℂ) (hc : -minimum < c.im) (z : UpperHalfPlane) :
    Elliptic.unitWeierstrass (firstAffine z) (period z) = 0 ∧
    Complex.exp (-2*Real.pi*Complex.I*shifted c z) =
      psi c*JacobiTheta.oddDerivative (-period z)^4/JacobiTheta.odd (firstAffine z) (-period z)^12 ∧
    0 < discriminant c z :=
  ⟨(native_weierstrass_zero z).2, native_theta_identity c z, (admissible_iff c).mpr hc z⟩

end Center.Native.ThetaRecognition

end
