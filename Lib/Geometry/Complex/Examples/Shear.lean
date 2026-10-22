/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodFamily
import Lib.Geometry.Manifold.ChartedSpace.Transport

/-!
# The conjugate shear

The complex structure on `ℂ × ℂ` pulled back by the real-linear homeomorphism
`F : (z, w) ↦ (z, w + z̄)` (`shearAtlas`, whose chart is `F`) has holomorphic projection to the
first factor, holomorphic fibre inclusions and holomorphic fibre translations, but its constant
section `z ↦ (z, 0)` is not holomorphic (`shearAtlas_counterexample`): the uniqueness of the
period structure needs the holomorphy of the constant sections. In standard coordinates its
complex structure is `DF⁻¹ ∘ i ∘ DF : (v₁, v₂) ↦ (i v₁, i v₂ + 2 i v̄₁)`.
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section
variable {E₁ : Type uE} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
variable {E₂ : Type uV} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {E₃ : Type uW} [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
variable {Z : Type w} [TopologicalSpace Z]

/-- Composition of holomorphic maps, for explicitly named structures. -/
theorem hol_comp_explicit (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y)
    (cZ : ChartedSpace E₃ Z) {g : Y → Z} {f : X → Y} (hg : Hol cY cZ g) (hf : Hol cX cY f) :
    Hol cX cZ (g ∘ f) := by
  let _x := cX
  let _y := cY
  let _z := cZ
  exact ContMDiff.comp hg hf

/-- The chart of a structure lifted along a homeomorphism, evaluated at a point. -/
theorem lift_openEmbedding_homeomorph_apply {X' : Type u} {Y' : Type v} {Z' : Type w}
    [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z'] [Nonempty Z']
    (e : OpenPartialHomeomorph X' Z') (h : X' ≃ₜ Y') (y : Y') :
    e.lift_openEmbedding h.isOpenEmbedding y = e (h.symm y) := by
  conv_lhs => rw [← h.apply_symm_apply y]
  exact OpenPartialHomeomorph.lift_openEmbedding_apply e h.isOpenEmbedding

/-- A homeomorphism onto a space with the transported complex structure is holomorphic in both
directions. -/
theorem transport_hol {M : Type u} [TopologicalSpace M] [ChartedSpace E₁ M]
    {N : Type v} [TopologicalSpace N] (h : M ≃ₜ N) :
    letI := ManifoldAtlasTransport.chartedSpace (H := E₁) h
    ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₁) 1 h ∧ ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₁) 1 h.symm := by
  let _i := ManifoldAtlasTransport.chartedSpace (H := E₁) h
  constructor
  · intro x
    refine contMDiffAt_hol_of_chartRep h.continuous.continuousAt
      (contDiffAt_id.congr_of_eventuallyEq ?_)
    filter_upwards [(chartAt E₁ x).open_target.mem_nhds (mem_chart_target E₁ x)] with z hz
    show (chartAt E₁ (h.symm (h x))).lift_openEmbedding h.isOpenEmbedding
      (h ((chartAt E₁ x).symm z)) = z
    rw [lift_openEmbedding_homeomorph_apply, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply, (chartAt E₁ x).right_inv hz]
  · intro y
    refine contMDiffAt_hol_of_chartRep h.symm.continuous.continuousAt
      (contDiffAt_id.congr_of_eventuallyEq ?_)
    have hpt : chartAt E₁ y y = chartAt E₁ (h.symm y) (h.symm y) :=
      lift_openEmbedding_homeomorph_apply (chartAt E₁ (h.symm y)) h y
    rw [hpt]
    filter_upwards [(chartAt E₁ (h.symm y)).open_target.mem_nhds
      (mem_chart_target E₁ (h.symm y))] with z hz
    show chartAt E₁ (h.symm y) (h.symm (h ((chartAt E₁ (h.symm y)).symm z))) = z
    rw [Homeomorph.symm_apply_apply, (chartAt E₁ (h.symm y)).right_inv hz]

end

section

/-- The real-linear homeomorphism `(z, w) ↦ (z, w + z̄)` of `ℂ × ℂ`. -/
def conjugateShear : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun p := (p.1, p.2 + conj p.1)
  invFun p := (p.1, p.2 - conj p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (Complex.continuous_conj.comp
    continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (Complex.continuous_conj.comp
    continuous_fst))

theorem conjugateShear_apply (z w : ℂ) : conjugateShear (z,w) = (z,w+conj z) := rfl

/-- The complex structure on `ℂ × ℂ` pulled back by the conjugate shear: its chart is the
conjugate shear itself (the structure transported along its inverse). -/
def shearAtlas : Atlas (ℂ × ℂ) (ℂ × ℂ) where
  charts := @ManifoldAtlasTransport.chartedSpace (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) _ _ _ _
    (chartedSpaceSelf (ℂ × ℂ)) conjugateShear.symm
  manifold := @ManifoldAtlasTransport.isManifold (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) _ _ _ _
    (chartedSpaceSelf (ℂ × ℂ)) ℂ (ℂ × ℂ) _ _ _ 𝓘(ℂ, ℂ × ℂ) 1 conjugateShear.symm inferInstance

/-- Complex conjugation is not complex-differentiable. -/
theorem not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (fun z : ℂ => conj z) z := by
  intro h
  have h₁ := h.fderiv_restrictScalars ℝ
  have h₂ : fderiv ℝ (fun z : ℂ => conj z) z = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.hasFDerivAt.fderiv
  have h₃ := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) (h₂.symm.trans h₁)
  have h₄ := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (h₂.symm.trans h₁)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_I,
    ContinuousLinearMap.coe_restrictScalars', map_one] at h₃ h₄
  have h₅ : (fderiv ℂ (fun z : ℂ => conj z) z) Complex.I =
      Complex.I * (fderiv ℂ (fun z : ℂ => conj z) z) 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [← h₃, ← h₄, mul_one] at h₅
  have h₆ : (2 : ℂ) * Complex.I = 0 := by linear_combination -h₅
  simp [Complex.I_ne_zero] at h₆

/-- The conjugate shear structure has holomorphic projection, fibre inclusions and fibre
translations, but a non-holomorphic constant section. -/
theorem shearAtlas_counterexample :
    Hol shearAtlas.charts (inferInstance : ChartedSpace ℂ ℂ) Prod.fst ∧
    (∀ z : ℂ, Hol (inferInstance : ChartedSpace ℂ ℂ) shearAtlas.charts (fun w => (z,w))) ∧
    (∀ t : ℂ, Hol shearAtlas.charts shearAtlas.charts (fun p : ℂ × ℂ => (p.1,p.2+t))) ∧
    ¬ Hol (inferInstance : ChartedSpace ℂ ℂ) shearAtlas.charts (fun z => (z,0)) ∧
    (∀ p v : ℂ × ℂ,
      fderiv ℝ conjugateShear.symm (conjugateShear p)
        (Complex.I • fderiv ℝ conjugateShear p v) =
      (Complex.I*v.1,Complex.I*v.2+2*Complex.I*conj v.1)) := by
  have hT := @transport_hol (ℂ × ℂ) _ _ (ℂ × ℂ) _ (chartedSpaceSelf (ℂ × ℂ)) (ℂ × ℂ) _
    conjugateShear.symm
  have hDf : Hol shearAtlas.charts (chartedSpaceSelf (ℂ × ℂ)) conjugateShear := hT.2
  have hDs : Hol (chartedSpaceSelf (ℂ × ℂ)) shearAtlas.charts conjugateShear.symm := hT.1
  have std : ∀ {f : ℂ × ℂ → ℂ × ℂ}, ContDiff ℂ 1 f →
      Hol (chartedSpaceSelf (ℂ × ℂ)) (chartedSpaceSelf (ℂ × ℂ)) f :=
    fun hf => hf.contMDiff
  refine ⟨?_, fun z => ?_, fun t => ?_, fun h => ?_, fun p v => ?_⟩
  · have h₁ : Hol (chartedSpaceSelf (ℂ × ℂ)) (inferInstance : ChartedSpace ℂ ℂ) Prod.fst :=
      (contDiff_fst : ContDiff ℂ 1 (Prod.fst : ℂ × ℂ → ℂ)).contMDiff
    have h₂ := hol_comp_explicit _ _ _ h₁ hDf
    have hfun : (Prod.fst : ℂ × ℂ → ℂ) = Prod.fst ∘ conjugateShear := by
      funext p
      rfl
    rw [hfun]
    exact h₂
  · have h₁ : Hol (inferInstance : ChartedSpace ℂ ℂ) (chartedSpaceSelf (ℂ × ℂ))
        (fun w : ℂ => (z, w + conj z)) :=
      (contDiff_const.prodMk (contDiff_id.add contDiff_const)).contMDiff
    have h₂ := hol_comp_explicit _ _ _ hDs h₁
    have hfun : (fun w : ℂ => (z, w)) = conjugateShear.symm ∘ (fun w : ℂ => (z, w + conj z)) := by
      funext w
      show (z, w) = (z, w + conj z - conj z)
      rw [add_sub_cancel_right]
    rw [hfun]
    exact h₂
  · have h₁ := hol_comp_explicit _ _ _ hDs (hol_comp_explicit _ _ _
      (std (contDiff_fst.prodMk (contDiff_snd.add contDiff_const) :
        ContDiff ℂ 1 (fun p : ℂ × ℂ => (p.1, p.2 + t)))) hDf)
    have hfun : (fun p : ℂ × ℂ => (p.1, p.2 + t)) =
        conjugateShear.symm ∘ (fun p : ℂ × ℂ => (p.1, p.2 + t)) ∘ conjugateShear := by
      funext p
      show (p.1, p.2 + t) = (p.1, p.2 + conj p.1 + t - conj p.1)
      congr 1
      ring
    rw [hfun]
    exact h₁
  · have h₁ := hol_comp_explicit _ _ _ hDf h
    let _c := chartedSpaceSelf (ℂ × ℂ)
    have h₂ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 1 (conjugateShear ∘ fun z : ℂ => (z, (0 : ℂ))) := h₁
    have h₃ : ContDiff ℂ 1 (conjugateShear ∘ fun z : ℂ => (z, (0 : ℂ))) := contMDiff_iff_contDiff.1 h₂
    have h₄ : (conjugateShear ∘ fun z : ℂ => (z, (0 : ℂ))) = fun z => (z, conj z) := by
      funext z
      show (z, 0 + conj z) = (z, conj z)
      rw [zero_add]
    rw [h₄] at h₃
    have h₅ : DifferentiableAt ℂ (fun z : ℂ => conj z) 0 :=
      (contDiff_snd.comp h₃).differentiable one_ne_zero 0
    exact not_differentiableAt_conj 0 h₅
  · let Sℝ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ +
        Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
    let Tℝ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ -
        Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
    have hS : (conjugateShear : ℂ × ℂ → ℂ × ℂ) = Sℝ := rfl
    have hT : (conjugateShear.symm : ℂ × ℂ → ℂ × ℂ) = Tℝ := rfl
    rw [hS, hT, Sℝ.fderiv, Tℝ.fderiv]
    refine Prod.ext ?_ ?_
    · simp [Sℝ, Tℝ]
    · simp only [Sℝ, Tℝ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, map_mul, Complex.conj_I]
      ring

end

end ComplexGeometry

end
