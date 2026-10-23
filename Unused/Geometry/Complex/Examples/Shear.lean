/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Examples.Shear
import Unused.Geometry.Complex.PeriodFamily

/-!
# Unused declarations of `Lib.Geometry.Complex.Examples.Shear`

Moved here verbatim from `Lib/Geometry/Complex/Examples/Shear.lean`: the chart lifted along a
homeomorphism and holomorphy of a homeomorphism onto the transported structure
(`ComplexGeometry.lift_openEmbedding_homeomorph_apply` and `ComplexGeometry.transport_hol`;
their replacements are `ComplexManifold.lift_homeomorph_apply` and
`ComplexManifold.transport_biholomorph` in `Lib.Geometry.Complex.Atlas`). Clause (5)
of `shearAtlas_counterexample` is now stated with the real differentials of the identity between
the standard and the shear structures; the old statement and proof are kept below as text.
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

end ComplexGeometry

end

/-
The old statement and proof of `ComplexGeometry.shearAtlas_counterexample`, whose clause (5) was stated with the real derivatives of the conjugate shear and its inverse:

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
  obtain ⟨⟨eT, hto, hinv⟩, heT⟩ :=
    ComplexManifold.transport_biholomorph (E := ℂ × ℂ) (M := ℂ × ℂ) conjugateShear.symm
  have hfun : (eT : ℂ × ℂ → ℂ × ℂ) = conjugateShear.symm :=
    congrArg (fun e : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) => (e : ℂ × ℂ → ℂ × ℂ)) heT
  have hfun' : (eT.symm : ℂ × ℂ → ℂ × ℂ) = conjugateShear :=
    congrArg (fun e : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) => (e.symm : ℂ × ℂ → ℂ × ℂ)) heT
  have hDs : Hol (chartedSpaceSelf (ℂ × ℂ)) shearAtlas.charts conjugateShear.symm := by
    have h : Hol (chartedSpaceSelf (ℂ × ℂ)) shearAtlas.charts eT := hto
    rwa [hfun] at h
  have hDf : Hol shearAtlas.charts (chartedSpaceSelf (ℂ × ℂ)) conjugateShear := by
    have h : Hol shearAtlas.charts (chartedSpaceSelf (ℂ × ℂ)) eT.symm := hinv
    rwa [hfun'] at h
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
-/

#print axioms ComplexGeometry.lift_openEmbedding_homeomorph_apply
#print axioms ComplexGeometry.transport_hol
