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
period structure needs the holomorphy of the constant sections. Read through the real
differentials of the identity between the standard structure and the shear structure, its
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
      let A : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
        @mfderiv ℝ _ (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ)
          (ℂ × ℂ) _ (inferInstance : ChartedSpace (ℂ × ℂ) (ℂ × ℂ))
          (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) _ shearAtlas.charts id p
      let B : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
        @mfderiv ℝ _ (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ)
          (ℂ × ℂ) _ shearAtlas.charts (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ)
          (ℂ × ℂ) _ (inferInstance : ChartedSpace (ℂ × ℂ) (ℂ × ℂ)) id p
      B (Complex.I • A v) =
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
  · intro A B
    let Sℝ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ +
        Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
    let Tℝ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ -
        Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
    -- the chart of the shear structure is the conjugate shear
    have hchart : ∀ x y : ℂ × ℂ,
        @chartAt (ℂ × ℂ) _ (ℂ × ℂ) _ shearAtlas.charts x y = conjugateShear y :=
      fun x y => ComplexManifold.lift_homeomorph_apply _ _ y
    have hA : A = Sℝ := by
      have hd : @MDifferentiableAt ℝ _ (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ)
            (ℂ × ℂ) _ (inferInstance : ChartedSpace (ℂ × ℂ) (ℂ × ℂ))
            (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) _ shearAtlas.charts id p := by
        simp only [mdifferentiableAt_iff]
        refine ⟨continuous_id.continuousAt, ?_⟩
        refine Sℝ.differentiableAt.differentiableWithinAt.congr (fun z _ => ?_) ?_
        · simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
            modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq]
          exact hchart _ _
        · simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
            modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq]
          exact hchart _ _
      show @mfderiv ℝ _ (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ)
            (ℂ × ℂ) _ (inferInstance : ChartedSpace (ℂ × ℂ) (ℂ × ℂ))
            (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) _ shearAtlas.charts id p = Sℝ
      unfold mfderiv
      simp only [hd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      refine (Sℝ.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).fderiv
      simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
            modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq]
      exact hchart _ _
    have hB : B = Tℝ := by
      have hd : @MDifferentiableAt ℝ _ (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ)
            (ℂ × ℂ) _ shearAtlas.charts (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ)
            (ℂ × ℂ) _ (inferInstance : ChartedSpace (ℂ × ℂ) (ℂ × ℂ)) id p := by
        simp only [mdifferentiableAt_iff]
        refine ⟨continuous_id.continuousAt, ?_⟩
        exact Tℝ.differentiableAt.differentiableWithinAt
      show @mfderiv ℝ _ (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ)
            (ℂ × ℂ) _ shearAtlas.charts (ℂ × ℂ) _ _ (ℂ × ℂ) _ 𝓘(ℝ, ℂ × ℂ)
            (ℂ × ℂ) _ (inferInstance : ChartedSpace (ℂ × ℂ) (ℂ × ℂ)) id p = Tℝ
      unfold mfderiv
      simp only [hd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      exact Tℝ.fderiv
    rw [hA, hB]
    refine Prod.ext ?_ ?_
    · simp [Sℝ, Tℝ]
    · simp only [Sℝ, Tℝ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        Prod.smul_mk, smul_eq_mul, map_mul, Complex.conj_I]
      ring

end

end ComplexGeometry

end
