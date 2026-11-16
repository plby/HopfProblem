/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.Complex.PeriodOpenCenter
import Lib.Geometry.Manifold.Instances.RiemannSphere

/-!
# The compact base near its cusp

The one-point compactification of `ℍ / Γ` carries the complex structure transported from the
normalized triangle coordinate.  It is biholomorphic to the Riemann sphere, contains the open
Riemann surface `ℍ / Γ` holomorphically, and near the cusp point it has a chart whose value on
high orbits is the cusp exponential.
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff

namespace Center.Native.Complex.CuspFilling
open ComplexGeometry

/-- The complex atlas of the compact base, transported from the normalized sphere coordinate. -/
def compactBaseAtlas : Atlas ℂ Center.Native.CompactBase := triangleCompactAtlas nativeTriangle

/-- The normalized sphere coordinate of the compact base. -/
def compactBaseSphere : Center.Native.CompactBase ≃ₜ RiemannSphere :=
  triangleSphereCoordinate nativeTriangle

private theorem sphere_holomorphic :
    Bihol compactBaseAtlas.charts (inferInstance : ChartedSpace ℂ RiemannSphere) compactBaseSphere :=
  (triangleSphereCoordinate_biholomorphic nativeTriangle).1

private theorem coarse_coordinate_holomorphic :
    Hol coarseBaseAtlas.charts complexCharts (trianglePlaneHomeomorph nativeTriangle) := by
  obtain ⟨F,hF,hFe⟩ := surface_invariant_descent baseAtlas gamma_holomorphic
    (triangleCoordinate nativeTriangle) (triangleCoordinate_holomorphic nativeTriangle)
    (fun g p => by
      have h : triangleOrbit Center.Native.Γ (g • p) = triangleOrbit Center.Native.Γ p :=
        Quotient.sound ⟨g,rfl⟩
      simp only [triangleCoordinate,h])
  have hFeq : F = trianglePlaneHomeomorph nativeTriangle := by
    funext x
    induction x using Quotient.inductionOn with
    | h p => rw [hFe]; rfl
  exact hFeq ▸ hF

private theorem sphere_inclusion :
    (fun x : Center.Native.BaseOrbifold => compactBaseSphere (OnePoint.some x)) =
      fun x => ((trianglePlaneHomeomorph nativeTriangle x : ℂ) : RiemannSphere) := rfl

private theorem cuspExponential_eq (z : UpperHalfPlane) :
    triangleCuspExponential nativeTriangle z = cuspExponential z := rfl

private theorem norm_cuspExponential (z : UpperHalfPlane) :
    ‖cuspExponential z‖ = Real.exp (-(2*Real.pi*(cuspParameter z).im)) := by
  rw [cuspExponential,Complex.norm_exp]
  congr 1
  simp

private theorem infinityChart_symm_coe {w : ℂ} (hw : w ≠ 0) :
    (RiemannSphere.standardCharts.parametrization true).symm (w : RiemannSphere) = w⁻¹ := by
  have h : RiemannSphere.standardCharts.affineMap true w⁻¹ = (w : RiemannSphere) := by
    change RiemannSphere.infinityParametrization w⁻¹ = (w : RiemannSphere)
    rw [RiemannSphere.infinityParametrization_of_ne (inv_ne_zero hw),inv_inv]
  rw [← h,TwoAffineCharts.parametrization_symm_apply]

private theorem infinityChart_symm_infty :
    (RiemannSphere.standardCharts.parametrization true).symm (OnePoint.infty : RiemannSphere) = 0 := by
  have h : RiemannSphere.standardCharts.affineMap true 0 = (OnePoint.infty : RiemannSphere) :=
    RiemannSphere.infinityParametrization_zero
  rw [← h,TwoAffineCharts.parametrization_symm_apply]

/-- The compact base is the Riemann sphere, contains `ℍ / Γ` holomorphically, and has a chart at
the cusp point whose value on high orbits is the cusp exponential. -/
theorem compactBase_compatibility :
    Bihol compactBaseAtlas.charts (inferInstance : ChartedSpace ℂ RiemannSphere) compactBaseSphere ∧
    Hol coarseBaseAtlas.charts compactBaseAtlas.charts
      (OnePoint.some : Center.Native.BaseOrbifold → Center.Native.CompactBase) ∧
    ∃ q : OpenPartialHomeomorph Center.Native.CompactBase ℂ,
      Center.Native.cuspPoint ∈ q.source ∧ q Center.Native.cuspPoint=0 ∧
      HolOn compactBaseAtlas.charts complexCharts q q.source ∧
      HolOn complexCharts compactBaseAtlas.charts q.symm q.target ∧
      ∃ Y : ℝ, ∀ z : UpperHalfPlane, Y < (cuspParameter z).im →
        (Center.Native.baseMk z : Center.Native.CompactBase) ∈ q.source ∧
        q (Center.Native.baseMk z)=cuspExponential z := by
  let _ := coarseBaseAtlas.charts
  let _ := compactBaseAtlas.charts
  have hS := sphere_holomorphic
  have hS1 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 compactBaseSphere := hS.1
  have hS2 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 compactBaseSphere.symm := hS.2
  refine ⟨hS,?_,?_⟩
  · have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1
        (fun x : Center.Native.BaseOrbifold =>
          ((trianglePlaneHomeomorph nativeTriangle x : ℂ) : RiemannSphere)) :=
      ((RiemannSphere.standardCharts.affineMap_holomorphic false).of_le le_top).comp
        coarse_coordinate_holomorphic
    rw [← sphere_inclusion] at hc
    have h := hS2.comp hc
    exact (by simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using h :
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun x : Center.Native.BaseOrbifold => (x : Center.Native.CompactBase)))
  · let p := RiemannSphere.standardCharts.parametrization true
    have hmax : p.symm ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω RiemannSphere :=
      IsManifold.subset_maximalAtlas (Set.mem_range_self true)
    let c : OpenPartialHomeomorph Center.Native.CompactBase ℂ :=
      compactBaseSphere.toOpenPartialHomeomorph.trans p.symm
    have hcsrc (x : Center.Native.CompactBase) (hx : compactBaseSphere x ∈ p.target) :
        x ∈ c.source := by
      simp only [c,OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source,
        Homeomorph.toOpenPartialHomeomorph_apply,OpenPartialHomeomorph.symm_source]
      exact ⟨mem_univ x,hx⟩
    have hc_hol : HolOn compactBaseAtlas.charts complexCharts c c.source := by
      have hp : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 p.symm p.symm.source :=
        (contMDiffOn_of_mem_maximalAtlas hmax).of_le le_top
      exact hp.comp hS1.contMDiffOn fun x hx => hx.2
    have hc_symm_hol : HolOn complexCharts compactBaseAtlas.charts c.symm c.target := by
      have hp : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 p p.source := by
        simpa only [OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.symm_target] using
          (contMDiffOn_symm_of_mem_maximalAtlas hmax).of_le le_top
      exact hS2.comp_contMDiffOn (hp.mono fun x hx => hx.1)
    obtain ⟨ε,Y,hε,-,u,hu,hu0,hpole⟩ := triangleCoordinate_primitive_pole nativeTriangle
    let f : ℂ → ℂ := fun t => t * u t
    have hfd : ContDiffOn ℂ 1 f (Metric.ball 0 ε) :=
      (analyticOnNhd_id.mul hu).contDiffOn Metric.isOpen_ball.uniqueDiffOn
    have hderiv : deriv f 0 ≠ 0 := by
      have h : HasDerivAt f (1 * u 0 + 0 * deriv u 0) 0 :=
        (hasDerivAt_id 0).mul (hu 0 (Metric.mem_ball_self hε)).differentiableAt.hasDerivAt
      rw [h.deriv]
      simpa using hu0
    obtain ⟨ψ,hψ,h0,hsub,hψsymm⟩ :=
      holomorphic_inverse_chart Metric.isOpen_ball hfd (Metric.mem_ball_self hε) hderiv
    have hψ0 : ψ 0 = 0 := by rw [hψ]; simp [f]
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 ψ.open_source 0 h0
    have hinf : compactBaseSphere OnePoint.infty = OnePoint.infty := rfl
    have hcusp : c Center.Native.cuspPoint = 0 := by
      change p.symm (compactBaseSphere OnePoint.infty) = 0
      rw [hinf]
      exact infinityChart_symm_infty
    have hcusp_src : Center.Native.cuspPoint ∈ c.source := by
      apply hcsrc
      change compactBaseSphere OnePoint.infty ∈ p.target
      rw [hinf,
        TwoAffineCharts.parametrization_target]
      exact ⟨0,RiemannSphere.infinityParametrization_zero⟩
    refine ⟨c.trans ψ.symm,⟨hcusp_src,?_⟩,?_,?_,?_,?_⟩
    · show c Center.Native.cuspPoint ∈ ψ.symm.source
      rw [hcusp,OpenPartialHomeomorph.symm_source,← hψ0]
      exact ψ.map_source h0
    · change ψ.symm (c Center.Native.cuspPoint) = 0
      rw [hcusp]
      nth_rewrite 1 [← hψ0]
      exact ψ.left_inv h0
    · have hψs : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 ψ.symm ψ.symm.source :=
        hψsymm.contMDiffOn
      exact hψs.comp (hc_hol.mono fun x hx => hx.1) fun x hx => hx.2
    · have hψd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 ψ ψ.source := by
        rw [hψ]
        exact (hfd.mono hsub).contMDiffOn
      rw [OpenPartialHomeomorph.coe_trans_symm,OpenPartialHomeomorph.trans_target,
        OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.symm_target]
      exact hc_symm_hol.comp (hψd.mono fun x hx => hx.1) fun x hx => hx.2
    · refine ⟨max Y (-Real.log δ/(2*Real.pi)),fun z hz => ?_⟩
      have hzY : Y < (nativeTriangle.cusp z : ℂ).im := lt_of_le_of_lt (le_max_left _ _) hz
      obtain ⟨-,hinv⟩ := hpole z hzY
      rw [cuspExponential_eq] at hinv
      have hQδ : ‖cuspExponential z‖ < δ := by
        rw [norm_cuspExponential,← Real.lt_log_iff_exp_lt hδ]
        have h := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*Real.pi)).1
          (lt_of_le_of_lt (le_max_right _ _) hz)
        linarith
      have hQ : cuspExponential z ∈ ψ.source := hball (mem_ball_zero_iff.2 hQδ)
      have hfQ : f (cuspExponential z) = ψ (cuspExponential z) := by rw [hψ]
      have hne : triangleCoordinate nativeTriangle z ≠ 0 := by
        intro h0'
        rw [h0',inv_zero] at hinv
        have h := hinv.symm
        change f (cuspExponential z) = 0 at h
        rw [hfQ,← hψ0] at h
        exact Complex.exp_ne_zero _ (ψ.injOn hQ h0 h)
      have hsph : compactBaseSphere (Center.Native.baseMk z : Center.Native.CompactBase) =
          ((triangleCoordinate nativeTriangle z : ℂ) : RiemannSphere) := rfl
      have hcz : c (Center.Native.baseMk z) = ψ (cuspExponential z) := by
        change p.symm (compactBaseSphere (Center.Native.baseMk z : Center.Native.CompactBase)) = _
        rw [hsph,infinityChart_symm_coe hne,hinv,← hfQ]
      refine ⟨⟨hcsrc _ ?_,?_⟩,?_⟩
      · rw [hsph,TwoAffineCharts.parametrization_target]
        exact ⟨(triangleCoordinate nativeTriangle z)⁻¹,by
          change RiemannSphere.infinityParametrization _ = _
          rw [RiemannSphere.infinityParametrization_of_ne (inv_ne_zero hne),inv_inv]⟩
      · change c (Center.Native.baseMk z) ∈ ψ.symm.source
        rw [hcz,OpenPartialHomeomorph.symm_source]
        exact ψ.map_source hQ
      · change ψ.symm (c (Center.Native.baseMk z)) = _
        rw [hcz,ψ.left_inv hQ]
