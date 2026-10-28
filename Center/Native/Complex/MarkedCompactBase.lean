/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.MarkedOpenCenter
import Center.Native.Complex.CuspBase
import Lib.Geometry.Complex.Surface.BranchedCover

/-!
# The fixed complex compactified base

The compactified base `B = ℍ/Γ ∪ {cusp}` carries the complex structure of the C5 compact base
atlas. The inclusion of the coarse base is holomorphic, and this is the only complex structure on
`B` for which the inclusion is holomorphic and which has a chart at the cusp vanishing there and
equal to the cusp exponential `q = e^{2πiζ}` on a deep cusp neighbourhood: such a structure makes
the sphere coordinate of `B` holomorphic, first away from the cusp through the coarse base (an
injective holomorphic map of curves has holomorphic inverse) and then at the cusp, where its chart
agrees with the cusp chart of the compact base atlas.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry

/-- The complex atlas of the compactified base. -/
def markedCompactBaseAtlas : Atlas ℂ CompactBase := Center.Native.Complex.CuspFilling.compactBaseAtlas

/-- The inclusion of the coarse base into the compactified base is holomorphic. -/
theorem marked_compact_inclusion :
    Hol Center.Native.Complex.coarseBaseAtlas.charts markedCompactBaseAtlas.charts
      (OnePoint.some : BaseOrbifold → CompactBase) :=
  Center.Native.Complex.CuspFilling.compactBase_compatibility.2.1

/-- Two cusp charts, both vanishing at the cusp and equal to the cusp exponential on deep cusp
neighbourhoods, agree on a neighbourhood of the cusp. -/
private theorem cusp_charts_agree (q q' : OpenPartialHomeomorph CompactBase ℂ)
    (h0' : cuspPoint ∈ q'.source) (hq0 : q cuspPoint = 0) (hq0' : q' cuspPoint = 0)
    (hm : ∃ Y : ℝ, ∀ z : UpperHalfPlane, Y < (Center.Native.Complex.cuspParameter z).im →
      (baseMk z : CompactBase) ∈ q.source ∧ q (baseMk z)=Center.Native.Complex.cuspExponential z)
    (hm' : ∃ Y : ℝ, ∀ z : UpperHalfPlane, Y < (Center.Native.Complex.cuspParameter z).im →
      (baseMk z : CompactBase) ∈ q'.source ∧ q' (baseMk z)=Center.Native.Complex.cuspExponential z)
    (h0 : cuspPoint ∈ q.source) :
    ∃ W ∈ 𝓝 cuspPoint, ∀ x ∈ W, x ∈ q.source ∧ x ∈ q'.source ∧ q x = q' x := by
  obtain ⟨Y, hY⟩ := hm
  obtain ⟨Y', hY'⟩ := hm'
  set Y₀ := max (max Y Y') 0
  set r := Real.exp (-2*Real.pi*Y₀)
  have hr : 0 < r := Real.exp_pos _
  refine ⟨q'.source ∩ q' ⁻¹' Metric.ball 0 r,
    (q'.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨h0', by simp [hq0', hr]⟩, ?_⟩
  rintro x ⟨hx, hxr⟩
  rw [mem_preimage, Metric.mem_ball, dist_zero_right] at hxr
  by_cases hxc : x = cuspPoint
  · subst hxc
    exact ⟨h0, h0', hq0.trans hq0'.symm⟩
  have hw0 : q' x ≠ 0 := fun h => hxc (q'.injOn hx h0' (h.trans hq0'.symm))
  set s := Complex.log (q' x) / (2*Real.pi*Complex.I)
  have hexp : Complex.exp (2*Real.pi*Complex.I*s) = q' x := by
    rw [mul_div_cancel₀ _ ComplexGeometry.cuspPhase_ne_zero, Complex.exp_log hw0]
  have hsim : Y₀ < s.im := by
    rw [ComplexGeometry.cuspLog_im]
    have hl := Real.log_lt_log (norm_pos_iff.2 hw0) hxr
    rw [Real.log_exp] at hl
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hs0 : 0 < s.im := lt_of_le_of_lt (le_max_right _ _) hsim
  let z := Center.Native.Complex.nativeCuspHomeomorph.symm ⟨s, hs0⟩
  have hz : Center.Native.Complex.cuspParameter z = s :=
    congrArg (fun w : UpperHalfPlane => (w : ℂ))
      (Center.Native.Complex.nativeCuspHomeomorph.apply_symm_apply ⟨s, hs0⟩)
  have hzY : Y < (Center.Native.Complex.cuspParameter z).im := by
    rw [hz]; exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hsim
  have hzY' : Y' < (Center.Native.Complex.cuspParameter z).im := by
    rw [hz]; exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hsim
  obtain ⟨hzs, hzq⟩ := hY z hzY
  obtain ⟨hzs', hzq'⟩ := hY' z hzY'
  have hce : Center.Native.Complex.cuspExponential z = q' x := by
    rw [Center.Native.Complex.cuspExponential, hz, hexp]
  have hx' : (baseMk z : CompactBase) = x := q'.injOn hzs' hx (hzq'.trans hce)
  rw [← hx']
  exact ⟨hzs, hzs', hzq.trans hzq'.symm⟩

set_option linter.unusedVariables false in
/-- The complex structure of the compactified base is the unique one for which the inclusion of
the coarse base is holomorphic and which has the prescribed cusp coordinate. -/
theorem markedCompactBase_unique (c : Atlas ℂ CompactBase)
    (hι : Hol Center.Native.Complex.coarseBaseAtlas.charts c.charts (OnePoint.some : BaseOrbifold → CompactBase))
    (q : OpenPartialHomeomorph CompactBase ℂ) (h0 : cuspPoint ∈ q.source)
    (hq0 : q cuspPoint=0) (hq : HolOn c.charts complexCharts q q.source)
    (hqi : HolOn complexCharts c.charts q.symm q.target)
    (hm : ∃ Y : ℝ, ∀ z : UpperHalfPlane, Y < (Center.Native.Complex.cuspParameter z).im →
      (baseMk z : CompactBase) ∈ q.source ∧ q (baseMk z)=Center.Native.Complex.cuspExponential z) :
    _root_.ComplexManifold.maxAtlas (contDiffGroupoid 1 𝓘(ℂ,ℂ)) markedCompactBaseAtlas.charts =
      _root_.ComplexManifold.maxAtlas (contDiffGroupoid 1 𝓘(ℂ,ℂ)) c.charts := by
  obtain ⟨hS, hιK, q', h0', hq0', hq', hqi', hm'⟩ :=
    Center.Native.Complex.CuspFilling.compactBase_compatibility
  set φ := Center.Native.Complex.CuspFilling.compactBaseSphere
  let sphere : Atlas ℂ RiemannSphere := ⟨inferInstance, by infer_instance⟩
  obtain ⟨W, hW, hWq⟩ := cusp_charts_agree q q' h0' hq0 hq0' hm hm' h0
  -- the sphere coordinate through the coarse base and through the compact cusp chart
  have hcoarse : Hol Center.Native.Complex.coarseBaseAtlas.charts sphere.charts (φ ∘ OnePoint.some) := by
    let _ := Center.Native.Complex.coarseBaseAtlas.charts
    let _ := Center.Native.Complex.CuspFilling.compactBaseAtlas.charts
    have h1 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 φ := hS.1
    have h2 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (OnePoint.some : BaseOrbifold → CompactBase) := hιK
    exact h1.comp h2
  have hcusp : HolOn complexCharts sphere.charts (φ ∘ q'.symm) q'.target := by
    let _ := Center.Native.Complex.CuspFilling.compactBaseAtlas.charts
    have h1 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 φ := hS.1
    have h2 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 q'.symm q'.target := hqi'
    exact h1.comp_contMDiffOn h2
  -- the sphere coordinate is holomorphic for `c`
  have hφ : Hol c.charts sphere.charts φ := by
    let _ := c.charts
    let _ := Center.Native.Complex.coarseBaseAtlas.charts
    intro x
    induction x using OnePoint.rec with
    | infty =>
      have hqA : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 q cuspPoint :=
        (hq : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 q q.source).contMDiffAt (q.open_source.mem_nhds h0)
      have hgA : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (φ ∘ q'.symm) (q cuspPoint) := by
        rw [hq0, ← hq0']
        exact (hcusp : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 (φ ∘ q'.symm) q'.target).contMDiffAt
          (q'.open_target.mem_nhds (q'.map_source h0'))
      refine (hgA.comp _ hqA).congr_of_eventuallyEq ?_
      filter_upwards [hW] with x hx
      obtain ⟨-, hx', hqx⟩ := hWq x hx
      simp only [Function.comp_apply, hqx, q'.left_inv hx']
    | coe y =>
      have : Nonempty BaseOrbifold := ⟨y⟩
      let ι : OpenPartialHomeomorph BaseOrbifold CompactBase :=
        OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph _
      have hιon : HolOn Center.Native.Complex.coarseBaseAtlas.charts c.charts ι ι.source :=
        (hι : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (OnePoint.some : BaseOrbifold → CompactBase)).contMDiffOn
      have hinv := liftGerm_curve_inverse Center.Native.Complex.coarseBaseAtlas c ι hιon
      have hy : (y : CompactBase) ∈ ι.target := by
        rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨y, rfl⟩
      have hinvA : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 ι.symm (y : CompactBase) :=
        (hinv : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 ι.symm ι.target).contMDiffAt (ι.open_target.mem_nhds hy)
      have hcA : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (φ ∘ OnePoint.some) (ι.symm (y : CompactBase)) :=
        (hcoarse : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (φ ∘ OnePoint.some)) _
      refine (hcA.comp _ hinvA).congr_of_eventuallyEq ?_
      filter_upwards [ι.open_target.mem_nhds hy] with x hx
      simp only [Function.comp_apply]
      congr 1
      exact (ι.right_inv hx).symm
  -- its inverse is holomorphic, so `c` is the structure transported from the sphere
  have hφinv : Hol sphere.charts c.charts φ.symm := by
    let _ := c.charts
    have h := liftGerm_curve_inverse c sphere φ.toOpenPartialHomeomorph
      (hφ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 φ).contMDiffOn
    exact contMDiffOn_univ.mp h
  let _ := c.charts
  let d : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) RiemannSphere CompactBase 1 :=
    { toEquiv := φ.symm.toEquiv
      contMDiff_toFun := hφinv
      contMDiff_invFun := hφ }
  exact (_root_.ComplexManifold.transport_unique (E := ℂ) φ.symm c.charts c.manifold
    ⟨d, rfl⟩).symm

end Center.Native.Complex.FixedCarrier

end
