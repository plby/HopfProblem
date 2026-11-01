/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Geometry.Manifold.ChartedSpace
import Lib.Geometry.Complex.PeriodBasics
import Lib.Geometry.Manifold.Gluing.OpenEmbedding

/-!
# Orientations of manifolds modelled on a real vector space as chart signs

An orientation of a charted space modelled on a finite-dimensional real vector space `E`
(`SmoothOrientation.Data`) assigns to each chart of the atlas a continuous sign `±1` on its source
such that every transition, multiplied by the two signs, has positive Jacobian determinant. A map
preserves orientations (`Preserving`) when its chart representations, multiplied by the signs, have
positive Jacobian determinant.

By the chain rule and `s² = 1` for the middle sign, the signed Jacobian determinant of `g ∘ f` at
`x` is the product of those of `g` at `f x` and of `f` at `x` (`signed_det_comp`). Hence, at a point
where `f` preserves orientations, `g` preserves them at `f x` exactly when `g ∘ f` preserves them at
`x` (`preserving_comp_iff_at`), and where `g` preserves them, `f` does as soon as `g ∘ f` does
(`preserving_of_comp_left`); the sign condition at a point depends only on the germ of the map
(`preservingAt_congr`). An orientation restricts to open
subsets (`restrict`), a complex atlas carries the orientation with all signs `+1`
(`complexOrientation`), since the real determinant of a complex-linear map is the squared modulus
of its complex determinant, a biholomorphism preserves these orientations
(`complexOrientation_preserving`), and two oriented manifolds glued along an open set by
an orientation-preserving smooth transition carry the glued orientation (`gluedOrientation`), whose
signs are those of the two sides (`gluedOrientation_signs`) and for which both inclusions preserve
orientations (`gluedOrientation_inclusions`).
-/

universe u v w

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace SmoothOrientation

/-- An orientation of a charted space: a continuous sign `±1` for each chart of the atlas on its
source, such that the transitions multiplied by the two signs have positive Jacobian determinant. -/
structure Data (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type v)
    [TopologicalSpace X] [ChartedSpace E X] where
  sign : OpenPartialHomeomorph X E → X → ℝ
  unit : ∀ e ∈ atlas E X, ∀ x ∈ e.source, (sign e x)^2 = 1
  continuous : ∀ e ∈ atlas E X, ContinuousOn (sign e) e.source
  compatible : ∀ e ∈ atlas E X, ∀ f ∈ atlas E X,
    ∀ x ∈ e.source ∩ f.source,
      0 < sign f x *
        LinearMap.det (fderiv ℝ (f ∘ e.symm) (e x)).toLinearMap *
        sign e x

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type v} [TopologicalSpace X] [ChartedSpace E X]
variable {Y : Type w} [TopologicalSpace Y] [ChartedSpace E Y]

/-- A map preserves orientations: in the preferred charts its Jacobian determinant multiplied by
the two signs is positive. -/
def Preserving (oX : Data E X) (oY : Data E Y) (f : X → Y) : Prop :=
  ∀ x, 0 < oY.sign (chartAt E (f x)) (f x) *
    LinearMap.det
      (fderiv ℝ ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap *
    oX.sign (chartAt E x) x

/-! ### Sign arithmetic -/

/-- Two signs whose product is positive are equal. -/
private theorem eq_of_mul_pos {s t : ℝ} (hs : s^2 = 1) (ht : t^2 = 1) (h : 0 < s * t) : s = t := by
  have h2 : (s*t)^2 = 1 := by rw [mul_pow, hs, ht, one_mul]
  have h3 : s*t = 1 := by nlinarith
  calc s = s * (s*t) := by rw [h3, mul_one]
    _ = s^2 * t := by ring
    _ = t := by rw [hs, one_mul]

omit [FiniteDimensional ℝ E] in
/-- A transition which is the identity near a point has Jacobian determinant `1` there. -/
private theorem det_eq_one {F : E → E} {p : E} (h : F =ᶠ[𝓝 p] id) :
    LinearMap.det (fderiv ℝ F p).toLinearMap = 1 := by
  rw [h.fderiv_eq, fderiv_id]
  exact LinearMap.det_id

/-- Two charts which agree near a point have the same sign there. -/
private theorem sign_eq_of_eventuallyEq (o : Data E X) {c c' : OpenPartialHomeomorph X E}
    (hc : c ∈ atlas E X) (hc' : c' ∈ atlas E X) {p : X} (hp : p ∈ c.source) (hp' : p ∈ c'.source)
    (h : (c' ∘ c.symm) =ᶠ[𝓝 (c p)] id) : o.sign c' p = o.sign c p := by
  have := o.compatible c hc c' hc' p ⟨hp, hp'⟩
  rw [det_eq_one h, mul_one] at this
  exact eq_of_mul_pos (o.unit c' hc' p hp') (o.unit c hc p hp) this

/-- Charts of `X` with the same inverse have the same sign. -/
private theorem sign_eq_of_symm_eq (o : Data E X) {x x₀ : X} {p : X}
    (hsymm : ((chartAt E x).symm : E → X) = (chartAt E x₀).symm)
    (htarget : (chartAt E x).target = (chartAt E x₀).target)
    (hp : p ∈ (chartAt E x).source) (hp₀ : p ∈ (chartAt E x₀).source) :
    o.sign (chartAt E x₀) p = o.sign (chartAt E x) p := by
  apply sign_eq_of_eventuallyEq o (chart_mem_atlas E x) (chart_mem_atlas E x₀) hp hp₀
  filter_upwards [(chartAt E x).open_target.mem_nhds ((chartAt E x).map_source hp)] with v hv
  simp only [Function.comp_apply, id_eq]
  rw [hsymm]
  exact (chartAt E x₀).right_inv (htarget ▸ hv)

/-- The signed Jacobian determinant of a map at a point in two charts. -/
private def signedJacobian (oX : Data E X) (oY : Data E Y) (T : X → Y) (p : X) (x : X) (y : Y) :
    ℝ :=
  oY.sign (chartAt E y) (T p) *
    LinearMap.det (fderiv ℝ ((chartAt E y) ∘ T ∘ (chartAt E x).symm) (chartAt E x p)).toLinearMap *
    oX.sign (chartAt E x) p

/-- The signed Jacobian determinant of a smooth map in two pairs of charts differ by positive
factors. -/
private theorem signedJacobian_change [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y]
    (oX : Data E X) (oY : Data E Y) {T : X → Y} {p : X}
    (hT : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ T p) (x₀ x : X) (y₀ y : Y)
    (hx₀ : p ∈ (chartAt E x₀).source) (hy₀ : T p ∈ (chartAt E y₀).source)
    (hx : p ∈ (chartAt E x).source) (hy : T p ∈ (chartAt E y).source) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      signedJacobian oX oY T p x y = α * signedJacobian oX oY T p x₀ y₀ * β := by
  unfold signedJacobian
  set c := chartAt E x
  set c₀ := chartAt E x₀
  set d := chartAt E y
  set d₀ := chartAt E y₀
  have hcs : ContinuousAt c.symm (c p) := c.continuousAt_symm (c.map_source hx)
  have hcsp : c.symm (c p) = p := c.left_inv hx
  have hTc : ContinuousAt (T ∘ c.symm) (c p) := by
    refine ContinuousAt.comp ?_ hcs
    rw [hcsp]
    exact hT.continuousAt
  have h1 : c.symm ⁻¹' c₀.source ∈ 𝓝 (c p) := by
    apply hcs.preimage_mem_nhds; rw [hcsp]; exact c₀.open_source.mem_nhds hx₀
  have h2 : (T ∘ c.symm) ⁻¹' d₀.source ∈ 𝓝 (c p) := by
    apply hTc.preimage_mem_nhds
    simp only [Function.comp_apply, hcsp]; exact d₀.open_source.mem_nhds hy₀
  have heq : (d ∘ T ∘ c.symm) =ᶠ[𝓝 (c p)] (d ∘ d₀.symm) ∘ (d₀ ∘ T ∘ c₀.symm) ∘ (c₀ ∘ c.symm) := by
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [mem_preimage, Function.comp_apply] at hz1 hz2
    simp only [Function.comp_apply, c₀.left_inv hz1, d₀.left_inv hz2]
  have hF3 : DifferentiableAt ℝ (c₀ ∘ c.symm) (c p) := by
    have h := contDiffOn_chart_trans (𝕜 := ℝ) (E := E) (n := ∞) x x₀
    have hm : c p ∈ (c.symm ≫ₕ c₀).source := by
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
        mem_preimage]
      exact ⟨c.map_source hx, by rw [hcsp]; exact hx₀⟩
    exact ((h.contDiffAt ((c.symm ≫ₕ c₀).open_source.mem_nhds hm)).differentiableAt (by simp))
  have hF1 : DifferentiableAt ℝ (d ∘ d₀.symm) (d₀ (T p)) := by
    have h := contDiffOn_chart_trans (𝕜 := ℝ) (E := E) (n := ∞) y₀ y
    have hm : d₀ (T p) ∈ (d₀.symm ≫ₕ d).source := by
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
        mem_preimage]
      exact ⟨d₀.map_source hy₀, by rw [d₀.left_inv hy₀]; exact hy⟩
    exact ((h.contDiffAt ((d₀.symm ≫ₕ d).open_source.mem_nhds hm)).differentiableAt (by simp))
  have hF2 : DifferentiableAt ℝ (d₀ ∘ T ∘ c₀.symm) (c₀ p) :=
    (contDiffAt_chart_of_contMDiffAt (n := ∞) hT x₀ y₀ hx₀ hy₀).differentiableAt (by simp)
  have h30 : (c₀ ∘ c.symm) (c p) = c₀ p := by simp only [Function.comp_apply, hcsp]
  have h20 : (d₀ ∘ T ∘ c₀.symm) (c₀ p) = d₀ (T p) := by
    simp only [Function.comp_apply, c₀.left_inv hx₀]
  have hd3 : HasFDerivAt (c₀ ∘ c.symm) (fderiv ℝ (c₀ ∘ c.symm) (c p)) (c p) := hF3.hasFDerivAt
  have hd2 : HasFDerivAt (d₀ ∘ T ∘ c₀.symm) (fderiv ℝ (d₀ ∘ T ∘ c₀.symm) (c₀ p))
      ((c₀ ∘ c.symm) (c p)) := by rw [h30]; exact hF2.hasFDerivAt
  have hd1 : HasFDerivAt (d ∘ d₀.symm) (fderiv ℝ (d ∘ d₀.symm) (d₀ (T p)))
      ((d₀ ∘ T ∘ c₀.symm) ((c₀ ∘ c.symm) (c p))) := by rw [h30, h20]; exact hF1.hasFDerivAt
  have hd := HasFDerivAt.comp (f := (d₀ ∘ T ∘ c₀.symm) ∘ (c₀ ∘ c.symm)) (c p) hd1
    (HasFDerivAt.comp (f := c₀ ∘ c.symm) (c p) hd2 hd3)
  have hder : fderiv ℝ (d ∘ T ∘ c.symm) (c p) =
      (fderiv ℝ (d ∘ d₀.symm) (d₀ (T p))).comp
        ((fderiv ℝ (d₀ ∘ T ∘ c₀.symm) (c₀ p)).comp (fderiv ℝ (c₀ ∘ c.symm) (c p))) := by
    rw [heq.fderiv_eq]; exact hd.fderiv
  have hY := oY.compatible d₀ (chart_mem_atlas E y₀) d (chart_mem_atlas E y) (T p) ⟨hy₀, hy⟩
  have hX := oX.compatible c (chart_mem_atlas E x) c₀ (chart_mem_atlas E x₀) p ⟨hx, hx₀⟩
  have hu1 := oY.unit d₀ (chart_mem_atlas E y₀) (T p) hy₀
  have hu2 := oX.unit c₀ (chart_mem_atlas E x₀) p hx₀
  rw [hder, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp]
  set a := LinearMap.det (fderiv ℝ (d ∘ d₀.symm) (d₀ (T p))).toLinearMap
  set b := LinearMap.det (fderiv ℝ (d₀ ∘ T ∘ c₀.symm) (c₀ p)).toLinearMap
  set k := LinearMap.det (fderiv ℝ (c₀ ∘ c.symm) (c p)).toLinearMap
  refine ⟨oY.sign d (T p) * a * oY.sign d₀ (T p), oX.sign c₀ p * k * oX.sign c p, hY, hX, ?_⟩
  linear_combination (-(oY.sign d (T p) * a * b * k * oX.sign c p)) * hu1 +
    (-(oY.sign d (T p) * a * b * k * oX.sign c p * oY.sign d₀ (T p) ^ 2)) * hu2

/-- The sign condition of a smooth map at a point holds in any two charts once it holds in the
preferred ones. -/
private theorem pos_of_chartAt [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y]
    (oX : Data E X) (oY : Data E Y) {T : X → Y} {p : X}
    (hT : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ T p)
    (hpos : 0 < oY.sign (chartAt E (T p)) (T p) *
      LinearMap.det (fderiv ℝ ((chartAt E (T p)) ∘ T ∘ (chartAt E p).symm)
        (chartAt E p p)).toLinearMap * oX.sign (chartAt E p) p)
    (x : X) (y : Y) (hx : p ∈ (chartAt E x).source) (hy : T p ∈ (chartAt E y).source) :
    0 < oY.sign (chartAt E y) (T p) *
      LinearMap.det (fderiv ℝ ((chartAt E y) ∘ T ∘ (chartAt E x).symm)
        (chartAt E x p)).toLinearMap * oX.sign (chartAt E x) p := by
  obtain ⟨α, β, hα, hβ, h⟩ := signedJacobian_change oX oY hT p x (T p) y (mem_chart_source E p)
    (mem_chart_source E (T p)) hx hy
  change 0 < signedJacobian oX oY T p x y
  rw [h]
  exact mul_pos (mul_pos hα hpos) hβ

omit [FiniteDimensional ℝ E] in
/-- The Jacobian determinant of a diffeomorphism in charts does not vanish. -/
private theorem det_ne_zero_of_diffeomorph [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y]
    (f : X ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ Y) {w : X} (x : X) (y : Y) (hx : w ∈ (chartAt E x).source)
    (hy : f w ∈ (chartAt E y).source) :
    LinearMap.det (fderiv ℝ ((chartAt E y) ∘ f ∘ (chartAt E x).symm) (chartAt E x w)).toLinearMap
      ≠ 0 := by
  set c := chartAt E x
  set d := chartAt E y
  have hF : DifferentiableAt ℝ (d ∘ f ∘ c.symm) (c w) :=
    (contDiffAt_chart_of_contMDiffAt (n := ∞) (f.contMDiff.contMDiffAt) x y hx hy).differentiableAt
      (by simp)
  have hfw : f.symm (f w) = w := f.symm_apply_apply w
  have hG : DifferentiableAt ℝ (c ∘ f.symm ∘ d.symm) (d (f w)) :=
    (contDiffAt_chart_of_contMDiffAt (n := ∞) (f.symm.contMDiff.contMDiffAt) y x hy
      (by rw [hfw]; exact hx)).differentiableAt (by simp)
  have hpt : (d ∘ f ∘ c.symm) (c w) = d (f w) := by simp only [Function.comp_apply, c.left_inv hx]
  have hcs : ContinuousAt c.symm (c w) := c.continuousAt_symm (c.map_source hx)
  have hfc : ContinuousAt (f ∘ c.symm) (c w) := by
    refine ContinuousAt.comp ?_ hcs
    rw [c.left_inv hx]
    exact f.continuous.continuousAt
  have hid : ((c ∘ f.symm ∘ d.symm) ∘ (d ∘ f ∘ c.symm)) =ᶠ[𝓝 (c w)] id := by
    have h2 : (f ∘ c.symm) ⁻¹' d.source ∈ 𝓝 (c w) := by
      apply hfc.preimage_mem_nhds
      simp only [Function.comp_apply, c.left_inv hx]
      exact d.open_source.mem_nhds hy
    filter_upwards [c.open_target.mem_nhds (c.map_source hx), h2] with z hz hz2
    simp only [mem_preimage, Function.comp_apply] at hz2
    simp only [Function.comp_apply, id_eq, d.left_inv hz2, f.symm_apply_apply, c.right_inv hz]
  have hG' : DifferentiableAt ℝ (c ∘ f.symm ∘ d.symm) ((d ∘ f ∘ c.symm) (c w)) := by
    rw [hpt]; exact hG
  have hcomp := fderiv_comp (c w) hG' hF
  rw [hid.fderiv_eq, fderiv_id] at hcomp
  intro h0
  have := congrArg (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap) hcomp
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h0, mul_zero,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at this
  exact one_ne_zero this

/-- A smooth map with a smooth left inverse has an invertible derivative in any charts. -/
theorem det_ne_zero_of_leftInverse {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold (𝓘(ℝ,E)) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold (𝓘(ℝ,E)) ∞ Y] {T : X → Y} {R : Y → X}
    {w : X} (hT : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ T w)
    (hR : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ R (T w)) (hRT : ∀ᶠ z in 𝓝 w, R (T z) = z)
    (x : X) (y : Y) (hx : w ∈ (chartAt E x).source) (hy : T w ∈ (chartAt E y).source) :
    LinearMap.det (fderiv ℝ (chartAt E y ∘ T ∘ (chartAt E x).symm) (chartAt E x w)).toLinearMap ≠ 0 := by
  set c := chartAt E x
  set d := chartAt E y
  have hRw : R (T w) = w := hRT.self_of_nhds
  have hF := (contDiffAt_chart_of_contMDiffAt (n := ∞) hT x y hx hy).differentiableAt (by simp)
  have hG := (contDiffAt_chart_of_contMDiffAt (n := ∞) hR y x hy (by rw [hRw]; exact hx)).differentiableAt
    (by simp)
  have hpt : (d ∘ T ∘ c.symm) (c w) = d (T w) := by simp only [Function.comp_apply, c.left_inv hx]
  have hcs : ContinuousAt c.symm (c w) := c.continuousAt_symm (c.map_source hx)
  have hTc : ContinuousAt (T ∘ c.symm) (c w) := by
    refine ContinuousAt.comp ?_ hcs
    rw [c.left_inv hx]; exact hT.continuousAt
  have hid : ((c ∘ R ∘ d.symm) ∘ (d ∘ T ∘ c.symm)) =ᶠ[𝓝 (c w)] id := by
    have h1 : (T ∘ c.symm) ⁻¹' d.source ∈ 𝓝 (c w) := by
      apply hTc.preimage_mem_nhds
      simp only [Function.comp_apply, c.left_inv hx]
      exact d.open_source.mem_nhds hy
    have h2 : c.symm ⁻¹' {z | R (T z) = z} ∈ 𝓝 (c w) :=
      hcs.preimage_mem_nhds (by rw [c.left_inv hx]; exact hRT)
    filter_upwards [c.open_target.mem_nhds (c.map_source hx), h1, h2] with z hz hz1 hz2
    simp only [mem_preimage, Function.comp_apply, Set.mem_ofPred_eq] at hz1 hz2 ⊢
    rw [d.left_inv hz1, hz2, c.right_inv hz]; rfl
  have hG' : DifferentiableAt ℝ (c ∘ R ∘ d.symm) ((d ∘ T ∘ c.symm) (c w)) := by
    rw [hpt]; exact hG
  have hcomp := fderiv_comp (c w) hG' hF
  rw [hid.fderiv_eq, fderiv_id] at hcomp
  intro h0
  have := congrArg (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap) hcomp
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h0, mul_zero,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at this
  exact one_ne_zero this

/-- The points at which a diffeomorphism between oriented manifolds preserves orientation form a
clopen set. -/
theorem isClopen_preserving_points [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y]
    (oX : Data E X) (oY : Data E Y) (f : X ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ Y) :
    IsClopen {x | 0 < oY.sign (chartAt E (f x)) (f x) *
      LinearMap.det (fderiv ℝ ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x} := by
  -- near `x₀`, the signed Jacobian in the charts at `x₀` and `f x₀` is continuous and nonzero
  have key : ∀ x₀ : X, ∀ᶠ w in 𝓝 x₀,
      (0 < signedJacobian oX oY f w w (f w) ↔ 0 < signedJacobian oX oY f x₀ x₀ (f x₀)) := by
    intro x₀
    set c := chartAt E x₀
    set d := chartAt E (f x₀)
    let R : X → ℝ := fun w => signedJacobian oX oY f w x₀ (f x₀)
    have hsrc : c.source ∩ f ⁻¹' d.source ∈ 𝓝 x₀ :=
      Filter.inter_mem (c.open_source.mem_nhds (mem_chart_source E x₀))
        (f.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds
          (mem_chart_source E (f x₀))))
    set O := c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source)
    have hO : IsOpen O := c.isOpen_inter_preimage_symm (d.open_source.preimage f.continuous)
    have hFO : ContDiffOn ℝ ∞ (d ∘ f ∘ c.symm) O := by
      intro z hz
      have hw : c.symm z ∈ c.source := c.map_target hz.1
      have h := contDiffAt_chart_of_contMDiffAt (n := ∞) (f.contMDiff.contMDiffAt) x₀ (f x₀) hw hz.2
      rw [c.right_inv hz.1] at h
      exact h.contDiffWithinAt
    have hcont : ContinuousAt R x₀ := by
      have hs1 : ContinuousAt (fun w => oY.sign d (f w)) x₀ :=
        ((oY.continuous d (chart_mem_atlas E _)).continuousAt (d.open_source.mem_nhds
          (mem_chart_source E (f x₀)))).comp f.continuous.continuousAt
      have hs2 : ContinuousAt (oX.sign c) x₀ :=
        (oX.continuous c (chart_mem_atlas E _)).continuousAt (c.open_source.mem_nhds
          (mem_chart_source E x₀))
      have hmem : c x₀ ∈ O := ⟨c.map_source (mem_chart_source E x₀), by
        simp only [mem_preimage, c.left_inv (mem_chart_source E x₀)]; exact mem_chart_source E _⟩
      have hd : ContinuousAt (fun w => fderiv ℝ (d ∘ f ∘ c.symm) (c w)) x₀ :=
        ((hFO.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hmem)).comp
          (c.continuousAt (mem_chart_source E x₀))
      exact (hs1.mul (ContinuousLinearMap.continuous_det.continuousAt.comp hd)).mul hs2
    have hR0 : R x₀ ≠ 0 := by
      have hu1 := oY.unit d (chart_mem_atlas E _) (f x₀) (mem_chart_source E _)
      have hu2 := oX.unit c (chart_mem_atlas E _) x₀ (mem_chart_source E _)
      have hdet := det_ne_zero_of_diffeomorph f x₀ (f x₀) (mem_chart_source E x₀)
        (mem_chart_source E (f x₀))
      refine mul_ne_zero (mul_ne_zero ?_ hdet) ?_
      · intro h; rw [h] at hu1; norm_num at hu1
      · intro h; rw [h] at hu2; norm_num at hu2
    have hsign : ∀ᶠ w in 𝓝 x₀, (0 < R w ↔ 0 < R x₀) := by
      rcases hR0.lt_or_gt with hneg | hpos
      · filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with w hw
        exact ⟨fun h => absurd h (not_lt.mpr hw.le), fun h => absurd h (not_lt.mpr hneg.le)⟩
      · filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with w hw
        exact ⟨fun _ => hpos, fun _ => hw⟩
    filter_upwards [hsrc, hsign] with w hw hws
    obtain ⟨α, β, hα, hβ, h⟩ := signedJacobian_change oX oY (f.contMDiff.contMDiffAt) x₀ w
      (f x₀) (f w) hw.1 hw.2 (mem_chart_source E w) (mem_chart_source E (f w))
    rw [h, ← hws]
    constructor
    · intro hpos
      by_contra hn
      have : α * R w * β ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα.le (not_lt.mp hn)) hβ.le
      exact absurd hpos (not_lt.mpr this)
    · intro hpos
      exact mul_pos (mul_pos hα hpos) hβ
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x₀ hx₀
    filter_upwards [key x₀] with w hw
    exact fun h => hx₀ (hw.mp h)
  · rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    filter_upwards [key x₀] with w hw
    exact hw.mpr hx₀

/-! ### Composition -/

/-- The signed Jacobian determinant of a composition in the preferred charts is the product of those
of the two factors: `sZ · det D(g ∘ f) · sX = (sZ · det Dg · sY) · (sY · det Df · sX)`, by the chain
rule and `sY² = 1`. -/
theorem signed_det_comp {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y] [IsManifold (𝓘(ℝ,E)) ∞ Z]
    (oX : Data E X) (oY : Data E Y) (oZ : Data E Z) {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ f x) (hg : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ g (f x)) :
    oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ (g ∘ f) ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x =
    (oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ g ∘ (chartAt E (f x)).symm)
        (chartAt E (f x) (f x))).toLinearMap * oY.sign (chartAt E (f x)) (f x)) *
    (oY.sign (chartAt E (f x)) (f x) *
      LinearMap.det (fderiv ℝ ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x) := by
  set c := chartAt E x
  set d := chartAt E (f x)
  set k := chartAt E (g (f x))
  have hx : x ∈ c.source := mem_chart_source E x
  have hy : f x ∈ d.source := mem_chart_source E (f x)
  have hz : g (f x) ∈ k.source := mem_chart_source E (g (f x))
  have hF : DifferentiableAt ℝ (d ∘ f ∘ c.symm) (c x) :=
    (contDiffAt_chart_of_contMDiffAt (n := ∞) hf x (f x) hx hy).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (k ∘ g ∘ d.symm) (d (f x)) :=
    (contDiffAt_chart_of_contMDiffAt (n := ∞) hg (f x) (g (f x)) hy hz).differentiableAt
      (by simp)
  have hpt : (d ∘ f ∘ c.symm) (c x) = d (f x) := by simp only [Function.comp_apply, c.left_inv hx]
  have hcs : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  have hfc : ContinuousAt (f ∘ c.symm) (c x) := by
    refine ContinuousAt.comp ?_ hcs
    rw [c.left_inv hx]
    exact hf.continuousAt
  have hnear : (f ∘ c.symm) ⁻¹' d.source ∈ 𝓝 (c x) := by
    apply hfc.preimage_mem_nhds
    simp only [Function.comp_apply, c.left_inv hx]
    exact d.open_source.mem_nhds hy
  have heq : (k ∘ (g ∘ f) ∘ c.symm) =ᶠ[𝓝 (c x)] (k ∘ g ∘ d.symm) ∘ (d ∘ f ∘ c.symm) := by
    filter_upwards [hnear] with w hw
    simp only [mem_preimage, Function.comp_apply] at hw ⊢
    rw [d.left_inv hw]
  have hG' : DifferentiableAt ℝ (k ∘ g ∘ d.symm) ((d ∘ f ∘ c.symm) (c x)) := by rw [hpt]; exact hG
  have hder : fderiv ℝ (k ∘ (g ∘ f) ∘ c.symm) (c x) =
      (fderiv ℝ (k ∘ g ∘ d.symm) (d (f x))).comp (fderiv ℝ (d ∘ f ∘ c.symm) (c x)) := by
    rw [heq.fderiv_eq, fderiv_comp (c x) hG' hF, hpt]
  rw [hder, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have hu := oY.unit d (chart_mem_atlas E (f x)) (f x) hy
  linear_combination (-(oZ.sign k (g (f x)) *
    LinearMap.det (fderiv ℝ (k ∘ g ∘ d.symm) (d (f x))).toLinearMap *
    LinearMap.det (fderiv ℝ (d ∘ f ∘ c.symm) (c x)).toLinearMap * oX.sign c x)) * hu

/-- At a point where `f` preserves orientations, `g` preserves orientations at `f x` exactly when
`g ∘ f` preserves orientations at `x`: by the chain rule the signed Jacobian determinant of
`g ∘ f` is the product of those of `g` and `f`. -/
theorem preserving_comp_iff_at {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y] [IsManifold (𝓘(ℝ,E)) ∞ Z]
    (oX : Data E X) (oY : Data E Y) (oZ : Data E Z) {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ f x) (hg : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ g (f x))
    (hfx : 0 < oY.sign (chartAt E (f x)) (f x) *
      LinearMap.det (fderiv ℝ ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x) :
    (0 < oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ g ∘ (chartAt E (f x)).symm)
        (chartAt E (f x) (f x))).toLinearMap * oY.sign (chartAt E (f x)) (f x)) ↔
    (0 < oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ (g ∘ f) ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x) := by
  rw [signed_det_comp oX oY oZ hf hg]
  exact ⟨fun h => mul_pos h hfx, fun h => pos_of_mul_pos_left h hfx.le⟩

/-- The composition of maps preserving orientations at matching points. -/
theorem preserving_comp_at {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y] [IsManifold (𝓘(ℝ,E)) ∞ Z]
    (oX : Data E X) (oY : Data E Y) (oZ : Data E Z) {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ f x) (hg : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ g (f x))
    (hfx : 0 < oY.sign (chartAt E (f x)) (f x) *
      LinearMap.det (fderiv ℝ ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x)
    (hgx : 0 < oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ g ∘ (chartAt E (f x)).symm)
        (chartAt E (f x) (f x))).toLinearMap * oY.sign (chartAt E (f x)) (f x)) :
    0 < oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ (g ∘ f) ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x :=
  (preserving_comp_iff_at oX oY oZ hf hg hfx).mp hgx

/-- At a point where `g` preserves orientations, `f` preserves orientations as soon as `g ∘ f`
does. -/
theorem preserving_of_comp_left {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y] [IsManifold (𝓘(ℝ,E)) ∞ Z]
    (oX : Data E X) (oY : Data E Y) (oZ : Data E Z) {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ f x) (hg : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ g (f x))
    (hgx : 0 < oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ g ∘ (chartAt E (f x)).symm)
        (chartAt E (f x) (f x))).toLinearMap * oY.sign (chartAt E (f x)) (f x))
    (hgf : 0 < oZ.sign (chartAt E (g (f x))) (g (f x)) *
      LinearMap.det (fderiv ℝ ((chartAt E (g (f x))) ∘ (g ∘ f) ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x) :
    0 < oY.sign (chartAt E (f x)) (f x) *
      LinearMap.det (fderiv ℝ ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x := by
  rw [signed_det_comp oX oY oZ hf hg] at hgf
  exact (pos_iff_pos_of_mul_pos hgf).mp hgx

/-- The sign condition of orientation preservation at a point depends only on the germ of the
map. -/
theorem preservingAt_congr (oX : Data E X) (oY : Data E Y) {f g : X → Y} {x : X}
    (h : f =ᶠ[𝓝 x] g)
    (hf : 0 < oY.sign (chartAt E (f x)) (f x) *
      LinearMap.det (fderiv ℝ ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x) :
    0 < oY.sign (chartAt E (g x)) (g x) *
      LinearMap.det (fderiv ℝ ((chartAt E (g x)) ∘ g ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x := by
  have hx : f x = g x := h.eq_of_nhds
  have hcs : ContinuousAt (chartAt E x).symm (chartAt E x x) :=
    (chartAt E x).continuousAt_symm (mem_chart_target E x)
  have hc : ((chartAt E (f x)) ∘ f ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)]
      ((chartAt E (f x)) ∘ g ∘ (chartAt E x).symm) := by
    have hpre : (chartAt E x).symm ⁻¹' {y | f y = g y} ∈ 𝓝 (chartAt E x x) :=
      hcs.preimage_mem_nhds (by rw [(chartAt E x).left_inv (mem_chart_source E x)]; exact h)
    filter_upwards [hpre] with w hw
    simp only [Function.comp_apply]
    rw [show f ((chartAt E x).symm w) = g ((chartAt E x).symm w) from hw]
  rw [← hx, ← hc.fderiv_eq]
  exact hf

/-! ### Restriction to open subsets -/

open Classical in
/-- The sign of a chart of an open subset: the sign of the chart of the ambient space it
restricts. -/
private def restrictSign (o : Data E X) (U : TopologicalSpace.Opens X)
    (e : OpenPartialHomeomorph U E) (y : U) : ℝ :=
  if h : ∃ x : U, e = (chartAt E x.1).subtypeRestr ⟨x⟩ then o.sign (chartAt E h.choose.1) y.1
  else 1

private theorem restrictSign_atlas (o : Data E X) (U : TopologicalSpace.Opens X)
    {e : OpenPartialHomeomorph U E} (he : e ∈ atlas E U) (y : U) :
    ∃ x : U, e = (chartAt E x.1).subtypeRestr ⟨x⟩ ∧
      restrictSign o U e = fun z => o.sign (chartAt E x.1) z.1 := by
  classical
  have h : ∃ x : U, e = (chartAt E x.1).subtypeRestr ⟨x⟩ := by
    obtain ⟨x, hx⟩ := TopologicalSpace.Opens.chart_eq ⟨y⟩ he
    exact ⟨x, hx⟩
  refine ⟨h.choose, h.choose_spec, ?_⟩
  funext z
  simp only [restrictSign, dif_pos h]

/-- The restriction of an orientation to an open subset. -/
def restrict (o : Data E X) (U : TopologicalSpace.Opens X) : Data E U where
  sign := restrictSign o U
  unit := by
    intro e he y hy
    obtain ⟨x, rfl, hs⟩ := restrictSign_atlas o U he y
    rw [hs]
    exact o.unit _ (chart_mem_atlas E x.1) y.1 (by simpa using hy)
  continuous := by
    intro e he
    by_cases hU : Nonempty U
    · obtain ⟨y⟩ := hU
      obtain ⟨x, rfl, hs⟩ := restrictSign_atlas o U he y
      rw [hs]
      refine (o.continuous _ (chart_mem_atlas E x.1)).comp continuous_subtype_val.continuousOn ?_
      intro z hz
      simpa using hz
    · intro z
      exact (hU ⟨z⟩).elim
  compatible := by
    intro e he f hf y hy
    obtain ⟨x₁, rfl, hs₁⟩ := restrictSign_atlas o U he y
    obtain ⟨x₂, rfl, hs₂⟩ := restrictSign_atlas o U hf y
    rw [hs₁, hs₂]
    set c₁ := chartAt E x₁.1
    set c₂ := chartAt E x₂.1
    have hy₁ : y.1 ∈ c₁.source := by simpa using hy.1
    have hy₂ : y.1 ∈ c₂.source := by simpa using hy.2
    have heq : ((c₂.subtypeRestr ⟨x₂⟩) ∘ (c₁.subtypeRestr ⟨x₁⟩).symm) =ᶠ[𝓝 (c₁ y.1)]
        c₂ ∘ c₁.symm := by
      have hmem : c₁ y.1 ∈ (c₁.subtypeRestr ⟨x₁⟩).target :=
        (c₁.subtypeRestr ⟨x₁⟩).map_source hy.1
      filter_upwards [(c₁.subtypeRestr ⟨x₁⟩).open_target.mem_nhds hmem] with z hz
      have h := c₁.subtypeRestr_symm_eqOn ⟨x₁⟩ hz
      simp only [Function.comp_apply] at h
      simp only [Function.comp_apply]
      rw [h]
      rfl
    have hpt : (c₁.subtypeRestr ⟨x₁⟩) y = c₁ y.1 := rfl
    rw [hpt, heq.fderiv_eq]
    exact o.compatible c₁ (chart_mem_atlas E _) c₂ (chart_mem_atlas E _) y.1 ⟨hy₁, hy₂⟩

/-- The inclusion of an open subset preserves the restricted orientation. -/
theorem restrict_inclusion (o : Data E X) (U : TopologicalSpace.Opens X) :
  Preserving (restrict o U) o ((↑) : U → X) := by
  intro y
  obtain ⟨x₀, hx₀, hs⟩ := restrictSign_atlas o U (chart_mem_atlas E y) y
  change 0 < _ * _ * restrictSign o U (chartAt E y) y
  rw [hs]
  set c := chartAt E y.1
  set c₀ := chartAt E x₀.1
  have hcy : chartAt E y = c.subtypeRestr ⟨y⟩ := rfl
  have hyc : y.1 ∈ c.source := mem_chart_source E y.1
  have hpt : chartAt E y y = c y.1 := rfl
  have hid : (c ∘ (↑) ∘ (chartAt E y).symm) =ᶠ[𝓝 (chartAt E y y)] id := by
    have hmem : chartAt E y y ∈ (chartAt E y).target := (chartAt E y).map_source (mem_chart_source E y)
    filter_upwards [(chartAt E y).open_target.mem_nhds hmem] with z hz
    rw [hcy] at hz ⊢
    simp only [Function.comp_apply, id_eq]
    have h := c.subtypeRestr_symm_eqOn ⟨y⟩ hz
    simp only [Function.comp_apply] at h
    rw [← h]
    refine c.right_inv ?_
    simp only [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target] at hz
    exact hz.1
  rw [det_eq_one hid, mul_one]
  have hyc₀ : y.1 ∈ c₀.source := by
    have : y ∈ (c₀.subtypeRestr ⟨x₀⟩).source := by rw [← hx₀]; exact mem_chart_source E y
    simpa using this
  have hsymm : ∀ z ∈ (c₀.subtypeRestr ⟨x₀⟩).target, c.symm z = c₀.symm z := by
    intro z hz
    have h1 := c₀.subtypeRestr_symm_eqOn ⟨x₀⟩ hz
    have hz' : z ∈ (chartAt E y).target := by rw [hx₀]; exact hz
    have h2 := c.subtypeRestr_symm_eqOn ⟨y⟩ (by rw [← hcy]; exact hz')
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2, ← hcy, hx₀]
  have hc₀y : c₀ y.1 = c y.1 := by
    have := congrArg (fun φ : OpenPartialHomeomorph U E => φ y) hx₀
    simpa [hcy] using this.symm
  have hev : (c ∘ c₀.symm) =ᶠ[𝓝 (c₀ y.1)] id := by
    have hmem : c₀ y.1 ∈ (c₀.subtypeRestr ⟨x₀⟩).target :=
      (c₀.subtypeRestr ⟨x₀⟩).map_source (by simpa using hyc₀)
    filter_upwards [(c₀.subtypeRestr ⟨x₀⟩).open_target.mem_nhds hmem] with z hz
    simp only [Function.comp_apply, id_eq]
    rw [← hsymm z hz]
    refine c.right_inv ?_
    have hz' : z ∈ (c.subtypeRestr ⟨y⟩).target := by rw [← hcy, hx₀]; exact hz
    simp only [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target] at hz'
    exact hz'.1
  have := sign_eq_of_eventuallyEq o (chart_mem_atlas E x₀.1) (chart_mem_atlas E y.1) hyc₀ hyc hev
  change 0 < o.sign c y.1 * o.sign c₀ y.1
  rw [this]
  have hu := o.unit c₀ (chart_mem_atlas E x₀.1) y.1 hyc₀
  nlinarith

/-- A restricted orientation has the constant sign of the ambient one. -/
theorem restrict_sign (o : Data E X) (U : TopologicalSpace.Opens X) (c : ℝ)
    (hc : ∀ e ∈ atlas E X, ∀ x ∈ e.source, o.sign e x=c) :
  ∀ e ∈ atlas E U, ∀ x ∈ e.source, (restrict o U).sign e x=c := by
  intro e he y hy
  obtain ⟨x, rfl, hs⟩ := restrictSign_atlas o U he y
  change restrictSign o U _ y = c
  rw [hs]
  exact hc _ (chart_mem_atlas E x.1) y.1 (by simpa using hy)

section Complex
variable {d : ℕ} {Z : Type v} [TopologicalSpace Z]

/-- The real determinant of the derivative of a transition of a complex atlas is positive. -/
private theorem complex_det_pos (A : _root_.ComplexGeometry.Atlas (Fin d → ℂ) Z) :
    letI := A.charts
    ∀ e ∈ atlas (Fin d → ℂ) Z, ∀ f ∈ atlas (Fin d → ℂ) Z, ∀ x ∈ e.source ∩ f.source,
      0 < LinearMap.det (fderiv ℝ (f ∘ e.symm) (e x)).toLinearMap := by
  let _ := A.charts
  have := A.manifold
  intro e he f hf x hx
  have hef := (HasGroupoid.compatible (G := contDiffGroupoid 1 𝓘(ℂ, Fin d → ℂ)) he hf).1
  have hfe := (HasGroupoid.compatible (G := contDiffGroupoid 1 𝓘(ℂ, Fin d → ℂ)) hf he).1
  simp only [contDiffPregroupoid, mfld_simps] at hef hfe
  have hm1 : e x ∈ e.target ∩ e.symm ⁻¹' f.source :=
    ⟨e.map_source hx.1, by simp only [mem_preimage, e.left_inv hx.1]; exact hx.2⟩
  have hm2 : f x ∈ f.target ∩ f.symm ⁻¹' e.source :=
    ⟨f.map_source hx.2, by simp only [mem_preimage, f.left_inv hx.2]; exact hx.1⟩
  have ho1 : IsOpen (e.target ∩ e.symm ⁻¹' f.source) := e.isOpen_inter_preimage_symm f.open_source
  have ho2 : IsOpen (f.target ∩ f.symm ⁻¹' e.source) := f.isOpen_inter_preimage_symm e.open_source
  have hd1 : DifferentiableAt ℂ (f ∘ e.symm) (e x) :=
    (hef.contDiffAt (ho1.mem_nhds hm1)).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℂ (e ∘ f.symm) (f x) :=
    (hfe.contDiffAt (ho2.mem_nhds hm2)).differentiableAt one_ne_zero
  have hpt : (f ∘ e.symm) (e x) = f x := by simp only [Function.comp_apply, e.left_inv hx.1]
  have hid : ((e ∘ f.symm) ∘ (f ∘ e.symm)) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [ho1.mem_nhds hm1] with z hz
    simp only [Function.comp_apply, id_eq, f.left_inv hz.2, e.right_inv hz.1]
  have hd2' : DifferentiableAt ℂ (e ∘ f.symm) ((f ∘ e.symm) (e x)) := by rw [hpt]; exact hd2
  have hcomp := fderiv_comp (e x) hd2' hd1
  rw [hid.fderiv_eq, fderiv_id] at hcomp
  have hdet : LinearMap.det (fderiv ℂ (f ∘ e.symm) (e x)).toLinearMap ≠ 0 := by
    intro h0
    have := congrArg (fun L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) => LinearMap.det L.toLinearMap) hcomp
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h0, mul_zero,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at this
    exact zero_ne_one this.symm
  rw [hd1.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.mpr hdet

/-- The orientation of a complex atlas: every chart has sign `+1`. -/
def complexOrientation (A : _root_.ComplexGeometry.Atlas (Fin d → ℂ) Z) :
  letI := A.charts
  Data (Fin d → ℂ) Z :=
  letI := A.charts
  { sign := fun _ _ => 1
    unit := fun _ _ _ _ => one_pow 2
    continuous := fun _ _ => continuousOn_const
    compatible := fun e he f hf x hx => by
      rw [mul_one, one_mul]
      exact complex_det_pos A e he f hf x hx }

/-- Every chart of a complex atlas has sign `+1`. -/
theorem complexOrientation_sign (A : _root_.ComplexGeometry.Atlas (Fin d → ℂ) Z) :
  letI := A.charts
  ∀ e ∈ atlas (Fin d → ℂ) Z, ∀ x ∈ e.source, (complexOrientation A).sign e x=1 :=
  fun _ _ _ _ => rfl
/-- A biholomorphism preserves the orientations of the two complex atlases. -/
theorem complexOrientation_preserving {Y' : Type w} [TopologicalSpace Y']
    (A : _root_.ComplexGeometry.Atlas (Fin d → ℂ) Z)
    (B : _root_.ComplexGeometry.Atlas (Fin d → ℂ) Y') (f : Z ≃ₜ Y')
    (hf : _root_.ComplexGeometry.Bihol A.charts B.charts f) :
    letI := A.charts
    letI := B.charts
    Preserving (complexOrientation A) (complexOrientation B) f := by
  let _ := A.charts
  let _ := B.charts
  have := A.manifold
  have := B.manifold
  intro x
  change 0 < 1 * _ * 1
  rw [one_mul, mul_one]
  set c := chartAt (Fin d → ℂ) x
  set e := chartAt (Fin d → ℂ) (f x)
  have hx : x ∈ c.source := mem_chart_source _ x
  have hy : f x ∈ e.source := mem_chart_source _ (f x)
  have hfx : f.symm (f x) = x := f.symm_apply_apply x
  have hF : DifferentiableAt ℂ (e ∘ f ∘ c.symm) (c x) :=
    (contDiffAt_chart_of_contMDiffAt (𝕜 := ℂ) (n := 1) (hf.1 x) x (f x) hx hy).differentiableAt
      one_ne_zero
  have hG : DifferentiableAt ℂ (c ∘ f.symm ∘ e.symm) (e (f x)) :=
    (contDiffAt_chart_of_contMDiffAt (𝕜 := ℂ) (n := 1) (hf.2 (f x)) (f x) x hy
      (by rw [hfx]; exact hx)).differentiableAt one_ne_zero
  have hpt : (e ∘ f ∘ c.symm) (c x) = e (f x) := by simp only [Function.comp_apply, c.left_inv hx]
  have hcs : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  have hfc : ContinuousAt (f ∘ c.symm) (c x) := by
    refine ContinuousAt.comp ?_ hcs
    rw [c.left_inv hx]
    exact f.continuous.continuousAt
  have hid : ((c ∘ f.symm ∘ e.symm) ∘ (e ∘ f ∘ c.symm)) =ᶠ[𝓝 (c x)] id := by
    have h2 : (f ∘ c.symm) ⁻¹' e.source ∈ 𝓝 (c x) := by
      apply hfc.preimage_mem_nhds
      simp only [Function.comp_apply, c.left_inv hx]
      exact e.open_source.mem_nhds hy
    filter_upwards [c.open_target.mem_nhds (c.map_source hx), h2] with z hz hz2
    simp only [mem_preimage, Function.comp_apply] at hz2
    simp only [Function.comp_apply, id_eq, e.left_inv hz2, f.symm_apply_apply, c.right_inv hz]
  have hG' : DifferentiableAt ℂ (c ∘ f.symm ∘ e.symm) ((e ∘ f ∘ c.symm) (c x)) := by
    rw [hpt]; exact hG
  have hcomp := fderiv_comp (c x) hG' hF
  rw [hid.fderiv_eq, fderiv_id] at hcomp
  have hdet : LinearMap.det (fderiv ℂ (e ∘ f ∘ c.symm) (c x)).toLinearMap ≠ 0 := by
    intro h0
    have := congrArg (fun L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) => LinearMap.det L.toLinearMap) hcomp
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h0, mul_zero,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at this
    exact one_ne_zero this
  rw [hF.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.mpr hdet
end Complex

section Gluing
variable {A : Type*} [TopologicalSpace A] [Nonempty A] [Nonempty X] [Nonempty Y]
variable [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y]
variable {e : A → X} {f : A → Y} (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)
variable (oX : Data E X) (oY : Data E Y)
variable (hs : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (_root_.Glue.transitionLR he f) (Set.range e))
variable (hsi : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (_root_.Glue.transitionRL hf e) (Set.range f))
variable (ho : ∀ x ∈ Set.range e,
  0 < oY.sign (chartAt E (_root_.Glue.transitionLR he f x)) (_root_.Glue.transitionLR he f x) *
    LinearMap.det (fderiv ℝ
      ((chartAt E (_root_.Glue.transitionLR he f x)) ∘ (_root_.Glue.transitionLR he f) ∘
        (chartAt E x).symm) (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x)

open _root_.Glue

omit [Nonempty X] [Nonempty Y] in
include hs ho in
/-- The transition from `X` to `Y` has the sign condition in any two charts. -/
private theorem transition_pos {x' : X} (hx' : x' ∈ Set.range e) (x : X) (y : Y)
    (hx : x' ∈ (chartAt E x).source) (hy : transitionLR he f x' ∈ (chartAt E y).source) :
    0 < oY.sign (chartAt E y) (transitionLR he f x') *
      LinearMap.det (fderiv ℝ ((chartAt E y) ∘ transitionLR he f ∘ (chartAt E x).symm)
        (chartAt E x x')).toLinearMap * oX.sign (chartAt E x) x' :=
  pos_of_chartAt oX oY ((hs x' hx').contMDiffAt (he.isOpen_range.mem_nhds hx')) (ho x' hx') x y hx hy

/-- Away from `range e` the transition `T` is inverted by the transition `T'`. -/
private theorem transitionRL_LR {x' : X} (hx' : x' ∈ Set.range e) :
    transitionRL hf e (transitionLR he f x') = x' := by
  obtain ⟨q, rfl⟩ := hx'
  rw [transitionLR_apply, transitionRL_apply]

private theorem transitionLR_mem {x' : X} (hx' : x' ∈ Set.range e) :
    transitionLR he f x' ∈ Set.range f := by
  obtain ⟨q, rfl⟩ := hx'
  rw [transitionLR_apply]
  exact ⟨q, rfl⟩

private theorem transitionLR_RL {y' : Y} (hy' : y' ∈ Set.range f) :
    transitionLR he f (transitionRL hf e y') = y' := by
  obtain ⟨q, rfl⟩ := hy'
  rw [transitionRL_apply, transitionLR_apply]

private theorem transitionRL_mem {y' : Y} (hy' : y' ∈ Set.range f) :
    transitionRL hf e y' ∈ Set.range e := by
  obtain ⟨q, rfl⟩ := hy'
  rw [transitionRL_apply]
  exact ⟨q, rfl⟩

include hs hsi ho in
/-- The transition from `Y` to `X` has the sign condition in any two charts. -/
private theorem transition_pos' {y' : Y} (hy' : y' ∈ Set.range f) (x : X) (y : Y)
    (hx : transitionRL hf e y' ∈ (chartAt E x).source) (hy : y' ∈ (chartAt E y).source) :
    0 < oX.sign (chartAt E x) (transitionRL hf e y') *
      LinearMap.det (fderiv ℝ ((chartAt E x) ∘ transitionRL hf e ∘ (chartAt E y).symm)
        (chartAt E y y')).toLinearMap * oY.sign (chartAt E y) y' := by
  set x' := transitionRL hf e y'
  have hx' : x' ∈ Set.range e := transitionRL_mem hf hy'
  have hTx' : transitionLR he f x' = y' := transitionLR_RL he hf hy'
  have hL := transition_pos he oX oY hs ho hx' x y hx (by rw [hTx']; exact hy)
  rw [hTx'] at hL
  set c := chartAt E x
  set d := chartAt E y
  set G := d ∘ transitionLR he f ∘ c.symm
  set H := c ∘ transitionRL hf e ∘ d.symm
  have hTs : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (transitionLR he f) x' :=
    (hs x' hx').contMDiffAt (he.isOpen_range.mem_nhds hx')
  have hT's : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (transitionRL hf e) y' :=
    (hsi y' hy').contMDiffAt (hf.isOpen_range.mem_nhds hy')
  have hG : DifferentiableAt ℝ G (c x') := by
    have h := contDiffAt_chart_of_contMDiffAt (n := ∞) hTs x y hx (by rw [hTx']; exact hy)
    exact h.differentiableAt (by simp)
  have hH : DifferentiableAt ℝ H (d y') :=
    (contDiffAt_chart_of_contMDiffAt (n := ∞) hT's y x hy hx).differentiableAt (by simp)
  have hGp : G (c x') = d y' := by simp only [G, Function.comp_apply, c.left_inv hx, hTx']
  have hcs : ContinuousAt c.symm (c x') := c.continuousAt_symm (c.map_source hx)
  have hcsp : c.symm (c x') = x' := c.left_inv hx
  have hTc : ContinuousAt (transitionLR he f ∘ c.symm) (c x') := by
    refine ContinuousAt.comp ?_ hcs
    rw [hcsp]
    exact hTs.continuousAt
  have hid : (H ∘ G) =ᶠ[𝓝 (c x')] id := by
    have h1 : c.symm ⁻¹' Set.range e ∈ 𝓝 (c x') := by
      apply hcs.preimage_mem_nhds; rw [hcsp]; exact he.isOpen_range.mem_nhds hx'
    have h2 : (transitionLR he f ∘ c.symm) ⁻¹' d.source ∈ 𝓝 (c x') := by
      apply hTc.preimage_mem_nhds
      simp only [Function.comp_apply, hcsp, hTx']
      exact d.open_source.mem_nhds hy
    filter_upwards [c.open_target.mem_nhds (c.map_source hx), h1, h2] with z hz hz1 hz2
    simp only [mem_preimage, Function.comp_apply] at hz1 hz2
    simp only [H, G, Function.comp_apply, id_eq]
    rw [d.left_inv hz2, transitionRL_LR he hf hz1, c.right_inv hz]
  have hH' : DifferentiableAt ℝ H (G (c x')) := by rw [hGp]; exact hH
  have hcomp := fderiv_comp (c x') hH' hG
  rw [hid.fderiv_eq, fderiv_id, hGp] at hcomp
  have hdet := congrArg (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap) hcomp
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.coe_id,
    LinearMap.det_id] at hdet
  change 0 < oX.sign c x' * LinearMap.det (fderiv ℝ H (d y')).toLinearMap * oY.sign d y'
  set a := LinearMap.det (fderiv ℝ H (d y')).toLinearMap
  set b := LinearMap.det (fderiv ℝ G (c x')).toLinearMap
  have ha : a ≠ 0 := by rintro h; rw [h, zero_mul] at hdet; exact one_ne_zero hdet
  have key : oX.sign c x' * a * oY.sign d y' = (oY.sign d y' * b * oX.sign c x') * (a^2) := by
    linear_combination (oX.sign c x' * a * oY.sign d y') * hdet
  rw [key]
  exact mul_pos hL (lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha)))

open Classical in
/-- The sign of a chart of the glued space: that of the chart of `X` or of `Y` it comes from. -/
private def gluedSign (z : OpenPartialHomeomorph (Glue e f) E) (w : Glue e f) : ℝ :=
  if h : ∃ x, z = chartL (E := E) he hf x then oX.sign (chartAt E h.choose) ((inlHomeo he hf).symm w)
  else if h' : ∃ y, z = chartR (E := E) he hf y then
    oY.sign (chartAt E h'.choose) ((inrHomeo he hf).symm w)
  else 1

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E Y] [Nonempty A] [Nonempty Y]
  [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y] in
/-- Two points of `X` with the same chart of the glued space have charts with the same
inverse. -/
private theorem chartL_eq_symm {x x₀ : X}
    (h : chartL (E := E) he hf x = chartL (E := E) he hf x₀) :
    ((chartAt E x).symm : E → X) = (chartAt E x₀).symm := by
  funext v
  have := congrArg (fun φ : OpenPartialHomeomorph (Glue e f) E => φ.symm v) h
  exact inl_injective he.injective hf.injective this

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X] [Nonempty A] [Nonempty X]
  [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y] in
/-- Two points of `Y` with the same chart of the glued space have charts with the same
inverse. -/
private theorem chartR_eq_symm {y y₀ : Y}
    (h : chartR (E := E) he hf y = chartR (E := E) he hf y₀) :
    ((chartAt E y).symm : E → Y) = (chartAt E y₀).symm := by
  funext v
  have := congrArg (fun φ : OpenPartialHomeomorph (Glue e f) E => φ.symm v) h
  exact inr_injective he.injective hf.injective this

omit [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y] in
private theorem gluedSign_chartL (x : X) (w : Glue e f)
    (hw : w ∈ (chartL (E := E) he hf x).source) :
    gluedSign he hf oX oY (chartL (E := E) he hf x) w =
      oX.sign (chartAt E x) ((inlHomeo he hf).symm w) := by
  classical
  have h : ∃ x', chartL (E := E) he hf x = chartL (E := E) he hf x' := ⟨x, rfl⟩
  simp only [gluedSign, dif_pos h]
  have hx := h.choose_spec
  have hw₀ : w ∈ (chartL (E := E) he hf h.choose).source := hx ▸ hw
  rw [mem_chartL_source_iff] at hw hw₀
  refine sign_eq_of_symm_eq oX (chartL_eq_symm he hf hx) ?_ hw.2 hw₀.2
  have := congrArg (fun φ : OpenPartialHomeomorph (Glue e f) E => φ.target) hx
  rwa [chartL_target, chartL_target] at this

include hs hsi ho in
private theorem gluedSign_chartR (y : Y) (w : Glue e f)
    (hw : w ∈ (chartR (E := E) he hf y).source) :
    gluedSign he hf oX oY (chartR (E := E) he hf y) w =
      oY.sign (chartAt E y) ((inrHomeo he hf).symm w) := by
  classical
  by_cases hL : ∃ x, chartR (E := E) he hf y = chartL (E := E) he hf x
  · simp only [gluedSign, dif_pos hL]
    set x₀ := hL.choose
    have hx₀ : chartR (E := E) he hf y = chartL (E := E) he hf x₀ := hL.choose_spec
    have hwL : w ∈ (chartL (E := E) he hf x₀).source := hx₀ ▸ hw
    rw [mem_chartR_source_iff] at hw
    rw [mem_chartL_source_iff] at hwL
    obtain ⟨y', rfl⟩ := hw.1
    simp only [inrHomeo_symm_inr] at hw ⊢
    have hy' : y' ∈ Set.range f := (inr_mem_range_inl_iff he hf y').mp hwL.1
    rw [inlHomeo_symm_inr he hf hy'] at hwL ⊢
    have hP := transition_pos' he hf oX oY hs hsi ho hy' x₀ y hwL.2 hw.2
    have hsymm : ∀ v, inr e f ((chartAt E y).symm v) = inl e f ((chartAt E x₀).symm v) := by
      intro v
      have := congrArg (fun φ : OpenPartialHomeomorph (Glue e f) E => φ.symm v) hx₀
      simpa only [chartR_symm_apply, chartL_symm_apply] using this
    have htarget : (chartAt E y).target = (chartAt E x₀).target := by
      have := congrArg (fun φ : OpenPartialHomeomorph (Glue e f) E => φ.target) hx₀
      rwa [chartR_target, chartL_target] at this
    have hcs : ContinuousAt (chartAt E y).symm (chartAt E y y') :=
      (chartAt E y).continuousAt_symm ((chartAt E y).map_source hw.2)
    have hid : ((chartAt E x₀) ∘ transitionRL hf e ∘ (chartAt E y).symm) =ᶠ[𝓝 (chartAt E y y')] id := by
      have h1 : (chartAt E y).symm ⁻¹' Set.range f ∈ 𝓝 (chartAt E y y') := by
        apply hcs.preimage_mem_nhds
        rw [(chartAt E y).left_inv hw.2]
        exact hf.isOpen_range.mem_nhds hy'
      filter_upwards [(chartAt E y).open_target.mem_nhds ((chartAt E y).map_source hw.2), h1]
        with v hv hv1
      simp only [Function.comp_apply, id_eq]
      have h2 := inlHomeo_symm_inr he hf hv1
      rw [hsymm v, inlHomeo_symm_inl] at h2
      rw [← h2]
      exact (chartAt E x₀).right_inv (htarget ▸ hv)
    rw [det_eq_one hid, mul_one] at hP
    exact eq_of_mul_pos (oX.unit _ (chart_mem_atlas E x₀) _ hwL.2)
      (oY.unit _ (chart_mem_atlas E y) _ hw.2) hP
  · have h : ∃ y', chartR (E := E) he hf y = chartR (E := E) he hf y' := ⟨y, rfl⟩
    simp only [gluedSign, dif_neg hL, dif_pos h]
    have hy := h.choose_spec
    have hw₀ : w ∈ (chartR (E := E) he hf h.choose).source := hy ▸ hw
    rw [mem_chartR_source_iff] at hw hw₀
    refine sign_eq_of_symm_eq oY (chartR_eq_symm he hf hy) ?_ hw.2 hw₀.2
    have := congrArg (fun φ : OpenPartialHomeomorph (Glue e f) E => φ.target) hy
    rwa [chartR_target, chartR_target] at this

omit [IsManifold (𝓘(ℝ,E)) ∞ X] [IsManifold (𝓘(ℝ,E)) ∞ Y] in
set_option linter.overlappingInstances false in
/-- The orientation of the glued space whose charts carry the signs of the two sides. -/
def gluedOrientation
    [hX : IsManifold (𝓘(ℝ,E)) ∞ X] [hY : IsManifold (𝓘(ℝ,E)) ∞ Y]
    (oX : Data E X) (oY : Data E Y)
    (hs : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (_root_.Glue.transitionLR he f) (Set.range e))
    (hsi : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (_root_.Glue.transitionRL hf e) (Set.range f))
    (ho : ∀ x ∈ Set.range e,
      0 < oY.sign (chartAt E (_root_.Glue.transitionLR he f x)) (_root_.Glue.transitionLR he f x) *
        LinearMap.det (fderiv ℝ
          ((chartAt E (_root_.Glue.transitionLR he f x)) ∘ (_root_.Glue.transitionLR he f) ∘
            (chartAt E x).symm) (chartAt E x x)).toLinearMap * oX.sign (chartAt E x) x) :
  letI := _root_.Glue.chartedSpace (E := E) he hf
  Data E (_root_.Glue e f) :=
  letI := _root_.Glue.chartedSpace (E := E) he hf
  { sign := gluedSign he hf oX oY
    unit := by
      rintro φ (⟨x, rfl⟩ | ⟨y, rfl⟩) w hw
      · rw [gluedSign_chartL he hf oX oY x w hw]
        rw [mem_chartL_source_iff] at hw
        exact oX.unit _ (chart_mem_atlas E x) _ hw.2
      · rw [gluedSign_chartR he hf oX oY hs hsi ho y w hw]
        rw [mem_chartR_source_iff] at hw
        exact oY.unit _ (chart_mem_atlas E y) _ hw.2
    continuous := by
      rintro φ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · refine ContinuousOn.congr ?_ (fun w hw => gluedSign_chartL he hf oX oY x w hw)
        refine (oX.continuous _ (chart_mem_atlas E x)).comp
          ((inlHomeo he hf).continuousOn_symm.mono ?_) ?_
        · intro w hw; rw [mem_chartL_source_iff] at hw; simpa using hw.1
        · intro w hw; rw [mem_chartL_source_iff] at hw; exact hw.2
      · refine ContinuousOn.congr ?_ (fun w hw => gluedSign_chartR he hf oX oY hs hsi ho y w hw)
        refine (oY.continuous _ (chart_mem_atlas E y)).comp
          ((inrHomeo he hf).continuousOn_symm.mono ?_) ?_
        · intro w hw; rw [mem_chartR_source_iff] at hw; simpa using hw.1
        · intro w hw; rw [mem_chartR_source_iff] at hw; exact hw.2
    compatible := by
      rintro φ (⟨x₁, rfl⟩ | ⟨y₁, rfl⟩) ψ (⟨x₂, rfl⟩ | ⟨y₂, rfl⟩) w ⟨hw₁, hw₂⟩
      · rw [gluedSign_chartL he hf oX oY x₁ w hw₁, gluedSign_chartL he hf oX oY x₂ w hw₂]
        have hfun : (chartL (E := E) he hf x₂) ∘ (chartL (E := E) he hf x₁).symm =
            (chartAt E x₂) ∘ (chartAt E x₁).symm := by
          funext v
          simp only [Function.comp_apply, chartL_apply, chartL_symm_apply, inlHomeo_symm_inl]
        rw [hfun, chartL_apply]
        rw [mem_chartL_source_iff] at hw₁ hw₂
        exact oX.compatible _ (chart_mem_atlas E x₁) _ (chart_mem_atlas E x₂) _ ⟨hw₁.2, hw₂.2⟩
      · rw [gluedSign_chartL he hf oX oY x₁ w hw₁, gluedSign_chartR he hf oX oY hs hsi ho y₂ w hw₂]
        rw [mem_chartL_source_iff] at hw₁
        rw [mem_chartR_source_iff] at hw₂
        obtain ⟨x', rfl⟩ := hw₁.1
        simp only [inlHomeo_symm_inl] at hw₁ ⊢
        have hx' : x' ∈ Set.range e := (inl_mem_range_inr_iff he hf x').mp hw₂.1
        rw [inrHomeo_symm_inl he hf hx'] at hw₂ ⊢
        have hcs : ContinuousAt (chartAt E x₁).symm (chartAt E x₁ x') :=
          (chartAt E x₁).continuousAt_symm ((chartAt E x₁).map_source hw₁.2)
        have heq : ((chartR (E := E) he hf y₂) ∘ (chartL (E := E) he hf x₁).symm) =ᶠ[𝓝
            (chartL (E := E) he hf x₁ (inl e f x'))]
            (chartAt E y₂) ∘ transitionLR he f ∘ (chartAt E x₁).symm := by
          rw [chartL_apply, inlHomeo_symm_inl]
          have h1 : (chartAt E x₁).symm ⁻¹' Set.range e ∈ 𝓝 (chartAt E x₁ x') := by
            apply hcs.preimage_mem_nhds
            rw [(chartAt E x₁).left_inv hw₁.2]
            exact he.isOpen_range.mem_nhds hx'
          filter_upwards [h1] with v hv
          simp only [Function.comp_apply, chartR_apply, chartL_symm_apply]
          rw [inrHomeo_symm_inl he hf hv]
        rw [heq.fderiv_eq, chartL_apply, inlHomeo_symm_inl]
        exact transition_pos he oX oY hs ho hx' x₁ y₂ hw₁.2 hw₂.2
      · rw [gluedSign_chartR he hf oX oY hs hsi ho y₁ w hw₁, gluedSign_chartL he hf oX oY x₂ w hw₂]
        rw [mem_chartR_source_iff] at hw₁
        rw [mem_chartL_source_iff] at hw₂
        obtain ⟨y', rfl⟩ := hw₁.1
        simp only [inrHomeo_symm_inr] at hw₁ ⊢
        have hy' : y' ∈ Set.range f := (inr_mem_range_inl_iff he hf y').mp hw₂.1
        rw [inlHomeo_symm_inr he hf hy'] at hw₂ ⊢
        have hcs : ContinuousAt (chartAt E y₁).symm (chartAt E y₁ y') :=
          (chartAt E y₁).continuousAt_symm ((chartAt E y₁).map_source hw₁.2)
        have heq : ((chartL (E := E) he hf x₂) ∘ (chartR (E := E) he hf y₁).symm) =ᶠ[𝓝
            (chartR (E := E) he hf y₁ (inr e f y'))]
            (chartAt E x₂) ∘ transitionRL hf e ∘ (chartAt E y₁).symm := by
          rw [chartR_apply, inrHomeo_symm_inr]
          have h1 : (chartAt E y₁).symm ⁻¹' Set.range f ∈ 𝓝 (chartAt E y₁ y') := by
            apply hcs.preimage_mem_nhds
            rw [(chartAt E y₁).left_inv hw₁.2]
            exact hf.isOpen_range.mem_nhds hy'
          filter_upwards [h1] with v hv
          simp only [Function.comp_apply, chartL_apply, chartR_symm_apply]
          rw [inlHomeo_symm_inr he hf hv]
        rw [heq.fderiv_eq, chartR_apply, inrHomeo_symm_inr]
        exact transition_pos' he hf oX oY hs hsi ho hy' x₂ y₁ hw₂.2 hw₁.2
      · rw [gluedSign_chartR he hf oX oY hs hsi ho y₁ w hw₁,
          gluedSign_chartR he hf oX oY hs hsi ho y₂ w hw₂]
        have hfun : (chartR (E := E) he hf y₂) ∘ (chartR (E := E) he hf y₁).symm =
            (chartAt E y₂) ∘ (chartAt E y₁).symm := by
          funext v
          simp only [Function.comp_apply, chartR_apply, chartR_symm_apply, inrHomeo_symm_inr]
        rw [hfun, chartR_apply]
        rw [mem_chartR_source_iff] at hw₁ hw₂
        exact oY.compatible _ (chart_mem_atlas E y₁) _ (chart_mem_atlas E y₂) _ ⟨hw₁.2, hw₂.2⟩ }

include hs hsi ho in
/-- Both inclusions preserve the glued orientation. -/
theorem gluedOrientation_inclusions :
  letI := _root_.Glue.chartedSpace (E := E) he hf
  Preserving oX (gluedOrientation he hf oX oY hs hsi ho) (_root_.Glue.inl e f) ∧
  Preserving oY (gluedOrientation he hf oX oY hs hsi ho) (_root_.Glue.inr e f) := by
  classical
  let _ := _root_.Glue.chartedSpace (E := E) he hf
  constructor
  · intro x
    have hc : chartAt E (inl e f x) = chartL (E := E) he hf x := by
      change (if h : ∃ x', inl e f x' = inl e f x then chartL (E := E) he hf h.choose
        else chartR (E := E) he hf ((exists_rep (inl e f x)).resolve_left h).choose) = _
      have h : ∃ x', inl e f x' = inl e f x := ⟨x, rfl⟩
      rw [dif_pos h]
      congr 1
      exact inl_injective he.injective hf.injective h.choose_spec
    have hsrc : inl e f x ∈ (chartL (E := E) he hf x).source := by
      rw [inl_mem_chartL_source_iff]; exact mem_chart_source E x
    change 0 < gluedSign he hf oX oY _ _ * _ * _
    rw [hc, gluedSign_chartL he hf oX oY x _ hsrc, inlHomeo_symm_inl]
    have hid : ((chartL (E := E) he hf x) ∘ inl e f ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)] id := by
      filter_upwards [(chartAt E x).open_target.mem_nhds ((chartAt E x).map_source
        (mem_chart_source E x))] with v hv
      simp only [Function.comp_apply, chartL_apply, inlHomeo_symm_inl, id_eq]
      exact (chartAt E x).right_inv hv
    rw [det_eq_one hid, mul_one]
    have hu := oX.unit _ (chart_mem_atlas E x) x (mem_chart_source E x)
    nlinarith
  · intro y
    change 0 < gluedSign he hf oX oY (chartAt E (inr e f y)) (inr e f y) * _ * _
    by_cases hL : ∃ x', inl e f x' = inr e f y
    · have hc : chartAt E (inr e f y) = chartL (E := E) he hf hL.choose := by
        change (if h : ∃ x', inl e f x' = inr e f y then chartL (E := E) he hf h.choose
          else chartR (E := E) he hf ((exists_rep (inr e f y)).resolve_left h).choose) = _
        rw [dif_pos hL]
      set x₀ := hL.choose
      have hx₀ : inl e f x₀ = inr e f y := hL.choose_spec
      have hy : y ∈ Set.range f := (inr_mem_range_inl_iff he hf y).mp ⟨x₀, hx₀⟩
      have hx₀' : x₀ = transitionRL hf e y := by
        have := inlHomeo_symm_inr he hf hy
        rwa [← hx₀, inlHomeo_symm_inl] at this
      have hsrc : inr e f y ∈ (chartL (E := E) he hf x₀).source := by
        rw [← hx₀, inl_mem_chartL_source_iff]; exact mem_chart_source E x₀
      rw [hc, gluedSign_chartL he hf oX oY x₀ _ hsrc, inlHomeo_symm_inr he hf hy]
      have hcs : ContinuousAt (chartAt E y).symm (chartAt E y y) :=
        (chartAt E y).continuousAt_symm ((chartAt E y).map_source (mem_chart_source E y))
      have heq : ((chartL (E := E) he hf x₀) ∘ inr e f ∘ (chartAt E y).symm) =ᶠ[𝓝 (chartAt E y y)]
          (chartAt E x₀) ∘ transitionRL hf e ∘ (chartAt E y).symm := by
        have h1 : (chartAt E y).symm ⁻¹' Set.range f ∈ 𝓝 (chartAt E y y) := by
          apply hcs.preimage_mem_nhds
          rw [(chartAt E y).left_inv (mem_chart_source E y)]
          exact hf.isOpen_range.mem_nhds hy
        filter_upwards [h1] with v hv
        simp only [Function.comp_apply, chartL_apply]
        rw [inlHomeo_symm_inr he hf hv]
      rw [heq.fderiv_eq]
      refine transition_pos' he hf oX oY hs hsi ho hy x₀ y ?_ (mem_chart_source E y)
      rw [← hx₀']; exact mem_chart_source E x₀
    · have hc : chartAt E (inr e f y) = chartR (E := E) he hf y := by
        change (if h : ∃ x', inl e f x' = inr e f y then chartL (E := E) he hf h.choose
          else chartR (E := E) he hf ((exists_rep (inr e f y)).resolve_left h).choose) = _
        rw [dif_neg hL]
        congr 1
        exact inr_injective he.injective hf.injective
          ((exists_rep (inr e f y)).resolve_left hL).choose_spec.2
      have hsrc : inr e f y ∈ (chartR (E := E) he hf y).source := by
        rw [inr_mem_chartR_source_iff]; exact mem_chart_source E y
      rw [hc, gluedSign_chartR he hf oX oY hs hsi ho y _ hsrc, inrHomeo_symm_inr]
      have hid : ((chartR (E := E) he hf y) ∘ inr e f ∘ (chartAt E y).symm) =ᶠ[𝓝 (chartAt E y y)]
          id := by
        filter_upwards [(chartAt E y).open_target.mem_nhds ((chartAt E y).map_source
          (mem_chart_source E y))] with v hv
        simp only [Function.comp_apply, chartR_apply, inrHomeo_symm_inr, id_eq]
        exact (chartAt E y).right_inv hv
      rw [det_eq_one hid, mul_one]
      have hu := oY.unit _ (chart_mem_atlas E y) y (mem_chart_source E y)
      nlinarith

include hs hsi ho in
/-- The glued orientation carries the signs of `X` on the charts from `X` and those of `Y` on the
charts from `Y`. -/
theorem gluedOrientation_signs :
  letI := _root_.Glue.chartedSpace (E := E) he hf
  (∀ x z, z ∈ (_root_.Glue.chartL (E := E) he hf x).source →
    (gluedOrientation he hf oX oY hs hsi ho).sign (_root_.Glue.chartL (E := E) he hf x) z =
      oX.sign (chartAt E x) ((_root_.Glue.inlHomeo he hf).symm z)) ∧
  ∀ y z, z ∈ (_root_.Glue.chartR (E := E) he hf y).source →
    (gluedOrientation he hf oX oY hs hsi ho).sign (_root_.Glue.chartR (E := E) he hf y) z =
      oY.sign (chartAt E y) ((_root_.Glue.inrHomeo he hf).symm z) :=
  ⟨fun x z hz => gluedSign_chartL he hf oX oY x z hz,
    fun y z hz => gluedSign_chartR he hf oX oY hs hsi ho y z hz⟩
end Gluing
end SmoothOrientation
