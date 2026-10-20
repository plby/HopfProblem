/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.OrientedManifold
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Radial parametrization of a convex polytope

Let `Q = b + L(T)` where `L : ℝᵏ → E` is a linear isometry and
`T = {z | λⱼ(L z) ≤ aⱼ for all j}` with `aⱼ > 0`. If `Q` is bounded, the gauge
`γ(y) = maxⱼ λⱼ(y)/aⱼ` is positive on `L z` for `z ≠ 0`, and
`h(z) = b + (‖z‖ / γ(L z)) • L z` is a homeomorphism from the closed unit ball onto `Q`, with
`h(0) = b` and `h(t ω) = b + t r(ω) L ω` for `r(ω) = 1 / γ(L ω)`. The same radial rescaling
`x ↦ (‖x‖_∞ / ‖x‖₂) x` identifies the unit balls of the sup norm and the Euclidean norm.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Metric
open scoped BigOperators

namespace PolytopeRadial

set_option linter.unusedVariables false in
/-- The polytope `b + {L z | λⱼ(L z) ≤ aⱼ}`. -/
def polytope {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {ι : Type v} [Fintype ι] [Nonempty ι]
    (b : E) (L : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E)
    (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (ha : ∀ j, 0 < a j) : Set E :=
  {x | x-b ∈ LinearMap.range L.toLinearMap ∧ ∀ j, f j (x-b) ≤ a j}

set_option linter.unusedVariables false in
/-- The terminal radius `r(ω) = 1 / maxⱼ (λⱼ(L ω) / aⱼ)`. -/
def radius {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {ι : Type v} [Fintype ι] [Nonempty ι]
    (b : E) (L : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E)
    (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (ha : ∀ j, 0 < a j) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (fun j => f j (L ω.val) / a j))⁻¹

section Gauge

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {ι : Type v} [Fintype ι] [Nonempty ι]

/-- The gauge `γ(y) = maxⱼ λⱼ(y) / aⱼ`. -/
def gaugeFn (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (y : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => f j y / a j)

theorem le_gaugeFn (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (y : E) (j : ι) : f j y / a j ≤ gaugeFn f a y :=
  Finset.le_sup' (fun j => f j y / a j) (Finset.mem_univ j)

theorem gaugeFn_smul (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (y : E) :
    gaugeFn f a (c • y) = c * gaugeFn f a y := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_gaugeFn f a y j) hc
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => f j y / a j)
    rw [gaugeFn, hj]
    refine le_trans (le_of_eq ?_) (le_gaugeFn f a (c • y) j)
    rw [map_smul, smul_eq_mul, mul_div_assoc]

theorem gaugeFn_zero (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) : gaugeFn f a 0 = 0 := by
  have := gaugeFn_smul f a (le_refl 0) (0 : E)
  rwa [zero_smul, zero_mul] at this

theorem continuous_gaugeFn (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) : Continuous (gaugeFn f a) :=
  Continuous.finset_sup'_apply _ fun j _ => (f j).continuous.div_const _

theorem gaugeFn_le_one_iff (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (ha : ∀ j, 0 < a j) (y : E) :
    gaugeFn f a y ≤ 1 ↔ ∀ j, f j y ≤ a j := by
  rw [gaugeFn, Finset.sup'_le_iff]
  exact ⟨fun h j => (div_le_one (ha j)).mp (h j (Finset.mem_univ j)),
    fun h j _ => (div_le_one (ha j)).mpr (h j)⟩

theorem le_mul_gaugeFn (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (ha : ∀ j, 0 < a j) (y : E) (j : ι) :
    f j y ≤ a j * gaugeFn f a y := by
  have := le_gaugeFn f a y j
  rw [div_le_iff₀ (ha j)] at this
  linarith

end Gauge

section Radial

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {ι : Type v} [Fintype ι] [Nonempty ι]
    (b : E) (L : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E)
    (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (ha : ∀ j, 0 < a j)

theorem mem_polytope_of (z : EuclideanSpace ℝ (Fin k)) (hz : ∀ j, f j (L z) ≤ a j) :
    b + L z ∈ polytope b L f a ha := by
  refine ⟨?_, fun j => ?_⟩
  · rw [add_sub_cancel_left]
    exact ⟨z, rfl⟩
  · rw [add_sub_cancel_left]
    exact hz j

include ha in
/-- On a bounded polytope the gauge is positive in every nonzero direction. -/
theorem gaugeFn_pos (hbounded : Bornology.IsBounded (polytope b L f a ha))
    {z : EuclideanSpace ℝ (Fin k)} (hz : z ≠ 0) : 0 < gaugeFn f a (L z) := by
  by_contra hneg
  push Not at hneg
  obtain ⟨R, hR⟩ := hbounded.subset_closedBall b
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set t : ℝ := (|R| + 1) / ‖z‖
  have ht : 0 ≤ t := div_nonneg (by positivity) hzn.le
  have hmem : b + L (t • z) ∈ polytope b L f a ha := by
    refine mem_polytope_of b L f a ha _ fun j => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    have h1 := le_mul_gaugeFn f a ha (L z) j
    have h2 : f j (L z) ≤ 0 := le_trans h1 (mul_nonpos_of_nonneg_of_nonpos (ha j).le hneg)
    nlinarith [ha j]
  have := hR hmem
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, LinearIsometry.norm_map, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ht, div_mul_cancel₀ _ hzn.ne'] at this
  linarith [le_abs_self R]

/-- The forward radial map `z ↦ b + (‖z‖ / γ(L z)) • L z`. -/
def radialFun (z : EuclideanSpace ℝ (Fin k)) : E :=
  b + (‖z‖ / gaugeFn f a (L z)) • L z

theorem radialFun_mem (hbounded : Bornology.IsBounded (polytope b L f a ha))
    (z : EuclideanSpace ℝ (Fin k)) (hz : ‖z‖ ≤ 1) : radialFun b L f a z ∈ polytope b L f a ha := by
  rw [radialFun, ← map_smul]
  refine mem_polytope_of b L f a ha _ fun j => ?_
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [(ha j).le]
  · have hg := gaugeFn_pos b L f a ha hbounded hz0
    rw [map_smul, map_smul, smul_eq_mul]
    have h1 := le_mul_gaugeFn f a ha (L z) j
    have h2 : 0 ≤ ‖z‖ / gaugeFn f a (L z) := div_nonneg (norm_nonneg _) hg.le
    calc ‖z‖ / gaugeFn f a (L z) * (f j) (L z) ≤ ‖z‖ / gaugeFn f a (L z) * (a j * gaugeFn f a (L z)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = ‖z‖ * a j := by field_simp
      _ ≤ a j := by nlinarith [ha j]

/-- The direction part `L z / γ(L z)` of the radial map lies in `Q - b`. -/
theorem radial_direction_mem (hbounded : Bornology.IsBounded (polytope b L f a ha))
    {z : EuclideanSpace ℝ (Fin k)} (hz : z ≠ 0) :
    b + L ((gaugeFn f a (L z))⁻¹ • z) ∈ polytope b L f a ha := by
  have hg := gaugeFn_pos b L f a ha hbounded hz
  refine mem_polytope_of b L f a ha _ fun j => ?_
  rw [map_smul, map_smul, smul_eq_mul, inv_mul_le_iff₀ hg, mul_comm]
  exact le_mul_gaugeFn f a ha (L z) j

theorem continuous_radialFun (hbounded : Bornology.IsBounded (polytope b L f a ha)) :
    Continuous (radialFun b L f a) := by
  obtain ⟨R, hR⟩ := hbounded.subset_closedBall b
  refine continuous_iff_continuousAt.mpr fun z0 => ?_
  rcases eq_or_ne z0 0 with rfl | hz0
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hb : radialFun b L f a 0 = b := by simp [radialFun]
    rw [hb]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun z => |R| * ‖z‖) (fun z => ?_) ?_
    · rcases eq_or_ne z 0 with rfl | hz
      · simp [radialFun]
      · have hd := hR (radial_direction_mem b L f a ha hbounded hz)
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hd
        have he : radialFun b L f a z - b = ‖z‖ • L ((gaugeFn f a (L z))⁻¹ • z) := by
          rw [radialFun, add_sub_cancel_left, map_smul, smul_smul, div_eq_mul_inv]
        rw [he, norm_smul, norm_norm, mul_comm]
        exact mul_le_mul_of_nonneg_right (hd.trans (le_abs_self R)) (norm_nonneg _)
    · have : Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin k) => |R| * ‖z‖) (nhds 0) (nhds (|R| * ‖(0 : EuclideanSpace ℝ (Fin k))‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      simpa using this
  · have hg := gaugeFn_pos b L f a ha hbounded hz0
    exact (continuousAt_const.add ((continuous_norm.continuousAt.div
      ((continuous_gaugeFn f a).comp L.continuous).continuousAt hg.ne').smul
      L.continuous.continuousAt))

/-- The preimage `L⁻¹(y - b)`. -/
def radialW (y : polytope b L f a ha) : EuclideanSpace ℝ (Fin k) :=
  L.equivRange.symm ⟨y.val - b, y.property.1⟩

/-- The inverse radial map `y ↦ (γ(y - b) / ‖y - b‖) • L⁻¹(y - b)`. -/
def radialInv (y : polytope b L f a ha) : EuclideanSpace ℝ (Fin k) :=
  (gaugeFn f a (y.val - b) / ‖y.val - b‖) • radialW b L f a ha y

theorem L_equivRange_symm (w : LinearMap.range L.toLinearMap) : L (L.equivRange.symm w) = w := by
  have := L.equivRange_apply_coe (L.equivRange.symm w)
  rw [LinearIsometryEquiv.apply_symm_apply] at this
  exact this.symm

theorem norm_equivRange_symm (w : LinearMap.range L.toLinearMap) :
    ‖L.equivRange.symm w‖ = ‖(w : E)‖ := by
  rw [← L_equivRange_symm L w, LinearIsometry.norm_map]

theorem L_radialW (y : polytope b L f a ha) : L (radialW b L f a ha y) = y.val - b :=
  L_equivRange_symm L _

theorem norm_radialW (y : polytope b L f a ha) : ‖radialW b L f a ha y‖ = ‖y.val - b‖ :=
  norm_equivRange_symm L _

theorem continuous_radialW : Continuous (radialW b L f a ha) := by
  have h1 : Continuous fun y : polytope b L f a ha =>
      (⟨y.val - b, y.property.1⟩ : LinearMap.range L.toLinearMap) :=
    (continuous_subtype_val.sub continuous_const).subtype_mk _
  exact L.equivRange.symm.continuous.comp h1

theorem norm_radialInv (y : polytope b L f a ha) :
    ‖radialInv b L f a ha y‖ = |gaugeFn f a (y.val - b)| := by
  rw [radialInv, norm_smul, norm_radialW, Real.norm_eq_abs, abs_div, abs_norm]
  rcases eq_or_ne (y.val - b) 0 with h | h
  · simp [h, gaugeFn_zero]
  · exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)

theorem continuous_radialInv : Continuous (radialInv b L f a ha) := by
  refine continuous_iff_continuousAt.mpr fun y0 => ?_
  have hsub : Continuous fun y : polytope b L f a ha => y.val - b :=
    continuous_subtype_val.sub continuous_const
  rcases eq_or_ne (y0.val - b) 0 with h0 | h0
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hval : radialInv b L f a ha y0 = 0 := by
      rw [radialInv, h0, norm_zero, div_zero, zero_smul]
    rw [hval]
    simp only [sub_zero]
    have hle : ∀ y : polytope b L f a ha, ‖radialInv b L f a ha y‖ ≤ |gaugeFn f a (y.val - b)| :=
      fun y => (norm_radialInv b L f a ha y).le
    have hc : Continuous fun y : polytope b L f a ha => |gaugeFn f a (y.val - b)| :=
      ((continuous_gaugeFn f a).comp hsub).abs
    have h1 := hc.tendsto y0
    have h2 : |gaugeFn f a (y0.val - b)| = 0 := by rw [h0, gaugeFn_zero, abs_zero]
    rw [h2] at h1
    exact squeeze_zero (fun y => norm_nonneg _) hle h1
  · exact ((((continuous_gaugeFn f a).comp hsub).continuousAt.div
      (hsub.norm.continuousAt) (norm_ne_zero_iff.mpr h0)).smul
      (continuous_radialW b L f a ha).continuousAt)

end Radial

/-- The radial homeomorphism from the closed unit ball onto a bounded polytope. -/
def radialHomeomorph {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {ι : Type v} [Fintype ι] [Nonempty ι]
    (b : E) (L : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E)
    (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (ha : ∀ j, 0 < a j) (hbounded : Bornology.IsBounded (polytope b L f a ha)) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ≃ₜ polytope b L f a ha where
  toFun z := ⟨radialFun b L f a z.val, radialFun_mem b L f a ha hbounded z.val
    (by have := z.property; rwa [mem_closedBall, dist_zero_right] at this)⟩
  invFun y := ⟨radialInv b L f a ha y, by
    rw [mem_closedBall, dist_zero_right, norm_radialInv]
    have h1 := (gaugeFn_le_one_iff f a ha (y.val - b)).mpr y.property.2
    rcases eq_or_ne (y.val - b) 0 with h | h
    · simp [h, gaugeFn_zero]
    · obtain ⟨w, hw⟩ := y.property.1
      have hw0 : w ≠ 0 := by rintro rfl; exact h (by rw [← hw]; simp)
      have hg := gaugeFn_pos b L f a ha hbounded hw0
      change 0 < gaugeFn f a (L w) at hg
      rw [show L w = y.val - b from hw] at hg
      rw [abs_of_pos hg]
      exact h1⟩
  left_inv z := by
    apply Subtype.ext
    rcases eq_or_ne z.val 0 with hz | hz
    · simp [radialInv, radialFun, hz, gaugeFn_zero]
    · have hg := gaugeFn_pos b L f a ha hbounded hz
      set c := ‖z.val‖ / gaugeFn f a (L z.val)
      have hc : 0 < c := div_pos (norm_pos_iff.mpr hz) hg
      show radialInv b L f a ha ⟨radialFun b L f a z.val, _⟩ = z.val
      have hsub : radialFun b L f a z.val - b = L (c • z.val) := by
        rw [radialFun, add_sub_cancel_left, map_smul]
      have hsymm : ∀ hy, radialW b L f a ha ⟨radialFun b L f a z.val, hy⟩ = c • z.val := by
        intro hy
        apply L.injective
        rw [L_radialW]
        exact hsub
      rw [radialInv, hsymm]
      simp only
      rw [hsub, map_smul, gaugeFn_smul f a hc.le, norm_smul, LinearIsometry.norm_map,
        Real.norm_eq_abs, abs_of_pos hc, smul_smul]
      have : c * gaugeFn f a (L z.val) = ‖z.val‖ := by
        simp only [c]; field_simp
      rw [this, div_mul_eq_mul_div]
      have hzn : 0 < ‖z.val‖ := norm_pos_iff.mpr hz
      rw [show ‖z.val‖ * c / (c * ‖z.val‖) = 1 by field_simp, one_smul]
  right_inv y := by
    apply Subtype.ext
    rcases eq_or_ne (y.val - b) 0 with h | h
    · have hy : radialInv b L f a ha y = 0 := by
        rw [radialInv, h, norm_zero, div_zero, zero_smul]
      show radialFun b L f a (radialInv b L f a ha y) = y.val
      rw [hy, radialFun]
      simp only [norm_zero, map_zero, smul_zero, add_zero]
      exact (sub_eq_zero.mp h).symm
    · set w := radialW b L f a ha y
      have hLw : L w = y.val - b := L_radialW b L f a ha y
      have hw0 : w ≠ 0 := by rintro hw; rw [hw, map_zero] at hLw; exact h hLw.symm
      have hg := gaugeFn_pos b L f a ha hbounded hw0
      rw [hLw] at hg
      set d := gaugeFn f a (y.val - b) / ‖y.val - b‖
      have hd : 0 < d := div_pos hg (norm_pos_iff.mpr h)
      show radialFun b L f a (d • w) = y.val
      rw [radialFun, map_smul, hLw, gaugeFn_smul f a hd.le, norm_smul, Real.norm_eq_abs, abs_of_pos hd,
        norm_radialW, smul_smul]
      have : d * ‖y.val - b‖ / (d * gaugeFn f a (y.val - b)) * d = 1 := by
        simp only [d]; field_simp
      rw [this, one_smul, add_sub_cancel]
  continuous_toFun := ((continuous_radialFun b L f a ha hbounded).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_radialInv b L f a ha).subtype_mk _

theorem radialHomeomorph_zero {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {ι : Type v} [Fintype ι] [Nonempty ι]
    (b : E) (L : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E)
    (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (ha : ∀ j, 0 < a j) (hbounded : Bornology.IsBounded (polytope b L f a ha))
    (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) (hz : z.val=0) :
    (radialHomeomorph b L f a ha hbounded z).val=b := by
  show radialFun b L f a z.val = b
  simp [radialFun, hz]

theorem radialHomeomorph_ray {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {ι : Type v} [Fintype ι] [Nonempty ι]
    (b : E) (L : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E)
    (f : ι → E →L[ℝ] ℝ) (a : ι → ℝ) (ha : ∀ j, 0 < a j) (hbounded : Bornology.IsBounded (polytope b L f a ha))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (t : ℝ) (ht : 0<t ∧ t≤1)
    (hmem : t • ω.val ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (radialHomeomorph b L f a ha hbounded ⟨t • ω.val,hmem⟩).val = b+(t*radius b L f a ha ω) • L ω.val := by
  show radialFun b L f a (t • ω.val) = _
  have hω : ‖ω.val‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
  have hω0 : ω.val ≠ 0 := by rintro h; rw [h, norm_zero] at hω; exact zero_ne_one hω
  have hg := gaugeFn_pos b L f a ha hbounded hω0
  rw [radialFun, map_smul, gaugeFn_smul f a ht.1.le, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hω,
    mul_one, smul_smul, radius]
  congr 2
  change t / (t * gaugeFn f a (L ω.val)) * t = t * (gaugeFn f a (L ω.val))⁻¹
  field_simp

/-! ### The sup-norm and Euclidean unit balls -/

/-- The radial map `x ↦ (‖x‖_∞ / ‖x‖₂) • x` from `Fin k → ℝ` to `EuclideanSpace ℝ (Fin k)`. -/
def ballFun (k : ℕ) (x : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) :=
  (‖x‖ / ‖(WithLp.equiv 2 (Fin k → ℝ)).symm x‖) • (WithLp.equiv 2 (Fin k → ℝ)).symm x

/-- The inverse radial map `y ↦ (‖y‖₂ / ‖y‖_∞) • y`. -/
def ballInv (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) : Fin k → ℝ :=
  (‖y‖ / ‖WithLp.equiv 2 (Fin k → ℝ) y‖) • WithLp.equiv 2 (Fin k → ℝ) y

theorem equiv_symm_ne_zero {k : ℕ} {x : Fin k → ℝ} (hx : x ≠ 0) :
    (WithLp.equiv 2 (Fin k → ℝ)).symm x ≠ 0 := by
  intro h
  apply hx
  have := congrArg (WithLp.equiv 2 (Fin k → ℝ)) h
  simpa using this

theorem equiv_ne_zero {k : ℕ} {y : EuclideanSpace ℝ (Fin k)} (hy : y ≠ 0) :
    WithLp.equiv 2 (Fin k → ℝ) y ≠ 0 := by
  intro h
  apply hy
  have := congrArg (WithLp.equiv 2 (Fin k → ℝ)).symm h
  simpa using this

theorem norm_ballFun (k : ℕ) (x : Fin k → ℝ) : ‖ballFun k x‖ = ‖x‖ := by
  rw [ballFun, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, abs_norm]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (equiv_symm_ne_zero hx))

theorem norm_ballInv (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) : ‖ballInv k y‖ = ‖y‖ := by
  rw [ballInv, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, abs_norm]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (equiv_ne_zero hy))

theorem continuous_ballFun (k : ℕ) : Continuous (ballFun k) := by
  have he : Continuous fun x : Fin k → ℝ => (WithLp.equiv 2 (Fin k → ℝ)).symm x :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous
  refine continuous_iff_continuousAt.mpr fun x0 => ?_
  rcases eq_or_ne x0 0 with rfl | hx0
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : ballFun k 0 = 0 := by simp [ballFun]
    simp only [h0, sub_zero, norm_ballFun]
    simpa using (continuous_norm.tendsto (0 : Fin k → ℝ))
  · exact (continuous_norm.continuousAt.div he.norm.continuousAt
      (norm_ne_zero_iff.mpr (equiv_symm_ne_zero hx0))).smul he.continuousAt

theorem continuous_ballInv (k : ℕ) : Continuous (ballInv k) := by
  have he : Continuous fun y : EuclideanSpace ℝ (Fin k) => WithLp.equiv 2 (Fin k → ℝ) y :=
    (EuclideanSpace.equiv (Fin k) ℝ).continuous
  refine continuous_iff_continuousAt.mpr fun y0 => ?_
  rcases eq_or_ne y0 0 with rfl | hy0
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : ballInv k 0 = 0 := by simp [ballInv]
    simp only [h0, sub_zero, norm_ballInv]
    simpa using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin k)))
  · exact (continuous_norm.continuousAt.div he.norm.continuousAt
      (norm_ne_zero_iff.mpr (equiv_ne_zero hy0))).smul he.continuousAt

theorem ballInv_ballFun (k : ℕ) (x : Fin k → ℝ) : ballInv k (ballFun k x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ballFun, ballInv]
  · have hn : 0 < ‖(WithLp.equiv 2 (Fin k → ℝ)).symm x‖ := norm_pos_iff.mpr (equiv_symm_ne_zero hx)
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set c := ‖x‖ / ‖(WithLp.equiv 2 (Fin k → ℝ)).symm x‖
    have hc : 0 < c := div_pos hx' hn
    have h1 : WithLp.equiv 2 (Fin k → ℝ) (ballFun k x) = c • x := rfl
    rw [ballInv, norm_ballFun, h1, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    rw [show ‖x‖ / (c * ‖x‖) * c = 1 by field_simp, one_smul]

theorem ballFun_ballInv (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) : ballFun k (ballInv k y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [ballFun, ballInv]
  · have hn : 0 < ‖WithLp.equiv 2 (Fin k → ℝ) y‖ := norm_pos_iff.mpr (equiv_ne_zero hy)
    have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
    set c := ‖y‖ / ‖WithLp.equiv 2 (Fin k → ℝ) y‖
    have hc : 0 < c := div_pos hy' hn
    have h1 : (WithLp.equiv 2 (Fin k → ℝ)).symm (ballInv k y) = c • y := rfl
    rw [ballFun, norm_ballInv, h1, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    rw [show ‖y‖ / (c * ‖y‖) * c = 1 by field_simp, one_smul]

/-- The radial homeomorphism between the sup-norm and the Euclidean closed unit balls. -/
def unitBallHomeomorph (k : ℕ) :
    Metric.closedBall (0 : Fin k → ℝ) 1 ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 where
  toFun x := ⟨ballFun k x.val, by
    rw [mem_closedBall, dist_zero_right, norm_ballFun]
    have := x.property; rwa [mem_closedBall, dist_zero_right] at this⟩
  invFun y := ⟨ballInv k y.val, by
    rw [mem_closedBall, dist_zero_right, norm_ballInv]
    have := y.property; rwa [mem_closedBall, dist_zero_right] at this⟩
  left_inv x := Subtype.ext (ballInv_ballFun k x.val)
  right_inv y := Subtype.ext (ballFun_ballInv k y.val)
  continuous_toFun := ((continuous_ballFun k).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_ballInv k).comp continuous_subtype_val).subtype_mk _

theorem unitBallHomeomorph_value (k : ℕ) (x : Metric.closedBall (0 : Fin k → ℝ) 1) :
    (unitBallHomeomorph k x).val =
      (‖x.val‖ / ‖(WithLp.equiv 2 (Fin k → ℝ)).symm x.val‖) • (WithLp.equiv 2 (Fin k → ℝ)).symm x.val :=
  rfl

end PolytopeRadial

end
