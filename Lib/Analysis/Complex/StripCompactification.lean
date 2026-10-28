/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-! # A Euclidean triangle and its disc homeomorphism -/

noncomputable section
open Set Function Filter Topology
set_option autoImplicit false
namespace ComplexGeometry.HalfStripStraightening

/-- The closed Euclidean triangle with vertices `0`, `I`, and `1+I`. -/
def closedEuclideanTriangle : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ w.im ∧ w.im ≤ 1}

theorem closedEuclideanTriangle_closed : IsClosed closedEuclideanTriangle :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))

theorem closedEuclideanTriangle_compact : IsCompact closedEuclideanTriangle := by
  apply Metric.isCompact_of_isClosed_isBounded closedEuclideanTriangle_closed
  have hb : Bornology.IsBounded (Metric.closedBall (0 : ℂ) 2) := Metric.isBounded_closedBall
  apply hb.subset
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  have h1 : 0 ≤ w.im := hw.1.trans hw.2.1
  have h2 := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg hw.1,abs_of_nonneg h1] at h2
  linarith [hw.2.1,hw.2.2]

theorem closedEuclideanTriangle_convex : Convex ℝ closedEuclideanTriangle := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ (a • x+b • y).re ∧ (a • x+b • y).re ≤ (a • x+b • y).im ∧
    (a • x+b • y).im ≤ 1
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),?_,?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha,mul_le_mul_of_nonneg_left hy.2.2 hb]

/-- The three strict affine inequalities describe the triangle's interior. -/
theorem closedEuclideanTriangle_interior : interior closedEuclideanTriangle =
    {w | 0 < w.re ∧ w.re < w.im ∧ w.im < 1} := by
  have hR : IsOpenMap (fun w : ℂ => w.re) :=
    Complex.reCLM.isOpenMap (fun r => ⟨(r:ℂ),Complex.ofReal_re r⟩)
  have hI : IsOpenMap (fun w : ℂ => w.im) :=
    Complex.imCLM.isOpenMap (fun r => ⟨(r:ℂ)*Complex.I,by simp⟩)
  have hD : IsOpenMap (fun w : ℂ => w.im-w.re) :=
    (Complex.imCLM-Complex.reCLM).isOpenMap (fun r => ⟨(r:ℂ)*Complex.I,by simp⟩)
  have he : closedEuclideanTriangle =
      (fun w : ℂ => w.re) ⁻¹' Set.Ici 0 ∩
      ((fun w : ℂ => w.im-w.re) ⁻¹' Set.Ici 0 ∩
        (fun w : ℂ => w.im) ⁻¹' Set.Iic 1) := by
    ext w
    simp only [closedEuclideanTriangle,Set.mem_setOf_eq,Set.mem_inter_iff,
      Set.mem_preimage,Set.mem_Ici,Set.mem_Iic,sub_nonneg]
  rw [he,interior_inter,interior_inter,
    ← hR.preimage_interior_eq_interior_preimage Complex.continuous_re,
    ← hD.preimage_interior_eq_interior_preimage (Complex.continuous_im.sub Complex.continuous_re),
    ← hI.preimage_interior_eq_interior_preimage Complex.continuous_im,
    interior_Ici,interior_Iic]
  ext w
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_Ioi,Set.mem_Iio,sub_pos]

/-- The triangle has nonempty interior. -/
theorem closedEuclideanTriangle_interior_nonempty : (interior closedEuclideanTriangle).Nonempty := by
  rw [closedEuclideanTriangle_interior]
  refine ⟨(1/4:ℂ)+(1/2:ℂ)*Complex.I,?_⟩
  norm_num

/-- An ambient homeomorphism carrying the closed triangle to the closed disk. -/
theorem closedEuclideanTriangle_disk_exists : ∃ e : ℂ ≃ₜ ℂ,
    e '' closedEuclideanTriangle = Metric.closedBall (0:ℂ) 1 ∧
      e '' interior closedEuclideanTriangle = Metric.ball (0:ℂ) 1 := by
  obtain ⟨e,hi,hc,hf⟩ := exists_homeomorph_image_eq closedEuclideanTriangle_convex
    closedEuclideanTriangle_interior_nonempty (closedEuclideanTriangle_compact.isVonNBounded ℝ)
    (convex_closedBall (0:ℂ) 1)
    (show (interior (Metric.closedBall (0:ℂ) 1)).Nonempty from
      ⟨0,Metric.ball_subset_interior_closedBall (by simp)⟩)
    ((isCompact_closedBall (0:ℂ) 1).isVonNBounded ℝ)
  exact ⟨e,by simpa only [closedEuclideanTriangle_closed.closure_eq,Metric.isClosed_closedBall.closure_eq] using hc,
    by simpa only [interior_closedBall (0:ℂ) one_ne_zero] using hi⟩

/-- The ambient triangle-to-disk homeomorphism. -/
def closedEuclideanTriangleDisk : ℂ ≃ₜ ℂ := closedEuclideanTriangle_disk_exists.choose

theorem closedEuclideanTriangleDisk_image : closedEuclideanTriangleDisk '' closedEuclideanTriangle =
    Metric.closedBall (0:ℂ) 1 := closedEuclideanTriangle_disk_exists.choose_spec.1

theorem closedEuclideanTriangleDisk_interior : closedEuclideanTriangleDisk '' interior closedEuclideanTriangle =
    Metric.ball (0:ℂ) 1 := closedEuclideanTriangle_disk_exists.choose_spec.2

end ComplexGeometry.HalfStripStraightening
end
