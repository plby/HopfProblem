/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterData
import Center.Native.Complex.Marking

/-!
# The native end and its horoball representatives

The native end `e(A_c × (0, δ))` of the open center is open. Every point of it has a
representative `(z, x)` in the horoball `Im ζ(z) > 1/δ`, and conversely every such representative
lies in the end; there the cusp exponential has norm `< exp (-2π/δ)`.
-/

noncomputable section
open Set Function Topology Manifold
namespace Center.Native.Complex.CuspFilling

/-- The native end `e(A_c × (0, δ))` of the open center. -/
def nativeEndOpen (δ : ℝ) : TopologicalSpace.Opens Center.Native.OpenCenter :=
  ⟨Center.Native.toricCuspCap.cuspEnd '' {z | (z.2:ℝ) < δ}, by
    exact Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding.isOpenMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)⟩

/-- Every point of the native end has a representative in the horoball `Im ζ > 1/δ`. -/
theorem nativeEndOpen_exists_rep (δ : ℝ) (hδ : 0 < δ)
    (y : nativeEndOpen δ) :
    ∃ (z : UpperHalfPlane) (x : Center.Native.E 4),
      1 / δ < (cuspParameter z).im ∧ Center.Native.openCenterMk (z,x) = y.val := by
  obtain ⟨q,hq,heq⟩ := y.property
  obtain ⟨p,hp⟩ := Center.Native.cuspEndMk_surjective (1/2)
    ((Center.Native.cuspEndHomeo (1/2) (by norm_num)).symm q)
  have hqeq : q = Center.Native.cuspEndHomeo (1/2) (by norm_num)
      (Center.Native.cuspEndMk (1/2) p) := by rw [hp]; simp
  refine ⟨p.val.1,p.val.2,?_,?_⟩
  · rw [hqeq] at hq
    change (1/2:ℝ) / (Center.Native.cuspCoord p.val.1).im < δ at hq
    have hi := (Center.Native.cuspCoord p.val.1).im_pos
    have he : (cuspParameter p.val.1).im = 2*(Center.Native.cuspCoord p.val.1).im := by
      simp [cuspParameter]
    rw [he,div_lt_iff₀ hδ]
    have hh := (div_lt_iff₀ hi).mp hq
    nlinarith
  · rw [← heq,hqeq]
    exact (Center.Native.cuspEnd_cuspEndHomeo (1/2) (by norm_num) p).symm

/-- A representative in the horoball `Im ζ > 1/δ` lies in the native end, for `δ < 1`. -/
theorem nativeEndOpen_mk_mem (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (z : UpperHalfPlane) (x : Center.Native.E 4)
    (hz : 1 / δ < (cuspParameter z).im) :
    Center.Native.openCenterMk (z,x) ∈ nativeEndOpen δ := by
  have he : (cuspParameter z).im = 2*(Center.Native.cuspCoord z).im := by
    simp [cuspParameter]
  have hi := (Center.Native.cuspCoord z).im_pos
  have hlarge : 1 < (cuspParameter z).im :=
    (one_lt_div hδ).mpr hδ1 |>.trans hz
  let p : Center.Native.HoroTotal (1/2) := ⟨(z,x),by
    change (1/2:ℝ) < (Center.Native.cuspCoord z).im
    rw [he] at hlarge; linarith⟩
  refine ⟨Center.Native.cuspEndHomeo (1/2) (by norm_num)
    (Center.Native.cuspEndMk (1/2) p),?_,?_⟩
  · change (1/2:ℝ) / (Center.Native.cuspCoord z).im < δ
    rw [div_lt_iff₀ hi]
    rw [he,div_lt_iff₀ hδ] at hz
    nlinarith
  · exact Center.Native.cuspEnd_cuspEndHomeo (1/2) (by norm_num) p

/-- On the horoball `Im ζ > 1/δ` the cusp exponential has norm `< exp (-2π/δ)`. -/
theorem cuspExponential_norm_lt (δ : ℝ) (z : UpperHalfPlane)
    (hz : 1 / δ < (cuspParameter z).im) :
    ‖cuspExponential z‖ < Real.exp (-2*Real.pi/δ) := by
  rw [cuspExponential,Complex.norm_exp]
  apply Real.exp_lt_exp.mpr
  have he : (2*Real.pi*Complex.I*cuspParameter z).re =
      -2*Real.pi*(cuspParameter z).im := by simp
  rw [he]
  have hm := mul_lt_mul_of_pos_left hz (by positivity : 0 < 2*Real.pi)
  calc -2*Real.pi*(cuspParameter z).im < -(2*Real.pi*(1/δ)) := by linarith
       _ = -2*Real.pi/δ := by ring

end Center.Native.Complex.CuspFilling
end
