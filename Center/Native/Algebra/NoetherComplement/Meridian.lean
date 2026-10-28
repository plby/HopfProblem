/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.MeridianDisc
import Center.Native.ToricClosed

/-!
# The meridian of the closed toric center

The path `θ ↦ (η(θ), P(θ) + σ_ℓ(θ))` in `ℍ × ℝ⁴`, along the horocycle `η` at height `r` and the
cusp polynomial plus the framing shear, runs from `(η(0), 0)` to its image under the meridian
relator `t(ℓ γ̃) ã₀` (`meridian_endpoint`). In the closed center `X_ℓ` it lies on the collar
curve of the transverse disc (`meridian_disc_boundary`), so it bounds the image of the closed
disc `z ↦ [r z, 1, 1]` (`meridian_disc_fills`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open scoped BigOperators ContDiff Manifold

/-- The lift of the meridian to `ℍ × ℝ⁴`. -/
def meridianLift (ell : ℤ) (r : Collar) (theta : ℝ) : Total 4 :=
    (horoPoint (1/2) (by norm_num) theta r,cuspPolynomial theta + shearVector ell theta)

private theorem cuspPolynomial_zero : cuspPolynomial 0 = 0 := by
  simp [cuspPolynomial]

private theorem cuspPolynomial_one : cuspPolynomial 1 = paperData.cuspShift := by
  simp [cuspPolynomial]

private theorem shearVector_one (ell : ℤ) : shearVector ell 1 = realVec (ell • eγ) := by
  funext i
  fin_cases i <;> simp [shearVector, realVec, eγ]

theorem meridian_endpoint (ell : ℤ) (r : Collar) :
    (meridianLift ell r 0).2 = 0 ∧
    (meridianLift ell r 1).2 = paperData.cuspShift + realVec (ell • eγ) ∧
    meridianLift ell r 1 = (meridianRelator ell : Total 4 ≃ₜ Total 4) (meridianLift ell r 0) := by
  have h0 : (meridianLift ell r 0).2 = 0 := by
    change cuspPolynomial 0 + shearVector ell 0 = 0
    rw [cuspPolynomial_zero, shearVector_zero, add_zero]
  have h1 : (meridianLift ell r 1).2 = paperData.cuspShift + realVec (ell • eγ) := by
    change cuspPolynomial 1 + shearVector ell 1 = _
    rw [cuspPolynomial_one, shearVector_one]
  refine ⟨h0, h1, ?_⟩
  change _ = translationHomeo (ell • eγ) (liftHomeo₀ (meridianLift ell r 0))
  rw [liftHomeo₀_apply, translationHomeo_apply]
  refine Prod.ext ?_ ?_
  · change horoPoint (1/2) (by norm_num) 1 r = baseAction a₀ (horoPoint (1/2) (by norm_num) 0 r)
    have h := horoPoint_add_int (1/2) (by norm_num) 0 1 r
    rw [Int.cast_one, zero_add, zpow_one] at h
    exact h
  · rw [h1, h0, Matrix.mulVec_zero, zero_add]

theorem meridian_disc_boundary (ell : ℤ) (r : Collar) (theta : ℝ) :
    toricCuspCap.inclusion ell (openCenterMk (meridianLift ell r theta)) =
      toricCuspCap.capInclusion ell
        (ToricCap.collar (Quotient.mk'' (toTorus (cuspPolynomial theta),theta),r)) := by
  set y := cuspPolynomial theta + shearVector ell theta
  let p : HoroTotal (1/2) := ⟨meridianLift ell r theta, horoPoint_mem_horoball (1/2) (by norm_num) theta r⟩
  have hq : cuspEndHomeo (1/2) (by norm_num) (cuspEndMk (1/2) p) =
      (Quotient.mk'' (toTorus y, theta), r) := by
    change cuspEndParam (1/2) (by norm_num) p = _
    rw [cuspEndParam_apply]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change Quotient.mk'' (toTorus y, 2 * (cuspCoord (horoPoint (1/2) (by norm_num) theta r)).re) = _
      rw [re_cuspCoord_horoPoint]
      congr 2
      ring
    · change (1/2 : ℝ) / (cuspCoord (horoPoint (1/2) (by norm_num) theta r)).im = r
      rw [im_cuspCoord_horoPoint]
      field_simp [r.2.1.ne']
  have hend : openCenterMk (meridianLift ell r theta) =
      toricCuspCap.cuspEnd (Quotient.mk'' (toTorus y, theta), r) := by
    rw [← hq]
    exact (cuspEnd_cuspEndHomeo (1/2) (by norm_num) p).symm
  rw [hend]
  change Glue.inl _ _ (toricCuspCap.cuspEnd _) = Glue.inr _ _ _
  rw [Glue.inl_eq_inr]
  congr 1
  change ToricCap.collar ((cuspShearHomeo ell).symm (Quotient.mk'' (toTorus y, theta)), r) = _
  rw [cuspShearHomeo_symm_apply, cuspShear_mk]
  congr 2
  apply congrArg
  refine Prod.ext ?_ rfl
  change toTorus y + toTorus (shearVector (-ell) theta) = toTorus (cuspPolynomial theta)
  rw [shearVector_neg, toTorus_neg, ← sub_eq_add_neg, ← toTorus_sub]
  congr 1
  simp [y]

theorem meridian_disc_fills (ell : ℤ) (r : Collar) :
    ∃ d : C({z : ℂ // ‖z‖ ≤ 1},ToricClosed ell),
      ∀ theta : ℝ, ∀ h : ‖Complex.exp (2 * Real.pi * theta * Complex.I)‖ ≤ 1,
        d ⟨Complex.exp (2 * Real.pi * theta * Complex.I),h⟩ =
          toricCuspCap.inclusion ell (openCenterMk (meridianLift ell r theta)) := by
  have hsmall : ∀ z : {z : ℂ // ‖z‖ ≤ 1}, ‖(r : ℂ) * z.1‖ < 1 := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.2.1]
    calc (r : ℝ) * ‖z.1‖ ≤ r * 1 := mul_le_mul_of_nonneg_left z.2 r.2.1.le
      _ < 1 := by rw [mul_one]; exact r.2.2
  refine ⟨⟨fun z => toricCuspCap.capInclusion ell (transverseDisc ⟨(r : ℂ) * z.1, hsmall z⟩), ?_⟩,
    fun theta h => ?_⟩
  · exact (toricCuspCap.continuous_capInclusion ell).comp (transverseDisc_continuous.comp
      ((continuous_const.mul continuous_subtype_val).subtype_mk _))
  · rw [meridian_disc_boundary]
    obtain ⟨ht, hd⟩ := transverseDisc_boundary r theta
    change toricCuspCap.capInclusion ell (transverseDisc _) = _
    rw [← hd]

end
end Center.Native.Algebra.NoetherComplement
