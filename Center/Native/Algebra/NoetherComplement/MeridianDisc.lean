/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.Collar
import Center.Native.Algebra.NoetherComplement.PuncturedCap

/-!
# The transverse meridian disc

In the chart of the base cone, `t ↦ [t, 1, 1]` is a disc in the toric cap transverse to the
central fibre, on which the cap height is `t` (`transverseDisc`, `transverseDisc_height`). Its
boundary circles are the collar curves `θ ↦ [P(θ), θ, r]` along the cusp polynomial
(`transverseDisc_boundary`): there the collar coordinates are `(1, 1, r e^{2πiθ})`.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open scoped BigOperators ContDiff Manifold

/-- The transverse disc `t ↦ [t, 1, 1]` in the chart of the base cone. -/
def transverseDisc : {t : ℂ // ‖t‖ < 1} → ToricCap.Cap := fun t =>
  ToricCap.capMk ⟨ToricCap.chart (0,0,true) ![t.1,1,1], by
    show ‖ToricCap.height (ToricCap.chart _ _)‖ < 1
    rw [ToricCap.height_chart]
    simpa using t.2⟩

theorem transverseDisc_chart (t : ℂ) (ht : ‖t‖ < 1) :
    ∃ y : ToricCap.Tube, y.1 = ToricCap.chart (0,0,true) ![t,1,1] ∧
      transverseDisc ⟨t,ht⟩ = ToricCap.capMk y :=
  ⟨_, rfl, rfl⟩

theorem transverseDisc_continuous : Continuous transverseDisc := by
  refine ToricCap.continuous_capMk.comp (Continuous.subtype_mk ?_ _)
  refine (ToricCap.continuous_chart _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_subtype_val
  · exact continuous_const
  · exact continuous_const

theorem transverseDisc_height (t : {t : ℂ // ‖t‖ < 1}) : ToricCap.capHeight (transverseDisc t) = t := by
  change ToricCap.height (ToricCap.chart _ _) = _
  rw [ToricCap.height_chart]
  simp

theorem transverseDisc_boundary (r : Collar) (theta : ℝ) :
    ∃ ht : ‖(r : ℂ) * Complex.exp (2 * Real.pi * theta * Complex.I)‖ < 1,
      transverseDisc ⟨(r : ℂ) * Complex.exp (2 * Real.pi * theta * Complex.I),ht⟩ =
        ToricCap.collar (Quotient.mk'' (toTorus (cuspPolynomial theta),theta),r) := by
  have hnorm : ‖(r : ℂ) * Complex.exp (2 * Real.pi * theta * Complex.I)‖ = r := by
    have : (2 * Real.pi * theta * Complex.I : ℂ) = ((2 * Real.pi * theta : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos r.2.1]
  refine ⟨by rw [hnorm]; exact r.2.2, ?_⟩
  rw [ToricCap.collar_mk_toTorus]
  change ToricCap.capMk _ = ToricCap.capMk (ToricCap.collarTube _ _ _)
  congr 1
  apply Subtype.ext
  rw [collar_formula, sub_self]
  have hexp : Complex.exp (ToricCap.logHeight theta r) =
      (r : ℂ) * Complex.exp (2 * Real.pi * theta * Complex.I) := by
    rw [ToricCap.logHeight, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log r.2.1]
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, add_zero,
    Complex.exp_zero, hexp]
  change ToricCap.chart (0,0,true) _ = ToricCap.chart ToricCap.baseCone _
  congr 1
  funext i
  fin_cases i <;> simp [ToricCap.monomial, ToricCap.dual, ToricCap.baseCone, Fin.prod_univ_three]

end
end Center.Native.Algebra.NoetherComplement
