/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspAttachment
import Lib.Geometry.Complex.Cusp.BlockSignReindex

/-!
# The sign convention of the native periods

The corrected toric action of the sign-reversed native periodic fan with the sign-reversed native
correction is the native restricted action with the inverse label
(`RealizationFunctor.Native.native_label_inversion`): reversing the block and the correction
replaces the label `m` by `-m`, and the units of the native correction are the native restricted
units.
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Topology

universe u v w

namespace RealizationFunctor

namespace Native

open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling

attribute [local instance] C5CorrectedFilling.topology

/-- The units of the native correction are the native restricted units. -/
private theorem native_units_eq (c : ℂ) (hc : AdmissibleConstant c) (r : ℝ) (hr : 0 < r)
    (hrD : r ≤ (nativeCuspPeriodData c hc).radius) (ρ : ℝ) (hρ : ρ ≤ r) :
    nativeRestrictedUnits c hc ρ (hρ.trans hrD) =
      correctionUnits (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ := by
  have hv : (nativeRestrictedUnits c hc ρ (hρ.trans hrD)).value =
      (correctionUnits (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ).value := by
    funext ell q j
    change cuspUnit (nativeCuspPeriodData c hc) ell q j =
      Complex.exp (2*Real.pi*Complex.I*(((1:ℝ):ℂ) • nativeToricCorrection c q).mulVec
        (fun i => (ell i:ℂ)) j)
    rw [cuspUnit, nativeToricCorrection, Complex.ofReal_one, one_smul, Matrix.neg_mulVec]
    congr 1
    change _ = 2*Real.pi*Complex.I*-((nativeCuspPeriodData c hc).correction q).mulVec _ j
    ring
  cases h1 : nativeRestrictedUnits c hc ρ (hρ.trans hrD)
  cases h2 : correctionUnits (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ
  rw [h1, h2] at hv
  simp only at hv
  subst hv
  rfl

/-- The sign-reversed native action with label `m` is the native restricted action with label
`-m`. -/
theorem native_label_inversion (c : ℂ) (hc : AdmissibleConstant c)
    (r : ℝ) (hr : 0 < r) (hrD : r ≤ (nativeCuspPeriodData c hc).radius)
    (ρ : ℝ) (hρ : ρ ≤ r) (m : Fin 2 → ℤ)
    (x : ToricTube nativeSmoothFan nativeFanHeightOne ρ) :
    correctedToricAction (BlockSignReindex.negBlock nativePeriodicFan).fan
      (BlockSignReindex.negBlock nativePeriodicFan).heightOne
      (BlockSignReindex.negBlock nativePeriodicFan).block
      (BlockSignReindex.negBlock nativePeriodicFan).shears ρ
      (correctionUnits (scaledCorrection (BlockSignReindex.negCorrection (nativeCorrection c hc r hr hrD)) 1) ρ hρ) m x =
    correctedToricAction nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears ρ
      (nativeRestrictedUnits c hc ρ (hρ.trans hrD)) (-m) x := by
  refine (BlockSignReindex.actions_neg nativePeriodicFan (nativeCorrection c hc r hr hrD) ρ hρ
    1 m x).trans ?_
  rw [native_units_eq c hc r hr hrD ρ hρ]
  rfl

end Native

end RealizationFunctor
