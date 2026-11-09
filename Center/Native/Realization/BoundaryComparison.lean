/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CompletedCuspComparison
import Lib.Geometry.Manifold.Toric.MarkedRealization

/-!
# The positive boundary discrepancy

At the native annulus `R = 1/2`, the positive discrepancy at angle `s` and radius `r` is the real
fibre vector whose period at the corrected parameter `S = s + i/r` is the period of the
difference of the cusp polynomials at `S` and at `s` (`positiveDiscrepancy_formula`); it is
exactly covariant under the peripheral monodromy. For a common-height comparison the discrepancy
of the attachment and the comparison is translation by this vector in the mapping-torus
coordinates, and its translation class in the integral coinvariants vanishes
(`actual_discrepancy`).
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
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def positiveDiscrepancy (c : ℂ) (s r : ℝ) : E 4 :=
    nativeBoundaryDelta c (1/2) s r
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section Formula

variable {c : ℂ}

/-- The corrected parameter of the annulus lies in the logarithmic strip of the cusp data. -/
private theorem annulus_strip (P : NativeAnnularParameters c) (hc : AdmissibleConstant c) (θ : ℝ)
    (r : Set.Ioo P.inner P.outer) :
    nativeS P.R θ r.val ∈ logStripOpen (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc)) := by
  have h := P.disc r.val ⟨le_of_lt r.property.1, le_of_lt r.property.2⟩
  rw [← Real.exp_log (nativeCuspData c).positive, Real.exp_lt_exp] at h
  have hs : (nativeS P.R θ r.val).im = 2*P.R/r.val := by simp [nativeS]
  change -Real.log (nativeCuspData c).radius/(2*Real.pi) < (nativeS P.R θ r.val).im
  rw [hs]
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2*Real.pi)).mpr
  nlinarith [show -4*Real.pi*P.R/r.val = -(2*P.R/r.val)*(2*Real.pi) by ring]

end Formula

theorem positiveDiscrepancy_formula (c : ℂ) (hc : AdmissibleConstant c)
    (P : NativeAnnularParameters c) (hP : P.R = 1/2)
    (s : ℝ) (r : Set.Ioo P.inner P.outer) :
    nativeLogPeriodMap c (nativeS (1/2) s r.val)
      (realForm.embed (positiveDiscrepancy c s r.val)) =
    nativeLogPeriodMap c (nativeS (1/2) s r.val)
      (nativeCuspPolynomial (nativeS (1/2) s r.val) - nativeCuspPolynomial s) ∧
    positiveDiscrepancy c (s+1) r.val = nativePeripheralLinear (positiveDiscrepancy c s r.val) := by
  unfold positiveDiscrepancy
  rw [← hP]
  refine ⟨?_, sub_eq_zero.mp (nativeBoundaryDelta_defect P s r)⟩
  let Z := cuspGraphMatrix (nativeCuspPeriodData c hc) (nativeS P.R s r.val)
  have hZ : IsUnit (Z.map Complex.im).det :=
    (nativeCuspPeriodData c hc).nondegenerate _ (annulus_strip P hc s r)
  have he (x : E 4) : nativeLogPeriodMap c (nativeS P.R s r.val) (realForm.embed x) =
      realGraphPeriod Z (![x 0, x 1], ![x 2, x 3]) := by
    rw [nativeLogPeriodMap_apply]
    ext i
    fin_cases i <;> simp [Z, realGraphPeriod, cuspGraphMatrix, nativeLogPeriodMatrix,
      nativeCuspPeriodData, realForm, piOfRealCLM, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring
  let v := nativeLogPeriodMap c (nativeS P.R s r.val)
    (nativeCuspPolynomial (nativeS P.R s r.val) - nativeCuspPolynomial s)
  have hδ : nativeBoundaryDelta c P.R s r.val =
      ![(realGraphInverse Z v).1 0, (realGraphInverse Z v).1 1,
        (realGraphInverse Z v).2 0, (realGraphInverse Z v).2 1] := rfl
  rw [he, hδ]
  convert realGraphInverse_right Z hZ v using 1
  congr 1
  apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem actual_discrepancy {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (s : ℝ) (x : E 4)
    (r : Set.Ioo C.annulus.inner C.annulus.outer) :
    psi C ⟨r.val,C.annulus.inner_positive.trans r.property.1,r.property.2.trans C.annulus_inside⟩
      (nativeBoundaryMk s x) = nativeBoundaryMk s (x + positiveDiscrepancy c s r.val) ∧
    nativeRealCoinvariantEquiv
      (translationClass nativeFullLattice nativePeripheralLinear nativePeripheralLattice
        (nativeBoundaryTranslation C.annulus hc r)) = (0 : Fin 2 → ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [psi_annulus, nativeBoundaryComparison_identity, C.native_radius]
    rfl
  · rw [(nativeBoundaryTranslation_zero C.annulus hc r).2.2]
    ext i
    fin_cases i <;> rfl
end Native
end RealizationFunctor
