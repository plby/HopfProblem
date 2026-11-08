/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MarkedExtension
import Center.Native.Algebra.SquareZeroQuotient
import Center.Native.Algebra.NoetherComplement.Nilpotents
import Center.Native.Complex.GraphAlgebra
import Center.Native.Algebra.ExteriorForm
import Center.Native.Algebra.SmoothFillingGauge

/-!
# The selected native round trip

The four selected certificates of the native center — the Noether complement `W₄`, the marked
fillings `W₅`, the fixed-datum period variation `W₆` and the complex `(3,4,∞)` realization `W₇` —
are sets of classes of identified presentations of one retained construction. Each is in bijection
with the admissible parameter set `𝒜 = {c : Im c > -d_min}`, and the six interpretation maps
between adjacent certificates are defined through these bijections.

* The integral context: `Q_Λ = -6 Q₀⁻¹` over `ℚ`, and the canonical splitting `s = v₁` with its
  native coordinates `η_{a₁} = 0`, `η_{a₂} = (0,2,0,-1)`, `k₂ = (0,-1,-1,0)`.
-/

noncomputable section
universe u v w z
open Set Function Topology Manifold
open scoped ContDiff Matrix
set_option autoImplicit false

namespace Center.Native.Algebra.SelectedRoundTrip
open _root_.Center.Native _root_.Center.Native.Algebra _root_.Center.Native.Complex
open _root_.ComplexGeometry

/-- The two retained alternating forms are related by `Q_Λ = -6 Q₀⁻¹` after extension of scalars
to `ℚ`; both forms are integral. -/
theorem rationalFormInverse :
    nativeQLambda.map (Int.castRingHom ℚ) =
      (-(6 : ℚ)) • (nativeQ0.map (Int.castRingHom ℚ))⁻¹ := by
  have hinv : (nativeQ0.map (Int.castRingHom ℚ))⁻¹ =
      !![0, 0, 0, -1; 0, 0, -1/6, 0; 0, 1/6, 0, 0; 1, 0, 0, 0] := by
    apply Matrix.inv_eq_right_inv
    rw [nativeQ0_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [nativeQLambda]

end Center.Native.Algebra.SelectedRoundTrip
