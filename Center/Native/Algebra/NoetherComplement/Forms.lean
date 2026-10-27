/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.ExteriorForm
import Center.Native.Algebra.NoetherComplement.BaseData

/-!
# The invariant exterior form

The native invariant bivector is `e₁ ∧ e₂ + 6 e₀ ∧ e₃`; its square is `12` times the volume
(the Pfaffian is `6`), and its complementary alternating matrix is `Q₀` (`signed_exterior`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- The native bivector, its square and its complementary matrix. -/
theorem signed_exterior :
    nativeBivector = exteriorPower.ιMulti ℤ 2 ![Pi.single 1 1,Pi.single 2 1] +
      6 • exteriorPower.ιMulti ℤ 2 ![Pi.single 0 1,Pi.single 3 1] ∧
    exteriorPower.wedge ℤ 2 2 nativeBivector nativeBivector = 12 • nativeVolume 0 ∧
    nativeQ0 = !![0,0,0,1;0,0,6,0;0,-6,0,0;-1,0,0,0] := by
  refine ⟨?_, ?_, nativeQ0_eq⟩
  · simp [nativeBivector, bivectorFour, q, Pi.basisFun_apply]
    abel
  · unfold nativeBivector nativeVolume
    rw [(exteriorForm_coordinates_four (Pi.basisFun ℤ (Fin 4)) q).2.1, native_pfaffian]
    rfl

end
end Center.Native.Algebra.NoetherComplement
