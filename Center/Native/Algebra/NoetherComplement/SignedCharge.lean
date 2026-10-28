/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.Meridian
import Center.Native.Algebra.NoetherComplement.Coordinates

/-!
# The signed charge of the meridian

The deck character of the meridian relator `t(ℓ γ̃) ã₀` is `p(ℓ) = 12 ℓ - 4 ℓ₁ - 3 ℓ₂ = 12 ℓ - 1`,
the negative of the determinant of the boundary matrix (`geometric_charge`). With the local
charges `ℓ₁ = 1`, `ℓ₂ = -1`, the charge is a unit exactly for `ℓ = 0`, where it is `-1`, and it is
never `+1` (`signed_unit_framing`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open scoped BigOperators ContDiff Manifold

/-- The charge of the meridian relator and the boundary determinant. -/
theorem geometric_charge (ell : ℤ) :
    deckCharacter (meridianRelator ell) = Multiplicative.ofAdd (p ell) ∧
    p ell = 12 * ell - 1 ∧ p ell = 12 * ell - 4 * ℓ₁ - 3 * ℓ₂ ∧
    (R ell).det = -p ell :=
  ⟨deckCharacter_meridianRelator ell, p_eq ell, rfl, det_R ell⟩

/-- The local charges, and the unit framing. -/
theorem signed_unit_framing :
    ℓ₁ = 1 ∧ ℓ₂ = -1 ∧ p 0 = -1 ∧
    (∀ ell : ℤ, ((p ell).natAbs = 1 ↔ ell = 0) ∧ (ell = 0 ↔ p ell = -1) ∧ p ell ≠ 1) := by
  refine ⟨ℓ₁_eq, ℓ₂_eq, by rw [p_eq]; norm_num, fun ell => ?_⟩
  rw [p_eq]
  omega

end
end Center.Native.Algebra.NoetherComplement
