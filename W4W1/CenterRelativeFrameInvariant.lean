/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterRegularHigherNearbyModels

/-!
# Relative elliptic frames act trivially on local invariant coordinates

The frame relating two lifts over the same small elliptic attaching point need not be the
globally normalized `nativeTailFrame`.  Monodromy shows that it centralizes the corresponding
elliptic triangle-group generator.  The triangle-group centralizer calculation then expresses
its inverse by a power of that generator, which is enough to make every local invariant dual
coordinate independent of the chosen frame.

This CHARGED production owner isolates that algebraic consequence of a supplied commuting frame.
It does not construct a relative frame, prove the geometric commutation hypothesis, identify a
puncture evaluation, or establish the final higher-nearby compatibility square.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section



namespace W4W1.CenterRelativeFrameInvariant

open W4W1.CenterRegularHigherMonodromy
open W4W1.CenterRegularHigherNearbyModels

/-- The free meridian used by the local-invariant model maps to the corresponding elliptic
triangle-group generator. -/
theorem sourceFreeTriangleHom_localEllipticGenerator
    (j : Elliptic.Kind) :
    PeriodFamily.Meridians.sourceFreeTriangleHom
        (FreeGroup.of (ellipticGenerator j)) =
      SpecialPeriods.Triangle.ellipticGenerator j := by
  cases j <;> rfl

/-- A coordinate fixed by one free generator is fixed by every nonnegative power of it. -/
theorem regularCohomologyRepresentation_pow_fixed
    (n : ℕ) (b : Bool) (phi : Module.Dual ℤ (FibreHomology n))
    (hphi : regularCohomologyRepresentation n (FreeGroup.of b) phi = phi)
    (k : ℕ) :
    regularCohomologyRepresentation n ((FreeGroup.of b) ^ k) phi = phi := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, map_mul, LinearEquiv.mul_apply, hphi, ih]

/-- The inverse of any frame centralizing the local elliptic generator has a free-word lift
which fixes every local invariant dual coordinate.  This is the parameterized replacement for
the special-purpose `nativeTailFrame` statement. -/
theorem exists_freeWord_relativeFrame_inv_fixed
    (n : ℕ) (j : Elliptic.Kind) (h : SpecialPeriods.TriangleGroup)
    (hcomm : Commute h (SpecialPeriods.Triangle.ellipticGenerator j))
    (phi : Module.Dual ℤ (FibreHomology n))
    (hphi :
      regularCohomologyRepresentation n (FreeGroup.of (ellipticGenerator j)) phi = phi) :
    ∃ g : FreeGroup Bool,
      PeriodFamily.Meridians.sourceFreeTriangleHom g = h⁻¹ ∧
        regularCohomologyRepresentation n g phi = phi := by
  have hc : Commute (SpecialPeriods.Triangle.ellipticGenerator j) h⁻¹ :=
    hcomm.symm.inv_right
  cases j with
  | three =>
      obtain ⟨k, _hklt, hk⟩ :=
        SpecialPeriods.triangleGenerator₁_commute_eq_pow h⁻¹ hc
      refine ⟨(FreeGroup.of (ellipticGenerator .three)) ^ k, ?_, ?_⟩
      · rw [map_pow, sourceFreeTriangleHom_localEllipticGenerator]
        exact hk.symm
      · exact regularCohomologyRepresentation_pow_fixed n _ phi hphi k
  | four =>
      obtain ⟨k, _hklt, hk⟩ :=
        SpecialPeriods.triangleGenerator₂_commute_eq_pow h⁻¹ hc
      refine ⟨(FreeGroup.of (ellipticGenerator .four)) ^ k, ?_, ?_⟩
      · rw [map_pow, sourceFreeTriangleHom_localEllipticGenerator]
        exact hk.symm
      · exact regularCohomologyRepresentation_pow_fixed n _ phi hphi k

/-- Subtype membership in the local invariant module supplies the fixedness assumption needed
by `exists_freeWord_relativeFrame_inv_fixed`. -/
theorem exists_freeWord_relativeFrame_inv_fixed_localInvariant
    (n : ℕ) (j : Elliptic.Kind) (h : SpecialPeriods.TriangleGroup)
    (hcomm : Commute h (SpecialPeriods.Triangle.ellipticGenerator j))
    (phi : LocalInvariantCoefficients n j) :
    ∃ g : FreeGroup Bool,
      PeriodFamily.Meridians.sourceFreeTriangleHom g = h⁻¹ ∧
        regularCohomologyRepresentation n g phi.1 = phi.1 := by
  apply exists_freeWord_relativeFrame_inv_fixed n j h hcomm phi.1
  exact (mem_localInvariantSubmodule_iff n j phi.1).mp phi.2

end W4W1.CenterRelativeFrameInvariant
