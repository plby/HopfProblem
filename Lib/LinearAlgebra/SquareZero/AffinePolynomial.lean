/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# The affine untwisting polynomial of a square-zero endomorphism

Over a field of characteristic zero, for `L` with `L² = 0`, `M = 1 + L` and a vector `a`, the
polynomial `k(s) = s a + s(s-1)/2 · L a` satisfies `k(s+1) = M k(s) + a`
(`LinearMap.squareZeroAffinePolynomial_recurrence`). Hence for a family of linear maps with
`Π(s+1) M = Π(s)`, the increment of `Π(s) k(s)` is `Π(s+1) a`
(`LinearMap.squareZeroAffinePolynomial_quotient`).
-/

@[expose] public noncomputable section

universe u v w

namespace LinearMap

/-- The polynomial `k(s) = s a + s(s-1)/2 · L a`. -/
def squareZeroAffinePolynomial {𝕜 : Type u} [Field 𝕜] [CharZero 𝕜]
    {E : Type v} [AddCommGroup E] [Module 𝕜 E] (L : E →ₗ[𝕜] E) (a : E) (s : 𝕜) : E :=
    s • a + (s * (s - 1) / 2) • L a

/-- For `L² = 0`, the polynomial satisfies the affine recurrence `k(s+1) = (1 + L) k(s) + a`. -/
theorem squareZeroAffinePolynomial_recurrence {𝕜 : Type u} [Field 𝕜] [CharZero 𝕜]
    {E : Type v} [AddCommGroup E] [Module 𝕜 E] (L : E →ₗ[𝕜] E)
    (hL : L * L = 0) (a : E) (s : 𝕜) :
    squareZeroAffinePolynomial L a (s+1) =
      ((_root_.LinearMap.id : E →ₗ[𝕜] E) + L) (squareZeroAffinePolynomial L a s) + a := by
  have hLL : L (L a) = 0 := by
    rw [← Module.End.mul_apply, hL, LinearMap.zero_apply]
  simp only [squareZeroAffinePolynomial, LinearMap.add_apply, LinearMap.id_apply, map_add,
    map_smul, hLL, add_zero]
  have h : (s + 1) * (s + 1 - 1) / 2 = s * (s - 1) / 2 + s := by ring
  rw [h]
  simp only [add_smul, one_smul, smul_add]
  abel

/-- For a family of linear maps with `Π(s+1) ∘ (1 + L) = Π(s)`, the increment of `Π(s) k(s)` is
`Π(s+1) a`. -/
theorem squareZeroAffinePolynomial_quotient {𝕜 : Type u} [Field 𝕜] [CharZero 𝕜]
    {E : Type v} [AddCommGroup E] [Module 𝕜 E]
    {F : Type w} [AddCommGroup F] [Module 𝕜 F]
    (L : E →ₗ[𝕜] E) (hL : L * L = 0) (a : E) (piq : 𝕜 → E →ₗ[𝕜] F)
    (hpiq : ∀ s, (piq (s+1)).comp ((_root_.LinearMap.id : E →ₗ[𝕜] E) + L) = piq s) (s : 𝕜) :
    piq (s+1) (squareZeroAffinePolynomial L a (s+1)) - piq s (squareZeroAffinePolynomial L a s) =
      piq (s+1) a := by
  rw [squareZeroAffinePolynomial_recurrence L hL a s, map_add, ← LinearMap.comp_apply, hpiq s,
    add_sub_cancel_left]

end LinearMap
