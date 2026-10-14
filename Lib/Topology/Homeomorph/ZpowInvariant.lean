/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib

/-!
# Invariance under the powers of a homeomorphism

`Homeomorph.zpow_invariant`: a function `F` with `F ∘ g = F` for a homeomorphism `g` satisfies
`F ∘ g ^ k = F` for every `k : ℤ` (induction on `k`).

(Generalised from `Center.Native.ToricCap.glueHomeo_zpow_invariant`, `Center/Native/ToricCap/Collar.lean`,
2026-10-14: the specific homeomorphism `glueHomeo` of `T⁴ × ℝ` became the variable `g`; the proof is
unchanged.)
-/

/-- A function invariant under a homeomorphism is invariant under its powers. -/
theorem Homeomorph.zpow_invariant {X α : Type*} [TopologicalSpace X] (g : X ≃ₜ X) (F : X → α)
    (hF : ∀ p, F (g p) = F p) (k : ℤ) (p : X) : F ((g ^ k) p) = F p := by
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one]
    show F ((g ^ (n : ℤ)) (g p)) = F p
    rw [ih, hF]
  | pred n ih =>
    rw [zpow_sub_one]
    show F ((g ^ (-(n : ℤ))) (g⁻¹ p)) = F p
    rw [ih]
    have := hF (g⁻¹ p)
    rw [show g (g⁻¹ p) = p from g.apply_symm_apply p] at this
    exact this.symm
