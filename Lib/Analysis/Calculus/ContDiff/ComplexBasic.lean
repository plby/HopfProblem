/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib

/-!
# Two smoothness lemmas for complex-valued maps

* `contDiffAt_zpow_complex`: `x ↦ x ^ m` (`m : ℤ`) is `C^n` on `ℂ` at every `x ≠ 0`, and everywhere
  when `m ≥ 0` (Mathlib has the `ContDiff` lemma for `pow` but not for `zpow`);
* `contDiff_ofReal_comp`: a real-smooth real-valued map is real-smooth as a map into `ℂ`.

(Promoted verbatim from `Center/Native/Smooth/ToricCap.lean` and `Center/Native/Smooth/Overlap.lean`,
2026-10-14; the namespace `Center.Native.ToricCap` was dropped.)
-/

open scoped ContDiff

/-! ## Monomials are smooth -/

/-- `x ↦ x ^ m` is smooth at nonzero points, and everywhere for `m ≥ 0`. -/
theorem contDiffAt_zpow_complex (m : ℤ) {x : ℂ} (h : x ≠ 0 ∨ 0 ≤ m) (n : ℕ∞ω) :
    ContDiffAt ℂ n (fun x : ℂ => x ^ m) x := by
  rcases m with k | k
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact (contDiff_id.pow k).contDiffAt
  · have hx : x ≠ 0 := h.resolve_right (by omega)
    simp only [zpow_negSucc]
    exact (contDiff_id.pow (k + 1)).contDiffAt.inv (pow_ne_zero _ hx)

/-- The real coordinates are smooth into `ℂ`. -/
theorem contDiff_ofReal_comp {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {f : α → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => (f x : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hf
