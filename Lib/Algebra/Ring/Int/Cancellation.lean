/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Int.Basic

/-!
# A cancellation lemma for two integer equations

If `t ≠ 0` and `t (c - b) = 0`, then `b = c`; substituting into `r c = (r + s) p - s b` gives
`(r + s) c = (r + s) p`, hence `c = p` when `r + s ≠ 0`.

* `Int.eq_of_two_cancellation_equations` : `b = c` and `c = p`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u v w

namespace Int

/-- Two integer equations `r c = (r + s) p - s b` and `t (c - b) = 0`, with `t ≠ 0` and
`r + s ≠ 0`, force `b = c = p`. -/
theorem eq_of_two_cancellation_equations (r s t p b c : ℤ)
    (ht : t ≠ 0) (hrs : r + s ≠ 0)
    (h₁ : r * c = (r + s) * p - s * b) (h₂ : t * (c - b) = 0) :
    b = c ∧ c = p := by
  have hbc : b = c := (Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp h₂).resolve_left ht)).symm
  subst hbc
  refine ⟨rfl, ?_⟩
  have h : (r + s) * b = (r + s) * p := by rw [Int.add_mul, h₁, Int.sub_add_cancel]
  exact Int.eq_of_mul_eq_mul_left hrs h

end Int
