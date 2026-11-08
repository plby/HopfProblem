/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Integer-valued characters kill torsion

A homomorphism `ψ : G → ℤ` (written multiplicatively as `G →* Multiplicative ℤ`) vanishes on
every element of finite order: `g ^ m = 1` with `m > 0` gives `m ψ(g) = 0`, hence `ψ(g) = 0`
because `ℤ` is torsion free.

## Main results

* `MonoidHom.intCharacter_eq_zero_of_isOfFinOrder`
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

universe u v w

namespace MonoidHom

/-- An integer-valued character vanishes on every element of finite order. -/
theorem intCharacter_eq_zero_of_isOfFinOrder {G : Type u} [Group G]
    (χ : G →* Multiplicative ℤ) (g : G) (hg : IsOfFinOrder g) :
    (χ g).toAdd = 0 := by
  obtain ⟨m, hm, hgm⟩ := hg.exists_pow_eq_one
  have h : ((χ g) ^ m).toAdd = 0 := by rw [← map_pow, hgm, map_one]; rfl
  rw [toAdd_pow, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hm.ne')

end MonoidHom
