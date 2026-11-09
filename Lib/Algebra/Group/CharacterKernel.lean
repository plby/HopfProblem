/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Tactic.LinearCombination

/-!
# Integer characters that agree on the kernel of a character

Two characters `α β : G →* Multiplicative ℤ` that agree on the kernel of a character `θ` and
differ by `c` on an element `μ` with `θ μ = 1` differ by `c θ`
(`MonoidHom.sub_eq_mul_of_eqOn_ker`).
-/

@[expose] public section

set_option autoImplicit false

namespace MonoidHom

/-- Two characters of a group which agree on the kernel of a character `θ` and differ by `c` on an
element `μ` with `θ(μ) = 1` differ by `c θ`: write `g = (g μ^{-θ(g)}) μ^{θ(g)}`. -/
theorem sub_eq_mul_of_eqOn_ker {G : Type*} [Group G] (θ α β : G →* Multiplicative ℤ)
    (μ : G) (c : ℤ) (hμ : θ μ = Multiplicative.ofAdd 1) (hker : ∀ g, θ g = 1 → α g = β g)
    (hperiod : (α μ).toAdd - (β μ).toAdd = c) (g : G) :
    (α g).toAdd - (β g).toAdd = c * (θ g).toAdd := by
  have key := hker (g * μ ^ (-(θ g).toAdd)) (by
    rw [map_mul, map_zpow, hμ]
    apply Multiplicative.toAdd.injective
    simp)
  have h := congrArg Multiplicative.toAdd key
  simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul] at h
  linear_combination h + (θ g).toAdd * hperiod

end MonoidHom

end
