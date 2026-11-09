/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.RepresentationTheory.ParabolicCocycles

/-!
# An unused statement on the peripheral loops of the free group of rank two

For an action `ρ` of the free group `F(a₁, a₂)` on an abelian group by additive automorphisms,
the peripheral monodromies `Sᵢ = ρ (aᵢ)`, `a₀ = (a₁ a₂)⁻¹`, satisfy `S₀ S₁ S₂ = 1`
(`peripheral_product`).  Moved verbatim from `Lib.RepresentationTheory.ParabolicCocycles`.
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

universe u v w

namespace AddEquiv.Parabolic

section Normalization

variable {M : Type u} [AddCommGroup M] (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))

/-- The peripheral monodromies satisfy `S₀ S₁ S₂ = 1`. -/
theorem peripheral_product (x : M) :
    (ρ (punctureLoop 0)).toAdd ((ρ (punctureLoop 1)).toAdd ((ρ (punctureLoop 2)).toAdd x)) = x := by
  rw [← action_mul, ← action_mul]
  have h : punctureLoop 0 * punctureLoop 1 * punctureLoop 2 = 1 := by
    simp [punctureLoop, mul_assoc]
  rw [h, action_one]

end Normalization

end AddEquiv.Parabolic

end

#print axioms AddEquiv.Parabolic.peripheral_product
