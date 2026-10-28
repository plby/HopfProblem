/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# A kernel witness obstructs factorization

If `ρ g = 1` but `R g ≠ 1`, then `R` does not factor through `ρ`, not even up to conjugation in
the target.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MonoidHom
section
universe u v w x
variable {G : Type u} {H : Type v} {J : Type w} [Group G] [Group H] [Group J]

/-- A homomorphism nontrivial on an element of the kernel of `ρ` does not factor through `ρ`. -/
theorem no_factor_of_kernel_witness (rho : G →* H) (R : G →* J) (g : G)
    (hker : rho g = 1) (hne : R g ≠ 1) : ¬ ∃ F : H →* J, R = F.comp rho := by
  rintro ⟨F, rfl⟩
  exact hne (by rw [comp_apply, hker, map_one])

/-- A homomorphism nontrivial on an element of the kernel of `ρ` does not factor through `ρ` up to
conjugation. -/
theorem functorial_kernel_obstruction (rho : G →* H) (R : G →* J) (g : G)
    (hker : rho g = 1) (hne : R g ≠ 1) :
    ∀ F : H →* J, ∀ c : J, ¬ ∀ a, R a = c * F (rho a) * c⁻¹ := by
  intro F c h
  exact hne (by rw [h g, hker, map_one, mul_one, mul_inv_cancel])

end
end MonoidHom
