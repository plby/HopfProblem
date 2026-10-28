/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group

/-!
# Reversal and rebasing of peripheral monodromy

For a representation `ρ` of a group on an abelian group `L`, the coinvariants
`L / (1 - ρ g) L` of `g` and of the reversed, rebased element `h g⁻¹ h⁻¹` are identified by
`x ↦ -ρ(h) ρ(g)⁻¹ x`; a cocycle `λ` is carried to `λ_{h g⁻¹ h⁻¹}` under this identification. A
lifted section `E (s + 1) = M (E s) + λ` reverses with defect `-M⁻¹ λ`.
-/

@[expose] public noncomputable section
open Set Function
set_option autoImplicit false
universe u v w a b
namespace PeripheralTransport

/-- The inverse of the product of inverted peripheral generators. -/
theorem inverse_peripheral {G : Type u} [Group G] (a₁ a₂ : G) :
    (a₁⁻¹*a₂⁻¹)⁻¹ = a₂*a₁ ∧
    (a₁⁻¹*a₂⁻¹)⁻¹ = a₁⁻¹*((a₁*a₂)⁻¹)⁻¹*a₁ := by
  constructor <;> group

section
variable {G : Type u} [Group G] {L : Type v} [AddCommGroup L]
variable (ρ : G →* (L ≃ₗ[ℤ] L))

/-- The coinvariants `L / (1 - ρ g) L` of an element `g`. -/
abbrev coinvariants (g : G) := L ⧸ (LinearMap.id - (ρ g).toLinearMap).range

private theorem rho_conj_apply (g h : G) (x : L) :
    ρ (h*g⁻¹*h⁻¹) x = ρ h ((ρ g).symm ((ρ h).symm x)) := by
  rw [map_mul, map_mul, map_inv, map_inv]
  rfl

/-- The identification of the coinvariants of `g` with those of `h g⁻¹ h⁻¹` induced by
`x ↦ -ρ(h) ρ(g)⁻¹ x`. -/
def reverseRebase (g h : G) : coinvariants ρ g ≃ₗ[ℤ] coinvariants ρ (h*g⁻¹*h⁻¹) :=
  Submodule.Quotient.equiv _ _ (((ρ g).symm.trans (ρ h)).trans (LinearEquiv.neg ℤ)) (by
    rw [← LinearMap.range_comp]
    have : (((ρ g).symm.trans (ρ h)).trans (LinearEquiv.neg ℤ)).toLinearMap.comp
        (LinearMap.id - (ρ g).toLinearMap) =
        (LinearMap.id - (ρ (h*g⁻¹*h⁻¹)).toLinearMap).comp (ρ h).toLinearMap := by
      ext x
      have hc : ρ (h*g⁻¹*h⁻¹) (ρ h x) = ρ h ((ρ g).symm x) := by
        rw [map_mul, map_mul, map_inv, map_inv]
        exact congrArg (ρ h) (congrArg (ρ g).symm ((ρ h).symm_apply_apply x))
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.neg_apply, hc,
        LinearEquiv.symm_apply_apply, map_sub]
      abel
    rw [this, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)])

theorem reverseRebase_mk (g h : G) (x : L) :
    reverseRebase ρ g h ((LinearMap.id - (ρ g).toLinearMap).range.mkQ x) =
      (LinearMap.id - (ρ (h*g⁻¹*h⁻¹)).toLinearMap).range.mkQ (-(ρ h) ((ρ g).symm x)) := rfl

/-- A cocycle `λ` on the reversed rebased element `h g⁻¹ h⁻¹`, and its class in the
coinvariants under `reverseRebase`. -/
theorem cocycle_reverse_rebase (lam : G → L)
    (hlam : ∀ g h, lam (g*h) = lam g + ρ g (lam h)) (g h : G) :
    lam g⁻¹ = -(ρ g).symm (lam g) ∧
    lam (h*g⁻¹*h⁻¹) = lam h - ρ (h*g⁻¹*h⁻¹) (lam h) - ρ h ((ρ g).symm (lam g)) ∧
    reverseRebase ρ g h ((LinearMap.id - (ρ g).toLinearMap).range.mkQ (lam g)) =
      (LinearMap.id - (ρ (h*g⁻¹*h⁻¹)).toLinearMap).range.mkQ (lam (h*g⁻¹*h⁻¹)) := by
  have h1 : lam 1 = 0 := by
    have := hlam 1 1
    rw [mul_one, map_one, LinearEquiv.coe_one, id] at this
    simpa using this
  have hinv : ∀ k : G, lam k⁻¹ = -(ρ k).symm (lam k) := by
    intro k
    have := hlam k k⁻¹
    rw [mul_inv_cancel, h1] at this
    have h2 := congrArg (ρ k).symm this
    rw [map_zero, map_add, LinearEquiv.symm_apply_apply] at h2
    exact eq_neg_of_add_eq_zero_right h2.symm
  have hk : lam (h*g⁻¹*h⁻¹) = lam h - ρ (h*g⁻¹*h⁻¹) (lam h) - ρ h ((ρ g).symm (lam g)) := by
    have hc : ∀ x, ρ (h*g⁻¹) x = ρ h ((ρ g).symm x) := by
      intro x; rw [map_mul, map_inv]; rfl
    rw [hlam, hlam, hinv, hinv, rho_conj_apply, hc]
    simp only [map_neg]
    abel
  refine ⟨hinv g, hk, ?_⟩
  rw [reverseRebase_mk, hk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨-lam h, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_neg]
  abel

end

/-- Reversal of a lifted section `E (s + 1) = M (E s) + λ` along a conjugacy `C M⁻¹ = M' C`
has defect `-C (M⁻¹ λ)`. -/
theorem boundary_reverse {E : Type u} [AddCommGroup E] [Module ℝ E]
    (M M' C : E ≃ₗ[ℝ] E) (hC : ∀ x, C (M.symm x) = M' (C x))
    (E₀ : ℝ → E) (lam : E) (hE : ∀ s, E₀ (s+1) = M (E₀ s)+lam) :
    ∀ s, C (E₀ (-(s+1))) = M' (C (E₀ (-s))) - C (M.symm lam) := by
  intro s
  have h := hE (-(s+1))
  rw [show -(s+1)+1 = -s by ring] at h
  have h2 : E₀ (-(s+1)) = M.symm (E₀ (-s)) - M.symm lam := by
    rw [h, map_add, LinearEquiv.symm_apply_apply, add_sub_cancel_right]
  rw [h2, map_sub, hC]
end PeripheralTransport
end
