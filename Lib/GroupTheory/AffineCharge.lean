/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# The character of an affine lift group

Let `G` act on a real vector space `E` by affine maps `x ↦ A_g x + d_g`, so that
`d_{gh} = d_g + A_g d_h`, and let `γ` be an `A`-invariant linear form.  Then
`g ↦ s · γ(d_g)` is additive: `γ(d_{gh}) = γ(d_g) + γ(d_h)`.  If it takes integer values on a
generating set, it takes integer values everywhere, and is an integer character of `G`; being
valued in an abelian group it is invariant under conjugation.
-/

universe u v w

@[expose] public noncomputable section

set_option autoImplicit false

open Set Function

namespace AffineCharge

variable {G : Type u} [Group G] {E : Type v} [AddCommGroup E] [Module ℝ E]

/-- An invariant form of the translation parts of an affine action which is integral on
generators is an integer character. -/
theorem integer_character_on_generators (A : G →* (E ≃ₗ[ℝ] E)) (d : G → E)
    (hd : ∀ g h, d (g*h)=d g+A g (d h)) (gamma : E →ₗ[ℝ] ℝ)
    (hgamma : ∀ g x, gamma (A g x)=gamma x) (scale : ℝ)
    (S : Set G) (hS : Subgroup.closure S=⊤)
    (hInt : ∀ g ∈ S, ∃ z : ℤ, scale*gamma (d g)=(z:ℝ)) :
  ∃ chi : G →* Multiplicative ℤ,
    (∀ g, ((chi g).toAdd:ℝ)=scale*gamma (d g)) ∧
    (∀ g h, chi (h*g*h⁻¹)=chi g) ∧
    ∀ g v, d g=v → ((chi g).toAdd:ℝ)=scale*gamma v := by
  set f : G → ℝ := fun g => scale * gamma (d g) with hfdef
  have hmul : ∀ g h, f (g * h) = f g + f h := by
    intro g h
    simp only [f, hd, map_add, hgamma, mul_add]
  have hone : f 1 = 0 := by
    have := hmul 1 1
    rw [one_mul] at this
    linarith
  have hinv : ∀ g, f g⁻¹ = - f g := by
    intro g
    have := hmul g⁻¹ g
    rw [inv_mul_cancel, hone] at this
    linarith
  let K : Subgroup G :=
    { carrier := {g | ∃ z : ℤ, f g = z}
      one_mem' := ⟨0, by simp [hone]⟩
      mul_mem' := by
        rintro a b ⟨za, ha⟩ ⟨zb, hb⟩
        exact ⟨za + zb, by simp only [hmul, ha, hb, Int.cast_add]⟩
      inv_mem' := by
        rintro a ⟨za, ha⟩
        exact ⟨-za, by simp only [hinv, ha, Int.cast_neg]⟩ }
  have hall : ∀ g, ∃ z : ℤ, f g = z := by
    intro g
    have hK : Subgroup.closure S ≤ K := (Subgroup.closure_le K).2 fun g hg => hInt g hg
    rw [hS] at hK
    exact hK (Subgroup.mem_top g)
  choose z hz using hall
  have hzmul : ∀ g h, z (g * h) = z g + z h := by
    intro g h
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, ← hz, ← hz, ← hz, hmul]
  let chi : G →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (z g)
      map_one' := by
        show Multiplicative.ofAdd (z 1) = Multiplicative.ofAdd 0
        congr 1
        apply Int.cast_injective (α := ℝ)
        rw [← hz, hone, Int.cast_zero]
      map_mul' := fun g h => by
        show Multiplicative.ofAdd (z (g * h)) = Multiplicative.ofAdd (z g + z h)
        rw [hzmul] }
  have hchi : ∀ g, ((chi g).toAdd : ℝ) = f g := fun g => (hz g).symm
  refine ⟨chi, hchi, ?_, ?_⟩
  · intro g h
    rw [map_mul, map_mul, map_inv, mul_comm (chi h), mul_assoc, mul_inv_cancel, mul_one]
  · rintro g v rfl
    exact hchi g

end AffineCharge
