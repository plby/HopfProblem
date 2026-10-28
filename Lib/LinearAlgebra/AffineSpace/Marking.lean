/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Change of marking of affine lattice actions

Conjugating an affine map `F x = A x + c` of a real vector space by a linear involution `S` with
`S A S = A⁻¹` gives the affine map `x ↦ A⁻¹ x + S c`; powers that are translations by `v` become
translations by `S v`, and a character `χ` with `χ ∘ S = -χ` changes sign on the transported
translations. An isomorphism of lattices transports a marked extension (action, character,
splitting vector, cocycle and charges) simultaneously.
-/

@[expose] public noncomputable section
open Set Function
set_option autoImplicit false
universe u v w a b
namespace AffineMarking
section
variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- A linear automorphism viewed as an affine automorphism. -/
def linearAffine (S : E ≃ₗ[ℝ] E) : E ≃ᵃ[ℝ] E := S.toAffineEquiv

/-- Transport of an affine map `F x = A x + c`, of its power `F^m = t_v` and of a character `χ`
along a linear involution `S` with `S A S = A⁻¹` and `χ ∘ S = -χ`. -/
theorem involution_lifts (F : E ≃ᵃ[ℝ] E) (S : E ≃ₗ[ℝ] E)
    (hS : Function.Involutive S) (hA : ∀ x, S (F.linear (S x)) = F.linear.symm x)
    (m : ℕ) (hm : 0 < m) (v : E) (hv : ∀ x, (F^[m]) x = x+v)
    (Λ : AddSubgroup E) (hΛ : ∀ x, x ∈ Λ ↔ S x ∈ Λ) (hvΛ : v ∈ Λ)
    (χ : E →ₗ[ℝ] ℝ) (hχ : ∀ x, χ (F.linear x) = χ x)
    (hχS : ∀ x, χ (S x) = -χ x) :
    (∀ x, S (F (S x)) = F.linear.symm x + S (F 0)) ∧
    (∀ x, S (F.symm (S x)) = F.linear x - S (F.linear.symm (F 0))) ∧
    (∀ x, (fun y => S (F (S y)))^[m] x = x+S v) ∧
    (∀ x, (fun y => S (F.symm (S y)))^[m] x = x-S v) ∧
    S v ∈ Λ ∧ -S v ∈ Λ ∧
    χ (S v) = -χ v ∧ χ (-S v) = χ v ∧
    χ (S.symm (S v)) = χ v ∧ χ (S.symm (-S v)) = -χ v ∧
    (F.linear (F 0) = F 0 → -S (F.linear.symm (F 0)) = -S (F 0)) := by
  -- `F x = A x + F 0` and `F⁻¹ y = A⁻¹ y - A⁻¹ (F 0)`
  have hF : ∀ x, F x = F.linear x + F 0 := by
    intro x
    have := F.toAffineMap.linearMap_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at this
    change F.linear x = F x - F 0 at this
    rw [this]; abel
  have hFs : ∀ y, F.symm y = F.linear.symm y - F.linear.symm (F 0) := by
    intro y
    apply F.injective
    rw [AffineEquiv.apply_symm_apply, hF, map_sub, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    abel
  -- `S A⁻¹ S = A`
  have hA' : ∀ x, S (F.linear.symm (S x)) = F.linear x := by
    intro x
    have h := hA (S (F.linear.symm (S x)))
    rw [hS, LinearEquiv.apply_symm_apply, hS] at h
    have h2 := congrArg F.linear h
    rw [LinearEquiv.apply_symm_apply] at h2
    exact h2.symm
  -- conjugated iterates
  have hiter : ∀ (f : E → E) (k : ℕ) (x : E), (fun y => S (f (S y)))^[k] x = S (f^[k] (S x)) := by
    intro f k
    induction k with
    | zero => intro x; simp [hS x]
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, hS, ← Function.iterate_succ_apply' f]
  have hvs : ∀ y, (F.symm^[m]) y = y - v := by
    intro y
    have hl : Function.LeftInverse (⇑F.symm)^[m] (⇑F)^[m] :=
      (Function.LeftInverse.iterate (fun x => F.symm_apply_apply x) m)
    have := hl (y - v)
    rwa [hv, sub_add_cancel] at this
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, (hΛ v).1 hvΛ,
    neg_mem ((hΛ v).1 hvΛ), hχS v, by rw [map_neg, hχS, neg_neg], by rw [S.symm_apply_apply],
    by rw [map_neg, S.symm_apply_apply, map_neg], fun hc => ?_⟩
  · rw [hF, map_add, hA]
  · rw [hFs, map_sub, hA']
  · rw [hiter, hv, map_add, hS]
  · rw [hiter, hvs, map_sub, hS]
  · have : F.linear.symm (F 0) = F 0 := by
      calc F.linear.symm (F 0) = F.linear.symm (F.linear (F 0)) := by rw [hc]
        _ = F 0 := F.linear.symm_apply_apply _
    rw [this]
end

/-- Transport of a marked lattice extension along an isomorphism `S : L ≃ L'`: the action, the
character, the splitting vector `s` with `χ s = 1`, the cocycle and the marked vectors with their
charges are transported simultaneously. -/
theorem marked_extension_transport
    {G : Type u} [Group G] {L : Type v} {L' : Type w}
    [AddCommGroup L] [AddCommGroup L']
    (A : G →* (L ≃ₗ[ℤ] L)) (χ : L →+ ℤ) (s : L)
    (hχ : ∀ g x, χ (A g x) = χ x) (hs : χ s = 1)
    (S : L ≃+ L') {I : Type a} (v : I → L) :
    (∀ g x, χ (S.symm (S (A g (S.symm x)))) = χ (S.symm x)) ∧
    χ (S.symm (S s)) = 1 ∧
    (∀ g, S (A g s-s) = S (A g (S.symm (S s)))-S s) ∧
    (∀ i, S (v i-(χ (v i)) • s) = S (v i)-(χ (v i)) • S s) ∧
    (∀ i, χ (S.symm (S (v i))) = χ (v i)) ∧
    (∀ i, S (v i) = S (v i-(χ (v i)) • s)+(χ (v i)) • S s) := by
  refine ⟨fun g x => ?_, by rw [S.symm_apply_apply, hs], fun g => ?_, fun i => ?_,
    fun i => by rw [S.symm_apply_apply], fun i => ?_⟩
  · rw [S.symm_apply_apply, hχ]
  · rw [S.symm_apply_apply, map_sub]
  · rw [map_sub, map_zsmul]
  · rw [map_sub, map_zsmul, sub_add_cancel]
end AffineMarking
end
