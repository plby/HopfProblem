/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Data.ZMod.Basic

/-!
# Cocycles on free products of finite cyclic groups

Let `∗ᵢ ℤ/mᵢ` act linearly on an abelian group `E` by `ρ`, with generators `gᵢ`.  A family of
vectors `wᵢ` with vanishing norms `∑_{j < mᵢ} ρ(gᵢ)^j wᵢ = 0` is the family of generator values of
a unique `1`-cocycle `c(gh) = c(g) + ρ(g) c(h)`: the affine maps `x ↦ ρ(gᵢ) x + wᵢ` have order
dividing `mᵢ`, so the universal property of the free product gives an affine action, whose
translation part is the cocycle.
-/

universe u v w

@[expose] public noncomputable section

set_option autoImplicit false

open Set Function
open scoped BigOperators Matrix

namespace CyclicFreeProductCocycle

variable {ι : Type u} (m : ι → ℕ) {E : Type v} [AddCommGroup E]

/-- The affine map `x ↦ r x + w`. -/
private def affine (r : E ≃ₗ[ℤ] E) (w : E) : E ≃ᵃ[ℤ] E :=
  r.toAffineEquiv.trans (AffineEquiv.constVAdd ℤ E w)

omit m in
private theorem affine_apply (r : E ≃ₗ[ℤ] E) (w x : E) : affine r w x = w + r x := rfl

omit m in
private theorem affine_pow_apply (r : E ≃ₗ[ℤ] E) (w : E) (k : ℕ) (x : E) :
    (affine r w ^ k) x = (r ^ k) x + ∑ j ∈ Finset.range k, (r ^ j) w := by
  induction k generalizing x with
  | zero => simp [AffineEquiv.coe_one]
  | succ k ih =>
    rw [pow_succ', AffineEquiv.coe_mul, Function.comp_apply, ih, affine_apply, map_add,
      Finset.sum_range_succ', pow_succ', LinearEquiv.mul_apply]
    simp only [pow_zero, LinearEquiv.coe_one, id_eq, map_sum, ← LinearEquiv.mul_apply, ← pow_succ']
    abel

set_option linter.unusedVariables false in
/-- A cocycle on a free product of finite cyclic groups with prescribed values on the generators,
provided the generator values have vanishing norms. -/
theorem exists_prescribed_cocycle
    (rho : Monoid.CoprodI (fun i => Multiplicative (ZMod (m i))) →* (E ≃ₗ[ℤ] E))
    (w : ι → E) (hm : ∀ i, 0 < m i)
    (hNorm : ∀ i, ∑ j ∈ Finset.range (m i),
      rho ((Monoid.CoprodI.of (M := fun i => Multiplicative (ZMod (m i))) (i := i) (Multiplicative.ofAdd (1 : ZMod (m i)))) ^ j) (w i) = 0) :
  ∃ c : Monoid.CoprodI (fun i => Multiplicative (ZMod (m i))) → E,
    (∀ g h, c (g*h)=c g+rho g (c h)) ∧
    (∀ i, c (Monoid.CoprodI.of (M := fun i => Multiplicative (ZMod (m i))) (i := i) (Multiplicative.ofAdd (1 : ZMod (m i)))) = w i) ∧
    ∀ g, c g⁻¹ = -(rho g⁻¹ (c g)) := by
  let gen : ∀ i, Monoid.CoprodI (fun i => Multiplicative (ZMod (m i))) := fun i =>
    Monoid.CoprodI.of (M := fun i => Multiplicative (ZMod (m i))) (i := i)
      (Multiplicative.ofAdd (1 : ZMod (m i)))
  let T : ∀ i, E ≃ᵃ[ℤ] E := fun i => affine (rho (gen i)) (w i)
  have hgenpow : ∀ i, gen i ^ m i = 1 := by
    intro i
    simp only [gen, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero,
      map_one]
  have hTpow : ∀ i, T i ^ m i = 1 := by
    intro i
    ext x
    have hN : ∑ j ∈ Finset.range (m i), rho (gen i ^ j) (w i) = 0 := hNorm i
    rw [affine_pow_apply, ← map_pow, hgenpow i, map_one, LinearEquiv.coe_one, id_eq]
    simp only [map_pow] at hN ⊢
    rw [hN, add_zero, AffineEquiv.coe_one, id_eq]
  -- the cyclic factor homomorphisms into the affine group
  let f : ∀ i, Multiplicative (ZMod (m i)) →* (E ≃ᵃ[ℤ] E) := fun i =>
    AddMonoidHom.toMultiplicativeLeft
      (ZMod.lift (m i) ⟨zmultiplesHom (Additive (E ≃ᵃ[ℤ] E)) (Additive.ofMul (T i)), by
        simp only [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hTpow i, ofMul_one]⟩)
  have hf : ∀ i, f i (Multiplicative.ofAdd 1) = T i := by
    intro i
    have h1 : (Multiplicative.ofAdd (1 : ZMod (m i))) =
        Multiplicative.ofAdd (((1 : ℤ) : ZMod (m i))) := by rw [Int.cast_one]
    rw [h1]
    show Additive.toMul (ZMod.lift (m i) _ ((1 : ℤ) : ZMod (m i))) = T i
    rw [ZMod.lift_coe]
    simp
  let Φ := Monoid.CoprodI.lift f
  have hΦlin : (AffineEquiv.linearHom).comp Φ = rho := by
    apply Monoid.CoprodI.ext_hom
    intro i
    apply MonoidHom.ext
    intro a
    -- both sides are determined by the generator of the cyclic factor
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
    have hn : (Multiplicative.ofAdd ((n : ℤ) : ZMod (m i))) = (Multiplicative.ofAdd 1) ^ n := by
      rw [← ofAdd_zsmul, zsmul_one]
    simp only [MonoidHom.comp_apply, Φ, Monoid.CoprodI.lift_of, hn, map_zpow, hf]
    rfl
  have hc : ∀ g h, Φ (g * h) 0 = Φ g 0 + rho g (Φ h 0) := by
    intro g h
    have hlin : (Φ g).linear = rho g := congrArg (fun F => F g) hΦlin
    rw [map_mul, AffineEquiv.coe_mul, Function.comp_apply]
    have := (Φ g).map_vadd 0 (Φ h 0)
    simp only [vadd_eq_add, add_zero, hlin] at this
    rw [this, add_comm]
  refine ⟨fun g => Φ g 0, hc, ?_, ?_⟩
  · intro i
    show Φ (gen i) 0 = w i
    simp only [Φ, gen, Monoid.CoprodI.lift_of, hf, T, affine_apply, map_zero, add_zero]
  · intro g
    have h1 := hc g⁻¹ g
    rw [inv_mul_cancel, map_one, AffineEquiv.coe_one, id_eq] at h1
    exact eq_neg_of_add_eq_zero_left h1.symm

end CyclicFreeProductCocycle
