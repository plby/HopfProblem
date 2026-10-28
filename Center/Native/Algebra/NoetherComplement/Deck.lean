/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.AffineDeckComparison
import Center.Native.DeckGroupCharacter
import Center.Native.Algebra.NoetherComplement.Character
import Center.Native.Algebra.NoetherComplement.OpenComparison
import Lib.GroupTheory.AffineLatticeExtension.CharacterTorsion

/-!
# The deck group is torsion-free and does not split

The deck character takes the values `12 γ(l)` on translations, `4`, `-3`, `-1` on the three
finite lifts (`character_values`). On a lift `t(k) d_i^j` of a nontrivial element of the `i`-th
factor it is `12 γ(k) + 4j` resp. `12 γ(k) - 3j`, which is nonzero for `0 < j < mᵢ`; hence the
deck group is torsion-free (`actual_deck_torsion_free`), and the projection to `Γ` has no
section, as a section would send `a₁` to an element of order three (`actual_deck_nonsplit`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- The deck character on translations and on the finite lifts. -/
theorem character_values :
    (∀ l, deckCharacter (dTrans l) = Multiplicative.ofAdd (12 * γ l)) ∧
    deckCharacter dLift₁ = Multiplicative.ofAdd 4 ∧
    deckCharacter dLift₂ = Multiplicative.ofAdd (-3) ∧
    deckCharacter dLift₀ = Multiplicative.ofAdd (-1) :=
  ⟨fun l => deckCharacter_dTrans l, deckCharacter_dLift₁, deckCharacter_dLift₂,
    deckCharacter_dLift₀⟩

/-- The pulled-back deck character on the abstract deck group. -/
private abbrev chi : Deck nativeAffineData →* Multiplicative ℤ :=
  deckCharacter.comp nativeDeckEquiv.toMonoidHom

private theorem chi_translation (k : Λ) :
    chi (translation nativeAffineData (Multiplicative.ofAdd k)) = Multiplicative.ofAdd (12 * k 0) := by
  change deckCharacter (nativeDeckEquiv _) = _
  rw [native_deck_comparisons.2.1, deckCharacter_dTrans]

private theorem chi_finiteLift :
    chi (finiteLift nativeAffineData 0) = Multiplicative.ofAdd 4 ∧
    chi (finiteLift nativeAffineData 1) = Multiplicative.ofAdd (-3) := by
  refine ⟨?_, ?_⟩
  · change deckCharacter (nativeDeckEquiv _) = _
    rw [native_deck_comparisons.2.2.1, deckCharacter_dLift₁]
  · change deckCharacter (nativeDeckEquiv _) = _
    rw [native_deck_comparisons.2.2.2.1, deckCharacter_dLift₂]

private theorem abstract_torsion_free (x : Deck nativeAffineData) (hx : IsOfFinOrder x) : x = 1 := by
  refine character_torsion_free nativeAffineData.order (deckExtension nativeAffineData) ?_ chi ?_ x hx
  · intro y hy
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
    have h : n • Multiplicative.toAdd y = 0 := by rw [← toAdd_pow, hpow, toAdd_one]
    rcases smul_eq_zero.mp h with h | h
    · exact absurd h hn.ne'
    · exact Multiplicative.toAdd.injective (by rw [h, toAdd_one])
  · intro i a ha x hxa
    have hord : nativeAffineData.order = ![3,4] := nativeAffineData_values.1
    -- write `a` as a power of the generator
    have hne : NeZero (nativeAffineData.order i) := ⟨by fin_cases i <;> simp [hord]⟩
    set j := (Multiplicative.toAdd a).val with hj
    have hjlt : j < nativeAffineData.order i := ZMod.val_lt _
    have hj0 : j ≠ 0 := by
      intro h0
      apply ha
      rw [Multiplicative.zmod_eq_pow a, ← hj, h0, pow_zero]
    have hproj : (deckExtension nativeAffineData).rightHom (finiteLift nativeAffineData i ^ j) =
        Monoid.CoprodI.of a := by
      rw [map_pow]
      change (cyclicGenerator nativeAffineData.order i) ^ j = _
      rw [cyclicGenerator, ← map_pow, ← Multiplicative.zmod_eq_pow a]
    -- the quotient by the finite lift power is a translation
    have hker : x * (finiteLift nativeAffineData i ^ j)⁻¹ ∈
        (deckExtension nativeAffineData).inl.range := by
      rw [(deckExtension nativeAffineData).range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
        map_mul, map_inv, hxa, hproj, mul_inv_cancel]
    obtain ⟨k, hk⟩ := hker
    have hx' : x = translation nativeAffineData k * finiteLift nativeAffineData i ^ j := by
      rw [show translation nativeAffineData k = (deckExtension nativeAffineData).inl k from rfl, hk,
        inv_mul_cancel_right]
    rw [hx', map_mul, map_pow]
    have hk' := chi_translation (Multiplicative.toAdd k)
    rw [ofAdd_toAdd] at hk'
    rw [hk']
    intro h
    have h' := congrArg Multiplicative.toAdd h
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [chi_finiteLift.1] at h'
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at h'
      have : j < 3 := by simpa [hord] using hjlt
      omega
    · rw [chi_finiteLift.2] at h'
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at h'
      have : j < 4 := by simpa [hord] using hjlt
      omega

/-- The deck group is torsion-free. -/
theorem actual_deck_torsion_free (g : DeckGroup) (h : IsOfFinOrder g) : g = 1 := by
  have h' : IsOfFinOrder (nativeDeckEquiv.symm g) := nativeDeckEquiv.symm.toMonoidHom.isOfFinOrder h
  have := abstract_torsion_free _ h'
  rw [MulEquiv.symm_apply_eq, map_one] at this
  exact this

/-- The projection of the deck group onto `Γ` has no section. -/
theorem actual_deck_nonsplit :
    ¬ ∃ s : Γ →* DeckGroup, nativeDeckProjection.comp s = MonoidHom.id Γ := by
  rintro ⟨s, hs⟩
  have hfin : IsOfFinOrder (s a₁) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, by rw [← map_pow, a₁_pow_three, map_one]⟩
  have h1 := actual_deck_torsion_free _ hfin
  have h2 := congrArg (fun f => f a₁) hs
  simp only [MonoidHom.comp_apply, h1, map_one, MonoidHom.id_apply] at h2
  have h3 := congrArg (fun g => (homologyRep g : M4)) h2
  simp only [map_one, Units.val_one, homologyRep_a₁, A₁gl_val] at h3
  revert h3
  decide

end
end Center.Native.Algebra.NoetherComplement
