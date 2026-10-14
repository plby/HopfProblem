/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.GroupTheory.FreeProduct.Torsion
import Center.Native.BaseFaithful
import Center.Native.DeckGroupProper

/-!
# Stabilisers in `Γ = ℤ/3 * ℤ/4` are conjugate into the factors

Under proper discontinuity of `Γ` on `ℍ` (placeholder P2′), an element `g ≠ 1` fixing a point
`h ∈ ℍ` has finite order (the stabiliser of `h` is finite, `ProperlyDiscontinuousSMul` applied to
`K = L = {h}`), hence by the torsion theorem for free products
(`Lib/GroupTheory/FreeProduct/Torsion.lean`, through `Γ ≅ CoprodI CyclicFactor`) it is conjugate to
a nontrivial power of `a₁` or `a₂`.  This is `baseFixedPointConjugate_of_properlyDiscontinuous`:
the former placeholder P1′ follows from P2′, so the open center has a single base hypothesis.
-/

open UpperHalfPlane

namespace Center.Native

theorem ofCoprodI_of_false (x : CyclicFactor false) :
    ofCoprodI (Monoid.CoprodI.of (M := CyclicFactor) (i := false) x) = Monoid.Coprod.inl x := by
  rw [ofCoprodI, Monoid.CoprodI.lift_of (M := CyclicFactor) _ (i := false)]

theorem ofCoprodI_of_true (x : CyclicFactor true) :
    ofCoprodI (Monoid.CoprodI.of (M := CyclicFactor) (i := true) x) = Monoid.Coprod.inr x := by
  rw [ofCoprodI, Monoid.CoprodI.lift_of (M := CyclicFactor) _ (i := true)]

/-- `toCoprodI` is also a right inverse of `ofCoprodI`. -/
theorem toCoprodI_comp_ofCoprodI :
    toCoprodI.comp ofCoprodI = MonoidHom.id (Monoid.CoprodI CyclicFactor) := by
  apply Monoid.CoprodI.ext_hom
  intro b
  cases b
  · refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [ofCoprodI_of_false, toCoprodI, Monoid.Coprod.lift_apply_inl]
  · refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [ofCoprodI_of_true, toCoprodI, Monoid.Coprod.lift_apply_inr]

/-- An element of `Γ` of finite order is `1` or conjugate to a nontrivial power of `a₁` or `a₂`. -/
theorem eq_one_or_conj_of_isOfFinOrder (g : Γ) (hg : IsOfFinOrder g) :
    g = 1 ∨ ∃ u : Γ, (∃ k, 0 < k ∧ k < 3 ∧ g = u * a₁ ^ k * u⁻¹) ∨
      (∃ k, 0 < k ∧ k < 4 ∧ g = u * a₂ ^ k * u⁻¹) := by
  have hg' : IsOfFinOrder (toCoprodI g) := toCoprodI.isOfFinOrder hg
  rcases Monoid.CoprodI.eq_one_or_exists_conj_of_isOfFinOrder (toCoprodI g) hg' with h1 | ⟨b, x, u, hu⟩
  · left
    exact toCoprodI_injective (by rw [h1, map_one])
  · have hback : g = ofCoprodI u * ofCoprodI (Monoid.CoprodI.of x) * (ofCoprodI u)⁻¹ := by
      have := congrArg ofCoprodI hu
      rwa [← MonoidHom.comp_apply, ofCoprodI_comp_toCoprodI, MonoidHom.id_apply, map_mul, map_mul,
        map_inv] at this
    by_cases hx : x = 1
    · left
      rw [hback, hx, map_one, map_one, mul_one, mul_inv_cancel]
    · right
      refine ⟨ofCoprodI u, ?_⟩
      cases b
      · left
        let x' : Multiplicative (ZMod 3) := x
        refine ⟨x'.toAdd.val, ?_, ZMod.val_lt _, ?_⟩
        · rcases Nat.eq_zero_or_pos x'.toAdd.val with h0 | h0
          · exact absurd (toAdd_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)) hx
          · exact h0
        · rw [hback, ofCoprodI_of_false]
          congr 2
          rw [a₁, ← map_pow]
          congr 1
          exact (Multiplicative.zmod_eq_pow x')
      · right
        let x' : Multiplicative (ZMod 4) := x
        refine ⟨x'.toAdd.val, ?_, ZMod.val_lt _, ?_⟩
        · rcases Nat.eq_zero_or_pos x'.toAdd.val with h0 | h0
          · exact absurd (toAdd_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)) hx
          · exact h0
        · rw [hback, ofCoprodI_of_true]
          congr 2
          rw [a₂, ← map_pow]
          congr 1
          exact (Multiplicative.zmod_eq_pow x')

/-- Under proper discontinuity, an element fixing a point of `ℍ` has finite order. -/
theorem isOfFinOrder_of_fixed (H : ProperlyDiscontinuousSMul Γ ℍ) (g : Γ) {h : ℍ}
    (hfix : baseAction g h = h) : IsOfFinOrder g := by
  have hS := H.finite_disjoint_inter_image (K := {h}) (L := {h}) isCompact_singleton
    isCompact_singleton
  have hmem : ∀ n : ℕ, g ^ n ∈ {γ : Γ | ((fun x => γ • x) '' ({h} : Set ℍ) ∩ {h}).Nonempty} := by
    intro n
    refine ⟨h, ⟨h, rfl, ?_⟩, rfl⟩
    show baseAction (g ^ n) h = h
    rw [map_pow]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Homeomorph.mul_apply, hfix, ih]
  obtain ⟨a, b, hab, hpow⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem hS
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨b - a, by omega, ?_⟩
  have := pow_sub_mul_pow g hab.le
  rw [← hpow] at this
  exact mul_right_cancel (this.trans (one_mul _).symm)

/-- The former placeholder P1′ follows from proper discontinuity of `Γ` on `ℍ`. -/
theorem baseFixedPointConjugate_of_properlyDiscontinuous (H : ProperlyDiscontinuousSMul Γ ℍ) :
    BaseFixedPointConjugate := by
  intro g hg hfix
  obtain ⟨h, hh⟩ := hfix
  rcases eq_one_or_conj_of_isOfFinOrder g (isOfFinOrder_of_fixed H g hh) with h1 | ⟨u, hu⟩
  · exact absurd h1 hg
  · exact ⟨u, hu⟩

/-- The open-center hypotheses of every lattice datum follow from proper discontinuity of `Γ`
on `ℍ` alone. -/
theorem LatticeData.openCenterHypotheses_of_baseDiscreteness {n : ℕ} (D : LatticeData n)
    (H : BaseDiscreteness) : D.OpenCenterHypotheses :=
  LatticeData.OpenCenterHypotheses.ofBaseStatements D
    (baseFixedPointConjugate_of_properlyDiscontinuous H.properlyDiscontinuous) H

end Center.Native
