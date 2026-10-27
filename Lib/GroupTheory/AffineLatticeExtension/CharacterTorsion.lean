/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.GroupTheory.AffineLatticeExtension.Basic
import Lib.GroupTheory.FreeProduct.Torsion
import Lib.GroupTheory.AffineLatticeExtension.PositiveOrder

/-!
# Torsion obstruction from an integer character

Let `E` be an extension of `ℤ/m₀ * ℤ/m₁` by a torsion-free abelian group, and `χ : E → ℤ` a
homomorphism which is nonzero on every lift of a nontrivial factor element. Then `E` is
torsion-free: an element `x` of finite order has `χ x = 0`; its image is of finite order in the
free product, hence trivial or conjugate to a factor element, and the latter is excluded by
conjugating `x` into a lift of that factor element; so `x` lies in the torsion-free kernel
(`character_torsion_free`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace MarkedLatticeExtension
section
universe u v
open _root_.MarkedLatticeExtension
variable {K : Type u} [AddCommGroup K] {E : Type v} [Group E]

/-- An extension of `ℤ/m₀ * ℤ/m₁` by a torsion-free group carrying an integer character which is
nonzero on all lifts of nontrivial factor elements is torsion-free. -/
theorem character_torsion_free (m : Fin 2 → ℕ) (D : GroupExtension (Multiplicative K) E (CyclicFreeProduct m))
    (hk : ∀ x : Multiplicative K, IsOfFinOrder x → x = 1)
    (chi : E →* Multiplicative ℤ)
    (hfactor : ∀ i (a : CyclicFactors m i), a ≠ 1 → ∀ x : E,
      D.rightHom x = Monoid.CoprodI.of a → chi x ≠ 1) :
    ∀ x : E, IsOfFinOrder x → x = 1 := by
  intro x hx
  have hchi : chi x = 1 := by
    obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_iff_pow_eq_one).1 (chi.isOfFinOrder hx)
    have h : (n : ℤ) * Multiplicative.toAdd (chi x) = 0 := by
      rw [← nsmul_eq_mul, ← toAdd_pow, hpow, toAdd_one]
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hn.ne'
    · exact Multiplicative.toAdd.injective (by rw [h, toAdd_one])
  have hbase : D.rightHom x = 1 := by
    rcases Monoid.CoprodI.eq_one_or_exists_conj_of_isOfFinOrder _
        (D.rightHom.isOfFinOrder hx) with h | ⟨i, a, u, h⟩
    · exact h
    · by_cases ha : a = 1
      · rw [h, ha, map_one, mul_one, mul_inv_cancel]
      · obtain ⟨y, hy⟩ := D.rightHom_surjective u
        refine absurd ?_ (hfactor i a ha (y⁻¹ * x * y) ?_)
        · rw [map_mul, map_mul, map_inv, hchi, mul_one, inv_mul_cancel]
        · rw [map_mul, map_mul, map_inv, hy, h]
          group
  have hmem : x ∈ D.inl.range := by
    rw [D.range_inl_eq_ker_rightHom]
    exact hbase
  obtain ⟨k, rfl⟩ := hmem
  rw [hk k (D.inl_injective.isOfFinOrder_iff.1 hx), map_one]

end
end MarkedLatticeExtension
