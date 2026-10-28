/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module
public import Lib.Algebra.MarkedLatticeExtensions.Basic
public import Lib.Algebra.MarkedLatticeExtensions.Normalization

/-!
# Coboundaries and invariant lifts

Let `s` be a charge-one vector of a marked extension and `η` the cocycle it defines. For an integer
`r` and `t ∈ K`, the identity `r η_g = R_g t - t` for all `g` is equivalent to the invariance of
`r s - t`, a vector of charge `r` (`multiple_coboundary_iff`, `invariant_lift_charge`). Hence, if
every invariant vector has charge zero, no nonzero multiple of `η` is a coboundary
(`infinite_cocycle_order`).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MarkedLatticeExtension
section
universe u
open _root_.MarkedLatticeExtension
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

/-- `r η` is the coboundary of `t` exactly when `r s - t` is invariant. -/
theorem multiple_coboundary_iff (D : MarkedExtension G K L I) (s : L) (hs : D.rightHom s = 1)
    (r : ℤ) (t : K) :
    (∀ g, r • (extract D s hs).eta g = D.R g t - t) ↔
      (∀ g, D.A g (r • s - D.inl t) = r • s - D.inl t) := by
  refine forall_congr' fun g => ?_
  have key := (extract_equations D s hs).1 g
  rw [map_sub, map_zsmul, D.inl_equivariant, ← D.inl_injective.eq_iff, map_zsmul, key,
    map_sub, smul_sub]
  constructor
  · intro h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · intro h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

/-- The vector `r s - t` has charge `r`. -/
theorem invariant_lift_charge (D : MarkedExtension G K L I) (s : L) (hs : D.rightHom s = 1)
    (r : ℤ) (t : K) : D.rightHom (r • s - D.inl t) = r := by
  rw [map_sub, map_zsmul, hs, AddGroupExtension.rightHom_inl, sub_zero, smul_eq_mul, mul_one]

/-- If every invariant vector has charge zero, then `r η` is a coboundary only for `r = 0`. -/
theorem infinite_cocycle_order (D : MarkedExtension G K L I) (s : L) (hs : D.rightHom s = 1)
    (hfixed : ∀ x : L, (∀ g, D.A g x = x) → D.rightHom x = 0)
    (r : ℤ) (t : K) (h : ∀ g, r • (extract D s hs).eta g = D.R g t - t) : r = 0 := by
  rw [← invariant_lift_charge D s hs r t]
  exact hfixed _ ((multiple_coboundary_iff D s hs r t).1 h)

end
end MarkedLatticeExtension
