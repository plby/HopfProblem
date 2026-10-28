/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module
public import Mathlib.Data.ZMod.Basic

/-!
# The signed Chinese-remainder orbit

For coprime positive integers `m, r`, the integers act on `ℤ/m × ℤ/r` by
`z · (a, b) = (a - z, b + z)`. The action is transitive and every stabilizer is `mrℤ`
(`ZMod.signed_crt`). Explicitly, if `um + vr = 1`, then `z = vr·a - um·b` sends `(a, b)` to zero
(`ZMod.signed_bezout_normalizer`). The orbit map `z ↦ (-z, z)` induces a bijection
`ℤ/(mr) → ℤ/m × ℤ/r` (`ZMod.signed_residue_bijective`).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace ZMod
section

/-- If `um + vr = 1`, then `z = vr·a - um·b` satisfies `a - z = 0` in `ℤ/m` and `b + z = 0` in
`ℤ/r`. -/
theorem signed_bezout_normalizer (m r : ℕ) (u v a b : ℤ)
    (h : u * m + v * r = 1) :
    ((a : ZMod m) - ((v * r * a - u * m * b : ℤ) : ZMod m) = 0) ∧
    ((b : ZMod r) + ((v * r * a - u * m * b : ℤ) : ZMod r) = 0) := by
  have hm := congrArg (Int.cast : ℤ → ZMod m) h
  have hr := congrArg (Int.cast : ℤ → ZMod r) h
  push_cast at hm hr ⊢
  simp only [ZMod.natCast_self, mul_zero, zero_add, add_zero, zero_mul, sub_zero] at hm hr ⊢
  exact ⟨by simp [hm], by simp [hr]⟩

/-- The signed action `z · (a, b) = (a - z, b + z)` of `ℤ` on `ℤ/m × ℤ/r` is transitive with
stabilizer `mrℤ` when `m` and `r` are coprime. -/
theorem signed_crt (m r : ℕ) (hcop : Nat.Coprime m r)
    (a : ZMod m) (b : ZMod r) :
    (∃ z : ℤ, a - (z : ZMod m) = 0 ∧ b + (z : ZMod r) = 0) ∧
    (∀ z : ℤ, (a - (z : ZMod m) = a ∧ b + (z : ZMod r) = b) ↔
      ((m * r : ℕ) : ℤ) ∣ z) := by
  refine ⟨?_, fun z => ?_⟩
  · have huv : Nat.gcdA m r * m + Nat.gcdB m r * r = 1 := by
      have := Nat.gcd_eq_gcd_ab m r
      rw [hcop] at this
      rw [mul_comm (Nat.gcdA m r), mul_comm (Nat.gcdB m r)]
      exact_mod_cast this.symm
    obtain ⟨A, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨B, rfl⟩ := ZMod.intCast_surjective b
    exact ⟨_, signed_bezout_normalizer m r _ _ A B huv⟩
  · rw [sub_eq_self, add_eq_left, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd]
    exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
      fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩

end

/-! ## The orbit map as a bijection (K5 N03) -/

open Set Function

/-- The signed orbit map `z ↦ (-z, z)` is a bijection `ℤ/(mn) → ℤ/m × ℤ/n` for coprime
positive `m, n`. -/
theorem signed_residue_bijective (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
  Function.Bijective (fun z : ZMod (m*n) => (-(z.val : ZMod m), (z.val : ZMod n))) := by
  have hmn : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  let e := ZMod.chineseRemainder hcop
  have he : ∀ z : ZMod (m * n), e z = ((z.val : ZMod m), (z.val : ZMod n)) := by
    intro z
    simp only [e, ZMod.chineseRemainder, RingEquiv.coe_mk, Equiv.coe_fn_mk]
    ext <;> simp
  have hfun : (fun z : ZMod (m*n) => (-(z.val : ZMod m), (z.val : ZMod n))) =
      (Prod.map (fun a : ZMod m => -a) id) ∘ e := by
    funext z; simp [he]
  rw [hfun]
  exact (Function.Bijective.prodMap (Equiv.neg (ZMod m)).bijective Function.bijective_id).comp
    e.bijective

end ZMod
