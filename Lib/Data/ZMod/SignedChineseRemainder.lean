/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# The signed Chinese remainder orbit

For coprime positive `m, n`, the integers act on `ℤ/m × ℤ/n` by `z · (a, b) = (a - z, b + z)`.
The orbit map `z ↦ (-z, z)` induces a bijection `ℤ/(mn) → ℤ/m × ℤ/n`: it is the Chinese remainder
isomorphism followed by negation in the first factor.
-/

universe u v w

@[expose] public noncomputable section

set_option autoImplicit false

open Set Function

namespace ZMod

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
