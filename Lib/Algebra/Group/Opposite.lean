/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib

/-!
# Opposite-group bookkeeping

`MonoidHom.ofOp f : Mᵐᵒᵖ →* N` for `f : M →* N` into a commutative monoid, and the normality of
`Subgroup.unop` of a normal subgroup of `Gᵐᵒᵖ`.

(Promoted verbatim from `Center/Native/ClosedCenterFundamentalGroup.lean`, 2026-10-14; the
declarations were already `_root_`-named, so the names are unchanged.)
-/

/-! ## Opposite-group bookkeeping -/

/-- A homomorphism into a commutative group, precomposed with `unop`. -/
def MonoidHom.ofOp {M N : Type*} [Monoid M] [CommMonoid N] (f : M →* N) : Mᵐᵒᵖ →* N where
  toFun x := f x.unop
  map_one' := by simp
  map_mul' x y := by simp [mul_comm]

@[simp] theorem MonoidHom.ofOp_apply {M N : Type*} [Monoid M] [CommMonoid N] (f : M →* N)
    (x : Mᵐᵒᵖ) : f.ofOp x = f x.unop := rfl

/-- The `unop` of a normal subgroup is normal. -/
theorem Subgroup.unop_normal {G : Type*} [Group G] (H : Subgroup Gᵐᵒᵖ) [hH : H.Normal] :
    H.unop.Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_unop] at hn ⊢
  have := hH.conj_mem _ hn (MulOpposite.op g)⁻¹
  simpa [mul_assoc] using this
