/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Homomorphisms between infinite cyclic groups

A homomorphism between two groups that are isomorphic to `ℤ` is injective if and only if it is
nonzero (`AddMonoidHom.injective_iff_ne_zero_of_addEquiv_int`).
-/

@[expose] public section

set_option autoImplicit false

namespace AddMonoidHom

/-- A homomorphism between infinite cyclic groups is injective if and only if it is nonzero. -/
theorem injective_iff_ne_zero_of_addEquiv_int {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (eA : A ≃+ ℤ) (eB : B ≃+ ℤ) (g : A →+ B) :
    Function.Injective g ↔ g ≠ 0 := by
  let h : ℤ →+ ℤ := (eB.toAddMonoidHom.comp g).comp eA.symm.toAddMonoidHom
  have hh : ∀ n : ℤ, h n = n * h 1 := fun n => by
    simpa using map_zsmul h n 1
  have hg : g = (eB.symm.toAddMonoidHom.comp h).comp eA.toAddMonoidHom := by
    ext a
    simp [h]
  constructor
  · intro hinj h0
    have := hinj (show g (eA.symm 1) = g 0 by rw [h0]; simp)
    simp at this
  · intro hne a b hab
    have h1 : h 1 ≠ 0 := by
      intro h1
      apply hne
      rw [hg]
      ext a
      simp [hh (eA a), h1]
    have : h (eA a) = h (eA b) := by simp [h, hab]
    rw [hh (eA a), hh (eA b)] at this
    exact eA.injective (mul_right_cancel₀ h1 this)

end AddMonoidHom

end
