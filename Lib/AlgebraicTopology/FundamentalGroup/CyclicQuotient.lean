/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Data.ZMod.Basic

/-!
# Cyclic quotients of the fundamental group of a simply connected space

A surjective character `π₁(X, x) →* ℤ/n` of a simply connected space `X` forces `n = 1`: the
fundamental group is a singleton, so its surjective image `ℤ/n` is a singleton, and `ℤ/n` is a
singleton exactly for `n = 1`.
-/

@[expose] public noncomputable section

universe u v

/-- A simply connected space admits a surjective character `π₁(X, x) →* ℤ/n` only for `n = 1`. -/
theorem FundamentalGroup.modulus_eq_one_of_simplyConnected_surjective
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) {n : ℕ}
    (χ : FundamentalGroup X x →* Multiplicative (ZMod n))
    (hχ : Function.Surjective χ) : n = 1 := by
  have : Subsingleton (Multiplicative (ZMod n)) := hχ.subsingleton
  exact ZMod.subsingleton_iff.mp this

end
