/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Basic

/-!
# Translations in a path-connected topological group are homotopic to the identity

In a path-connected topological additive group `T`, translation by any element `a` is homotopic
to the identity: a path `γ` from `a` to `0` gives the homotopy `(t, x) ↦ x + γ t`.  For a torus
`(Λ ⊗ ℝ)/Λ` this is the familiar homotopy `[x] ↦ [x + t ã]` along a lift `ã` of `a`.

## Main results

* `ContinuousMap.homotopic_add_const`
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open scoped ContinuousMap

universe u v w

namespace ContinuousMap

/-- In a path-connected topological additive group, translation by a constant is homotopic to the
identity. -/
theorem homotopic_add_const {T : Type u} [TopologicalSpace T] [AddGroup T]
    [IsTopologicalAddGroup T] [PathConnectedSpace T] (a : T) :
    ContinuousMap.Homotopic
      (⟨fun x : T => x + a, continuous_id.add continuous_const⟩ : C(T, T))
      (ContinuousMap.id T) := by
  let γ : Path a 0 := PathConnectedSpace.somePath a 0
  exact ⟨{
    toFun := fun p => p.2 + γ p.1
    continuous_toFun := continuous_snd.add (γ.continuous.comp continuous_fst)
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp }⟩

end ContinuousMap
