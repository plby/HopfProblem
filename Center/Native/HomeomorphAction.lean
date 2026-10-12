/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The tautological action of the homeomorphism group

`X ≃ₜ X` is a group under composition (`Homeomorph.instGroup`, with `(f * g) x = f (g x)`); this
module registers its evaluation action on `X` and the continuity of that action, used for the
deck groups of the native center (`Center/Native/OpenCenter.lean`, `CuspShear.lean`).
-/

namespace Center.Native

/-- Homeomorphisms of a space act on it by evaluation. -/
instance Homeomorph.instMulActionSelf {X : Type*} [TopologicalSpace X] :
    MulAction (X ≃ₜ X) X where
  smul f x := f x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem Homeomorph.smul_def {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (x : X) :
    f • x = f x := rfl

instance Homeomorph.instContinuousConstSMulSelf {X : Type*} [TopologicalSpace X] :
    ContinuousConstSMul (X ≃ₜ X) X :=
  ⟨fun f => f.continuous⟩

/-- Every subgroup of the homeomorphism group acts continuously. -/
instance Homeomorph.instContinuousConstSMulSubgroup {X : Type*} [TopologicalSpace X]
    (H : Subgroup (X ≃ₜ X)) : ContinuousConstSMul H X :=
  ⟨fun f => (f : X ≃ₜ X).continuous⟩

end Center.Native
