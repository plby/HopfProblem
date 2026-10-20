/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib

/-!
# Complete preimages under an open gluing

Let `X` be covered by the ranges of `i : O → X` and of an open embedding `κ : C → X`, and let
`f : X → B`.  Suppose `f (κ c) ∈ V` exactly for `c ∈ A`, and that every `i o` with
`f (i o) ∈ V` lies in the range of `κ`.  Then the complete preimage `f⁻¹(V)` is `κ(A)`, and
restricting the open embedding gives a homeomorphism `A ≃ₜ f⁻¹(V)` whose values are the
literal images `κ a` (`completePreimageHomeo`, `completePreimageHomeo_val`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
universe u v w z

/-- Every point of the complete preimage is in the range of the cap embedding. -/
theorem mem_range_of_mem_preimage {O : Type u} {C : Type v} {X : Type w} {B : Type z}
    (i : O → X) (κ : C → X) (f : X → B) (V : Set B)
    (hcover : ∀ x, x∈Set.range i ∨ x∈Set.range κ)
    (hopen : ∀ o, f (i o)∈V → i o∈Set.range κ) {x : X} (hx : x ∈ f ⁻¹' V) :
    x ∈ Set.range κ := by
  rcases hcover x with ⟨o, rfl⟩ | h
  · exact hopen o hx
  · exact h

def completePreimageHomeo {O : Type u} {C : Type v} {X : Type w} {B : Type z}
  [TopologicalSpace O] [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace B]
  (i : C(O,X)) (κ : C(C,X)) (f : C(X,B)) (V : Set B) (A : Set C)
  (hκ : IsOpenEmbedding κ) (hcover : ∀ x, x∈Set.range i ∨ x∈Set.range κ)
  (hcap : ∀ c, f (κ c)∈V ↔ c∈A)
  (hopen : ∀ o, f (i o)∈V → i o∈Set.range κ) : A ≃ₜ (f ⁻¹' V) where
  toFun a := ⟨κ a.1, (hcap a.1).mpr a.2⟩
  invFun y := ⟨hκ.isEmbedding.toHomeomorph.symm ⟨y.1, mem_range_of_mem_preimage i κ f V hcover hopen y.2⟩, by
    obtain ⟨c, hc⟩ := mem_range_of_mem_preimage i κ f V hcover hopen y.2
    have hy : (⟨y.1, mem_range_of_mem_preimage i κ f V hcover hopen y.2⟩ : Set.range κ) = ⟨κ c, by simp⟩ :=
      Subtype.ext hc.symm
    rw [hy, hκ.isEmbedding.toHomeomorph_symm_apply]
    refine (hcap c).mp ?_
    rw [hc]
    exact y.2⟩
  left_inv a := by
    refine Subtype.ext ?_
    exact hκ.isEmbedding.toHomeomorph_symm_apply a.1
  right_inv y := by
    refine Subtype.ext ?_
    obtain ⟨c, hc⟩ := mem_range_of_mem_preimage i κ f V hcover hopen y.2
    show κ (hκ.isEmbedding.toHomeomorph.symm ⟨y.1, _⟩) = y.1
    have hy : (⟨y.1, mem_range_of_mem_preimage i κ f V hcover hopen y.2⟩ : Set.range κ) = ⟨κ c, by simp⟩ :=
      Subtype.ext hc.symm
    rw [hy, hκ.isEmbedding.toHomeomorph_symm_apply, hc]
  continuous_toFun := (κ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (hκ.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

theorem completePreimageHomeo_val {O C X B : Type}
  [TopologicalSpace O] [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace B]
  (i : C(O,X)) (κ : C(C,X)) (f : C(X,B)) (V : Set B) (A : Set C)
  (hκ : IsOpenEmbedding κ) (hcover : ∀ x, x∈Set.range i ∨ x∈Set.range κ)
  (hcap : ∀ c, f (κ c)∈V ↔ c∈A)
  (hopen : ∀ o, f (i o)∈V → i o∈Set.range κ) (a : A) :
  (completePreimageHomeo i κ f V A hκ hcover hcap hopen a).1 = κ a.1 := rfl

end Geometry.Toric.A2
