/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.AlgebraicTopology.SingularCochains
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Ext

/-!
# Change of coefficients for singular cochains

A homomorphism `e : A → B` of coefficient groups induces the cochain map
`C*(X; A) → C*(X; B)`, `c ↦ e ∘ c`; an isomorphism of coefficient groups induces an isomorphism
of cochain complexes.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u v w

namespace AlgebraicTopology.SingularCochains

/-- The cochain map `C*(X; A) → C*(X; B)` of postcomposition with `e : A → B`. -/
def coefficientMap (X : Type) [TopologicalSpace X] {A B : AddCommGrpCat.{0}} (e : A →+ B) :
    _root_.AlgebraicTopology.SingularCochains.complex X A ⟶ _root_.AlgebraicTopology.SingularCochains.complex X B where
  f n := AddCommGrpCat.ofHom
    { toFun := fun c => e.comp c
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  comm' := by intros; ext; rfl

/-- The isomorphism `C*(X; A) ≅ C*(X; B)` of an isomorphism `e : A ≃ B` of coefficients. -/
def coefficientIso (X : Type) [TopologicalSpace X] {A B : AddCommGrpCat.{0}} (e : A ≃+ B) :
    _root_.AlgebraicTopology.SingularCochains.complex X A ≅ _root_.AlgebraicTopology.SingularCochains.complex X B where
  hom := coefficientMap X e.toAddMonoidHom
  inv := coefficientMap X e.symm.toAddMonoidHom
  hom_inv_id := by
    ext n c
    change e.symm.toAddMonoidHom.comp (e.toAddMonoidHom.comp c) = c
    ext z
    exact e.symm_apply_apply _
  inv_hom_id := by
    ext n c
    change e.toAddMonoidHom.comp (e.symm.toAddMonoidHom.comp c) = c
    ext z
    exact e.apply_symm_apply _

end AlgebraicTopology.SingularCochains
