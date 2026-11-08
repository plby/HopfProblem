/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Data.Setoid.Basic

/-!
# Maps through one normal form

* The graph `{(a, b) : b = f a}` of a fixed map projects bijectively onto its domain
  (`Equiv.selectedGraphEquiv`).
* Maps preserving equivalence relations that are mutually inverse up to the relations induce
  inverse maps on the sets of classes (`Equiv.quotient_maps_inverse`,
  `Equiv.quotientEquivOfInverseModulo`).
* Bijections `νᵢ : Xᵢ ≃ A` to a common normal form define transitions `f_{ij} = νⱼ⁻¹ ∘ νᵢ` with
  `νⱼ f_{ij} = νᵢ`, `f_{jk} f_{ij} = f_{ik}` and `f_{ii} = id`; any map `g` with `νⱼ g = νᵢ` is
  `f_{ij}`, and every fibre of `νᵢ` is a singleton (`Equiv.normalFormTransition` and its laws).
-/

@[expose] public noncomputable section

universe u v w z

namespace Equiv

/-- The graph of a fixed map `f : A → B` projects bijectively onto `A`, with inverse
`a ↦ (a, f a)`. -/
def selectedGraphEquiv {A : Type u} {B : Type v} (f : A → B) :
    {p : A × B // p.2 = f p.1} ≃ A :=
    { toFun := fun p => p.val.1
      invFun := fun a => ⟨(a, f a), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.property.symm)
      right_inv := fun _ => rfl }

/-- Maps preserving the relations and inverse to each other up to the relations induce inverse
maps on the sets of classes. -/
theorem quotient_maps_inverse {X : Type u} {Y : Type v} (r : Setoid X) (s : Setoid Y)
    (f : X → Y) (g : Y → X)
    (hf : ∀ x x', r.r x x' → s.r (f x) (f x'))
    (hg : ∀ y y', s.r y y' → r.r (g y) (g y'))
    (hgf : ∀ x, r.r (g (f x)) x) (hfg : ∀ y, s.r (f (g y)) y) :
    Function.LeftInverse (Quotient.map g hg) (Quotient.map f hf) ∧
    Function.RightInverse (Quotient.map g hg) (Quotient.map f hf) := by
  constructor
  · intro x
    induction x using Quotient.inductionOn with
    | h x => exact Quotient.sound (hgf x)
  · intro y
    induction y using Quotient.inductionOn with
    | h y => exact Quotient.sound (hfg y)

/-- The bijection of class sets induced by two maps that are inverse up to the relations. -/
def quotientEquivOfInverseModulo {X : Type u} {Y : Type v} (r : Setoid X) (s : Setoid Y)
    (f : X → Y) (g : Y → X)
    (hf : ∀ x x', r.r x x' → s.r (f x) (f x'))
    (hg : ∀ y y', s.r y y' → r.r (g y) (g y'))
    (hgf : ∀ x, r.r (g (f x)) x) (hfg : ∀ y, s.r (f (g y)) y) :
    Quotient r ≃ Quotient s :=
    { toFun := Quotient.map f hf
      invFun := Quotient.map g hg
      left_inv := (quotient_maps_inverse r s f g hf hg hgf hfg).1
      right_inv := (quotient_maps_inverse r s f g hf hg hgf hfg).2 }

/-- The transition `ν_Y⁻¹ ∘ ν_X` between two sets with bijections to a common normal form. -/
def normalFormTransition {A : Type u} {X : Type v} {Y : Type w}
    (nx : X ≃ A) (ny : Y ≃ A) : X ≃ Y := nx.trans ny.symm

/-- A transition preserves the normal form: `ν_Y ∘ f_{XY} = ν_X`. -/
theorem normalFormTransition_parameter {A : Type u} {X : Type v} {Y : Type w}
    (nx : X ≃ A) (ny : Y ≃ A) (x : X) :
    ny (normalFormTransition nx ny x) = nx x :=
  ny.apply_symm_apply (nx x)

/-- Transitions compose: `f_{YZ} ∘ f_{XY} = f_{XZ}`. -/
theorem normalFormTransition_comp {A : Type u} {X : Type v} {Y : Type w} {Z : Type z}
    (nx : X ≃ A) (ny : Y ≃ A) (nz : Z ≃ A) :
    (normalFormTransition nx ny).trans (normalFormTransition ny nz) =
      normalFormTransition nx nz := by
  ext x
  simp [normalFormTransition]

/-- The transition from a set to itself is the identity. -/
theorem normalFormTransition_self {A : Type u} {X : Type v} (nx : X ≃ A) :
    normalFormTransition nx nx = _root_.Equiv.refl X := by
  ext x
  simp [normalFormTransition]

/-- Any map preserving the normal form is the transition. -/
theorem normalFormTransition_unique {A : Type u} {X : Type v} {Y : Type w}
    (nx : X ≃ A) (ny : Y ≃ A) (f : X → Y) (hf : ∀ x, ny (f x) = nx x) :
    f = normalFormTransition nx ny := by
  funext x
  change f x = ny.symm (nx x)
  rw [← hf x, ny.symm_apply_apply]

/-- Every fibre of a bijection to the normal form is a singleton. -/
theorem normalForm_fibre {A : Type u} {X : Type v} (nx : X ≃ A) (a : A) :
    {x : X | nx x = a} = {nx.symm a} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h => by rw [← h, nx.symm_apply_apply], fun h => by rw [h, nx.apply_symm_apply]⟩

end Equiv
