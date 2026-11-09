/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Gluing.OpenEmbedding
import Lib.Topology.Collar.Extension

/-!
# Functorial comparison of gluings

An isomorphism of gluing diagrams `O ← A → C` and `O' ← A' → C'`, given by a bijection of the
overlaps and homeomorphisms of the two pieces commuting with the attaching maps, induces a
homeomorphism of the glued spaces restricting to the given homeomorphisms on both pieces
(`diagramHomeomorph`). It is the unique map with these restrictions, the identity diagram gives the
identity, and composition of diagram isomorphisms gives composition.

Regluing along a homeomorphism `ψ` of the overlap supported in `S` with `e(S)` closed is the same
gluing up to the extension of `ψ⁻¹` by the identity (`Collar.supported_regluing`).

When both gluings map to a fixed base compatibly with the pieces, the comparison is over the base
(`RealizationFunctor.Glue.diagramHomeomorph_over`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Glue
section
universe u v w u' v' w'
variable {A : Type u} {O : Type v} {C : Type w}
    {A' : Type u'} {O' : Type v'} {C' : Type w'}
    [TopologicalSpace O] [TopologicalSpace C] [TopologicalSpace O'] [TopologicalSpace C']

/-- The homeomorphism of gluings induced by an isomorphism of gluing diagrams. -/
def diagramHomeomorph (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C')
    (bA : A ≃ A') (bO : O ≃ₜ O') (bC : C ≃ₜ C')
    (he : ∀ a, bO (e a) = e' (bA a)) (hj : ∀ a, bC (j a) = j' (bA a)) :
    Glue e j ≃ₜ Glue e' j' where
  toFun := Glue.lift (fun x => Glue.inl e' j' (bO x)) (fun y => Glue.inr e' j' (bC y))
    (fun a => by rw [he, hj]; exact Glue.inl_eq_inr e' j' (bA a))
  invFun := Glue.lift (fun x => Glue.inl e j (bO.symm x)) (fun y => Glue.inr e j (bC.symm y))
    (fun a' => by
      obtain ⟨a, rfl⟩ := bA.surjective a'
      rw [← he, ← hj, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
      exact Glue.inl_eq_inr e j a)
  left_inv z := by
    induction z using Quot.ind with
    | mk z =>
      rcases z with x | y
      · exact congrArg (Glue.inl e j) (bO.symm_apply_apply x)
      · exact congrArg (Glue.inr e j) (bC.symm_apply_apply y)
  right_inv z := by
    induction z using Quot.ind with
    | mk z =>
      rcases z with x | y
      · exact congrArg (Glue.inl e' j') (bO.apply_symm_apply x)
      · exact congrArg (Glue.inr e' j') (bC.apply_symm_apply y)
  continuous_toFun := Glue.continuous_lift _ _ _
    ((Glue.continuous_inl e' j').comp bO.continuous) ((Glue.continuous_inr e' j').comp bC.continuous)
  continuous_invFun := Glue.continuous_lift _ _ _
    ((Glue.continuous_inl e j).comp bO.symm.continuous)
    ((Glue.continuous_inr e j).comp bC.symm.continuous)

theorem diagramHomeomorph_inl (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C')
    (bA : A ≃ A') (bO : O ≃ₜ O') (bC : C ≃ₜ C')
    (he : ∀ a, bO (e a) = e' (bA a)) (hj : ∀ a, bC (j a) = j' (bA a)) (x : O) :
    diagramHomeomorph e j e' j' bA bO bC he hj (Glue.inl e j x) = Glue.inl e' j' (bO x) := rfl

theorem diagramHomeomorph_inr (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C')
    (bA : A ≃ A') (bO : O ≃ₜ O') (bC : C ≃ₜ C')
    (he : ∀ a, bO (e a) = e' (bA a)) (hj : ∀ a, bC (j a) = j' (bA a)) (x : C) :
    diagramHomeomorph e j e' j' bA bO bC he hj (Glue.inr e j x) = Glue.inr e' j' (bC x) := rfl

theorem diagramHomeomorph_unique (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C')
    (bA : A ≃ A') (bO : O ≃ₜ O') (bC : C ≃ₜ C')
    (he : ∀ a, bO (e a) = e' (bA a)) (hj : ∀ a, bC (j a) = j' (bA a))
    (f : Glue e j → Glue e' j')
    (hl : ∀ x, f (Glue.inl e j x) = Glue.inl e' j' (bO x))
    (hr : ∀ x, f (Glue.inr e j x) = Glue.inr e' j' (bC x)) :
    f = diagramHomeomorph e j e' j' bA bO bC he hj := by
  funext z
  induction z using Quot.ind with
  | mk z =>
    rcases z with x | y
    · exact hl x
    · exact hr y

theorem diagramHomeomorph_identity (e : A → O) (j : A → C) :
    diagramHomeomorph e j e j (Equiv.refl A) (Homeomorph.refl O) (Homeomorph.refl C)
      (fun _ => rfl) (fun _ => rfl) = Homeomorph.refl (Glue e j) := by
  ext z
  induction z using Quot.ind with
  | mk z => rcases z with x | y <;> rfl

theorem diagramHomeomorph_composition
    {A'' O'' C'' : Type*} [TopologicalSpace O''] [TopologicalSpace C'']
    (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C') (e'' : A'' → O'') (j'' : A'' → C'')
    (bA : A ≃ A') (bO : O ≃ₜ O') (bC : C ≃ₜ C')
    (cA : A' ≃ A'') (cO : O' ≃ₜ O'') (cC : C' ≃ₜ C'')
    (he : ∀ a, bO (e a) = e' (bA a)) (hj : ∀ a, bC (j a) = j' (bA a))
    (he' : ∀ a, cO (e' a) = e'' (cA a)) (hj' : ∀ a, cC (j' a) = j'' (cA a))
    (he'' : ∀ a, cO (bO (e a)) = e'' (cA (bA a)))
    (hj'' : ∀ a, cC (bC (j a)) = j'' (cA (bA a))) :
    (diagramHomeomorph e j e' j' bA bO bC he hj).trans
      (diagramHomeomorph e' j' e'' j'' cA cO cC he' hj') =
    diagramHomeomorph e j e'' j'' (bA.trans cA) (bO.trans cO) (bC.trans cC) he'' hj'' := by
  ext z
  induction z using Quot.ind with
  | mk z => rcases z with x | y <;> rfl

end
end Glue

noncomputable section
open Set Function Topology
namespace Collar
/-- Regluing the cap collar by a supported change of the overlap coordinates. -/
theorem supported_regluing
    {A O C : Type*} [TopologicalSpace A] [TopologicalSpace O] [TopologicalSpace C]
    (e : A → O) (j : A → C) (he : IsOpenEmbedding e)
    (S : Set A) (hS : IsClosed (e '' S))
    (ψ : A ≃ₜ A) (hs : ∀ x, x ∉ S → ψ x = x) :
    ∃ K : O ≃ₜ O, ∃ H : Glue e j ≃ₜ Glue e (j ∘ ψ),
      (∀ a, K (e a) = e (ψ.symm a)) ∧
      (∀ x, x ∉ e '' S → K x = x) ∧
      (∀ x, H (Glue.inl e j x) = Glue.inl e (j ∘ ψ) (K x)) ∧
      (∀ y, H (Glue.inr e j y) = Glue.inr e (j ∘ ψ) y) := by
  let K := Collar.extendHomeomorph e he S hS ψ.symm
    (Collar.symm_apply_of_not_mem ψ hs)
  have hK : ∀ a, K (e a) = e (ψ.symm a) := fun a =>
    Collar.extendMap_apply e he ψ.symm a
  let H := Glue.diagramHomeomorph e j e (j ∘ ψ) ψ.symm.toEquiv K
    (Homeomorph.refl C) hK (fun a => by simp)
  refine ⟨K, H, hK, ?_, fun _ => rfl, fun _ => rfl⟩
  intro x hx
  exact Collar.extendMap_of_not_mem_image e he ψ.symm S
    (Collar.symm_apply_of_not_mem ψ hs) hx

end Collar
end

namespace RealizationFunctor

namespace Glue

universe u v

/-- The comparison of two gluings mapping compatibly to a fixed base is over the base. -/
theorem diagramHomeomorph_over
    {A A' : Type u} {O O' C C' B : Type v}
    [TopologicalSpace O] [TopologicalSpace O'] [TopologicalSpace C] [TopologicalSpace C']
    (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C')
    (bA : A ≃ A') (bO : O ≃ₜ O') (bC : C ≃ₜ C')
    (he : ∀ a, bO (e a) = e' (bA a)) (hj : ∀ a, bC (j a) = j' (bA a))
    (pO : O → B) (pC : C → B) (pO' : O' → B) (pC' : C' → B)
    (h : ∀ a, pO (e a) = pC (j a)) (h' : ∀ a, pO' (e' a) = pC' (j' a))
    (ho : ∀ x, pO' (bO x) = pO x) (hc : ∀ x, pC' (bC x) = pC x) :
    _root_.Glue.lift pO' pC' h' ∘ _root_.Glue.diagramHomeomorph e j e' j' bA bO bC he hj =
      _root_.Glue.lift pO pC h := by
  funext z
  induction z using Quot.ind with
  | mk z =>
    rcases z with x | y
    · exact ho x
    · exact hc y

end Glue

end RealizationFunctor
