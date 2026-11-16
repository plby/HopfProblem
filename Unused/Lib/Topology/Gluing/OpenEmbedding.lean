/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Gluing.OpenEmbedding

/-!
# Unused gluing along an open subcap

The gluing along the overlap of an open subcap `C'` with `C = C' ∪ B` and its identification with
the gluing along all of `B` (`Glue.shrinkHomeomorph`), and the comparison of two gluings along `B`
from an agreement on the subcap obtained through it (`Glue.compareShrunk`), from
`Lib.Topology.Gluing.OpenEmbedding`; nothing uses them, the comparison is `Glue.compareAlong`.
Moved here verbatim.
-/

noncomputable section

universe u v w

open Set Function Topology

namespace Glue

/-- The extension to the whole cap `C = C' ∪ B` of the inclusion of the subcap `C'` into the
gluing along `B' = B ∩ C'`: points of the overlap `B` are sent through the attachment. -/
def shrinkCap {C : Type u} {O : Type v} (B C' : Set C) (hcover : C' ∪ B = Set.univ)
    (f : B → O) (c : C) :
    _root_.Glue (fun z : {y : B // (y : C) ∈ C'} => f z.1)
      (fun z : {y : B // (y : C) ∈ C'} => (⟨z.1.1, z.2⟩ : C')) := by
  classical
  exact if h : c ∈ C' then inr _ _ ⟨c, h⟩ else
    inl _ _ (f ⟨c, (Set.mem_union _ _ _).mp (hcover ▸ Set.mem_univ c) |>.resolve_left h⟩)

theorem shrinkCap_of_mem {C : Type u} {O : Type v} (B C' : Set C) (hcover : C' ∪ B = Set.univ)
    (f : B → O) (c : C') : shrinkCap B C' hcover f c = inr _ _ c := by
  classical
  simp only [shrinkCap, dif_pos c.2]

theorem shrinkCap_val {C : Type u} {O : Type v} (B C' : Set C) (hcover : C' ∪ B = Set.univ)
    (f : B → O) (b : B) : shrinkCap B C' hcover f b = inl _ _ (f b) := by
  classical
  by_cases h : (b : C) ∈ C'
  · simp only [shrinkCap, dif_pos h]
    exact (inl_eq_inr _ _ (⟨b, h⟩ : {y : B // (y : C) ∈ C'})).symm
  · simp only [shrinkCap, dif_neg h]

/-- Gluing along the overlap of an open subcap `C'` with `C = C' ∪ B` gives the same space as
gluing along all of `B`. -/
def shrinkHomeomorph {C : Type u} {O : Type v} [TopologicalSpace C] [TopologicalSpace O]
    (B C' : Set C) (hB : IsOpen B) (hC' : IsOpen C') (hcover : C' ∪ B = Set.univ)
    (f : B → O) (hf : IsOpenEmbedding f) :
    _root_.Glue (fun z : {y : B // (y : C) ∈ C'} => f z.1)
      (fun z : {y : B // (y : C) ∈ C'} => (⟨z.1.1, z.2⟩ : C')) ≃ₜ
    _root_.Glue f (Subtype.val : B → C) where
  toFun := lift (inl f Subtype.val) (fun c : C' => inr f Subtype.val c.1)
    (fun z => inl_eq_inr f Subtype.val z.1)
  invFun := lift (inl _ _) (shrinkCap B C' hcover f) (fun b => (shrinkCap_val B C' hcover f b).symm)
  left_inv z := by
    induction z using Quot.ind with
    | mk a =>
      rcases a with x | c
      · rfl
      · exact shrinkCap_of_mem B C' hcover f c
  right_inv z := by
    induction z using Quot.ind with
    | mk a =>
      rcases a with x | c
      · rfl
      · change lift (inl f Subtype.val) (fun c : C' => inr f Subtype.val c.1) _
          (shrinkCap B C' hcover f c) = inr f Subtype.val c
        classical
        by_cases h : c ∈ C'
        · rw [show c = ((⟨c, h⟩ : C') : C) from rfl, shrinkCap_of_mem]
          rfl
        · have hb : c ∈ B := ((Set.mem_union _ _ _).mp (hcover ▸ Set.mem_univ c)).resolve_left h
          rw [show c = ((⟨c, hb⟩ : B) : C) from rfl, shrinkCap_val]
          exact inl_eq_inr f Subtype.val ⟨c, hb⟩
  continuous_toFun := continuous_lift _ _ _ (continuous_inl f Subtype.val)
    ((continuous_inr f Subtype.val).comp continuous_subtype_val)
  continuous_invFun := by
    apply continuous_lift _ _ _ (continuous_inl _ _)
    rw [continuous_iff_continuousAt]
    intro c
    by_cases h : c ∈ C'
    · have hemb := hC'.isOpenEmbedding_subtypeVal
      apply (hemb.isInducing.continuousAt_iff' (x := ⟨c, h⟩)
        (hemb.isOpen_range.mem_nhds (Set.mem_range_self _))).mp
      have : shrinkCap B C' hcover f ∘ Subtype.val = inr _ _ := by
        funext c'
        exact shrinkCap_of_mem B C' hcover f c'
      rw [this]
      exact (continuous_inr _ _).continuousAt
    · have hb : c ∈ B := ((Set.mem_union _ _ _).mp (hcover ▸ Set.mem_univ c)).resolve_left h
      have hemb := hB.isOpenEmbedding_subtypeVal
      apply (hemb.isInducing.continuousAt_iff' (x := ⟨c, hb⟩)
        (hemb.isOpen_range.mem_nhds (Set.mem_range_self _))).mp
      have : shrinkCap B C' hcover f ∘ Subtype.val = inl _ _ ∘ f := by
        funext b
        exact shrinkCap_val B C' hcover f b
      rw [this]
      exact ((continuous_inl _ _).comp hf.continuous).continuousAt

theorem shrinkHomeomorph_inl {C : Type u} {O : Type v} [TopologicalSpace C] [TopologicalSpace O]
    (B C' : Set C) (hB : IsOpen B) (hC' : IsOpen C') (hcover : C' ∪ B = Set.univ)
    (f : B → O) (hf : IsOpenEmbedding f) (x : O) :
    shrinkHomeomorph B C' hB hC' hcover f hf (_root_.Glue.inl _ _ x) =
      _root_.Glue.inl f Subtype.val x :=
  rfl

theorem shrinkHomeomorph_inr {C : Type u} {O : Type v} [TopologicalSpace C] [TopologicalSpace O]
    (B C' : Set C) (hB : IsOpen B) (hC' : IsOpen C') (hcover : C' ∪ B = Set.univ)
    (f : B → O) (hf : IsOpenEmbedding f) (x : C') :
    shrinkHomeomorph B C' hB hC' hcover f hf (_root_.Glue.inr _ _ x) =
      _root_.Glue.inr f Subtype.val x.1 :=
  rfl

/-- If `f₁ = K ∘ f₀` on the overlap of an open subcap `C'` with `C = C' ∪ B`, then `K` and the
identity of the cap induce a homeomorphism of the original gluings along all of `B`. -/
def compareShrunk {C : Type u} {O : Type v} [TopologicalSpace C] [TopologicalSpace O]
    (B C' : Set C) (hB : IsOpen B) (hC' : IsOpen C') (hcover : C' ∪ B = Set.univ)
    (f₀ f₁ : B → O) (hf₀ : IsOpenEmbedding f₀) (hf₁ : IsOpenEmbedding f₁)
    (K : O ≃ₜ O) (h : ∀ y : B, (y : C) ∈ C' → f₁ y = K (f₀ y)) :
    _root_.Glue f₀ (Subtype.val : B → C) ≃ₜ _root_.Glue f₁ (Subtype.val : B → C) :=
  ((shrinkHomeomorph B C' hB hC' hcover f₀ hf₀).symm.trans
    (compatibleHomeomorph (fun z : {y : B // (y : C) ∈ C'} => f₀ z.1)
      (fun z : {y : B // (y : C) ∈ C'} => f₁ z.1)
      (fun z : {y : B // (y : C) ∈ C'} => (⟨z.1.1, z.2⟩ : C')) K (fun z => h z.1 z.2))).trans
    (shrinkHomeomorph B C' hB hC' hcover f₁ hf₁)

theorem compareShrunk_inl {C : Type u} {O : Type v} [TopologicalSpace C] [TopologicalSpace O]
    (B C' : Set C) (hB : IsOpen B) (hC' : IsOpen C') (hcover : C' ∪ B = Set.univ)
    (f₀ f₁ : B → O) (hf₀ : IsOpenEmbedding f₀) (hf₁ : IsOpenEmbedding f₁)
    (K : O ≃ₜ O) (h : ∀ y : B, (y : C) ∈ C' → f₁ y = K (f₀ y)) (x : O) :
    compareShrunk B C' hB hC' hcover f₀ f₁ hf₀ hf₁ K h (_root_.Glue.inl _ _ x) =
      _root_.Glue.inl _ _ (K x) :=
  rfl

theorem compareShrunk_inr {C : Type u} {O : Type v} [TopologicalSpace C] [TopologicalSpace O]
    (B C' : Set C) (hB : IsOpen B) (hC' : IsOpen C') (hcover : C' ∪ B = Set.univ)
    (f₀ f₁ : B → O) (hf₀ : IsOpenEmbedding f₀) (hf₁ : IsOpenEmbedding f₁)
    (K : O ≃ₜ O) (h : ∀ y : B, (y : C) ∈ C' → f₁ y = K (f₀ y)) (x : C') :
    compareShrunk B C' hB hC' hcover f₀ f₁ hf₀ hf₁ K h (_root_.Glue.inr _ _ x.1) =
      _root_.Glue.inr _ _ x.1 := by
  change shrinkHomeomorph B C' hB hC' hcover f₁ hf₁ (compatibleHomeomorph _ _ _ K
    (fun z : {y : B // (y : C) ∈ C'} => h z.1 z.2) (shrinkCap B C' hcover f₀ x.1)) = _
  rw [shrinkCap_of_mem]
  rfl

end Glue

end

#print axioms Glue.shrinkCap
#print axioms Glue.shrinkCap_of_mem
#print axioms Glue.shrinkCap_val
#print axioms Glue.shrinkHomeomorph
#print axioms Glue.shrinkHomeomorph_inl
#print axioms Glue.shrinkHomeomorph_inr
#print axioms Glue.compareShrunk
#print axioms Glue.compareShrunk_inl
#print axioms Glue.compareShrunk_inr
