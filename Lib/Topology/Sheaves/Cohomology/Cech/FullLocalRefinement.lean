/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.Cech.LocallyZeroCochain
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement

/-!
# Simultaneous local properties on all tuples of a refined cover

Let `S` be a property of pairs consisting of an `(a + 1)`-tuple of indices of an open cover `U`
and an open set, stable under shrinking the open set, true for the empty open, and holding locally
on each tuple intersection: every point of the intersection of `U` over a tuple has an open
neighborhood on which `S` holds for that tuple.  On a paracompact Hausdorff space there is then a
set-valued open refinement `V` of `U`, with a chosen refinement assignment `r`, such that `S`
holds for every `(a + 1)`-tuple `j` of indices of `V`, at the coarse tuple `r ∘ j` and on the fine
intersection over `j`.  Repeated indices are allowed throughout.

The construction passes through a locally finite refinement with an open shrinking.  At each point
`x` one takes a neighborhood `W_x` meeting only finitely many fine members, contained in one shrunk
member, avoiding the closures of those shrunk members whose closure misses `x`, and contained in
the finitely many neighborhoods supplied by the local hypothesis for the tuples of fine members
through `x`.  If a tuple of such neighborhoods `W_{x_0}, …, W_{x_a}` has a common point, then
`x_0` lies in all fine members assigned to the `x_k`, so the intersection lies in one of the
chosen neighborhoods for `x_0`.

As a consequence every full Čech cochain with values in a locally zero presheaf, whose value on
the empty open is zero, becomes zero after refinement.

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, II.5.10
* G. E. Bredon, *Sheaf Theory*, III.4
* The Stacks Project, Tag 09UW
-/

@[expose] public section

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace

universe u

namespace TopologicalSpace.OpenCover.SetOpenCover

variable {X : TopCat.{u}}

/-- The neighborhood of a point used in the simultaneous refinement: it lies in a shrunk member,
meets a shrunk member only if the point lies in the corresponding fine member, and satisfies the
local property for every tuple of fine members containing the point. -/
private theorem exists_fullLocalNeighborhood
    {I : Type u} (U : I → Opens X) (hUfin : LocallyFinite fun i ↦ (U i : Set X))
    (Sh : Shrinking U) (a : ℕ)
    (Q : (Fin (a + 1) → I) → Opens X → Prop)
    (hmono : ∀ t W W', W' ≤ W → Q t W → Q t W')
    (hlocal : ∀ t (x : X), x ∈ IndexTuple.intersection U t → ∃ W : Opens X, x ∈ W ∧ Q t W)
    (x : X) :
    ∃ (b : I) (W : Opens X), x ∈ W ∧ W ≤ Sh.family b ∧
      (∀ i (y : X), y ∈ W → y ∈ Sh.family i → x ∈ U i) ∧
      ∀ t : Fin (a + 1) → I, (∀ k, x ∈ U (t k)) → Q t W := by
  obtain ⟨n, hnx, hnfinite⟩ := hUfin x
  let N : Opens X := ⟨interior n, isOpen_interior⟩
  have hxN : x ∈ N := mem_interior_iff_mem_nhds.mpr hnx
  let F : Set I := {i | ((U i : Set X) ∩ (N : Set X)).Nonempty}
  have hFfinite : F.Finite := hnfinite.subset fun i hi ↦
    hi.mono (inter_subset_inter_right _ interior_subset)
  let _ : Finite F := Set.finite_coe_iff.mpr hFfinite
  let G : Set I := {i | x ∈ U i}
  have hGF : G ⊆ F := fun i hi ↦ ⟨x, hi, hxN⟩
  let _ : Finite G := Set.finite_coe_iff.mpr (hFfinite.subset hGF)
  obtain ⟨b, hxb⟩ := Sh.isOpenCover.exists_mem x
  choose Z hxZ hQZ using fun t : Fin (a + 1) → G ↦
    hlocal (fun k ↦ (t k).1) x (by
      change x ∈ ((⨅ k, U (t k).1 : Opens X) : Set X)
      rw [Opens.coe_iInf]
      exact Set.mem_iInter.mpr fun k ↦ (t k).2)
  let avoiding : Opens X :=
    ⨅ i : {i : F | x ∉ closure (Sh.family i.1 : Set X)},
      ⟨(closure (Sh.family i.1.1 : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  let zeroing : Opens X := ⨅ t : Fin (a + 1) → G, Z t
  let W : Opens X := N ⊓ Sh.family b ⊓ avoiding ⊓ zeroing
  have hxAvoiding : x ∈ avoiding := by
    change x ∈ ((⨅ i : {i : F | x ∉ closure (Sh.family i.1 : Set X)},
      (⟨(closure (Sh.family i.1.1 : Set X))ᶜ, isClosed_closure.isOpen_compl⟩ : Opens X) :
        Opens X) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun i ↦ i.2
  have hxZeroing : x ∈ zeroing := by
    change x ∈ ((⨅ t : Fin (a + 1) → G, Z t : Opens X) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hxZ
  have hWN : W ≤ N := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hWb : W ≤ Sh.family b := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hWavoiding : W ≤ avoiding := inf_le_left.trans inf_le_right
  have hWzeroing : W ≤ zeroing := inf_le_right
  refine ⟨b, W, ⟨⟨⟨hxN, hxb⟩, hxAvoiding⟩, hxZeroing⟩, hWb, ?_, ?_⟩
  · intro i y hyW hyi
    apply Sh.closure_subset i
    by_contra hxi
    by_cases hiF : i ∈ F
    · let i' : {i : F | x ∉ closure (Sh.family i.1 : Set X)} := ⟨⟨i, hiF⟩, hxi⟩
      have hWcompl : W ≤
          ⟨(closure (Sh.family i : Set X))ᶜ, isClosed_closure.isOpen_compl⟩ :=
        hWavoiding.trans (iInf_le _ i')
      exact hWcompl hyW (subset_closure hyi)
    · exact hiF ⟨y, Sh.refinement.le i hyi, hWN hyW⟩
  · intro t ht
    let t' : Fin (a + 1) → G := fun k ↦ ⟨t k, ht k⟩
    exact hmono t (Z t') W (hWzeroing.trans (iInf_le _ t')) (hQZ t')

/-- On a paracompact Hausdorff space, a property of tuples of cover indices and open sets which
is stable under shrinking, holds on the empty open, and holds locally on every tuple intersection,
holds simultaneously for all tuples of a suitable set-valued refinement, on the fine tuple
intersections and at the coarse tuples selected by the chosen refinement assignment. -/
theorem exists_refinement_forall_tuple [ParacompactSpace X] [T2Space X]
    (U : SetOpenCover X) (a : ℕ)
    (S : (Fin (a + 1) → U.Index) → Opens X → Prop)
    (hmono : ∀ i W W', W' ≤ W → S i W → S i W')
    (hlocal : ∀ i (x : X), x ∈ IndexTuple.intersection U.family i →
      ∃ W : Opens X, x ∈ W ∧ W ≤ IndexTuple.intersection U.family i ∧ S i W)
    (hempty : ∀ i, S i ⊥) :
    ∃ (V : SetOpenCover X) (r : Refinement V.family U.family),
      ∀ j : Fin (a + 1) → V.Index, S (r.index ∘ j) (IndexTuple.intersection V.family j) := by
  obtain ⟨R⟩ := U.exists_isLocallyFinite_shrinkable_refinement
  let α : Refinement R.fine.family U.family := refinementOfLE R.refines
  let Q : (Fin (a + 1) → R.fine.Index) → Opens X → Prop := fun t W ↦ S (α.index ∘ t) W
  have hQlocal : ∀ t (x : X), x ∈ IndexTuple.intersection R.fine.family t →
      ∃ W : Opens X, x ∈ W ∧ Q t W := by
    intro t x hx
    obtain ⟨W, hxW, -, hSW⟩ := hlocal (α.index ∘ t) x (α.intersection_le t hx)
    exact ⟨W, hxW, hSW⟩
  choose β W hxW hWβ hmeets hkills using fun x : X ↦
    exists_fullLocalNeighborhood R.fine.family R.locallyFinite R.shrinking a Q
      (fun t ↦ hmono (α.index ∘ t)) hQlocal x
  have hW : TopologicalSpace.IsOpenCover W := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxW x⟩
  let rWU : Refinement W U.family := {
    index := fun x ↦ α.index (β x)
    le := fun x ↦ ((hWβ x).trans (R.shrinking.refinement.le (β x))).trans (α.le (β x))
  }
  have hpoint : ∀ τ : Fin (a + 1) → X,
      S (rWU.index ∘ τ) (IndexTuple.intersection W τ) := by
    intro τ
    by_cases hT : ((IndexTuple.intersection W τ : Opens X) : Set X).Nonempty
    · obtain ⟨y, hy⟩ := hT
      have hyk : ∀ k, y ∈ W (τ k) := fun k ↦ (iInf_le (fun j ↦ W (τ j)) k) hy
      have hx₀ : ∀ k, τ 0 ∈ R.fine.family (β (τ k)) := fun k ↦
        hmeets (τ 0) (β (τ k)) y (hyk 0) (hWβ (τ k) (hyk k))
      exact hmono _ (W (τ 0)) _ (iInf_le (fun j ↦ W (τ j)) 0)
        (hkills (τ 0) (β ∘ τ) hx₀)
    · have hTbot : IndexTuple.intersection W τ = ⊥ := by
        apply SetLike.coe_injective
        exact Set.not_nonempty_iff_eq_empty.mp hT
      rw [hTbot]
      exact hempty _
  refine ⟨rangeCover W hW, rangeCoverRefinement W hW rWU, ?_⟩
  intro j
  apply hmono _ _ _ _ (hpoint (fun k ↦ Set.rangeSplitting W (j k)))
  apply le_iInf
  intro k
  refine (iInf_le _ k).trans ?_
  exact (Set.apply_rangeSplitting W (j k)).ge

/-- On a paracompact Hausdorff space, every full Čech cochain with values in a locally zero
presheaf of abelian groups whose value on the empty open is zero becomes zero after pullback to a
suitable set-valued open refinement. -/
theorem exists_refinement_fullCech_refine_eq_zero_of_isLocallyZero_of_isZero_empty
    [ParacompactSpace X] [T2Space X]
    (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (hP : P.IsLocallyZero) (hPempty : IsZero (P.obj (op (⊥ : Opens X))))
    (U : SetOpenCover X) (a : ℕ) (z : FullCech.cochains U.family P a) :
    ∃ (V : SetOpenCover X) (r : Refinement V.family U.family),
      FullCech.refine r P a z = 0 := by
  obtain ⟨V, r, hV⟩ := exists_refinement_forall_tuple U a
    (fun i W ↦ ∃ h : W ≤ IndexTuple.intersection U.family i, P.map (homOfLE h).op (z i) = 0)
    (by
      rintro i W W' hW'W ⟨h, hz⟩
      refine ⟨hW'W.trans h, ?_⟩
      have hmaps : (homOfLE (hW'W.trans h)).op = (homOfLE h).op ≫ (homOfLE hW'W).op := by
        subsingleton
      rw [hmaps, P.map_comp, ConcreteCategory.comp_apply, hz, map_zero])
    (by
      intro i x hx
      obtain ⟨W, hWU, hxW, hz⟩ := hP _ (z i) x hx
      exact ⟨W, hxW, hWU, hWU, hz⟩)
    (by
      intro i
      refine ⟨bot_le, ?_⟩
      rw [hPempty.eq_zero_of_tgt (P.map (homOfLE (bot_le :
        (⊥ : Opens X) ≤ IndexTuple.intersection U.family i)).op)]
      rfl)
  refine ⟨V, r, ?_⟩
  funext j
  obtain ⟨h, hz⟩ := hV j
  change P.map (r.intersectionHom j).op (z (r.index ∘ j)) = 0
  rw [show r.intersectionHom j = homOfLE h from Subsingleton.elim _ _]
  exact hz

end TopologicalSpace.OpenCover.SetOpenCover
