/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.OpenRestriction.StalkUnit
public import Lib.Topology.Sheaves.OpenRestriction.NearbyRestrictionGerm

/-!
# Extension of a multiple of a section across finitely many points

Let `B` be a T₁ space, `Z ⊆ B` a finite set, `U = B ∖ Z`, and `j : U → B` the open inclusion.
For a sheaf `F` of abelian groups on `B`, the unit `F ⟶ j_*j^*F` restricts sections to `U`,
and on the stalk at `z ∈ Z` it maps `F_z` to the group of germs at `z` of sections of `F` over
`U` (`TopCat.Sheaf.OpenRestriction.nearbyStalkUnit`). Suppose `s ∈ F(U)` has infinite order and
that, for every `z ∈ Z`, some positive multiple `m_z s̄_z` of its germ lifts to `F_z`. Then with
`N = ∏ m_z` the multiple `N s` is the restriction of a nonzero global section of `F`: each lift
is represented by a section over a neighbourhood of its point which, after shrinking the
neighbourhood and removing the other points of `Z`, agrees with `N s` on the part inside `U`;
two such neighbourhoods meet only inside `U`, so these sections glue with `N s` (Godement,
*Topologie algébrique et théorie des faisceaux*, II.2; Iversen, *Cohomology of Sheaves*, II.6).

## Main results

* `TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso_hom`,
  `nearbyExtensionObjIso_hom_naturality`,
  `nearbyRestrictionUnit_app_comp_nearbyExtensionObjIso_hom`: the identification
  `(j_*j^*F)(V) ≅ F(V ∩ U)` is a restriction map, it is natural in `V`, and composed with the
  unit it is the restriction `F(V) → F(V ∩ U)`.
* `TopCat.Sheaf.exists_nonzero_multiple_extension`: the extension of a multiple across finitely
  many points.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Sheaf.OpenRestriction
open scoped BigOperators

universe u v

namespace TopCat.Presheaf

/-- The unit of the presheaf pullback along `f` at an open `V`, followed by the identification of
`f⁻¹ℱ` on `f⁻¹V` with `ℱ` on the open image `f(f⁻¹V)`, is the restriction `ℱ(V) → ℱ(f(f⁻¹V))`. -/
theorem lanUnit_app_comp_pullbackObjObjOfImageOpen_hom {X Y : TopCat.{u}} (f : X ⟶ Y)
    (ℱ : Y.Presheaf AddCommGrpCat.{u}) (V : Opens Y)
    (H : IsOpen (f '' ((Opens.map f).obj V : Set X))) :
    ((Opens.map f).op.lanUnit.app ℱ).app (op V) ≫
      (pullbackObjObjOfImageOpen f ℱ ((Opens.map f).obj V) H).hom =
    ℱ.map (homOfLE (Set.image_preimage_subset f V)).op := by
  have h0 : ((Opens.map f).op.lanUnit.app ℱ).app (op V) =
      ((Functor.LeftExtension.mk ((Opens.map f).op.leftKanExtension ℱ)
        ((Opens.map f).op.leftKanExtensionUnit ℱ)).coconeAt (op ((Opens.map f).obj V))).ι.app
          (CostructuredArrow.mk (𝟙 _)) := by
    first
    | rfl
    | (simp [Functor.lanUnit]; exact (Category.comp_id _).symm)
  rw [h0]
  refine (IsColimit.comp_coconePointUniqueUpToIso_hom
    ((Opens.map f).op.isPointwiseLeftKanExtensionLeftKanExtensionUnit ℱ (op ((Opens.map f).obj V)))
    (colimitOfDiagramTerminal _ _) _).trans ?_
  exact congrArg ℱ.map (Subsingleton.elim _ _)

end TopCat.Presheaf

namespace TopCat.Sheaf.OpenRestriction

variable {X : TopCat.{u}} (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X)

/-- The identification `(j_*j^*F)(V) ≅ F(V ∩ U)` is the transport along the equality of opens
`j(j⁻¹V) = V ∩ U`. -/
theorem nearbyExtensionObjIso_hom_eq (V : Opens X) :
    (nearbyExtensionObjIso U F V).hom =
      eqToHom (congrArg (fun W : Opens X => F.presheaf.obj (op W))
        (Opens.functor_map_eq_inf U V)) := by
  unfold nearbyExtensionObjIso
  generalize_proofs
  generalize hW : V ⊓ U = W at *
  have h : (openImage U).obj (preimageOpen U V) = W := hW ▸ Opens.functor_map_eq_inf U V
  subst h
  rfl

/-- The identification `(j_*j^*F)(V) ≅ F(V ∩ U)` is the restriction map of `F` along the equality
of opens `j(j⁻¹V) = V ∩ U`. -/
theorem nearbyExtensionObjIso_hom (V : Opens X) :
    (nearbyExtensionObjIso U F V).hom =
      F.presheaf.map (eqToHom (Opens.functor_map_eq_inf U V).symm).op := by
  rw [nearbyExtensionObjIso_hom_eq, eqToHom_op, eqToHom_map]

/-- The identification `(j_*j^*F)(V) ≅ F(V ∩ U)` is natural in `V`. -/
theorem nearbyExtensionObjIso_hom_naturality {V W : Opens X} (i : W ⟶ V) :
    ((nearbyExtension U).obj F).presheaf.map i.op ≫ (nearbyExtensionObjIso U F W).hom =
      (nearbyExtensionObjIso U F V).hom ≫
        F.presheaf.map (homOfLE (inf_le_inf_right U i.le)).op := by
  rw [nearbyExtensionObjIso_hom, nearbyExtensionObjIso_hom]
  have h1 : ((nearbyExtension U).obj F).presheaf.map i.op =
      F.presheaf.map ((openImage U).map ((Opens.map (inclusion U)).map i)).op := rfl
  rw [h1]
  exact (F.presheaf.map_comp _ _).symm.trans
    ((congrArg F.presheaf.map (Subsingleton.elim _ _)).trans (F.presheaf.map_comp _ _))

/-- Element form of `nearbyExtensionObjIso_hom_naturality`. -/
theorem nearbyExtensionObjIso_hom_map {V W : Opens X} (i : W ⟶ V)
    (t : ((nearbyExtension U).obj F).presheaf.obj (op V)) :
    (nearbyExtensionObjIso U F W).hom (((nearbyExtension U).obj F).presheaf.map i.op t) =
      F.presheaf.map (homOfLE (inf_le_inf_right U i.le)).op
        ((nearbyExtensionObjIso U F V).hom t) := by
  have h := ConcreteCategory.congr_hom (nearbyExtensionObjIso_hom_naturality U F i) t
  simp only [ConcreteCategory.comp_apply] at h
  exact h

/-- The unit `F ⟶ j_*j^*F` on sections over `V`, followed by `(j_*j^*F)(V) ≅ F(V ∩ U)`, is the
restriction `F(V) → F(V ∩ U)`. -/
theorem nearbyRestrictionUnit_app_comp_nearbyExtensionObjIso_hom (V : Opens X) :
    ((nearbyRestrictionUnit U).app F).hom.app (op V) ≫ (nearbyExtensionObjIso U F V).hom =
      F.presheaf.map (homOfLE inf_le_left).op := by
  rw [nearbyExtensionObjIso_hom, nearbyRestrictionUnit_app]
  unfold TopCat.Presheaf.pullbackPushforwardAdjunction
  rw [Functor.lanAdjunction_unit, IsOpenMap.pullbackObjIso_hom_app]
  refine (congrArg
    (fun k => k ≫ F.presheaf.map (eqToHom (Opens.functor_map_eq_inf U V).symm).op)
    (TopCat.Presheaf.lanUnit_app_comp_pullbackObjObjOfImageOpen_hom (inclusion U) F.presheaf V
      ((inclusion_isOpenEmbedding U).isOpenMap _ (preimageOpen U V).2))).trans ?_
  exact (F.presheaf.map_comp _ _).symm.trans (congrArg F.presheaf.map (Subsingleton.elim _ _))

/-- Element form of `nearbyRestrictionUnit_app_comp_nearbyExtensionObjIso_hom`. -/
theorem nearbyExtensionObjIso_hom_nearbyRestrictionUnit_app (V : Opens X)
    (c : F.presheaf.obj (op V)) :
    (nearbyExtensionObjIso U F V).hom (((nearbyRestrictionUnit U).app F).hom.app (op V) c) =
      F.presheaf.map (homOfLE inf_le_left).op c := by
  have h := ConcreteCategory.congr_hom
    (nearbyRestrictionUnit_app_comp_nearbyExtensionObjIso_hom U F V) c
  simp only [ConcreteCategory.comp_apply] at h
  exact h

/-- Restricting twice is restricting once. -/
theorem restrict_restrict {A B C : Opens X} (h₁ : B ≤ A) (h₂ : C ≤ B)
    (x : F.presheaf.obj (op A)) :
    F.presheaf.map (homOfLE h₂).op (F.presheaf.map (homOfLE h₁).op x) =
      F.presheaf.map (homOfLE (h₂.trans h₁)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

end TopCat.Sheaf.OpenRestriction

namespace TopCat.Sheaf

/-- **Extension of a multiple across finitely many points.** Let `Z` be a finite subset of the
T₁ space `B`, `U` its complement, `F` a sheaf of abelian groups on `B`, `s` a section of `F` over
`U` of infinite order, and `t` the section of `j_*j^*F` over `B` corresponding to `s`. If at every
`z ∈ Z` a positive multiple `m z` of the germ of `t` lifts along the unit to the stalk `F_z`, then
`(∏ m z) • s` is the restriction of a nonzero global section of `F`. -/
theorem exists_nonzero_multiple_extension
    {B : TopCat.{u}} [T1Space B]
    (Z : Finset B) (U : Opens B)
    (hU : (U : Set B) = (Z : Set B)ᶜ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} B)
    (s : F.presheaf.obj (op U))
    (hs : ∀ n : ℕ, 0 < n → n • s ≠ 0)
    (t : ((nearbyExtension U).obj F).presheaf.obj (op ⊤))
    (ht : (nearbyExtensionObjIso U F ⊤).hom t =
      F.presheaf.map (homOfLE inf_le_right).op s)
    (m : B → ℕ) (hm : ∀ z ∈ Z, 0 < m z)
    (hlift : ∀ z ∈ Z, ∃ a : F.presheaf.stalk z,
      nearbyStalkUnit U F z a = m z •
        ((nearbyExtension U).obj F).presheaf.germ ⊤ z (by trivial) t) :
    0 < (∏ z ∈ Z, m z) ∧ ∃ σ : F.presheaf.obj (op ⊤),
      F.presheaf.map (homOfLE le_top).op σ = (∏ z ∈ Z, m z) • s ∧ σ ≠ 0 := by
  classical
  have hNpos : 0 < ∏ z ∈ Z, m z :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun z hz => (hm z hz).ne')
  refine ⟨hNpos, ?_⟩
  set N : ℕ := ∏ z ∈ Z, m z with hN
  -- a section near each point of `Z`, agreeing with `N • s` on the part inside `U` and avoiding
  -- the other points of `Z`
  have hlocal : ∀ z ∈ Z, ∃ (W : Opens B) (_ : z ∈ W) (c : F.presheaf.obj (op W)),
      (∀ w ∈ Z, w ∈ W → w = z) ∧
      F.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op c =
        F.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op (N • s) := by
    intro z hz
    obtain ⟨a, ha⟩ := hlift z hz
    have hb : nearbyStalkUnit U F z ((N / m z) • a) =
        N • ((nearbyExtension U).obj F).presheaf.germ ⊤ z (by trivial) t := by
      rw [map_nsmul, ha, smul_smul, Nat.div_mul_cancel (Finset.dvd_prod_of_mem m hz)]
    obtain ⟨W₀, hz₀, c₀, hc₀⟩ := F.presheaf.exists_germ_eq ((N / m z) • a)
    have hgerm : ((nearbyExtension U).obj F).presheaf.germ W₀ z hz₀
        (((nearbyRestrictionUnit U).app F).hom.app (op W₀) c₀) =
        ((nearbyExtension U).obj F).presheaf.germ ⊤ z (by trivial) (N • t) := by
      rw [map_nsmul, ← hb, ← hc₀]
      have h := ConcreteCategory.congr_hom (germ_nearbyStalkUnit U F z W₀ hz₀) c₀
      simp only [ConcreteCategory.comp_apply] at h
      exact h.symm
    obtain ⟨W₁, hz₁, iW, iT, hW₁⟩ :=
      TopCat.Presheaf.germ_eq _ z hz₀ (by trivial) _ _ hgerm
    have hnat : ((nearbyRestrictionUnit U).app F).hom.app (op W₁) (F.presheaf.map iW.op c₀) =
        ((nearbyExtension U).obj F).presheaf.map iW.op
          (((nearbyRestrictionUnit U).app F).hom.app (op W₀) c₀) := by
      have h := ConcreteCategory.congr_hom
        (((nearbyRestrictionUnit U).app F).hom.naturality iW.op) c₀
      simp only [ConcreteCategory.comp_apply] at h
      exact h
    generalize hc₁ : F.presheaf.map iW.op c₀ = c₁ at hnat
    have hsec : F.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ U ≤ W₁)).op c₁ =
        F.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ U ≤ U)).op (N • s) := by
      calc F.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ U ≤ W₁)).op c₁
          = (nearbyExtensionObjIso U F W₁).hom
              (((nearbyRestrictionUnit U).app F).hom.app (op W₁) c₁) :=
            (nearbyExtensionObjIso_hom_nearbyRestrictionUnit_app U F W₁ c₁).symm
        _ = (nearbyExtensionObjIso U F W₁).hom
              (((nearbyExtension U).obj F).presheaf.map iT.op (N • t)) := by
            rw [hnat, hW₁]
        _ = F.presheaf.map (homOfLE (inf_le_inf_right U iT.le)).op
              ((nearbyExtensionObjIso U F ⊤).hom (N • t)) :=
            nearbyExtensionObjIso_hom_map U F iT (N • t)
        _ = F.presheaf.map (homOfLE (inf_le_inf_right U iT.le)).op
              (N • F.presheaf.map (homOfLE inf_le_right).op s) := by
            rw [map_nsmul, ht]
        _ = N • F.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ U ≤ U)).op s := by
            rw [map_nsmul, restrict_restrict]
        _ = F.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ U ≤ U)).op (N • s) :=
            (map_nsmul _ _ _).symm
    -- remove the other points of `Z`
    let E : Opens B :=
      ⟨((Z.erase z : Finset B) : Set B)ᶜ, (Z.erase z).finite_toSet.isClosed.isOpen_compl⟩
    have hzE : z ∈ E := Finset.notMem_erase z Z
    refine ⟨W₁ ⊓ E, ⟨hz₁, hzE⟩,
      F.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ E ≤ W₁)).op c₁, ?_, ?_⟩
    · intro w hw hwW
      by_contra hne
      exact hwW.2 (Finset.mem_erase.mpr ⟨hne, hw⟩)
    · have h := congrArg (F.presheaf.map
        (homOfLE (inf_le_inf_right U (inf_le_left : W₁ ⊓ E ≤ W₁))).op) hsec
      rw [restrict_restrict, restrict_restrict] at h
      rw [restrict_restrict]
      exact h
  choose W hzW c hWZ hc using hlocal
  -- the cover of `B` by `U` and the neighbourhoods of the points of `Z`
  let Uo : Option Z → Opens B := fun i => i.elim U (fun z => W z.1 z.2)
  let sf : ∀ i, F.presheaf.obj (op (Uo i)) := fun i =>
    match i with
    | none => N • s
    | some z => c z.1 z.2
  have hres : ∀ (i : Option Z) (V : Opens B) (h : V ≤ Uo i) (hVU : V ≤ U),
      F.presheaf.map (homOfLE h).op (sf i) = F.presheaf.map (homOfLE hVU).op (N • s) := by
    rintro (_ | ⟨z, hz⟩) V h hVU
    · rfl
    · calc F.presheaf.map (homOfLE h).op (sf (some ⟨z, hz⟩))
          = F.presheaf.map (homOfLE (le_inf h hVU : V ≤ W z hz ⊓ U)).op
              (F.presheaf.map (homOfLE (inf_le_left : W z hz ⊓ U ≤ W z hz)).op (c z hz)) :=
            (restrict_restrict F _ _ _).symm
        _ = F.presheaf.map (homOfLE (le_inf h hVU : V ≤ W z hz ⊓ U)).op
              (F.presheaf.map (homOfLE (inf_le_right : W z hz ⊓ U ≤ U)).op (N • s)) := by
            rw [hc z hz]
        _ = F.presheaf.map (homOfLE hVU).op (N • s) := restrict_restrict F _ _ _
  have hcover : (⊤ : Opens B) ≤ iSup Uo := by
    intro x _
    by_cases hx : x ∈ Z
    · exact Opens.mem_iSup.mpr ⟨some ⟨x, hx⟩, hzW x hx⟩
    · refine Opens.mem_iSup.mpr ⟨none, ?_⟩
      show x ∈ (U : Set B)
      rw [hU]
      exact hx
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf Uo sf := by
    intro i j
    by_cases hVU : Uo i ⊓ Uo j ≤ U
    · exact (hres i _ (Opens.infLELeft _ _).le hVU).trans
        (hres j _ (Opens.infLERight _ _).le hVU).symm
    · rcases i with _ | ⟨z, hz⟩ <;> rcases j with _ | ⟨w, hw⟩
      · exact absurd inf_le_left hVU
      · exact absurd inf_le_left hVU
      · exact absurd inf_le_right hVU
      · by_cases hzw : z = w
        · subst hzw
          rfl
        · exfalso
          apply hVU
          intro x hx
          show x ∈ (U : Set B)
          rw [hU]
          intro hxZ
          exact hzw ((hWZ z hz x hxZ hx.1).symm.trans (hWZ w hw x hxZ hx.2))
  obtain ⟨σ, hσ, -⟩ :=
    F.existsUnique_gluing' Uo ⊤ (fun _ => homOfLE le_top) hcover sf hcompat
  refine ⟨σ, hσ none, ?_⟩
  intro h0
  have h := hσ none
  rw [h0, map_zero] at h
  exact hs N hNpos h.symm

end TopCat.Sheaf

end
