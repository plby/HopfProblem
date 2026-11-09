/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.AddCommGroup
public import Lib.Topology.Sheaves.FiniteSupport.Cohomology
public import Lib.Topology.Sheaves.OpenRestriction.StalkCriterion
public import Lib.Topology.Sheaves.OpenRestriction.StalkUnit
public import Lib.Topology.Sheaves.OpenRestrictionStalk
public import Lib.Topology.Sheaves.SheafificationLocal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Ext

/-!
# Extension by zero, pushforward, and coinvariants of a monodromy action

For an open subspace `j : U → X` and a sheaf `L` on `U`, the unit `L ⟶ j^* j_! L` of extension
by zero is an isomorphism, and there is a canonical morphism `j_! L ⟶ j_* L` which is an
isomorphism on the stalks at the points of `U` (Iversen, *Cohomology of Sheaves*, II.6; Godement
II.2.9).  The second half of the file is the algebra of a group acting on an abelian group: the
coinvariants, and the top relative cellular cochain group of a labelled graph with coefficients
twisted by the action.
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w

namespace TopCat.Sheaf.OrientedSurface

open TopCat.Sheaf.OpenRestriction

variable {X : TopCat.{u}}

/-- The unit `L ⟶ j^* j_! L` of the adjunction between extension by zero and restriction. -/
def extensionUnit (U : Opens X) (L : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) :
    L ⟶ (TopCat.Sheaf.OpenRestriction.restriction U).obj ((TopCat.Sheaf.OpenRestriction.extension U).obj L) :=
  (CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (TopCat.Sheaf.OpenRestriction.openImage U) AddCommGrpCat.{u}
    (Opens.grothendieckTopology U) (Opens.grothendieckTopology X)).unit.app L

/-- The underlying presheaf map of the unit: the unit of the left Kan extension followed by the
restriction of the sheafification unit. -/
private theorem extensionUnit_hom (U : Opens X) (L : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) :
    (extensionUnit U L).hom =
      (openImage U).op.lanUnit.app L.obj ≫
        Functor.whiskerLeft (openImage U).op
          (toSheafify (Opens.grothendieckTopology X) ((openImage U).op.lan.obj L.obj)) := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app
    (L := TopCat.Sheaf.OpenRestriction.extension U) (R := TopCat.Sheaf.OpenRestriction.restriction U)
    (((openImage U).op.lanAdjunction AddCommGrpCat.{u}).comp
      (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology U) AddCommGrpCat.{u})
    (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _) L
  simp only [Iso.refl_hom, NatTrans.id_app, Adjunction.comp_unit_app, Functor.lanAdjunction_unit,
    sheafificationAdjunction_unit_app] at h
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The germ formula for the inverse of the stalk comparison of a presheaf on `X` and its
restriction to the opens of `U`. -/
private theorem presheafStalkIso_inv_germ (U : Opens X) (Q : TopCat.Presheaf AddCommGrpCat.{u} X)
    (V : Opens U) (x : U) (hx : x ∈ V) (s : Q.obj (op ((openImage U).obj V))) :
    (presheafStalkIso U Q x).inv
        (TopCat.Presheaf.germ (X := TopCat.of U) ((openImage U).op ⋙ Q) V x hx s) =
      Q.germ ((openImage U).obj V) ((inclusion U) x) (inclusion_mem_openImage U V x hx) s := by
  dsimp [presheafStalkIso]
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  rw [← ConcreteCategory.comp_apply]
  erw [TopCat.Presheaf.germ_stalkPullbackInv]
  let e := (inclusion_isOpenEmbedding U).isOpenMap.pullbackObjIso Q
  have he : e.inv.app (op V) ≫
        TopCat.Presheaf.germToPullbackStalk AddCommGrpCat.{u} (inclusion U) Q V x hx =
      Q.germ ((openImage U).obj V) ((inclusion U) x) (inclusion_mem_openImage U V x hx) := by
    apply (cancel_epi (e.hom.app (op V))).mp
    rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    dsimp [e, IsOpenMap.pullbackObjIso, TopCat.Presheaf.pullbackObjObjOfImageOpen,
      TopCat.Presheaf.germToPullbackStalk]
    apply ((Opens.map (inclusion U)).op
      |>.isPointwiseLeftKanExtensionLeftKanExtensionUnit Q (op V)).hom_ext
    intro j
    rw [Limits.IsColimit.fac, Limits.IsColimit.comp_coconePointUniqueUpToIso_hom_assoc,
      Limits.coconeOfDiagramTerminal_ι_app]
    dsimp
    symm
    apply TopCat.Presheaf.germ_res'
  exact ConcreteCategory.congr_hom he s

/-- The stalk comparison is natural in the presheaf. -/
private theorem stalkFunctor_map_whiskerLeft (U : Opens X)
    {Q Q' : TopCat.Presheaf AddCommGrpCat.{u} X} (η : Q ⟶ Q') (x : U) :
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of U) AddCommGrpCat.{u} x).map
        (Functor.whiskerLeft (openImage U).op η) ≫ (presheafStalkIso U Q' x).inv =
      (presheafStalkIso U Q x).inv ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((inclusion U) x)).map η := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro V hxV
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun s => ?_
  change (presheafStalkIso U Q' x).inv
      ((TopCat.Presheaf.stalkFunctor (X := TopCat.of U) AddCommGrpCat.{u} x).map
        (Functor.whiskerLeft (openImage U).op η)
        (TopCat.Presheaf.germ (X := TopCat.of U) ((openImage U).op ⋙ Q) V x hxV s)) =
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((inclusion U) x)).map η
      ((presheafStalkIso U Q x).inv
        (TopCat.Presheaf.germ (X := TopCat.of U) ((openImage U).op ⋙ Q) V x hxV s))
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, presheafStalkIso_inv_germ,
    presheafStalkIso_inv_germ, TopCat.Presheaf.stalkFunctor_map_germ_apply]
  rfl

/-- The unit `L ⟶ j^* j_! L` is an isomorphism: on the opens of `U` the left Kan extension along
the open inclusion restricts to the given presheaf, and sheafification does not change stalks. -/
theorem extensionUnit_isIso (U : Opens X) (L : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) : IsIso (extensionUnit U L) := by
  have hstalk : ∀ x : U, IsIso
      ((TopCat.Presheaf.stalkFunctor (X := TopCat.of U) AddCommGrpCat.{u} x).map
        (extensionUnit U L).hom) := by
    intro x
    rw [extensionUnit_hom]
    erw [Functor.map_comp]
    have h1 : IsIso ((openImage U).op.lanUnit.app L.obj) := NatIso.isIso_of_isIso_app _
    have h2 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((inclusion U) x)).map
        (toSheafify (Opens.grothendieckTopology X) ((openImage U).op.lan.obj L.obj))) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso _ _ _
    have h3 : IsIso ((TopCat.Presheaf.stalkFunctor (X := TopCat.of U) AddCommGrpCat.{u} x).map
        (Functor.whiskerLeft (openImage U).op
          (toSheafify (Opens.grothendieckTopology X) ((openImage U).op.lan.obj L.obj)))) := by
      have hcomp : IsIso ((TopCat.Presheaf.stalkFunctor (X := TopCat.of U) AddCommGrpCat.{u} x).map
          (Functor.whiskerLeft (openImage U).op
            (toSheafify (Opens.grothendieckTopology X) ((openImage U).op.lan.obj L.obj))) ≫
          (presheafStalkIso U _ x).inv) := by
        rw [stalkFunctor_map_whiskerLeft]
        exact IsIso.comp_isIso' (presheafStalkIso U _ x).symm.isIso_hom h2
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (presheafStalkIso U _ x).inv
        (presheafStalkIso U _ x).symm.isIso_hom hcomp
    exact IsIso.comp_isIso' (Functor.map_isIso _ _) h3
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (extensionUnit U L)

/-- The canonical morphism `j_! L ⟶ j_* L` from extension by zero to the pushforward: the unit
`j_! L ⟶ j_* j^* j_! L` followed by the pushforward of the inverse of `L ≅ j^* j_! L`. -/
def extensionToPushforward (U : Opens X) (L : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) :
    (TopCat.Sheaf.OpenRestriction.extension U).obj L ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.Sheaf.OpenRestriction.inclusion U)).obj L := by
  letI := extensionUnit_isIso U L
  exact (TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).app
    ((TopCat.Sheaf.OpenRestriction.extension U).obj L) ≫
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.Sheaf.OpenRestriction.inclusion U)).map
      (inv (extensionUnit U L))

/-- The comparison `j_! L ⟶ j_* L` is natural in `L`. -/
theorem extensionToPushforward_natural (U : Opens X)
    {L L' : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)} (f : L ⟶ L') :
    (TopCat.Sheaf.OpenRestriction.extension U).map f ≫ extensionToPushforward U L' =
      extensionToPushforward U L ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.Sheaf.OpenRestriction.inclusion U)).map f := by
  have := extensionUnit_isIso U L
  have := extensionUnit_isIso U L'
  have hunit : extensionUnit U L ≫ (restriction U).map ((extension U).map f) =
      f ≫ extensionUnit U L' :=
    ((CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
      (openImage U) AddCommGrpCat.{u} (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X)).unit.naturality f).symm
  have hinv : (restriction U).map ((extension U).map f) ≫ inv (extensionUnit U L') =
      inv (extensionUnit U L) ≫ f := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← hunit, IsIso.inv_hom_id_assoc]
  have hnat : (extension U).map f ≫ (nearbyRestrictionUnit U).app ((extension U).obj L') =
      (nearbyRestrictionUnit U).app ((extension U).obj L) ≫
        (nearbyExtension U).map ((extension U).map f) :=
    (nearbyRestrictionUnit U).naturality _
  unfold extensionToPushforward
  rw [← Category.assoc, hnat, Category.assoc, Functor.comp_map, ← Functor.map_comp, hinv,
    Functor.map_comp, Category.assoc]

/-- The comparison `j_! L ⟶ j_* L` is an isomorphism on the stalk at every point of `U`. -/
theorem extensionToPushforward_stalk_isIso (U : Opens X) (L : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) (x : X) (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (extensionToPushforward U L).hom) := by
  have := extensionUnit_isIso U L
  have hval : (extensionToPushforward U L).hom =
      ((nearbyRestrictionUnit U).app ((extension U).obj L)).hom ≫
        ((pushforward AddCommGrpCat.{u} (inclusion U)).map (inv (extensionUnit U L))).hom := rfl
  rw [hval]
  erw [Functor.map_comp]
  have h1 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((nearbyRestrictionUnit U).app ((extension U).obj L)).hom) :=
    nearbyStalkUnit_isIso_of_mem U _ x hx
  have h2 : IsIso ((pushforward AddCommGrpCat.{u} (inclusion U)).map (inv (extensionUnit U L))) :=
    inferInstance
  have h3 : IsIso ((pushforward AddCommGrpCat.{u} (inclusion U)).map (inv (extensionUnit U L))).hom := by
    change IsIso ((Sheaf.forget AddCommGrpCat.{u} X).map
      ((pushforward AddCommGrpCat.{u} (inclusion U)).map (inv (extensionUnit U L))))
    infer_instance
  exact IsIso.comp_isIso' h1 (Functor.map_isIso _ _)

/-! ## Coinvariants of a monodromy action and the top relative cellular group -/

/-- The subgroup generated by the differences `g • m - m` of a group action by additive
automorphisms. -/
def monodromyRelations {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) : AddSubgroup M :=
  AddSubgroup.closure {x | ∃ (g : G) (m : M), x = (ρ g).toAdd m - m}

/-- The coinvariants of a group action by additive automorphisms. -/
abbrev coinvariants {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) : Type u :=
  M ⧸ monodromyRelations ρ

/-- The quotient map onto the coinvariants. -/
def coinvariantQuotient {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) : M →+ coinvariants ρ :=
  QuotientAddGroup.mk' (monodromyRelations ρ)

/-- The quotient map onto the coinvariants identifies an element with its translates. -/
theorem coinvariantQuotient_monodromy {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) (g : G) (m : M) :
    coinvariantQuotient ρ ((ρ g).toAdd m) = coinvariantQuotient ρ m := by
  apply (QuotientAddGroup.eq_iff_sub_mem).2
  exact AddSubgroup.subset_closure ⟨g, m, rfl⟩

/-- The relative cellular coboundary from the labelled edges to the faces of a graph with twisted
coefficients: an edge from `source e` to `target e` with label `label e` sends a coefficient `z e`
to `ρ (label e) (z e)` on its target and `- z e` on its source. -/
def cellularTopBoundary {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I E : Type u} [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) : (E → M) →+ (I → M) where
  toFun z := ∑ e, (Pi.single (target e) ((ρ (label e)).toAdd (z e)) - Pi.single (source e) (z e))
  map_zero' := by simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Pi.add_apply, map_add, Pi.single_add]
    abel

/-- The top relative cellular cohomology group of a labelled graph with twisted coefficients: the
faces modulo the coboundaries of the edges. -/
abbrev cellularTopCohomology {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I E : Type u} [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) : Type u :=
  (I → M) ⧸ (cellularTopBoundary ρ source target label).range

end TopCat.Sheaf.OrientedSurface
