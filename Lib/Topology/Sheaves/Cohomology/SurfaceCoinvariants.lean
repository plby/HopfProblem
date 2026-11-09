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

/-! ## The transport sum and the top quotient of a labelled graph -/

/-- The sum of the classes of the components of a family in the coinvariants. -/
def transportSum {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I : Type u} [Fintype I] : (I → M) →+ coinvariants ρ where
  toFun z := ∑ i, coinvariantQuotient ρ (z i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- The transport sum of a single face. -/
private theorem transportSum_single {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I : Type u} [Fintype I] [DecidableEq I] (i : I) (m : M) :
    transportSum ρ (Pi.single i m) = coinvariantQuotient ρ m := by
  change ∑ j, coinvariantQuotient ρ ((Pi.single i m : I → M) j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The transport sum vanishes on relative cellular coboundaries. -/
theorem transportSum_boundary {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I E : Type u} [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) (z : E → M) :
    transportSum ρ (cellularTopBoundary ρ source target label z) = 0 := by
  change transportSum ρ (∑ e, (Pi.single (target e) ((ρ (label e)).toAdd (z e)) -
    Pi.single (source e) (z e))) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [map_sub, transportSum_single, transportSum_single, coinvariantQuotient_monodromy, sub_self]

/-- The transport sum on the top relative cellular group. -/
def topQuotientSum {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I E : Type u} [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) : cellularTopCohomology ρ source target label →+ coinvariants ρ :=
  QuotientAddGroup.lift (cellularTopBoundary ρ source target label).range (transportSum ρ)
    (by rintro _ ⟨z, rfl⟩; exact transportSum_boundary ρ source target label z)

/-- The top transport sum on the class of a family. -/
theorem topQuotientSum_mk {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I E : Type u} [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) (z : I → M) :
    topQuotientSum ρ source target label (QuotientAddGroup.mk z) = ∑ i, coinvariantQuotient ρ (z i) :=
  rfl

/-- The coboundary of a single edge. -/
private theorem cellularTopBoundary_single {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I E : Type u} [Fintype I] [Fintype E] [DecidableEq I]
    [DecidableEq E] (source target : E → I) (label : E → G) (e : E) (m : M) :
    cellularTopBoundary ρ source target label (Pi.single e m) =
      Pi.single (target e) ((ρ (label e)).toAdd m) - Pi.single (source e) m := by
  change ∑ e', ((Pi.single (target e') ((ρ (label e')).toAdd ((Pi.single e m : E → M) e')) : I → M) -
    (Pi.single (source e') ((Pi.single e m : E → M) e') : I → M)) = _
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- When the edges of trivial label connect the faces and the labels generate the group, the
transport sum identifies the top relative cellular group with the coinvariants: the edges of
trivial label move every face coefficient to a base face, and the labelled edges then realise
every monodromy relation at that face. -/
theorem topQuotientSum_bijective {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I E : Type u} [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) [Nonempty I]
    (htree : ∀ i j : I, Relation.ReflTransGen
      (fun a b => ∃ e : E, label e = 1 ∧ ((source e = a ∧ target e = b) ∨ (source e = b ∧ target e = a))) i j)
    (hgenerate : Subgroup.closure (Set.range label) = ⊤) :
    Function.Bijective (topQuotientSum ρ source target label) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  set R : AddSubgroup (I → M) := (cellularTopBoundary ρ source target label).range with hR
  have hedge : ∀ (e : E) (m : M),
      Pi.single (target e) ((ρ (label e)).toAdd m) - Pi.single (source e) m ∈ R :=
    fun e m => ⟨Pi.single e m, cellularTopBoundary_single ρ source target label e m⟩
  have hstep : ∀ a b : I, (∃ e : E, label e = 1 ∧
      ((source e = a ∧ target e = b) ∨ (source e = b ∧ target e = a))) →
      ∀ m : M, Pi.single b m - Pi.single a m ∈ R := by
    rintro a b ⟨e, he1, hab⟩ m
    have h := hedge e m
    have h1 : (ρ (label e)).toAdd m = m := by rw [he1]; simp
    rw [h1] at h
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · rw [← neg_sub]
      exact R.neg_mem h
  have hconn : ∀ a b : I, Relation.ReflTransGen (fun a b => ∃ e : E, label e = 1 ∧
      ((source e = a ∧ target e = b) ∨ (source e = b ∧ target e = a))) a b →
      ∀ m : M, Pi.single b m - Pi.single a m ∈ R := by
    intro a b hab m
    induction hab with
    | refl => rw [sub_self]; exact R.zero_mem
    | tail _ hbc ih =>
      have := R.add_mem (hstep _ _ hbc m) ih
      rwa [sub_add_sub_cancel] at this
  have hcollapse : ∀ z : I → M, z - Pi.single i₀ (∑ i, z i) ∈ R := by
    intro z
    have hz : z - Pi.single i₀ (∑ i, z i) = ∑ i, (Pi.single i (z i) - Pi.single i₀ (z i)) := by
      rw [Finset.sum_sub_distrib, Finset.univ_sum_single]
      congr 1
      exact map_sum (AddMonoidHom.single (fun _ : I => M) i₀) z Finset.univ
    rw [hz]
    exact R.sum_mem fun i _ => hconn i₀ i (htree i₀ i) (z i)
  have hgen : ∀ g : G, ∀ m : M, Pi.single i₀ ((ρ g).toAdd m - m) ∈ R := by
    let S : Subgroup G :=
      { carrier := {g | ∀ m : M, Pi.single i₀ ((ρ g).toAdd m - m) ∈ R}
        one_mem' := by
          intro m
          have h1 : (ρ (1 : G)).toAdd m = m := by simp
          rw [h1, sub_self, Pi.single_zero]
          exact R.zero_mem
        mul_mem' := by
          intro g h hg hh m
          have hmul : (ρ (g * h)).toAdd m = (ρ g).toAdd ((ρ h).toAdd m) := by simp
          have := R.add_mem (hg ((ρ h).toAdd m)) (hh m)
          rwa [← Pi.single_add, sub_add_sub_cancel, ← hmul] at this
        inv_mem' := by
          intro g hg m
          have hinv : (ρ g).toAdd ((ρ g⁻¹).toAdd m) = m := by simp
          have := R.neg_mem (hg ((ρ g⁻¹).toAdd m))
          rwa [hinv, ← Pi.single_neg, neg_sub] at this }
    have hS : Subgroup.closure (Set.range label) ≤ S := by
      refine (Subgroup.closure_le S).2 ?_
      rintro _ ⟨e, rfl⟩ m
      have h1 := hedge e m
      have h2 := hconn i₀ (target e) (htree i₀ (target e)) ((ρ (label e)).toAdd m)
      have h3 := hconn i₀ (source e) (htree i₀ (source e)) m
      have := R.add_mem (R.sub_mem h1 h2) h3
      rw [Pi.single_sub]
      convert this using 1
      abel
    intro g m
    have hg : g ∈ Subgroup.closure (Set.range label) := by
      rw [hgenerate]
      exact Subgroup.mem_top g
    exact hS hg m
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [topQuotientSum_mk] at hx
    have hsum : coinvariantQuotient ρ (∑ i, z i) = 0 := by
      rw [map_sum]
      exact hx
    have hrel : (∑ i, z i) ∈ monodromyRelations ρ := (QuotientAddGroup.eq_zero_iff _).1 hsum
    have hsingle : ∀ x ∈ monodromyRelations ρ, Pi.single i₀ x ∈ R := by
      intro x hx
      refine AddSubgroup.closure_induction (p := fun x _ => Pi.single i₀ x ∈ R) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨g, m, rfl⟩
        exact hgen g m
      · rw [Pi.single_zero]
        exact R.zero_mem
      · intro x y _ _ hx hy
        rw [Pi.single_add]
        exact R.add_mem hx hy
      · intro x _ hx
        rw [Pi.single_neg]
        exact R.neg_mem hx
    have hz : z ∈ R := by
      have := R.add_mem (hcollapse z) (hsingle _ hrel)
      rwa [sub_add_cancel] at this
    exact (QuotientAddGroup.eq_zero_iff z).2 hz
  · intro y
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨QuotientAddGroup.mk (Pi.single i₀ m), ?_⟩
    rw [topQuotientSum_mk, Finset.sum_eq_single i₀]
    · simp [coinvariantQuotient]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero]
    · intro h
      exact absurd (Finset.mem_univ i₀) h

/-- The transport sum as an isomorphism between the top relative cellular group and the
coinvariants. -/
def topQuotientSumEquiv {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I E : Type u} [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) [Nonempty I]
    (htree : ∀ i j : I, Relation.ReflTransGen
      (fun a b => ∃ e : E, label e = 1 ∧ ((source e = a ∧ target e = b) ∨ (source e = b ∧ target e = a))) i j)
    (hgenerate : Subgroup.closure (Set.range label) = ⊤) :
    cellularTopCohomology ρ source target label ≃+ coinvariants ρ :=
  AddEquiv.ofBijective (topQuotientSum ρ source target label)
    (topQuotientSum_bijective ρ source target label htree hgenerate)

/-- The transport sum does not depend on the transport of the individual coefficients. -/
theorem transportSum_path_independent {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I : Type u} [Fintype I]
    (paths : I → G) (z : I → M) :
    transportSum ρ (fun i => (ρ (paths i)).toAdd (z i)) = transportSum ρ z := by
  change ∑ i, coinvariantQuotient ρ ((ρ (paths i)).toAdd (z i)) = ∑ i, coinvariantQuotient ρ (z i)
  exact Finset.sum_congr rfl fun i _ => coinvariantQuotient_monodromy ρ (paths i) (z i)

/-- The map on coinvariants induced by an equivariant homomorphism. -/
def coinvariantMap {G M N : Type u} [Group G] [AddCommGroup M] [AddCommGroup N]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (f : M →+ N) (hf : ∀ g x, f ((ρ g).toAdd x) = (σ g).toAdd (f x)) : coinvariants ρ →+ coinvariants σ :=
  QuotientAddGroup.map (monodromyRelations ρ) (monodromyRelations σ) f (by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨g, m, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_comap, map_sub, hf]
    exact AddSubgroup.subset_closure ⟨g, f m, rfl⟩)

/-- The induced map on coinvariants on the class of an element. -/
theorem coinvariantMap_mk {G M N : Type u} [Group G] [AddCommGroup M] [AddCommGroup N]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (f : M →+ N) (hf : ∀ g x, f ((ρ g).toAdd x) = (σ g).toAdd (f x)) (x : M) :
    coinvariantMap ρ σ f hf (coinvariantQuotient ρ x) = coinvariantQuotient σ (f x) :=
  rfl

/-- The transport sum is natural in equivariant homomorphisms. -/
theorem transportSum_natural {G M N : Type u} [Group G] [AddCommGroup M] [AddCommGroup N]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (f : M →+ N) (hf : ∀ g x, f ((ρ g).toAdd x) = (σ g).toAdd (f x)) {I : Type u} [Fintype I] (z : I → M) :
    coinvariantMap ρ σ f hf (transportSum ρ z) = transportSum σ (fun i => f (z i)) := by
  change coinvariantMap ρ σ f hf (∑ i, coinvariantQuotient ρ (z i)) =
    ∑ i, coinvariantQuotient σ (f (z i))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => coinvariantMap_mk ρ σ f hf (z i)

/-! ## Top cohomology of extension by zero and of the pushforward -/

/-- The map on second cohomology induced by the comparison `j_! L ⟶ j_* L`. -/
def extensionTopMap (U : Opens X) (L : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) :
    CategoryTheory.Sheaf.H.{u} ((TopCat.Sheaf.OpenRestriction.extension U).obj L) 2 →+
    CategoryTheory.Sheaf.H.{u} ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.Sheaf.OpenRestriction.inclusion U)).obj L) 2 :=
  CategoryTheory.Sheaf.H.map (extensionToPushforward U L) 2

/-- When the complement of `U` is finite, the comparison `j_! L ⟶ j_* L` induces a bijection on
second cohomology, being an isomorphism on all stalks away from the finite complement. -/
theorem extensionTopMap_bijective (U : Opens X) (L : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) [T2Space X] (s : Finset X) (hs : ∀ x : X, x ∈ U ↔ x ∉ s) :
    Function.Bijective (extensionTopMap U L) :=
  TopCat.Sheaf.FiniteSupport.cohomologyTwo_map_bijective (extensionToPushforward U L) s
    (fun x hx => extensionToPushforward_stalk_isIso U L x ((hs x).mpr hx))

/-- The isomorphism `H²(X, j_! L) ≅ H²(X, j_* L)` for an open subspace with finite complement. -/
def extensionTopEquiv (U : Opens X) (L : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) [T2Space X] (s : Finset X) (hs : ∀ x : X, x ∈ U ↔ x ∉ s) :
    CategoryTheory.Sheaf.H.{u} ((TopCat.Sheaf.OpenRestriction.extension U).obj L) 2 ≃+
    CategoryTheory.Sheaf.H.{u} ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.Sheaf.OpenRestriction.inclusion U)).obj L) 2 :=
  AddEquiv.ofBijective (extensionTopMap U L) (extensionTopMap_bijective U L s hs)

/-- The top comparison: second cohomology of the pushforward, through extension by zero and a
cellular identification `ξ`, to the coinvariants. -/
def topComparison (U : Opens X) (L : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) [T2Space X] (s : Finset X) (hs : ∀ x : X, x ∈ U ↔ x ∉ s) {G M I E : Type u} [Group G] [AddCommGroup M] [Fintype I] [Fintype E] [DecidableEq I]
    (ρ : G →* Multiplicative (M ≃+ M)) (source target : E → I) (label : E → G)
    [Nonempty I]
    (htree : ∀ i j : I, Relation.ReflTransGen
      (fun a b => ∃ e : E, label e = 1 ∧ ((source e = a ∧ target e = b) ∨ (source e = b ∧ target e = a))) i j)
    (hgenerate : Subgroup.closure (Set.range label) = ⊤) (ξ : CategoryTheory.Sheaf.H.{u} ((TopCat.Sheaf.OpenRestriction.extension U).obj L) 2 ≃+
      cellularTopCohomology ρ source target label) :
    CategoryTheory.Sheaf.H.{u} ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.Sheaf.OpenRestriction.inclusion U)).obj L) 2 ≃+ coinvariants ρ :=
  (extensionTopEquiv U L s hs).symm.trans
    (ξ.trans (topQuotientSumEquiv ρ source target label htree hgenerate))

/-- The top comparison on the image of a class of extension by zero is the transport sum of its
cellular representative. -/
theorem topComparison_extension (U : Opens X) (L : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) [T2Space X] (s : Finset X) (hs : ∀ x : X, x ∈ U ↔ x ∉ s) {G M I E : Type u} [Group G] [AddCommGroup M] [Fintype I] [Fintype E] [DecidableEq I]
    (ρ : G →* Multiplicative (M ≃+ M)) (source target : E → I) (label : E → G)
    [Nonempty I]
    (htree : ∀ i j : I, Relation.ReflTransGen
      (fun a b => ∃ e : E, label e = 1 ∧ ((source e = a ∧ target e = b) ∨ (source e = b ∧ target e = a))) i j)
    (hgenerate : Subgroup.closure (Set.range label) = ⊤) (ξ : CategoryTheory.Sheaf.H.{u} ((TopCat.Sheaf.OpenRestriction.extension U).obj L) 2 ≃+
      cellularTopCohomology ρ source target label) (x : CategoryTheory.Sheaf.H.{u} ((TopCat.Sheaf.OpenRestriction.extension U).obj L) 2) :
    topComparison U L s hs ρ source target label htree hgenerate ξ (extensionTopMap U L x) =
      topQuotientSum ρ source target label (ξ x) := by
  change topQuotientSum ρ source target label
    (ξ ((extensionTopEquiv U L s hs).symm ((extensionTopEquiv U L s hs) x))) = _
  rw [AddEquiv.symm_apply_apply]

/-- The top comparison on the class of an oriented cell is the transport sum of its
coefficients. -/
theorem topComparison_oriented_cell (U : Opens X) (L : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) [T2Space X] (s : Finset X) (hs : ∀ x : X, x ∈ U ↔ x ∉ s) {G M I E : Type u} [Group G] [AddCommGroup M] [Fintype I] [Fintype E] [DecidableEq I]
    (ρ : G →* Multiplicative (M ≃+ M)) (source target : E → I) (label : E → G)
    [Nonempty I]
    (htree : ∀ i j : I, Relation.ReflTransGen
      (fun a b => ∃ e : E, label e = 1 ∧ ((source e = a ∧ target e = b) ∨ (source e = b ∧ target e = a))) i j)
    (hgenerate : Subgroup.closure (Set.range label) = ⊤) (ξ : CategoryTheory.Sheaf.H.{u} ((TopCat.Sheaf.OpenRestriction.extension U).obj L) 2 ≃+
      cellularTopCohomology ρ source target label) (z : I → M) :
    topComparison U L s hs ρ source target label htree hgenerate ξ
      (extensionTopMap U L (ξ.symm (QuotientAddGroup.mk z))) = transportSum ρ z := by
  rw [topComparison_extension, AddEquiv.apply_symm_apply]
  rfl

/-! ## Naturality in the coefficients and pairings -/

/-- The map on the top relative cellular groups induced by an equivariant homomorphism of
coefficients. -/
def cellularCoefficientMap {G M N : Type u} [Group G] [AddCommGroup M] [AddCommGroup N]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (φ : M →+ N) (hφ : ∀ g x, φ ((ρ g).toAdd x) = (σ g).toAdd (φ x))
    {I E : Type u} [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) :
    cellularTopCohomology ρ source target label →+ cellularTopCohomology σ source target label :=
  QuotientAddGroup.map (cellularTopBoundary ρ source target label).range
    (cellularTopBoundary σ source target label).range
    { toFun := fun z i => φ (z i)
      map_zero' := by ext i; exact map_zero φ
      map_add' := by intros; ext i; exact map_add φ _ _ } (by
    rintro _ ⟨z, rfl⟩
    refine ⟨fun e => φ (z e), ?_⟩
    change ∑ e, ((Pi.single (target e) ((σ (label e)).toAdd (φ (z e))) : I → N) -
        (Pi.single (source e) (φ (z e)) : I → N)) =
      fun i => φ ((∑ e, ((Pi.single (target e) ((ρ (label e)).toAdd (z e)) : I → M) -
        (Pi.single (source e) (z e) : I → M))) i)
    funext i
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, ← hφ]
    rw [Pi.apply_single (fun _ => φ) (fun _ => map_zero φ) (target e) ((ρ (label e)).toAdd (z e)) i,
      Pi.apply_single (fun _ => φ) (fun _ => map_zero φ) (source e) (z e) i])

/-- The top transport sum is natural in equivariant homomorphisms of coefficients. -/
theorem topQuotientSum_natural {G M N : Type u} [Group G] [AddCommGroup M] [AddCommGroup N]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (φ : M →+ N) (hφ : ∀ g x, φ ((ρ g).toAdd x) = (σ g).toAdd (φ x))
    {I E : Type u} [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) (z : cellularTopCohomology ρ source target label) :
    topQuotientSum σ source target label (cellularCoefficientMap ρ σ φ hφ source target label z) =
      coinvariantMap ρ σ φ hφ (topQuotientSum ρ source target label z) := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
  have h1 : cellularCoefficientMap ρ σ φ hφ source target label (QuotientAddGroup.mk w) =
      QuotientAddGroup.mk (fun i => φ (w i)) := rfl
  rw [h1, topQuotientSum_mk, topQuotientSum_mk, map_sum]
  exact Finset.sum_congr rfl fun i _ => (coinvariantMap_mk ρ σ φ hφ (w i)).symm

/-- The top comparison is natural in a morphism of local systems whose cellular identifications
are compatible. -/
theorem topComparison_natural (U : Opens X) [T2Space X] (s : Finset X) (hs : ∀ x : X, x ∈ U ↔ x ∉ s)
    (L L' : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of U)) (f : L ⟶ L') {G M N : Type u} [Group G] [AddCommGroup M] [AddCommGroup N]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (φ : M →+ N) (hφ : ∀ g x, φ ((ρ g).toAdd x) = (σ g).toAdd (φ x))
    {I E : Type u} [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G)
    [Nonempty I]
    (htree : ∀ i j : I, Relation.ReflTransGen
      (fun a b => ∃ e : E, label e = 1 ∧ ((source e = a ∧ target e = b) ∨ (source e = b ∧ target e = a))) i j)
    (hgenerate : Subgroup.closure (Set.range label) = ⊤)
    (ξ : CategoryTheory.Sheaf.H.{u} ((TopCat.Sheaf.OpenRestriction.extension U).obj L) 2 ≃+
      cellularTopCohomology ρ source target label)
    (ξ' : CategoryTheory.Sheaf.H.{u} ((TopCat.Sheaf.OpenRestriction.extension U).obj L') 2 ≃+
      cellularTopCohomology σ source target label)
    (N09_naturality : ∀ z, ξ' (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.extension U).map f) 2 z) =
      cellularCoefficientMap ρ σ φ hφ source target label (ξ z)) (z : CategoryTheory.Sheaf.H.{u}
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.Sheaf.OpenRestriction.inclusion U)).obj L) 2) :
    topComparison U L' s hs σ source target label htree hgenerate ξ'
      (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.Sheaf.OpenRestriction.inclusion U)).map f) 2 z) =
    coinvariantMap ρ σ φ hφ (topComparison U L s hs ρ source target label htree hgenerate ξ z) := by
  obtain ⟨x, rfl⟩ := (extensionTopEquiv U L s hs).surjective z
  have hx : (extensionTopEquiv U L s hs) x = extensionTopMap U L x := rfl
  rw [hx, topComparison_extension]
  have hcomp : CategoryTheory.Sheaf.H.map
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (inclusion U)).map f) 2 (extensionTopMap U L x) =
      extensionTopMap U L' (CategoryTheory.Sheaf.H.map ((extension U).map f) 2 x) := by
    change CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (inclusion U)).map f) 2
        (CategoryTheory.Sheaf.H.map (extensionToPushforward U L) 2 x) =
      CategoryTheory.Sheaf.H.map (extensionToPushforward U L') 2
        (CategoryTheory.Sheaf.H.map ((extension U).map f) 2 x)
    calc _ = CategoryTheory.Sheaf.H.map (extensionToPushforward U L ≫
          (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (inclusion U)).map f) 2 x :=
          (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm
      _ = CategoryTheory.Sheaf.H.map ((extension U).map f ≫ extensionToPushforward U L') 2 x :=
          congrArg (fun g => CategoryTheory.Sheaf.H.map g 2 x) (extensionToPushforward_natural U f).symm
      _ = _ := CategoryTheory.Sheaf.H.map_comp_apply _ _ _
  rw [hcomp, topComparison_extension, N09_naturality, topQuotientSum_natural]

/-- Pairing with an invariant element on the left is equivariant. -/
theorem leftCoefficient_equivariant {G M N P : Type u} [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (τ : G →* Multiplicative (P ≃+ P)) (μ : N →+ M →+ P)
    (hμ : ∀ g n m, μ ((σ g).toAdd n) ((ρ g).toAdd m) = (τ g).toAdd (μ n m))
    (x : N) (hx : ∀ g, (σ g).toAdd x = x) (g : G) (m : M) :
    μ x ((ρ g).toAdd m) = (τ g).toAdd (μ x m) := by
  have h := hμ g x m
  rwa [hx g] at h

/-- The map on coinvariants induced by pairing with an invariant element on the left. -/
def coinvariantLeftPairing {G M N P : Type u} [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (τ : G →* Multiplicative (P ≃+ P)) (μ : N →+ M →+ P)
    (hμ : ∀ g n m, μ ((σ g).toAdd n) ((ρ g).toAdd m) = (τ g).toAdd (μ n m))
    (x : N) (hx : ∀ g, (σ g).toAdd x = x) : coinvariants ρ →+ coinvariants τ :=
  coinvariantMap ρ τ (μ x) (leftCoefficient_equivariant ρ σ τ μ hμ x hx)

/-- The left pairing on coinvariants on the class of an element. -/
theorem coinvariantLeftPairing_mk {G M N P : Type u} [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (τ : G →* Multiplicative (P ≃+ P)) (μ : N →+ M →+ P)
    (hμ : ∀ g n m, μ ((σ g).toAdd n) ((ρ g).toAdd m) = (τ g).toAdd (μ n m))
    (x : N) (hx : ∀ g, (σ g).toAdd x = x) (m : M) :
    coinvariantLeftPairing ρ σ τ μ hμ x hx (coinvariantQuotient ρ m) = coinvariantQuotient τ (μ x m) :=
  rfl

/-! ## Right pairings on coinvariants -/

/-- Pairing with a fixed element on the right, as a homomorphism. -/
def rightCoefficient {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (ν : M →+ N →+ P) (x : N) : M →+ P where
  toFun m := ν m x
  map_zero' := by simp
  map_add' a b := DFunLike.congr_fun (map_add ν a b) x

/-- Pairing with an invariant element on the right is equivariant. -/
theorem rightCoefficient_equivariant {G M N P : Type u} [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (τ : G →* Multiplicative (P ≃+ P)) (ν : M →+ N →+ P)
    (hν : ∀ g m n, ν ((ρ g).toAdd m) ((σ g).toAdd n) = (τ g).toAdd (ν m n))
    (x : N) (hx : ∀ g, (σ g).toAdd x = x) (g : G) (m : M) :
    rightCoefficient ν x ((ρ g).toAdd m) = (τ g).toAdd (rightCoefficient ν x m) := by
  have h := hν g m x
  rw [hx g] at h
  exact h

/-- The map on coinvariants induced by pairing with an invariant element on the right. -/
def coinvariantRightPairing {G M N P : Type u} [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (τ : G →* Multiplicative (P ≃+ P)) (ν : M →+ N →+ P)
    (hν : ∀ g m n, ν ((ρ g).toAdd m) ((σ g).toAdd n) = (τ g).toAdd (ν m n))
    (x : N) (hx : ∀ g, (σ g).toAdd x = x) : coinvariants ρ →+ coinvariants τ :=
  coinvariantMap ρ τ (rightCoefficient ν x) (rightCoefficient_equivariant ρ σ τ ν hν x hx)

/-- The right pairing on coinvariants on the class of an element. -/
theorem coinvariantRightPairing_mk {G M N P : Type u} [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (τ : G →* Multiplicative (P ≃+ P)) (ν : M →+ N →+ P)
    (hν : ∀ g m n, ν ((ρ g).toAdd m) ((σ g).toAdd n) = (τ g).toAdd (ν m n))
    (x : N) (hx : ∀ g, (σ g).toAdd x = x) (m : M) :
    coinvariantRightPairing ρ σ τ ν hν x hx (coinvariantQuotient ρ m) = coinvariantQuotient τ (ν m x) :=
  rfl

/-- The right pairing on coinvariants is compatible with the transport sum. -/
theorem transportSum_rightPairing {G M N P : Type u} [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (ρ : G →* Multiplicative (M ≃+ M)) (σ : G →* Multiplicative (N ≃+ N))
    (τ : G →* Multiplicative (P ≃+ P)) (ν : M →+ N →+ P)
    (hν : ∀ g m n, ν ((ρ g).toAdd m) ((σ g).toAdd n) = (τ g).toAdd (ν m n))
    (x : N) (hx : ∀ g, (σ g).toAdd x = x) {I : Type u} [Fintype I] (z : I → M) :
    coinvariantRightPairing ρ σ τ ν hν x hx (transportSum ρ z) = transportSum τ (fun i => ν (z i) x) :=
  transportSum_natural ρ τ (rightCoefficient ν x) (rightCoefficient_equivariant ρ σ τ ν hν x hx) z

/-! ## Change of the face trivialisations -/

/-- Changing the trivialisation at every face by `h i` identifies the top relative cellular
groups of a labelled graph before and after the corresponding change of labels
`h (target e) * label e * (h (source e))⁻¹`: a face coefficient is transported by `h i`, an edge
coefficient by `h (source e)`, and the coboundaries correspond. -/
def cellularTopRetwist {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I E : Type u}
    [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) (h : I → G) :
    cellularTopCohomology ρ source target label ≃+
      cellularTopCohomology ρ source target
        (fun e => h (target e) * label e * (h (source e))⁻¹) :=
  QuotientAddGroup.congr (cellularTopBoundary ρ source target label).range
    (cellularTopBoundary ρ source target (fun e => h (target e) * label e * (h (source e))⁻¹)).range
    { toFun := fun z i => (ρ (h i)).toAdd (z i)
      invFun := fun z i => (ρ (h i)⁻¹).toAdd (z i)
      left_inv := fun z => by funext i; simp
      right_inv := fun z => by funext i; simp
      map_add' := fun x y => by funext i; simp } (by
    have key : ∀ w : E → M,
        cellularTopBoundary ρ source target (fun e => h (target e) * label e * (h (source e))⁻¹)
          (fun e => (ρ (h (source e))).toAdd (w e)) =
        fun i => (ρ (h i)).toAdd (cellularTopBoundary ρ source target label w i) := by
      intro w
      funext i
      change (∑ e, ((Pi.single (target e) ((ρ (h (target e) * label e * (h (source e))⁻¹)).toAdd
          ((ρ (h (source e))).toAdd (w e))) : I → M) -
          (Pi.single (source e) ((ρ (h (source e))).toAdd (w e)) : I → M))) i =
        (ρ (h i)).toAdd ((∑ e, ((Pi.single (target e) ((ρ (label e)).toAdd (w e)) : I → M) -
          (Pi.single (source e) (w e) : I → M))) i)
      rw [Finset.sum_apply, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Pi.sub_apply, Pi.single_apply, map_sub]
      split_ifs with h1 h2 h2 <;> subst_vars <;> simp_all
    rw [AddMonoidHom.map_range]
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      exact ⟨fun e => (ρ (h (source e))).toAdd (w e), key w⟩
    · rintro _ ⟨w, rfl⟩
      refine ⟨fun e => (ρ (h (source e))⁻¹).toAdd (w e), ?_⟩
      change (fun i => (ρ (h i)).toAdd (cellularTopBoundary ρ source target label _ i)) = _
      rw [← key]
      congr 1
      funext e
      simp)

/-- The re-twisting isomorphism on the class of a family of face coefficients. -/
theorem cellularTopRetwist_mk {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I E : Type u}
    [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) (h : I → G) (z : I → M) :
    cellularTopRetwist ρ source target label h (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (fun i => (ρ (h i)).toAdd (z i)) :=
  rfl

/-- Re-twisting does not change the top transport sum: each face coefficient changes by a
monodromy translate, which has the same class in the coinvariants. -/
theorem topQuotientSum_retwist {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : G →* Multiplicative (M ≃+ M)) {I E : Type u}
    [Fintype I] [Fintype E] [DecidableEq I]
    (source target : E → I) (label : E → G) (h : I → G)
    (x : cellularTopCohomology ρ source target label) :
    topQuotientSum ρ source target
      (fun e => h (target e) * label e * (h (source e))⁻¹)
      (cellularTopRetwist ρ source target label h x) =
      topQuotientSum ρ source target label x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [cellularTopRetwist_mk, topQuotientSum_mk, topQuotientSum_mk]
  exact transportSum_path_independent ρ h z

end TopCat.Sheaf.OrientedSurface
