/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.AddCommGroup
public import Lib.Topology.Sheaves.Cohomology.SurfaceCoefficients
public import Lib.Topology.Sheaves.Cohomology.SurfaceCoinvariants
public import Lib.Topology.Sheaves.OpenRestriction
public import Lib.Topology.Sheaves.PrincipalCoverLocalSystem
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Homotopy.Lifting
public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Lib.Topology.Sheaves.FiniteClosedPushforward.Cohomology
public import Lib.Topology.Sheaves.Cohomology.ShortExactAcyclicQuotient
public import Lib.Topology.Sheaves.Cohomology.MayerVietorisVanishing
public import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
public import Lib.AlgebraicTopology.SingularCochains.Vanishing
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The open/closed sequence of a sheaf

For an open subset `V` of a space `X` with closed complement `C = X ∖ V`, inclusions
`k : V → X` and `i : C → X`, and a sheaf of abelian groups `F` on `X`, the counit of extension by
zero and the unit of closed restriction form the short exact sequence

`0 → k_! k⁻¹ F → F → i_* i⁻¹ F → 0`

(Iversen, *Cohomology of Sheaves*, II.6; Stacks Project, Tag 02US).  Exactness is checked on
stalks: at a point of `V` the sequence of stalks is `0 → Fₓ → Fₓ → 0 → 0`, and at a point of `C`
it is `0 → 0 → Fₓ → Fₓ → 0`.  The construction is functorial in `F`.

Extension by zero through a closed embedding: if a closed embedding `k : K → X` carries an open
`V ⊆ K` homeomorphically onto an open `W ⊆ X`, then pushing forward the extension by zero from `V`
is the extension by zero from `W`.

## Main results

* `openExtensionCounit_stalk_inside`, `openExtension_stalk_outside`: the stalks of the counit
  and of an extension by zero.
* `closedComplementSequence`, `closedComplementSequence_shortExact`: the open/closed sequence.
* `closedComplementSequenceMap`: its functoriality.
* `closedCellInteriorIso`: extension through a closed cell.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace TopCat.Sheaf.OrientedSurface

open TopCat.Sheaf.OpenRestriction

/-- The cohomology of a sheaf on a space given as a type is an additive group. -/
instance cohomologyOnTypeAdd (Y : Type) [TopologicalSpace Y]
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y)) (n : ℕ) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0} F n) :=
  CategoryTheory.Sheaf.instAddCommGroupH (X := TopCat.of Y) F n

/-! ## Stalk lemmas -/

/-- A morphism of sheaves of abelian groups whose stalk maps all vanish is zero. -/
theorem sheafHom_eq_zero_of_stalk {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (f : F ⟶ G) (h : ∀ x : X, (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map f.hom = 0) :
    f = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  ext U s
  apply TopCat.Presheaf.section_ext G (unop U)
  intro x hx
  have h0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (0 : F ⟶ G).hom = 0 :=
    (Sheaf.forget AddCommGrpCat.{0} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map_zero
      F G
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply (unop U) x hx f.hom s
  have h2 := TopCat.Presheaf.stalkFunctor_map_germ_apply (unop U) x hx (0 : F ⟶ G).hom s
  rw [h x] at h1
  rw [h0] at h2
  exact h1.symm.trans h2

/-- The stalk of a presheaf of abelian groups whose sections on neighbourhoods of `x` all vanish
is zero. -/
theorem presheafStalk_isZero_of_isZero {X : TopCat.{0}} (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (x : X) (h : ∀ U : Opens X, x ∈ U → IsZero (P.obj (op U))) :
    IsZero (P.stalk x) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  constructor
  intro a b
  obtain ⟨U, hxU, s, rfl⟩ := P.exists_germ_eq a
  obtain ⟨V, hxV, t, rfl⟩ := P.exists_germ_eq b
  have hs : s = 0 := (AddCommGrpCat.isZero_iff_subsingleton.mp (h U hxU)).elim _ _
  have ht : t = 0 := (AddCommGrpCat.isZero_iff_subsingleton.mp (h V hxV)).elim _ _
  rw [hs, ht, map_zero, map_zero]

/-- The stalk of an extension by zero at a point outside the open set vanishes. -/
theorem openExtension_stalk_outside {X : TopCat.{0}} (V : Opens X)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of V)) (x : X) (hx : x ∉ V) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj
      ((TopCat.Sheaf.OpenRestriction.extension V).obj L).obj) := by
  let P : TopCat.Presheaf AddCommGrpCat.{0} X := (openImage V).op.lan.obj L.obj
  have hP : IsZero (P.stalk x) :=
    presheafStalk_isZero_of_isZero P x fun U hxU =>
      lan_obj_isZero_of_not_le V L.obj U (fun hle => hx (hle hxU))
  have hiso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (toSheafify (Opens.grothendieckTopology X) P)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso _ _ _
  exact hP.of_iso (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (toSheafify (Opens.grothendieckTopology X) P))).symm

/-- The stalk comparison for restriction to an open subspace is natural in the presheaf. -/
theorem stalkFunctor_map_restriction {X : TopCat.{0}} (V : Opens X)
    {F G : TopCat.Sheaf AddCommGrpCat.{0} X} (f : F ⟶ G) (x : V) :
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of V) AddCommGrpCat.{0} x).map
        ((restriction V).map f).hom ≫ (stalkIso V G x).inv =
      (stalkIso V F x).inv ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((inclusion V) x)).map f.hom := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro W hxW
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun s => ?_
  change (stalkIso V G x).inv
      ((TopCat.Presheaf.stalkFunctor (X := TopCat.of V) AddCommGrpCat.{0} x).map
        ((restriction V).map f).hom
        (((restriction V).obj F).presheaf.germ W x hxW s)) =
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((inclusion V) x)).map f.hom
      ((stalkIso V F x).inv (((restriction V).obj F).presheaf.germ W x hxW s))
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply, stalkIso_inv_germ, stalkIso_inv_germ,
    TopCat.Presheaf.stalkFunctor_map_germ_apply]
  rfl

/-! ## The extension counit -/

/-- The counit `k_! k⁻¹ F ⟶ F` of extension by zero from an open subset. -/
def openExtensionCounit {X : TopCat.{0}} (V : Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    (TopCat.Sheaf.OpenRestriction.extension V).obj
      ((TopCat.Sheaf.OpenRestriction.restriction V).obj F) ⟶ F :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (TopCat.Sheaf.OpenRestriction.openImage V) AddCommGrpCat.{0}
    (Opens.grothendieckTopology V) (Opens.grothendieckTopology X)).counit.app F

/-- The restriction of the extension counit to the open subset is an isomorphism, inverse to
the extension unit. -/
theorem restriction_map_openExtensionCounit_isIso {X : TopCat.{0}} (V : Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    IsIso ((restriction V).map (openExtensionCounit V F)) := by
  have hu := extensionUnit_isIso V ((restriction V).obj F)
  have htri := (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (TopCat.Sheaf.OpenRestriction.openImage V) AddCommGrpCat.{0}
    (Opens.grothendieckTopology V) (Opens.grothendieckTopology X)).right_triangle_components F
  change extensionUnit V ((restriction V).obj F) ≫
    (restriction V).map (openExtensionCounit V F) = 𝟙 _ at htri
  have : (restriction V).map (openExtensionCounit V F) =
      inv (extensionUnit V ((restriction V).obj F)) := by
    rw [← cancel_epi (extensionUnit V ((restriction V).obj F)), htri, IsIso.hom_inv_id]
  rw [this]
  infer_instance

/-- At a point of the open subset the extension counit is an isomorphism on stalks. -/
theorem openExtensionCounit_stalk_inside {X : TopCat.{0}} (V : Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) (x : X) (hx : x ∈ V) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (openExtensionCounit V F).hom) := by
  have hR := restriction_map_openExtensionCounit_isIso V F
  have hR' : IsIso ((restriction V).map (openExtensionCounit V F)).hom :=
    (inferInstance : IsIso ((Sheaf.forget AddCommGrpCat.{0} (TopCat.of V)).map
      ((restriction V).map (openExtensionCounit V F))))
  let x' : V := ⟨x, hx⟩
  have hnat := stalkFunctor_map_restriction V (openExtensionCounit V F) x'
  have h1 : IsIso ((TopCat.Presheaf.stalkFunctor (X := TopCat.of V) AddCommGrpCat.{0} x').map
      ((restriction V).map (openExtensionCounit V F)).hom) := by
    have := hR'
    exact Functor.map_isIso _ _
  have hcomp : IsIso ((stalkIso V _ x').inv ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((inclusion V) x')).map
        (openExtensionCounit V F).hom) := by
    rw [← hnat]
    exact IsIso.comp_isIso' h1 (Iso.isIso_inv _)
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (stalkIso V _ x').inv _ (Iso.isIso_inv _) hcomp

/-! ## Stalks of pushforwards and pullbacks -/

/-- The stalk of a presheaf of abelian groups vanishes if its sections vanish on all small
neighbourhoods. -/
theorem presheafStalk_isZero_of_nhds {X : TopCat.{0}} (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (x : X) (W : Opens X) (hxW : x ∈ W)
    (h : ∀ U : Opens X, U ≤ W → x ∈ U → IsZero (P.obj (op U))) :
    IsZero (P.stalk x) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  constructor
  intro a b
  have hz : ∀ c : P.stalk x, c = 0 := by
    intro c
    obtain ⟨U, hxU, s, rfl⟩ := P.exists_germ_eq c
    rw [← P.germ_res_apply (homOfLE (inf_le_left : U ⊓ W ≤ U)) x ⟨hxU, hxW⟩ s]
    have : P.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op s = 0 :=
      (AddCommGrpCat.isZero_iff_subsingleton.mp (h (U ⊓ W) inf_le_right ⟨hxU, hxW⟩)).elim _ _
    rw [this, map_zero]
  rw [hz a, hz b]

/-- A sheaf has zero sections over an empty open set. -/
theorem sheaf_obj_isZero_of_empty {Y : TopCat.{0}} (G : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (U : Opens Y) (hU : (U : Set Y) = ∅) : IsZero (G.obj.obj (op U)) := by
  have : U = ⊥ := by
    ext y
    simp [hU]
  subst this
  exact (TopCat.Sheaf.isTerminalOfEmpty G).isZero

/-- The stalk of a pushforward vanishes at a point having a neighbourhood with empty preimage. -/
theorem pushforward_stalk_isZero {Y X : TopCat.{0}} (f : Y ⟶ X)
    (G : TopCat.Sheaf AddCommGrpCat.{0} Y) (x : X) (W : Opens X) (hxW : x ∈ W)
    (hW : f ⁻¹' (W : Set X) = ∅) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj G).obj) := by
  apply presheafStalk_isZero_of_nhds _ x W hxW
  intro U hUW _
  apply sheaf_obj_isZero_of_empty G
  change f ⁻¹' (U : Set X) = ∅
  exact Set.eq_empty_of_subset_empty ((Set.preimage_mono hUW).trans hW.subset)

/-- The stalk comparison of a pushforward is natural in the presheaf. -/
theorem stalkPushforward_natural {Y X : TopCat.{0}} (f : Y ⟶ X)
    {P Q : TopCat.Presheaf AddCommGrpCat.{0} Y} (α : P ⟶ Q) (y : Y) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f y)).map
        ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).map α) ≫
      Q.stalkPushforward AddCommGrpCat.{0} f y =
    P.stalkPushforward AddCommGrpCat.{0} f y ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map α := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hU
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, TopCat.Presheaf.stalkPushforward_germ,
    ← Category.assoc, TopCat.Presheaf.stalkPushforward_germ, TopCat.Presheaf.stalkFunctor_map_germ]
  rfl

/-- The underlying presheaf map of the unit of the constructed pullback adjunction is the left
Kan extension unit followed by the pushforward of the sheafification unit. -/
theorem constructedPullbackUnit_hom {Y X : TopCat.{0}} (f : Y ⟶ X)
    [(Opens.map f).IsContinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)]
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f)
        AddCommGrpCat.{0} (Opens.grothendieckTopology X)
        (Opens.grothendieckTopology Y)).unit.app F).hom =
      (Opens.map f).op.lanUnit.app F.obj ≫
        Functor.whiskerLeft (Opens.map f).op
          (toSheafify (Opens.grothendieckTopology Y) ((Opens.map f).op.lan.obj F.obj)) := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app
    (L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map f) AddCommGrpCat.{0}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
    (R := (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{0}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
    (((Opens.map f).op.lanAdjunction AddCommGrpCat.{0}).comp
      (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{0}))
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _) F
  simp only [Iso.refl_hom, NatTrans.id_app, Adjunction.comp_unit_app, Functor.lanAdjunction_unit,
    sheafificationAdjunction_unit_app] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- For an inducing map `f`, the unit `F ⟶ f_* f⁻¹ F` of sheaf pullback is an isomorphism on
the stalk at every image point. -/
theorem pullbackUnit_stalk_isIso {Y X : TopCat.{0}} (f : Y ⟶ X) (hf : Topology.IsInducing f)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) (y : Y) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f y)).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f).unit.app F).hom) := by
  let adj₁ := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f
  let adj₂ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f)
    AddCommGrpCat.{0} (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  have hleft := adj₁.unit_leftAdjointUniq_hom_app adj₂ F
  let K := Sheaf.forget AddCommGrpCat.{0} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f y)
  -- the constructed unit is a stalk isomorphism
  let P : TopCat.Presheaf AddCommGrpCat.{0} Y := (Opens.map f).op.lan.obj F.obj
  have h₂ : IsIso (K.map (adj₂.unit.app F)) := by
    change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f y)).map
      (adj₂.unit.app F).hom)
    rw [constructedPullbackUnit_hom f F, Functor.map_comp]
    have hP := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (C := AddCommGrpCat.{0}) hf
      (sheafify (Opens.grothendieckTopology Y) P) y
    have hnat := stalkPushforward_natural f (toSheafify (Opens.grothendieckTopology Y) P) y
    have hpull : IsIso (TopCat.Presheaf.stalkPullbackHom AddCommGrpCat.{0} f F.obj y) :=
      (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{0} f F.obj y).isIso_hom
    have hsh : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
        (toSheafify (Opens.grothendieckTopology Y) P)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso _ _ _
    have hcomp : IsIso (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f y)).map
          ((Opens.map f).op.lanUnit.app F.obj) ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f y)).map
          (Functor.whiskerLeft (Opens.map f).op
            (toSheafify (Opens.grothendieckTopology Y) P))) ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} f
          (sheafify (Opens.grothendieckTopology Y) P : TopCat.Presheaf AddCommGrpCat.{0} Y) y) := by
      rw [Category.assoc]
      erw [hnat]
      rw [← Category.assoc]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hpull hsh
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hP hcomp
  have hiso : IsIso (K.map
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
        ((adj₁.leftAdjointUniq adj₂).hom.app F))) := Functor.map_isIso _ _
  have hK : K.map (adj₁.unit.app F) ≫ K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
      ((adj₁.leftAdjointUniq adj₂).hom.app F)) = K.map (adj₂.unit.app F) := by
    rw [← Functor.map_comp]
    exact congrArg K.map hleft
  have h₁ : IsIso (K.map (adj₁.unit.app F)) := by
    have : IsIso (K.map (adj₁.unit.app F) ≫ K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
      ((adj₁.leftAdjointUniq adj₂).hom.app F))) := by rw [hK]; exact h₂
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hiso this
  exact h₁

/-! ## The closed complement -/

/-- The inclusion of the closed complement of an open subset. -/
def closedComplementInclusion {X : TopCat.{0}} (V : Opens X) :
    TopCat.of {x : X // x ∉ V} ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of the closed complement is a closed embedding. -/
theorem closedComplementInclusion_isClosedEmbedding {X : TopCat.{0}} (V : Opens X) :
    Topology.IsClosedEmbedding (closedComplementInclusion V) :=
  (V.isOpen.isClosed_compl).isClosedEmbedding_subtypeVal

/-- Restriction `i⁻¹` of sheaves to the closed complement of an open subset. -/
def closedComplementRestriction {X : TopCat.{0}} (V : Opens X) :
    TopCat.Sheaf AddCommGrpCat.{0} X ⥤
      TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of {x : X // x ∉ V}) :=
  TopCat.Sheaf.pullback AddCommGrpCat.{0} (closedComplementInclusion V)

/-- The unit `F ⟶ i_* i⁻¹ F` of restriction to the closed complement. -/
def closedComplementUnit {X : TopCat.{0}} (V : Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    F ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (closedComplementInclusion V)).obj
      ((closedComplementRestriction V).obj F) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
    (closedComplementInclusion V)).unit.app F

/-- At a point of the open subset, the stalk of a pushforward from the closed complement
vanishes. -/
theorem closedComplement_pushforward_stalk_inside {X : TopCat.{0}} (V : Opens X)
    (G : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of {x : X // x ∉ V})) (x : X) (hx : x ∈ V) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (closedComplementInclusion V)).obj G).obj) := by
  apply pushforward_stalk_isZero _ G x V hx
  ext y
  simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  exact y.property

/-- At a point of the closed complement, the restriction unit is an isomorphism on stalks. -/
theorem closedComplementUnit_stalk_outside {X : TopCat.{0}} (V : Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) (x : X) (hx : x ∉ V) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (closedComplementUnit V F).hom) :=
  pullbackUnit_stalk_isIso (closedComplementInclusion V)
    (closedComplementInclusion_isClosedEmbedding V).isInducing F (⟨x, hx⟩ : {x : X // x ∉ V})

/-- The extension counit followed by the closed restriction unit is zero. -/
theorem closedComplement_comp_zero {X : TopCat.{0}} (V : Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    openExtensionCounit V F ≫ closedComplementUnit V F = 0 := by
  apply sheafHom_eq_zero_of_stalk
  intro x
  let K := Sheaf.forget AddCommGrpCat.{0} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x
  change K.map (openExtensionCounit V F ≫ closedComplementUnit V F) = 0
  rw [K.map_comp]
  by_cases hx : x ∈ V
  · exact (closedComplement_pushforward_stalk_inside V _ x hx).eq_of_tgt _ _
  · exact (openExtension_stalk_outside V _ x hx).eq_of_src _ _

/-- The open/closed short complex `k_! k⁻¹ F → F → i_* i⁻¹ F`. -/
def closedComplementSequence {X : TopCat.{0}} (V : Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X) :=
  ShortComplex.mk (openExtensionCounit V F) (closedComplementUnit V F)
    (closedComplement_comp_zero V F)

/-- A short complex of sheaves is short exact when at every point either the first arrow is an
isomorphism on stalks and the third stalk vanishes, or the first stalk vanishes and the second
arrow is an isomorphism on stalks. -/
theorem shortExact_of_stalks {X : TopCat.{0}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X))
    (h : ∀ x : X,
      (IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.f.hom) ∧
        IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj S.X₃.obj)) ∨
      (IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj S.X₁.obj) ∧
        IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.g.hom))) :
    S.ShortExact := by
  have hmono : ∀ x : X, Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.f.hom) := by
    intro x
    rcases h x with ⟨hf, _⟩ | ⟨hz, _⟩
    · exact @IsIso.mono_of_iso _ _ _ _ _ hf
    · rw [AddCommGrpCat.mono_iff_injective]
      intro a b _
      exact (AddCommGrpCat.isZero_iff_subsingleton.mp hz).elim a b
  have hepi : ∀ x : X, Function.Surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.g.hom) := by
    intro x
    rcases h x with ⟨_, hz⟩ | ⟨_, hg⟩
    · intro b
      exact ⟨0, (AddCommGrpCat.isZero_iff_subsingleton.mp hz).elim _ _⟩
    · exact ((ConcreteCategory.isIso_iff_bijective _).mp hg).2
  have hexact : S.Exact := by
    apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mpr
    intro x
    apply ShortComplex.ab_exact_iff _ |>.mpr
    intro b hb
    rcases h x with ⟨hf, _⟩ | ⟨_, hg⟩
    · exact ((ConcreteCategory.isIso_iff_bijective _).mp hf).2 b
    · have hinj := ((ConcreteCategory.isIso_iff_bijective _).mp hg).1
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact (hinj (hb.trans (map_zero _).symm)).symm
  have hm : Mono S.f := @TopCat.Presheaf.mono_of_stalk_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmono
  have he : Epi S.g := by
    let T := ShortComplex.mk S.g (0 : S.X₃ ⟶ 0) (by simp)
    have hT : T.Exact := by
      apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact T).mpr
      intro x
      apply ShortComplex.ab_exact_iff _ |>.mpr
      intro b _
      exact hepi x b
    exact (ShortComplex.exact_iff_epi T rfl).mp hT
  exact ShortComplex.ShortExact.mk' hexact hm he

/-- The open/closed sequence `0 → k_! k⁻¹ F → F → i_* i⁻¹ F → 0` is short exact
(Stacks Project, Tag 02US): its stalk sequence is `0 → Fₓ → Fₓ → 0 → 0` on the open subset and
`0 → 0 → Fₓ → Fₓ → 0` on the closed complement. -/
theorem closedComplementSequence_shortExact {X : TopCat.{0}} (V : Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) : (closedComplementSequence V F).ShortExact :=
  shortExact_of_stalks _ fun x => by
    by_cases hx : x ∈ V
    · exact Or.inl ⟨openExtensionCounit_stalk_inside V F x hx,
        closedComplement_pushforward_stalk_inside V _ x hx⟩
    · exact Or.inr ⟨openExtension_stalk_outside V _ x hx, closedComplementUnit_stalk_outside V F x hx⟩

/-- The open/closed sequence is functorial in the sheaf. -/
def closedComplementSequenceMap {X : TopCat.{0}} (V : Opens X)
    {F F' : TopCat.Sheaf AddCommGrpCat.{0} X} (f : F ⟶ F') :
    closedComplementSequence V F ⟶ closedComplementSequence V F' where
  τ₁ := (extension V).map ((restriction V).map f)
  τ₂ := f
  τ₃ := (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (closedComplementInclusion V)).map
    ((closedComplementRestriction V).map f)
  comm₁₂ := (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (TopCat.Sheaf.OpenRestriction.openImage V) AddCommGrpCat.{0}
    (Opens.grothendieckTopology V) (Opens.grothendieckTopology X)).counit.naturality f
  comm₂₃ := (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
    (closedComplementInclusion V)).unit.naturality f

/-- The middle component of the functoriality is the given morphism. -/
theorem closedComplementSequenceMap_tau₂ {X : TopCat.{0}} (V : Opens X)
    {F F' : TopCat.Sheaf AddCommGrpCat.{0} X} (f : F ⟶ F') :
    (closedComplementSequenceMap V f).τ₂ = f :=
  rfl

/-! ## Extension through a closed cell -/

/-- At every point outside `W`, the stalk of a sheaf on `X` vanishes; then the extension counit
from `W` is an isomorphism. -/
theorem openExtensionCounit_isIso_of_stalk {X : TopCat.{0}} (W : Opens X)
    (G : TopCat.Sheaf AddCommGrpCat.{0} X)
    (h : ∀ x : X, x ∉ W → IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj G.obj)) :
    IsIso (openExtensionCounit W G) := by
  have hst : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (openExtensionCounit W G).hom) := by
    intro x
    by_cases hx : x ∈ W
    · exact openExtensionCounit_stalk_inside W G x hx
    · exact isIso_of_source_target_iso_zero _ (openExtension_stalk_outside W _ x hx).isoZero
        (h x hx).isoZero
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst

/-- The preimage under a closed embedding `k` of the image of an open of `W` is the image of the
corresponding open of `V`, when `k` carries `V` homeomorphically onto `W`. -/
theorem closedCell_preimage_openImage {K X : TopCat.{0}} (k : K ⟶ X)
    (hk : Topology.IsClosedEmbedding k) (V : Opens K) (W : Opens X)
    (e : TopCat.of V ≅ TopCat.of W)
    (he : (TopCat.Sheaf.OpenRestriction.inclusion V) ≫ k =
      e.hom ≫ TopCat.Sheaf.OpenRestriction.inclusion W) (O : Opens (TopCat.of W)) :
    (Opens.map k).obj ((openImage W).obj O) = (openImage V).obj ((Opens.map e.hom).obj O) := by
  have hpt : ∀ v : V, k (v : K) = ((e.hom v : W) : X) := fun v =>
    ConcreteCategory.congr_hom he v
  ext y
  constructor
  · rintro ⟨o, ho, hoy⟩
    let v : V := e.inv o
    have hv : (v : K) = y := by
      apply hk.injective
      rw [hpt v]
      change ((e.hom (e.inv o) : W) : X) = k y
      rw [e.inv_hom_id_apply o]
      exact hoy
    refine ⟨v, ?_, hv⟩
    change e.hom (e.inv o) ∈ O
    rw [e.inv_hom_id_apply o]
    exact ho
  · rintro ⟨v, hv, rfl⟩
    exact ⟨e.hom v, hv, (hpt v).symm⟩

/-- Restricting a closed-cell pushforward to the image open is the transported restriction. -/
def closedCellRestrictionIso {K X : TopCat.{0}} (k : K ⟶ X)
    (hk : Topology.IsClosedEmbedding k) (V : Opens K) (W : Opens X)
    (e : TopCat.of V ≅ TopCat.of W)
    (he : (TopCat.Sheaf.OpenRestriction.inclusion V) ≫ k =
      e.hom ≫ TopCat.Sheaf.OpenRestriction.inclusion W)
    (E : TopCat.Sheaf AddCommGrpCat.{0} K) :
    (restriction W).obj ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj E) ≅
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.hom).obj ((restriction V).obj E) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents
      (fun O => E.obj.mapIso (eqToIso (congrArg op
        (closedCell_preimage_openImage k hk V W e he (unop O)))))
      (fun _ => by
        simp only [Functor.mapIso_hom, eqToIso.hom]
        erw [← E.obj.map_comp, ← E.obj.map_comp]
        rfl))

/-- The stalks of a closed-cell pushforward of an extension by zero vanish off the image open. -/
theorem closedCell_stalk_outside {K X : TopCat.{0}} (k : K ⟶ X)
    (hk : Topology.IsClosedEmbedding k) (V : Opens K) (W : Opens X)
    (e : TopCat.of V ≅ TopCat.of W)
    (he : (TopCat.Sheaf.OpenRestriction.inclusion V) ≫ k =
      e.hom ≫ TopCat.Sheaf.OpenRestriction.inclusion W)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of V)) (x : X) (hx : x ∉ W) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj
        ((TopCat.Sheaf.OpenRestriction.extension V).obj L)).obj) := by
  have hpt : ∀ v : V, k (v : K) = ((e.hom v : W) : X) := fun v =>
    ConcreteCategory.congr_hom he v
  by_cases hr : x ∈ Set.range k
  · obtain ⟨y, rfl⟩ := hr
    have hy : y ∉ V := fun hy => hx (by rw [hpt ⟨y, hy⟩]; exact (e.hom ⟨y, hy⟩).property)
    have hP := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      (C := AddCommGrpCat.{0}) hk.isInducing
      ((TopCat.Sheaf.OpenRestriction.extension V).obj L).obj y
    exact (openExtension_stalk_outside V L y hy).of_iso
      (@asIso _ _ _ _ (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} k
        ((TopCat.Sheaf.OpenRestriction.extension V).obj L).obj y) hP)
  · let O : Opens X := ⟨(Set.range k)ᶜ, hk.isClosed_range.isOpen_compl⟩
    apply pushforward_stalk_isZero k _ x O hr
    ext y
    simp [O]

/-- Extension by zero through a closed cell: if a closed embedding `k : K → X` carries the open
`V ⊆ K` homeomorphically onto the open `W ⊆ X`, then the pushforward along `k` of the extension
by zero from `V` is the extension by zero from `W` of the transported sheaf. -/
def closedCellInteriorIso {K X : TopCat.{0}} (k : K ⟶ X)
    (hk : Topology.IsClosedEmbedding k) (V : Opens K) (W : Opens X)
    (e : TopCat.of V ≅ TopCat.of W)
    (he : (TopCat.Sheaf.OpenRestriction.inclusion V) ≫ k =
      e.hom ≫ TopCat.Sheaf.OpenRestriction.inclusion W)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of V)) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj
      ((TopCat.Sheaf.OpenRestriction.extension V).obj L) ≅
    (TopCat.Sheaf.OpenRestriction.extension W).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.hom).obj L) :=
  have := openExtensionCounit_isIso_of_stalk W _
    (closedCell_stalk_outside k hk V W e he L)
  have := extensionUnit_isIso V L
  (asIso (openExtensionCounit W _)).symm ≪≫
    (extension W).mapIso (closedCellRestrictionIso k hk V W e he _ ≪≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.hom).mapIso (asIso (extensionUnit V L)).symm)

end TopCat.Sheaf.OrientedSurface
