/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.SurfaceTop
public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Lib.Topology.Sheaves.FiniteClosedPushforward.Cohomology
public import Lib.Topology.Sheaves.Cohomology.ShortExactAcyclicQuotient
public import Lib.Topology.Sheaves.Cohomology.MayerVietorisVanishing
public import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
public import Lib.AlgebraicTopology.SingularCochains.Vanishing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Lib.Topology.Sheaves.Cohomology.CutCellModels
public import Lib.Topology.Sheaves.FiniteClosedPushforward.Composition
public import Lib.Topology.Sheaves.ConstantPushforward.GlobalSections

/-!
# Oriented circle and disc coefficients

The perimeter `C` of the barycentric triangle is covered by its three edges, the closed arcs
from vertex `e` to vertex `e + 1`.  Removing the three vertices gives the short exact sequence

`0 → ⨁ₑ (aₑ)_* (I° → I)_! M → M_C → M_{vertices} → 0`

whose first arrow is the sum of the extension counits of the three open arcs.  The interval
coordinates of the three arcs identify `H¹` of the first term with `M³`; the connecting map from
the vertex values `v` is `e ↦ v (e + 1) - v e`, so `H¹(C, M) = M³ / {cyclic differences} ≅ M`
by the sum of the coordinates, and `H^n(C, M) = 0` for `n > 1`.

For an oriented arc, the extension counit sends the interval coordinate to the circle coordinate
with sign `+1` in the direction of the cyclic order and `-1` against it.  The sign of the
reversed arc comes from the reflection `t ↦ 1 - t` of the interval, which exchanges its endpoints
and so negates the endpoint difference.

For the closed triangle `D` with boundary `C`, the boundary sequence
`0 → (D° → D)_! M → M_D → b_* M_C → 0` and contractibility of `D` make the connecting map an
isomorphism `H¹(C, M) ≅ H²(D, (D° → D)_! M)`; with the circle coordinate this defines the disc
coefficient class, and the interior extension has no cohomology in other degrees.  Everything is
natural in the arbitrary abelian coefficient group `M`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace TopCat.Sheaf.OrientedSurface

open TopCat.Sheaf.OpenRestriction

/-! ## Oriented arcs -/

/-- The edge from vertex `e` to vertex `e + 1`, traversed positively or in reverse. -/
def orientedCutArc (e : Fin 3) (positive : Bool) : C(CutInterval, CutCircle) :=
  if positive then cutArc e else
    ⟨fun t => cutArc e ⟨1 - (t : ℝ), by
      constructor <;> linarith [t.2.1, t.2.2]⟩, by
      refine (cutArc e).continuous.comp ?_
      exact (continuous_const.sub continuous_subtype_val).subtype_mk _⟩

/-- The extension by zero of the constant interior sheaf of an oriented arc, pushed to the
perimeter. -/
def arcInteriorSheaf (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0}) :
    TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of CutCircle) :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (orientedCutArc e positive))).obj
    (cellInteriorExtension cutIntervalInterior M)

/-! ## Geometry of the edges -/

/-- The open edge from vertex `e` to vertex `e + 1`: both of its barycentric coordinates are
positive. -/
def cutArcInterior (e : Fin 3) : Opens (TopCat.of CutCircle) :=
  ⟨{z | 0 < z.val.val e ∧ 0 < z.val.val (e + 1)},
    (isOpen_lt continuous_const ((continuous_apply e).comp
      (continuous_subtype_val.comp continuous_subtype_val))).inter
    (isOpen_lt continuous_const ((continuous_apply (e + 1)).comp
      (continuous_subtype_val.comp continuous_subtype_val)))⟩

/-- The perimeter with its three vertices removed. -/
def cutCircleOpenEdges : Opens (TopCat.of CutCircle) :=
  ⟨(Set.range cutVertex)ᶜ, (Set.finite_range cutVertex).isClosed.isOpen_compl⟩

theorem fin3_succ_ne (e : Fin 3) : e + 1 ≠ e := by fin_cases e <;> decide

theorem fin3_succ_succ_ne (e : Fin 3) : e + 2 ≠ e := by fin_cases e <;> decide

theorem fin3_succ_succ_ne_succ (e : Fin 3) : e + 2 ≠ e + 1 := by fin_cases e <;> decide

/-- The coordinates of the point of edge `e` with parameter `t`. -/
theorem cutArc_apply_self (e : Fin 3) (t : CutInterval) :
    (cutArc e t).val.val e = 1 - (t : ℝ) := by
  simp [cutArc]

theorem cutArc_apply_succ (e : Fin 3) (t : CutInterval) :
    (cutArc e t).val.val (e + 1) = (t : ℝ) := by
  simp [cutArc, fin3_succ_ne e]

theorem cutArc_apply_succ_succ (e : Fin 3) (t : CutInterval) :
    (cutArc e t).val.val (e + 2) = 0 := by
  simp [cutArc, fin3_succ_succ_ne e, fin3_succ_succ_ne_succ e]

/-- The reversed edge is the edge precomposed with the reflection of the interval. -/
theorem orientedCutArc_false_apply (e : Fin 3) (t : CutInterval) :
    orientedCutArc e false t = cutArc e (unitInterval.symm t) :=
  rfl

theorem orientedCutArc_true (e : Fin 3) : orientedCutArc e true = cutArc e :=
  rfl

/-- The reflection `t ↦ 1 - t` of the interval, as a map of spaces. -/
def cutIntervalReflection : TopCat.of CutInterval ⟶ TopCat.of CutInterval :=
  TopCat.ofHom ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- The reversed edge factors through the reflection of the interval. -/
theorem orientedCutArc_false_eq (e : Fin 3) :
    TopCat.ofHom (orientedCutArc e false) = cutIntervalReflection ≫ TopCat.ofHom (cutArc e) :=
  rfl

/-- The reflection of the interval is a closed embedding. -/
theorem cutIntervalReflection_isClosedEmbedding :
    Topology.IsClosedEmbedding cutIntervalReflection :=
  unitInterval.symmHomeomorph.isClosedEmbedding

/-- Each oriented edge is a closed embedding. -/
theorem orientedCutArc_isClosedEmbedding (e : Fin 3) (positive : Bool) :
    Topology.IsClosedEmbedding (orientedCutArc e positive) := by
  cases positive
  · exact (cutArc_closedEmbedding e).comp unitInterval.symmHomeomorph.isClosedEmbedding
  · exact cutArc_closedEmbedding e

/-- A point of an oriented edge is in the open edge exactly when its parameter is interior. -/
theorem orientedCutArc_mem_iff (e : Fin 3) (positive : Bool) (t : CutInterval) :
    orientedCutArc e positive t ∈ cutArcInterior e ↔ t ∈ cutIntervalInterior := by
  cases positive
  · change 0 < (cutArc e (unitInterval.symm t)).val.val e ∧
      0 < (cutArc e (unitInterval.symm t)).val.val (e + 1) ↔ 0 < (t : ℝ) ∧ (t : ℝ) < 1
    rw [cutArc_apply_self, cutArc_apply_succ, unitInterval.coe_symm_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · change 0 < (cutArc e t).val.val e ∧ 0 < (cutArc e t).val.val (e + 1) ↔
      0 < (t : ℝ) ∧ (t : ℝ) < 1
    rw [cutArc_apply_self, cutArc_apply_succ]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A point of an open edge has vanishing third coordinate. -/
theorem cutArcInterior_coord (e : Fin 3) (z : CutCircle) (hz : z ∈ cutArcInterior e) :
    z.val.val (e + 2) = 0 := by
  obtain ⟨j, hj⟩ := z.property
  have hje : j ≠ e := fun h => by subst h; exact (lt_irrefl _ (hj ▸ hz.1))
  have hje1 : j ≠ e + 1 := fun h => by subst h; exact (lt_irrefl _ (hj ▸ hz.2))
  have : j = e + 2 := by
    fin_cases e <;> fin_cases j <;> simp_all
  exact this ▸ hj

/-- Every point of an open edge lies on each oriented parametrization, at an interior
parameter. -/
theorem exists_orientedCutArc_eq (e : Fin 3) (positive : Bool) (z : CutCircle)
    (hz : z ∈ cutArcInterior e) :
    ∃ t : CutInterval, t ∈ cutIntervalInterior ∧ orientedCutArc e positive t = z := by
  have h2 := cutArcInterior_coord e z hz
  have hsum := z.val.property.2
  have hsum' : z.val.val e + z.val.val (e + 1) = 1 := by
    have : ∑ i, z.val.val i = z.val.val e + z.val.val (e + 1) + z.val.val (e + 2) := by
      fin_cases e <;> simp [Fin.sum_univ_three] <;> ring
    linarith
  have hnn := z.val.property.1
  let s : CutInterval := ⟨z.val.val (e + 1), hnn _, by linarith [hnn e]⟩
  have hpt : cutArc e s = z := by
    apply Subtype.ext; apply Subtype.ext; funext i
    by_cases hi : i = e
    · subst hi; rw [cutArc_apply_self]; change 1 - z.val.val (i + 1) = _; linarith
    · by_cases hi1 : i = e + 1
      · subst hi1; rw [cutArc_apply_succ]
      · have : i = e + 2 := by fin_cases e <;> fin_cases i <;> simp_all
        subst this; rw [cutArc_apply_succ_succ, h2]
  have hs : s ∈ cutIntervalInterior :=
    (orientedCutArc_mem_iff e true s).mp (by rw [orientedCutArc_true, hpt]; exact hz)
  cases positive
  · refine ⟨unitInterval.symm s, ⟨?_, ?_⟩, ?_⟩
    · rw [unitInterval.coe_symm_eq]; linarith [hs.2]
    · rw [unitInterval.coe_symm_eq]; linarith [hs.1]
    · rw [orientedCutArc_false_apply, unitInterval.symm_symm, hpt]
  · exact ⟨s, hs, hpt⟩

/-- The vertices are not on any open edge. -/
theorem cutVertex_not_mem (i e : Fin 3) : cutVertex i ∉ cutArcInterior e := by
  rintro ⟨h1, h2⟩
  change 0 < (Pi.single i (1 : ℝ) : Fin 3 → ℝ) e at h1
  change 0 < (Pi.single i (1 : ℝ) : Fin 3 → ℝ) (e + 1) at h2
  by_cases he : e = i
  · subst he; simp [fin3_succ_ne e] at h2
  · simp [he] at h1

/-- Every point of the perimeter is a vertex or lies on an open edge. -/
theorem cutCircle_vertex_or_edge (z : CutCircle) :
    (∃ i, z = cutVertex i) ∨ ∃ e, z ∈ cutArcInterior e := by
  obtain ⟨j, hj⟩ := z.property
  have hsum := z.val.property.2
  have hnn := z.val.property.1
  by_cases ha : 0 < z.val.val (j + 1)
  · by_cases hb : 0 < z.val.val (j + 2)
    · right
      refine ⟨j + 1, ha, ?_⟩
      have : j + 1 + 1 = j + 2 := by fin_cases j <;> rfl
      rw [this]; exact hb
    · left
      have hb0 : z.val.val (j + 2) = 0 := le_antisymm (not_lt.mp hb) (hnn _)
      refine ⟨j + 1, Subtype.ext (Subtype.ext (funext fun i => ?_))⟩
      have h1 : z.val.val (j + 1) = 1 := by
        have : ∑ i, z.val.val i = z.val.val j + z.val.val (j + 1) + z.val.val (j + 2) := by
          fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
        linarith
      change z.val.val i = (Pi.single (j + 1) (1 : ℝ) : Fin 3 → ℝ) i
      fin_cases j <;> fin_cases i <;> simp_all
  · have ha0 : z.val.val (j + 1) = 0 := le_antisymm (not_lt.mp ha) (hnn _)
    left
    refine ⟨j + 2, Subtype.ext (Subtype.ext (funext fun i => ?_))⟩
    have h1 : z.val.val (j + 2) = 1 := by
      have : ∑ i, z.val.val i = z.val.val j + z.val.val (j + 1) + z.val.val (j + 2) := by
        fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
      linarith
    change z.val.val i = (Pi.single (j + 2) (1 : ℝ) : Fin 3 → ℝ) i
    fin_cases j <;> fin_cases i <;> simp_all

/-- The open edges are disjoint. -/
theorem cutArcInterior_disjoint {e e' : Fin 3} (z : CutCircle) (hz : z ∈ cutArcInterior e)
    (hz' : z ∈ cutArcInterior e') : e = e' := by
  by_contra hne
  have h2 := cutArcInterior_coord e z hz
  have h2' := cutArcInterior_coord e' z hz'
  have hz1 := hz.1; have hz2 := hz.2; have hz1' := hz'.1; have hz2' := hz'.2
  fin_cases e <;> fin_cases e' <;> simp_all

/-- The open edges are exactly the points of the perimeter which are not vertices. -/
theorem mem_cutCircleOpenEdges_iff (z : CutCircle) :
    z ∈ cutCircleOpenEdges ↔ ∃ e, z ∈ cutArcInterior e := by
  constructor
  · intro hz
    rcases cutCircle_vertex_or_edge z with ⟨i, rfl⟩ | h
    · exact absurd ⟨i, rfl⟩ hz
    · exact h
  · rintro ⟨e, he⟩ ⟨i, rfl⟩
    exact cutVertex_not_mem i e he

/-- The endpoints of an oriented edge. -/
theorem orientedCutArc_zero (e : Fin 3) (positive : Bool) :
    orientedCutArc e positive 0 = cutVertex (if positive then e else e + 1) := by
  cases positive
  · rw [orientedCutArc_false_apply, unitInterval.symm_zero, cutArc_one]; rfl
  · exact cutArc_zero e

theorem orientedCutArc_one (e : Fin 3) (positive : Bool) :
    orientedCutArc e positive 1 = cutVertex (if positive then e + 1 else e) := by
  cases positive
  · rw [orientedCutArc_false_apply, unitInterval.symm_one, cutArc_zero]; rfl
  · exact cutArc_one e

/-! ## Sheaves supported on an open set -/

/-- Two morphisms out of a sheaf whose stalks vanish off an open set `W` agree when their
restrictions to `W` agree. -/
theorem eq_of_restriction_eq_of_stalk {X : TopCat.{0}} (W : Opens X)
    {B G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (hB : ∀ x : X, x ∉ W → IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj B.obj))
    {φ ψ : B ⟶ G} (h : (restriction W).map φ = (restriction W).map ψ) : φ = ψ := by
  have := openExtensionCounit_isIso_of_stalk W B hB
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (TopCat.Sheaf.OpenRestriction.openImage W) AddCommGrpCat.{0}
    (Opens.grothendieckTopology W) (Opens.grothendieckTopology X)
  have nφ : (extension W).map ((restriction W).map φ) ≫ openExtensionCounit W G =
      openExtensionCounit W B ≫ φ := adj.counit.naturality φ
  have nψ : (extension W).map ((restriction W).map ψ) ≫ openExtensionCounit W G =
      openExtensionCounit W B ≫ ψ := adj.counit.naturality ψ
  apply (cancel_epi (openExtensionCounit W B)).mp
  rw [← nφ, ← nψ, h]

/-- The morphism out of a sheaf supported on an open set `W` determined by a morphism of the
restrictions to `W`: the adjunct of extension by zero, transported along the counit
isomorphism. -/
def extensionLift {X : TopCat.{0}} (W : Opens X) {B G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (hB : ∀ x : X, x ∉ W → IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj B.obj))
    (ψ : (restriction W).obj B ⟶ (restriction W).obj G) : B ⟶ G :=
  @inv _ _ _ _ (openExtensionCounit W B) (openExtensionCounit_isIso_of_stalk W B hB) ≫
    (extension W).map ψ ≫ openExtensionCounit W G

/-- Composing the lift with a morphism of sheaves lifts the composite with its restriction. -/
theorem extensionLift_comp {X : TopCat.{0}} (W : Opens X)
    {B G G' : TopCat.Sheaf AddCommGrpCat.{0} X}
    (hB : ∀ x : X, x ∉ W → IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj B.obj))
    (ψ : (restriction W).obj B ⟶ (restriction W).obj G) (χ : G ⟶ G') :
    extensionLift W hB ψ ≫ χ = extensionLift W hB (ψ ≫ (restriction W).map χ) := by
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (TopCat.Sheaf.OpenRestriction.openImage W) AddCommGrpCat.{0}
    (Opens.grothendieckTopology W) (Opens.grothendieckTopology X)
  have n : (extension W).map ((restriction W).map χ) ≫ openExtensionCounit W G' =
      openExtensionCounit W G ≫ χ := adj.counit.naturality χ
  unfold extensionLift
  rw [Category.assoc, Category.assoc, ← n, Functor.map_comp, Category.assoc]

/-- The lift of a restricted morphism is the morphism itself. -/
theorem extensionLift_restriction {X : TopCat.{0}} (W : Opens X)
    {B G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (hB : ∀ x : X, x ∉ W → IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj B.obj))
    (φ : B ⟶ G) : extensionLift W hB ((restriction W).map φ) = φ := by
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (TopCat.Sheaf.OpenRestriction.openImage W) AddCommGrpCat.{0}
    (Opens.grothendieckTopology W) (Opens.grothendieckTopology X)
  have n : (extension W).map ((restriction W).map φ) ≫ openExtensionCounit W G =
      openExtensionCounit W B ≫ φ := adj.counit.naturality φ
  unfold extensionLift
  rw [n, IsIso.inv_hom_id_assoc]

/-- A morphism of sheaves which is an isomorphism on the stalks at the points of an open set
restricts to an isomorphism on that open set. -/
theorem restriction_map_isIso_of_stalk {X : TopCat.{0}} (W : Opens X)
    {F G : TopCat.Sheaf AddCommGrpCat.{0} X} (χ : F ⟶ G)
    (h : ∀ x : X, x ∈ W → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map χ.hom)) :
    IsIso ((restriction W).map χ) := by
  have hst : ∀ x : W, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      ((restriction W).map χ).hom) := by
    intro x
    have hnat := stalkFunctor_map_restriction W χ x
    have hx := h x.val x.property
    have e := (Iso.comp_inv_eq _).mp hnat
    rw [e]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (@IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv _) hx) (Iso.isIso_hom _)
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst

/-- The restriction to an open set of a sheaf whose stalks vanish on that set is zero. -/
theorem restriction_isZero_of_stalk {X : TopCat.{0}} (W : Opens X)
    (G : TopCat.Sheaf AddCommGrpCat.{0} X)
    (h : ∀ x : X, x ∈ W → IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj G.obj)) :
    IsZero ((restriction W).obj G) := by
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  exact (h x.val x.property).of_iso (stalkIso W G x).symm

/-! ## Closed-embedding pushforwards and constant sheaves -/

/-- A closed embedding has finite fibres. -/
theorem closedEmbedding_finite_fibres {Y X : TopCat.{0}} (a : Y ⟶ X)
    (ha : Topology.IsClosedEmbedding a) (x : X) : (a ⁻¹' {x}).Finite :=
  Set.Subsingleton.finite fun _ h₁ _ h₂ => ha.injective (h₁.trans h₂.symm)

/-- The stalk of a closed-embedding pushforward at an image point is the stalk at the point. -/
theorem pushforward_stalk_isZero_of_image {Y X : TopCat.{0}} (a : Y ⟶ X)
    (ha : Topology.IsClosedEmbedding a) (G : TopCat.Sheaf AddCommGrpCat.{0} Y) (y : Y)
    (hy : IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).obj G.obj)) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (a y)).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj G).obj) := by
  have hP := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := AddCommGrpCat.{0}) ha.isInducing G.obj y
  exact hy.of_iso (@asIso _ _ _ _ (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a G.obj y) hP)

/-- The stalk of a closed-embedding pushforward vanishes off the image. -/
theorem pushforward_stalk_isZero_of_not_mem_range {Y X : TopCat.{0}} (a : Y ⟶ X)
    (ha : Topology.IsClosedEmbedding a) (G : TopCat.Sheaf AddCommGrpCat.{0} Y) (x : X)
    (hx : x ∉ Set.range a) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj G).obj) := by
  let O : Opens X := ⟨(Set.range a)ᶜ, ha.isClosed_range.isOpen_compl⟩
  apply pushforward_stalk_isZero a G x O hx
  ext y
  simp [O]

/-- The canonical map from a constant sheaf to the pushforward of a constant sheaf is the
identity on the stalk identifications. -/
theorem pushforwardHom_stalkEquiv {Y X : TopCat.{0}} (a : Y ⟶ X) (M : AddCommGrpCat.{0}) (y : Y)
    (s : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (cellConstant X M).obj (a y)) :
    TopCat.ConstantSheaf.stalkEquiv Y M y
        (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a (cellConstant Y M).obj y
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (a y)).map
            (TopCat.ConstantSheaf.pushforwardHom M a).hom s)) =
      TopCat.ConstantSheaf.stalkEquiv X M (a y) s := by
  have hsurj : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (a y)).map
      (TopCat.ConstantSheaf.unit X M)) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp
      (TopCat.ConstantSheaf.unit_stalk_isIso X M (a y))).2
  obtain ⟨b, rfl⟩ := hsurj s
  obtain ⟨U, hU, m, rfl⟩ := (TopCat.ConstantSheaf.presheaf X M).exists_germ_eq b
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply U (a y) hU
    (TopCat.ConstantSheaf.unit X M) m
  have h2 := TopCat.Presheaf.stalkFunctor_map_germ_apply U (a y) hU
    (TopCat.ConstantSheaf.pushforwardHom M a).hom
    ((TopCat.ConstantSheaf.unit X M).app (op U) m)
  have h3 := TopCat.ConstantSheaf.pushforwardHom_app_unit M a U m
  have h4 := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} a
    (cellConstant Y M).obj U y hU) ((TopCat.ConstantSheaf.unit Y M).app (op ((Opens.map a).obj U)) m)
  refine (congrArg (fun z => TopCat.ConstantSheaf.stalkEquiv Y M y
    (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a (cellConstant Y M).obj y
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (a y)).map
        (TopCat.ConstantSheaf.pushforwardHom M a).hom z))) h1).trans ?_
  refine (congrArg (fun z => TopCat.ConstantSheaf.stalkEquiv Y M y
    (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a (cellConstant Y M).obj y z)) h2).trans ?_
  refine (congrArg (fun z => TopCat.ConstantSheaf.stalkEquiv Y M y
    (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a (cellConstant Y M).obj y
      (TopCat.Presheaf.germ ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj
        (cellConstant Y M)).obj U (a y) hU z))) h3).trans ?_
  refine (congrArg (TopCat.ConstantSheaf.stalkEquiv Y M y) h4).trans ?_
  refine (TopCat.ConstantSheaf.stalkEquiv_germ_unit Y M y _ hU m).trans ?_
  exact ((congrArg (TopCat.ConstantSheaf.stalkEquiv X M (a y)) h1).trans
    (TopCat.ConstantSheaf.stalkEquiv_germ_unit X M (a y) U hU m)).symm

/-- The canonical map from a constant sheaf to the pushforward of a constant sheaf is an
isomorphism on the stalks at the image points of an embedding. -/
theorem pushforwardHom_stalk_isIso {Y X : TopCat.{0}} (a : Y ⟶ X) (ha : Topology.IsInducing a)
    (M : AddCommGrpCat.{0}) (y : Y) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (a y)).map
      (TopCat.ConstantSheaf.pushforwardHom M a).hom) := by
  have hP := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := AddCommGrpCat.{0}) ha (cellConstant Y M).obj y
  rw [ConcreteCategory.isIso_iff_bijective]
  have hbij : Function.Bijective ((TopCat.ConstantSheaf.stalkEquiv Y M y) ∘
      (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a (cellConstant Y M).obj y) ∘
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (a y)).map
        (TopCat.ConstantSheaf.pushforwardHom M a).hom)) := by
    have : (TopCat.ConstantSheaf.stalkEquiv Y M y) ∘
        (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a (cellConstant Y M).obj y) ∘
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (a y)).map
          (TopCat.ConstantSheaf.pushforwardHom M a).hom) =
        TopCat.ConstantSheaf.stalkEquiv X M (a y) := funext (pushforwardHom_stalkEquiv a M y)
    rw [this]
    exact (TopCat.ConstantSheaf.stalkEquiv X M (a y)).bijective
  have hl : Function.Bijective ((TopCat.ConstantSheaf.stalkEquiv Y M y) ∘
      (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a (cellConstant Y M).obj y)) :=
    (TopCat.ConstantSheaf.stalkEquiv Y M y).bijective.comp
      ((ConcreteCategory.isIso_iff_bijective _).mp hP)
  exact (Function.Bijective.of_comp_iff' hl _).mp hbij

/-! ## The extension counit of an oriented arc -/

/-- An oriented edge as a map of spaces. -/
abbrev arcMap (e : Fin 3) (positive : Bool) : TopCat.of CutInterval ⟶ TopCat.of CutCircle :=
  TopCat.ofHom (orientedCutArc e positive)

/-- The arc sheaf vanishes off the open edge. -/
theorem arcInteriorSheaf_stalk_outside (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0})
    (c : CutCircle) (hc : c ∉ cutArcInterior e) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} c).obj
      (arcInteriorSheaf e positive M).obj) := by
  by_cases hr : c ∈ Set.range (orientedCutArc e positive)
  · obtain ⟨t, rfl⟩ := hr
    have ht : t ∉ cutIntervalInterior := fun h => hc ((orientedCutArc_mem_iff e positive t).mpr h)
    exact pushforward_stalk_isZero_of_image (arcMap e positive)
      (orientedCutArc_isClosedEmbedding e positive) _ t
      (openExtension_stalk_outside cutIntervalInterior _ t ht)
  · exact pushforward_stalk_isZero_of_not_mem_range (arcMap e positive)
      (orientedCutArc_isClosedEmbedding e positive) _ c hr

/-- The restriction of the constant perimeter sheaf to an oriented edge. -/
abbrev arcRestriction (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0}) :
    cellConstant (TopCat.of CutCircle) M ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).obj
        (cellConstant (TopCat.of CutInterval) M) :=
  TopCat.ConstantSheaf.pushforwardHom M (arcMap e positive)

/-- On the open edge, restriction of constant sheaves is an isomorphism. -/
theorem arcRestriction_restriction_isIso (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0}) :
    IsIso ((restriction (cutArcInterior e)).map (arcRestriction e positive M)) := by
  apply restriction_map_isIso_of_stalk
  intro c hc
  obtain ⟨t, _, rfl⟩ := exists_orientedCutArc_eq e positive c hc
  exact pushforwardHom_stalk_isIso (arcMap e positive)
    (orientedCutArc_isClosedEmbedding e positive).isInducing M t

/-- The pushforward along an oriented edge of the interval extension counit. -/
def arcInclusion (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0}) :
    arcInteriorSheaf e positive M ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).obj
        (cellConstant (TopCat.of CutInterval) M) :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).map (intervalSequence M).f

/-- The pushforward of the interval counit is an isomorphism on the stalks of the open edge. -/
theorem arcInclusion_stalk_isIso (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0})
    (c : CutCircle) (hc : c ∈ cutArcInterior e) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} c).map
      (arcInclusion e positive M).hom) := by
  obtain ⟨t, ht, rfl⟩ := exists_orientedCutArc_eq e positive c hc
  have hnat := stalkPushforward_natural (arcMap e positive) (intervalSequence M).f.hom t
  have hP₁ := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := AddCommGrpCat.{0}) (f := arcMap e positive)
    (orientedCutArc_isClosedEmbedding e positive).isInducing
    (intervalSequence M).X₁.obj t
  have hP₂ := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := AddCommGrpCat.{0}) (f := arcMap e positive)
    (orientedCutArc_isClosedEmbedding e positive).isInducing
    (intervalSequence M).X₂.obj t
  have hf := openExtensionCounit_stalk_inside cutIntervalInterior
    (cellConstant (TopCat.of CutInterval) M) t ht
  have hcomp : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (arcMap e positive t)).map
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).map
        (intervalSequence M).f.hom) ≫
      TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (arcMap e positive)
        (intervalSequence M).X₂.obj t) := by
    rw [hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hP₁ hf
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hP₂ hcomp

/-- The extension counit of an oriented arc into the constant perimeter sheaf: on the open
edge it is the interval counit followed by the inverse of the restriction of constant sheaves,
and the arc sheaf vanishes elsewhere. -/
def arcToCircle (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0}) :
    arcInteriorSheaf e positive M ⟶ cellConstant (TopCat.of CutCircle) M :=
  extensionLift (cutArcInterior e) (arcInteriorSheaf_stalk_outside e positive M)
    ((restriction (cutArcInterior e)).map (arcInclusion e positive M) ≫
      @inv _ _ _ _ ((restriction (cutArcInterior e)).map (arcRestriction e positive M))
        (arcRestriction_restriction_isIso e positive M))

/-- Restricted back to its edge, the extension counit of an arc is the pushed-forward interval
counit. -/
theorem arcToCircle_comp_arcRestriction (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0}) :
    arcToCircle e positive M ≫ arcRestriction e positive M = arcInclusion e positive M := by
  have := arcRestriction_restriction_isIso e positive M
  unfold arcToCircle
  rw [extensionLift_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    extensionLift_restriction]

/-- Morphisms out of an arc sheaf are determined by their restriction to the arc. -/
theorem arcInteriorSheaf_hom_ext (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0})
    {G : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of CutCircle)}
    {φ ψ : arcInteriorSheaf e positive M ⟶ G}
    (h : (restriction (cutArcInterior e)).map φ = (restriction (cutArcInterior e)).map ψ) :
    φ = ψ :=
  eq_of_restriction_eq_of_stalk (cutArcInterior e) (arcInteriorSheaf_stalk_outside e positive M) h

/-- Morphisms from an arc sheaf to the constant perimeter sheaf are determined by their
restriction to the arc. -/
theorem arcInteriorSheaf_hom_ext' (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0})
    {φ ψ : arcInteriorSheaf e positive M ⟶ cellConstant (TopCat.of CutCircle) M}
    (h : φ ≫ arcRestriction e positive M = ψ ≫ arcRestriction e positive M) : φ = ψ := by
  have := arcRestriction_restriction_isIso e positive M
  apply arcInteriorSheaf_hom_ext
  rw [← cancel_mono ((restriction (cutArcInterior e)).map (arcRestriction e positive M)),
    ← Functor.map_comp, ← Functor.map_comp, h]

/-- On the stalks of the open edge, the extension counit of an arc is an isomorphism. -/
theorem arcToCircle_stalk_isIso (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0})
    (c : CutCircle) (hc : c ∈ cutArcInterior e) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} c).map
      (arcToCircle e positive M).hom) := by
  obtain ⟨t, _, rfl⟩ := exists_orientedCutArc_eq e positive c hc
  have hρ := pushforwardHom_stalk_isIso (arcMap e positive)
    (orientedCutArc_isClosedEmbedding e positive).isInducing M t
  have hi := arcInclusion_stalk_isIso e positive M _ ((orientedCutArc_mem_iff e positive t).mpr
    (by assumption))
  have h := congrArg (fun φ => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
    (arcMap e positive t)).map φ.hom) (arcToCircle_comp_arcRestriction e positive M)
  have hcomp : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (arcMap e positive t)).map
      (arcToCircle e positive M).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
        (arcMap e positive t)).map (arcRestriction e positive M).hom) := by
    rw [← Functor.map_comp]
    exact (congrArg IsIso h).mpr hi
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hρ hcomp

/-- The interval coordinate of an oriented arc. -/
def arcInteriorCohomology (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0}) :
    CategoryTheory.Sheaf.H.{0} (arcInteriorSheaf e positive M) 1 ≃+ M :=
  (TopCat.FiniteClosedPushforward.cohomologyEquiv (arcMap e positive)
    (orientedCutArc_isClosedEmbedding e positive).isClosedMap
    (closedEmbedding_finite_fibres _ (orientedCutArc_isClosedEmbedding e positive))
    (cellInteriorExtension cutIntervalInterior M) 1).trans (intervalInteriorCohomology M)

/-! ## Generic sheaf and cohomology lemmas -/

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

section ExtMaps

open CategoryTheory.Abelian

variable {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]

theorem ext_map_add {P F G : C} (f g : F ⟶ G) {n : ℕ} (x : Ext.{0} P F n) :
    x.comp (Ext.mk₀ (f + g)) (add_zero n) =
      x.comp (Ext.mk₀ f) (add_zero n) + x.comp (Ext.mk₀ g) (add_zero n) := by
  rw [Ext.mk₀_add, Ext.comp_add]

theorem ext_map_zero {P F G : C} {n : ℕ} (x : Ext.{0} P F n) :
    x.comp (Ext.mk₀ (0 : F ⟶ G)) (add_zero n) = 0 := by
  rw [Ext.mk₀_zero, Ext.comp_zero]

theorem ext_map_id {P F : C} {n : ℕ} (x : Ext.{0} P F n) :
    x.comp (Ext.mk₀ (𝟙 F)) (add_zero n) = x :=
  Ext.comp_mk₀_id x

theorem ext_exact_two {P : C} {S : ShortComplex C} (hS : S.ShortExact) {n : ℕ}
    (y : Ext.{0} P S.X₂ n) (hy : y.comp (Ext.mk₀ S.g) (add_zero n) = 0) :
    ∃ x : Ext.{0} P S.X₁ n, x.comp (Ext.mk₀ S.f) (add_zero n) = y :=
  Ext.covariant_sequence_exact₂ P hS y hy

end ExtMaps

/-- The cohomology map of a sum of morphisms is the sum of the cohomology maps. -/
theorem cohomologyMap_add {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat.{0} X} (f g : F ⟶ G)
    (n : ℕ) (x : CategoryTheory.Sheaf.H.{0} F n) :
    CategoryTheory.Sheaf.H.map (f + g) n x =
      CategoryTheory.Sheaf.H.map f n x + CategoryTheory.Sheaf.H.map g n x :=
  @ext_map_add (TopCat.Sheaf AddCommGrpCat.{0} X) _ _ (IsGrothendieckAbelian.hasExt _) _ _ _ f g n x

theorem cohomologyMap_zero {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (n : ℕ) (x : CategoryTheory.Sheaf.H.{0} F n) :
    CategoryTheory.Sheaf.H.map (0 : F ⟶ G) n x = 0 :=
  @ext_map_zero (TopCat.Sheaf AddCommGrpCat.{0} X) _ _ (IsGrothendieckAbelian.hasExt _) _ _ _ n x

theorem cohomologyMap_id {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (n : ℕ) (x : CategoryTheory.Sheaf.H.{0} F n) :
    CategoryTheory.Sheaf.H.map (𝟙 F) n x = x :=
  @ext_map_id (TopCat.Sheaf AddCommGrpCat.{0} X) _ _ (IsGrothendieckAbelian.hasExt _) _ _ n x

/-- Exactness of the cohomology sequence at `Hⁿ(S₂)`. -/
theorem cohomology_exact_two {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact) {n : ℕ}
    (y : CategoryTheory.Sheaf.H.{0} S.X₂ n) (hy : CategoryTheory.Sheaf.H.map S.g n y = 0) :
    ∃ x : CategoryTheory.Sheaf.H.{0} S.X₁ n, CategoryTheory.Sheaf.H.map S.f n x = y :=
  @ext_exact_two (TopCat.Sheaf AddCommGrpCat.{0} X) _ _ (IsGrothendieckAbelian.hasExt _) _ _
    hS n y hy

/-- The cohomology map induced by morphisms, as an additive map in the morphism. -/
def cohomologyMapHom {X : TopCat.{0}} (F G : TopCat.Sheaf AddCommGrpCat.{0} X) (n : ℕ)
    (x : CategoryTheory.Sheaf.H.{0} F n) : (F ⟶ G) →+ CategoryTheory.Sheaf.H.{0} G n where
  toFun f := CategoryTheory.Sheaf.H.map f n x
  map_zero' := cohomologyMap_zero n x
  map_add' f g := cohomologyMap_add f g n x

/-- The cohomology map of a finite sum of morphisms is the sum of the cohomology maps. -/
theorem cohomologyMap_sum {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat.{0} X} {ι : Type*}
    (s : Finset ι) (f : ι → (F ⟶ G)) (n : ℕ) (x : CategoryTheory.Sheaf.H.{0} F n) :
    CategoryTheory.Sheaf.H.map (show F ⟶ G from ∑ i ∈ s, f i) n x =
      ∑ i ∈ s, CategoryTheory.Sheaf.H.map (f i) n x :=
  map_sum (cohomologyMapHom F G n x) f s

/-! ## Finite biproducts of sheaves and their stalks -/

/-- Sheaves of abelian groups have finite biproducts, being an abelian category. -/
theorem sheafHasFiniteBiproducts (X : TopCat.{0}) :
    HasFiniteBiproducts (TopCat.Sheaf AddCommGrpCat.{0} X) :=
  Abelian.hasFiniteBiproducts

attribute [local instance] sheafHasFiniteBiproducts

/-- The stalk at a point, as an additive functor on sheaves. -/
abbrev stalkAt {X : TopCat.{0}} (x : X) :
    TopCat.Sheaf AddCommGrpCat.{0} X ⥤ AddCommGrpCat.{0} :=
  TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x

/-- If all summands have zero stalk at `x`, so has the biproduct. -/
theorem biproduct_stalk_isZero {X : TopCat.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → TopCat.Sheaf AddCommGrpCat.{0} X) (x : X) (h : ∀ i, IsZero ((stalkAt x).obj (A i))) :
    IsZero ((stalkAt x).obj (⨁ A)) := by
  rw [IsZero.iff_id_eq_zero, ← (stalkAt x).map_id, ← biproduct.total, Functor.map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Functor.map_comp, (h i).eq_zero_of_tgt ((stalkAt x).map (biproduct.π A i)), zero_comp]

/-- If all summands but one have zero stalk at `x`, the projection to that summand is an
isomorphism on the stalk at `x`, with inverse the inclusion. -/
theorem biproduct_stalk_π_comp_ι {X : TopCat.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → TopCat.Sheaf AddCommGrpCat.{0} X) (x : X) (i : ι)
    (h : ∀ j, j ≠ i → IsZero ((stalkAt x).obj (A j))) :
    (stalkAt x).map (biproduct.π A i) ≫ (stalkAt x).map (biproduct.ι A i) = 𝟙 _ := by
  rw [← (stalkAt x).map_comp, ← (stalkAt x).map_id, ← biproduct.total, Functor.map_sum,
    Finset.sum_eq_single i]
  · intro j _ hj
    rw [Functor.map_comp, (h j hj).eq_zero_of_tgt ((stalkAt x).map (biproduct.π A j)), zero_comp]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem biproduct_stalk_π_isIso {X : TopCat.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → TopCat.Sheaf AddCommGrpCat.{0} X) (x : X) (i : ι)
    (h : ∀ j, j ≠ i → IsZero ((stalkAt x).obj (A j))) :
    IsIso ((stalkAt x).map (biproduct.π A i)) :=
  ⟨⟨(stalkAt x).map (biproduct.ι A i), biproduct_stalk_π_comp_ι A x i h, by
    rw [← (stalkAt x).map_comp, biproduct.ι_π_self, (stalkAt x).map_id]⟩⟩

/-- If all summands but one have zero stalk at `x`, a morphism out of the biproduct is, on the
stalk at `x`, the projection followed by the component on that summand. -/
theorem biproduct_stalk_desc {X : TopCat.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → TopCat.Sheaf AddCommGrpCat.{0} X) {G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (φ : ∀ j, A j ⟶ G) (x : X) (i : ι) (h : ∀ j, j ≠ i → IsZero ((stalkAt x).obj (A j))) :
    (stalkAt x).map (biproduct.desc φ) = (stalkAt x).map (biproduct.π A i) ≫ (stalkAt x).map (φ i) := by
  rw [← (stalkAt x).map_comp, biproduct.desc_eq, Functor.map_sum, Finset.sum_eq_single i]
  · intro j _ hj
    rw [Functor.map_comp, (h j hj).eq_zero_of_tgt ((stalkAt x).map (biproduct.π A j)), zero_comp]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ## The vertex sequence of the perimeter -/

/-- The three positively oriented arc sheaves. -/
abbrev circleArcs (M : AddCommGrpCat.{0}) : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of CutCircle) :=
  ⨁ fun e : Fin 3 => arcInteriorSheaf e true M

/-- The sum of the three arc counits. -/
def circleArcMap (M : AddCommGrpCat.{0}) : circleArcs M ⟶ cellConstant (TopCat.of CutCircle) M :=
  biproduct.desc fun e => arcToCircle e true M

/-- The vertex sheaf of the perimeter: the constant sheaf restricted to the vertices. -/
abbrev circleVertexSheaf (M : AddCommGrpCat.{0}) :=
  (closedComplementSequence cutCircleOpenEdges (cellConstant (TopCat.of CutCircle) M)).X₃

/-- Restriction of the constant perimeter sheaf to the vertices. -/
def circleVertexUnit (M : AddCommGrpCat.{0}) :
    cellConstant (TopCat.of CutCircle) M ⟶ circleVertexSheaf M :=
  closedComplementUnit cutCircleOpenEdges (cellConstant (TopCat.of CutCircle) M)

/-- The vertex sheaf vanishes on the open edges. -/
theorem circleVertexSheaf_stalk (M : AddCommGrpCat.{0}) (c : CutCircle)
    (hc : c ∈ cutCircleOpenEdges) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} c).obj (circleVertexSheaf M).obj) :=
  closedComplement_pushforward_stalk_inside cutCircleOpenEdges
    ((closedComplementRestriction cutCircleOpenEdges).obj (cellConstant (TopCat.of CutCircle) M))
    c hc

/-- An arc counit followed by restriction to the vertices is zero. -/
theorem arcToCircle_comp_vertexUnit (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0}) :
    arcToCircle e positive M ≫ circleVertexUnit M = 0 := by
  apply sheafHom_eq_zero_of_stalk
  intro c
  change (stalkAt c).map (arcToCircle e positive M ≫ circleVertexUnit M) = 0
  rw [(stalkAt c).map_comp]
  by_cases hc : c ∈ cutArcInterior e
  · exact (circleVertexSheaf_stalk M c ((mem_cutCircleOpenEdges_iff c).mpr ⟨e, hc⟩)).eq_of_tgt _ _
  · exact (arcInteriorSheaf_stalk_outside e positive M c hc).eq_of_src _ _

theorem circleArcMap_comp (M : AddCommGrpCat.{0}) : circleArcMap M ≫ circleVertexUnit M = 0 := by
  apply biproduct.hom_ext'
  intro e
  rw [comp_zero, ← Category.assoc, circleArcMap, biproduct.ι_desc]
  exact arcToCircle_comp_vertexUnit e true M

/-- The vertex sequence `0 → ⨁ₑ arcₑ → M_C → M_{vertices} → 0` of the perimeter. -/
def circleSequence (M : AddCommGrpCat.{0}) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of CutCircle)) :=
  ShortComplex.mk (circleArcMap M) (circleVertexUnit M) (circleArcMap_comp M)

/-- The vertex sequence is short exact: on an open edge it is `0 → M → M → 0 → 0`, at a vertex
it is `0 → 0 → M → M → 0`. -/
theorem circleSequence_shortExact (M : AddCommGrpCat.{0}) : (circleSequence M).ShortExact := by
  apply shortExact_of_stalks
  intro c
  rcases cutCircle_vertex_or_edge c with ⟨i, rfl⟩ | ⟨e, he⟩
  · right
    refine ⟨biproduct_stalk_isZero _ _ fun e =>
      arcInteriorSheaf_stalk_outside e true M _ (cutVertex_not_mem i e), ?_⟩
    exact closedComplementUnit_stalk_outside cutCircleOpenEdges _ _ (fun h => h ⟨i, rfl⟩)
  · left
    have hz : ∀ j, j ≠ e → IsZero ((stalkAt c).obj (arcInteriorSheaf j true M)) :=
      fun j hj => arcInteriorSheaf_stalk_outside j true M c
        (fun hc => hj (cutArcInterior_disjoint c hc he))
    refine ⟨?_, circleVertexSheaf_stalk M c ((mem_cutCircleOpenEdges_iff c).mpr ⟨e, he⟩)⟩
    change IsIso ((stalkAt c).map (biproduct.desc fun e => arcToCircle e true M))
    rw [biproduct_stalk_desc _ _ c e hz]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (biproduct_stalk_π_isIso _ c e hz)
      (arcToCircle_stalk_isIso e true M c he)

/-! ## Cohomology of the arc sheaves -/

/-- Cohomology of a finite biproduct is the sum of the contributions of the summands. -/
theorem cohomology_biproduct_eq_sum {X : TopCat.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → TopCat.Sheaf AddCommGrpCat.{0} X) (n : ℕ)
    (z : CategoryTheory.Sheaf.H.{0} (show TopCat.Sheaf AddCommGrpCat.{0} X from ⨁ A) n) :
    z = ∑ i, CategoryTheory.Sheaf.H.map (biproduct.ι A i) n
      (CategoryTheory.Sheaf.H.map (biproduct.π A i) n z) := by
  have h1 := cohomologyMap_id n z
  have h2 := congrArg (fun φ : (⨁ A ⟶ ⨁ A) => CategoryTheory.Sheaf.H.map φ n z)
    (biproduct.total (f := A))
  refine h1.symm.trans (h2.symm.trans ?_)
  refine (cohomologyMap_sum Finset.univ _ n z).trans ?_
  exact Finset.sum_congr rfl fun i _ => cohomologyMap_comp _ _ n z

theorem cohomologyMap_ι_π_self {X : TopCat.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → TopCat.Sheaf AddCommGrpCat.{0} X) (i : ι) (n : ℕ)
    (y : CategoryTheory.Sheaf.H.{0} (A i) n) :
    CategoryTheory.Sheaf.H.map (biproduct.π A i) n (CategoryTheory.Sheaf.H.map (biproduct.ι A i) n y) =
      y := by
  refine (cohomologyMap_comp _ _ n y).symm.trans ?_
  refine (congrArg (fun φ : (A i ⟶ A i) => CategoryTheory.Sheaf.H.map φ n y)
    (biproduct.ι_π_self A i)).trans ?_
  exact cohomologyMap_id n y

theorem cohomologyMap_ι_π_ne {X : TopCat.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → TopCat.Sheaf AddCommGrpCat.{0} X) {i j : ι} (hij : i ≠ j) (n : ℕ)
    (y : CategoryTheory.Sheaf.H.{0} (A i) n) :
    CategoryTheory.Sheaf.H.map (biproduct.π A j) n (CategoryTheory.Sheaf.H.map (biproduct.ι A i) n y) =
      0 := by
  refine (cohomologyMap_comp _ _ n y).symm.trans ?_
  refine (congrArg (fun φ : (A i ⟶ A j) => CategoryTheory.Sheaf.H.map φ n y)
    (biproduct.ι_π_ne A hij)).trans ?_
  exact cohomologyMap_zero n y

/-- An arc sheaf has no cohomology except in degree one. -/
theorem arcInteriorSheaf_vanishing (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0}) (n : ℕ)
    (hn : n ≠ 1) : Subsingleton (CategoryTheory.Sheaf.H.{0} (arcInteriorSheaf e positive M) n) := by
  have := intervalInterior_vanishing M n hn
  exact (TopCat.FiniteClosedPushforward.cohomologyEquiv (arcMap e positive)
    (orientedCutArc_isClosedEmbedding e positive).isClosedMap
    (closedEmbedding_finite_fibres _ (orientedCutArc_isClosedEmbedding e positive))
    (cellInteriorExtension cutIntervalInterior M) n).injective.subsingleton

/-- The inclusion of an arc sheaf into the sum of the arc sheaves. -/
def circleArcι (M : AddCommGrpCat.{0}) (e : Fin 3) : arcInteriorSheaf e true M ⟶ circleArcs M :=
  biproduct.ι (fun e => arcInteriorSheaf e true M) e

/-- The projection of the sum of the arc sheaves to one arc sheaf. -/
def circleArcπ (M : AddCommGrpCat.{0}) (e : Fin 3) : circleArcs M ⟶ arcInteriorSheaf e true M :=
  biproduct.π (fun e => arcInteriorSheaf e true M) e

theorem circleArc_eq_sum (M : AddCommGrpCat.{0}) (n : ℕ)
    (z : CategoryTheory.Sheaf.H.{0} (circleArcs M) n) :
    z = ∑ e, CategoryTheory.Sheaf.H.map (circleArcι M e) n
      (CategoryTheory.Sheaf.H.map (circleArcπ M e) n z) :=
  cohomology_biproduct_eq_sum (fun e => arcInteriorSheaf e true M) n z

theorem circleArc_ι_π_self (M : AddCommGrpCat.{0}) (e : Fin 3) (n : ℕ)
    (y : CategoryTheory.Sheaf.H.{0} (arcInteriorSheaf e true M) n) :
    CategoryTheory.Sheaf.H.map (circleArcπ M e) n (CategoryTheory.Sheaf.H.map (circleArcι M e) n y) =
      y :=
  cohomologyMap_ι_π_self (fun e => arcInteriorSheaf e true M) e n y

theorem circleArc_ι_π_ne (M : AddCommGrpCat.{0}) {e e' : Fin 3} (h : e ≠ e') (n : ℕ)
    (y : CategoryTheory.Sheaf.H.{0} (arcInteriorSheaf e true M) n) :
    CategoryTheory.Sheaf.H.map (circleArcπ M e') n (CategoryTheory.Sheaf.H.map (circleArcι M e) n y) =
      0 :=
  cohomologyMap_ι_π_ne (fun e => arcInteriorSheaf e true M) h n y

/-- The interval coordinates of the three arcs. -/
def circleArcCoordinates (M : AddCommGrpCat.{0}) :
    CategoryTheory.Sheaf.H.{0} (circleArcs M) 1 →+ (Fin 3 → M) :=
  AddMonoidHom.pi fun e => (arcInteriorCohomology e true M).toAddMonoidHom.comp
    (CategoryTheory.Sheaf.H.map (circleArcπ M e) 1)

theorem circleArcCoordinates_apply (M : AddCommGrpCat.{0})
    (z : CategoryTheory.Sheaf.H.{0} (circleArcs M) 1) (e : Fin 3) :
    circleArcCoordinates M z e =
      arcInteriorCohomology e true M (CategoryTheory.Sheaf.H.map (circleArcπ M e) 1 z) :=
  rfl

/-- The arc coordinates of the class of one arc. -/
theorem circleArcCoordinates_ι (M : AddCommGrpCat.{0}) (e e' : Fin 3)
    (y : CategoryTheory.Sheaf.H.{0} (arcInteriorSheaf e true M) 1) :
    circleArcCoordinates M (CategoryTheory.Sheaf.H.map (circleArcι M e) 1 y) e' =
      if e = e' then arcInteriorCohomology e true M y else 0 := by
  split_ifs with h
  · subst h
    exact congrArg (arcInteriorCohomology e true M) (circleArc_ι_π_self M e 1 y)
  · exact (congrArg (arcInteriorCohomology e' true M) (circleArc_ι_π_ne M h 1 y)).trans
      (map_zero _)

/-- The arc coordinates identify the first cohomology of the arc sheaves with `M³`. -/
theorem circleArcCoordinates_bijective (M : AddCommGrpCat.{0}) :
    Function.Bijective (circleArcCoordinates M) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    refine (circleArc_eq_sum M 1 z).trans (Finset.sum_eq_zero fun e _ => ?_)
    have : CategoryTheory.Sheaf.H.map (circleArcπ M e) 1 z = 0 :=
      (arcInteriorCohomology e true M).injective ((congrFun hz e).trans (map_zero _).symm)
    rw [this, map_zero]
  · intro w
    refine ⟨∑ e, CategoryTheory.Sheaf.H.map (circleArcι M e) 1
      ((arcInteriorCohomology e true M).symm (w e)), ?_⟩
    funext e'
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single e']
    · rw [circleArcCoordinates_ι, if_pos rfl, AddEquiv.apply_symm_apply]
    · intro b _ hb
      rw [circleArcCoordinates_ι, if_neg hb]
    · intro h; exact absurd (Finset.mem_univ e') h

/-- The arc sheaves have no cohomology above degree one. -/
theorem circleArcs_vanishing (M : AddCommGrpCat.{0}) (n : ℕ) (hn : 1 < n) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (circleArcs M) n) := by
  constructor
  intro x y
  have hz : ∀ z : CategoryTheory.Sheaf.H.{0} (circleArcs M) n, z = 0 := by
    intro z
    refine (circleArc_eq_sum M n z).trans (Finset.sum_eq_zero fun e _ => ?_)
    have := arcInteriorSheaf_vanishing e true M n (by omega)
    rw [Subsingleton.elim (CategoryTheory.Sheaf.H.map (circleArcπ M e) n z) 0, map_zero]
  exact (hz x).trans (hz y).symm

/-! ## Finite closed pushforward: degree zero and connecting maps -/

/-- In degree zero, the finite closed pushforward comparison preserves the global section. -/
theorem cohomologyForward_equiv₀ {Y X : TopCat.{0}} [T2Space Y] (a : Y ⟶ X) (ha : IsClosedMap a)
    (hfin : ∀ x : X, (a ⁻¹' {x}).Finite) (G : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (x : CategoryTheory.Sheaf.H.{0} G 0) :
    CategoryTheory.Sheaf.H.equiv₀ ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj G)
        (show IsTerminal (⊤ : Opens X) from isTerminalTop)
        (TopCat.FiniteClosedPushforward.cohomologyForward a ha hfin G 0 x) =
      CategoryTheory.Sheaf.H.equiv₀ G (show IsTerminal (⊤ : Opens Y) from isTerminalTop) x := by
  let _ := (TopCat.FiniteClosedPushforward.pushforward_preservesFiniteLimitsAndColimits a ha hfin).1
  let _ := TopCat.FiniteClosedPushforward.pushforward_preservesFiniteColimits a ha hfin
  obtain ⟨g, rfl⟩ := (Abelian.Ext.mk₀_bijective (TopCat.ConstantSheaf.integralSheaf Y) G).surjective x
  have hmk := Abelian.Ext.ExactFunctorComparison.map_mk₀
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} a)
    (TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) a) g
  have hy : CategoryTheory.Sheaf.H.equiv₀ ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj G)
      (show IsTerminal (⊤ : Opens X) from isTerminalTop)
      (Abelian.Ext.mk₀ (TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) a ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).map g)) =
      TopCat.ConstantSheaf.integralHomGlobalEquiv X
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj G)
        (TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) a ≫
          (TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).map g) :=
    congrArg (TopCat.ConstantSheaf.integralHomGlobalEquiv X _)
      ((Abelian.Ext.addEquiv₀ (X := TopCat.ConstantSheaf.integralSheaf X)).apply_symm_apply _)
  have hx : CategoryTheory.Sheaf.H.equiv₀ G (show IsTerminal (⊤ : Opens Y) from isTerminalTop)
      (Abelian.Ext.mk₀ g) = TopCat.ConstantSheaf.integralHomGlobalEquiv Y G g :=
    congrArg (TopCat.ConstantSheaf.integralHomGlobalEquiv Y G)
      ((Abelian.Ext.addEquiv₀ (X := TopCat.ConstantSheaf.integralSheaf Y) (Y := G)).apply_symm_apply g)
  change CategoryTheory.Sheaf.H.equiv₀ _ _ (Abelian.Ext.ExactFunctorComparison.map
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} a)
    (TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) a) G 0
      (Abelian.Ext.mk₀ g)) = _
  rw [hmk]
  exact hy.trans ((congrArg (TopCat.ConstantSheaf.integralHomGlobalEquiv X _)
    (TopCat.ConstantSheaf.integralPushforwardHom_comp a g)).trans
      ((TopCat.ConstantSheaf.integralHomPushforwardEquiv_global a G g).trans hx.symm))

/-- In degree zero, the finite closed pushforward equivalence preserves the global section. -/
theorem cohomologyEquiv_equiv₀ {Y X : TopCat.{0}} [T2Space Y] (a : Y ⟶ X) (ha : IsClosedMap a)
    (hfin : ∀ x : X, (a ⁻¹' {x}).Finite) (G : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (w : CategoryTheory.Sheaf.H.{0} ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj G) 0) :
    CategoryTheory.Sheaf.H.equiv₀ G (show IsTerminal (⊤ : Opens Y) from isTerminalTop)
        (TopCat.FiniteClosedPushforward.cohomologyEquiv a ha hfin G 0 w) =
      CategoryTheory.Sheaf.H.equiv₀ ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj G)
        (show IsTerminal (⊤ : Opens X) from isTerminalTop) w := by
  have h := cohomologyForward_equiv₀ a ha hfin G
    (TopCat.FiniteClosedPushforward.cohomologyEquiv a ha hfin G 0 w)
  rw [TopCat.FiniteClosedPushforward.cohomologyForward_equiv] at h
  exact h.symm

/-- The finite closed pushforward comparison commutes with connecting maps. -/
theorem cohomologyForward_boundary {Y X : TopCat.{0}} [T2Space Y] (a : Y ⟶ X)
    (ha : IsClosedMap a) (hfin : ∀ x : X, (a ⁻¹' {x}).Finite)
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} Y)} (hS : S.ShortExact)
    (hT : (S.map (TopCat.Sheaf.pushforward AddCommGrpCat.{0} a)).ShortExact) (n : ℕ)
    (y : CategoryTheory.Sheaf.H.{0} S.X₃ n) :
    TopCat.FiniteClosedPushforward.cohomologyForward a ha hfin S.X₁ (n + 1)
        (cohomologyBoundary hS n y) =
      cohomologyBoundary hT n (TopCat.FiniteClosedPushforward.cohomologyForward a ha hfin S.X₃ n y) :=
  let _ := (TopCat.FiniteClosedPushforward.pushforward_preservesFiniteLimitsAndColimits a ha hfin).1
  let _ := TopCat.FiniteClosedPushforward.pushforward_preservesFiniteColimits a ha hfin
  @Abelian.Ext.ExactFunctorComparison.map_connecting
    (TopCat.Sheaf AddCommGrpCat.{0} Y) _ _ (IsGrothendieckAbelian.hasExt _)
    (TopCat.Sheaf AddCommGrpCat.{0} X) _ _ (IsGrothendieckAbelian.hasExt _)
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} a) (TopCat.Sheaf.pushforwardAdditive a)
    (TopCat.FiniteClosedPushforward.pushforward_preservesFiniteLimitsAndColimits a ha hfin).1
    (TopCat.FiniteClosedPushforward.pushforward_preservesFiniteColimits a ha hfin)
    _ _ (TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) a) S hS n y

/-- The finite closed pushforward equivalence commutes with connecting maps. -/
theorem cohomologyEquiv_boundary {Y X : TopCat.{0}} [T2Space Y] (a : Y ⟶ X)
    (ha : IsClosedMap a) (hfin : ∀ x : X, (a ⁻¹' {x}).Finite)
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} Y)} (hS : S.ShortExact)
    (hT : (S.map (TopCat.Sheaf.pushforward AddCommGrpCat.{0} a)).ShortExact) (n : ℕ)
    (w : CategoryTheory.Sheaf.H.{0} ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj S.X₃) n) :
    TopCat.FiniteClosedPushforward.cohomologyEquiv a ha hfin S.X₁ (n + 1)
        (cohomologyBoundary hT n w) =
      cohomologyBoundary hS n (TopCat.FiniteClosedPushforward.cohomologyEquiv a ha hfin S.X₃ n w) := by
  have hw : w = TopCat.FiniteClosedPushforward.cohomologyForward a ha hfin S.X₃ n
      (TopCat.FiniteClosedPushforward.cohomologyEquiv a ha hfin S.X₃ n w) :=
    (TopCat.FiniteClosedPushforward.cohomologyForward_equiv a ha hfin S.X₃ n w).symm
  refine (congrArg (fun z => TopCat.FiniteClosedPushforward.cohomologyEquiv a ha hfin S.X₁ (n + 1)
    (cohomologyBoundary hT n z)) hw).trans ?_
  refine (congrArg (TopCat.FiniteClosedPushforward.cohomologyEquiv a ha hfin S.X₁ (n + 1))
    (cohomologyForward_boundary a ha hfin hS hT n _).symm).trans ?_
  exact (TopCat.FiniteClosedPushforward.cohomologyEquiv a ha hfin S.X₁ (n + 1)).apply_symm_apply _

/-! ## Endpoint values along a map into the interval sequence -/

/-- If a map of closed-complement sequences restricts constant sections along `a`, the endpoint
value at `t` of the image of a global section is its value at `a t`. -/
theorem closedComplementValue_pushforward {Y : TopCat.{0}} (VY : Opens Y) (M : AddCommGrpCat.{0})
    (a : TopCat.of CutInterval ⟶ Y)
    (τ₃ : (closedComplementSequence VY (cellConstant Y M)).X₃ ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj (intervalSequence M).X₃)
    (hτ : closedComplementUnit VY (cellConstant Y M) ≫ τ₃ =
      TopCat.ConstantSheaf.pushforwardHom M a ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).map (intervalSequence M).g)
    (t : CutInterval) (ht : t ∉ cutIntervalInterior) (hat : a t ∉ VY)
    (s : (closedComplementSequence VY (cellConstant Y M)).X₃.obj.obj (op (⊤ : Opens Y))) :
    closedComplementValue cutIntervalInterior M t ht (τ₃.hom.app (op ⊤) s) =
      closedComplementValue VY M (a t) hat s := by
  have hY := closedComplementUnit_stalk_outside VY (cellConstant Y M) (a t) hat
  have hI := closedComplementUnit_stalk_outside cutIntervalInterior
    (cellConstant (TopCat.of CutInterval) M) t ht
  let K := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (a t)
  let gY := K.map (closedComplementUnit VY (cellConstant Y M)).hom
  let gI := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} t).map
    (closedComplementUnit cutIntervalInterior (cellConstant (TopCat.of CutInterval) M)).hom
  let y := @inv _ _ _ _ gY hY
    ((closedComplementSequence VY (cellConstant Y M)).X₃.presheaf.germ ⊤ (a t) True.intro s)
  have h1 : gY y = (closedComplementSequence VY (cellConstant Y M)).X₃.presheaf.germ ⊤ (a t)
      True.intro s :=
    ConcreteCategory.congr_hom (@IsIso.inv_hom_id _ _ _ _ gY hY) _
  have h2 := TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : Opens Y) (a t) True.intro τ₃.hom s
  have h3 : K.map τ₃.hom (gY y) = K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).map
      (intervalSequence M).g).hom (K.map (TopCat.ConstantSheaf.pushforwardHom M a).hom y) := by
    have := congrArg (fun φ => K.map φ.hom) hτ
    have e1 := (K.map_comp (closedComplementUnit VY (cellConstant Y M)).hom τ₃.hom).symm.trans
      (this.trans (K.map_comp _ _))
    exact ConcreteCategory.congr_hom e1 y
  have h4 : TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a (intervalSequence M).X₃.obj t
      (K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).map (intervalSequence M).g).hom
        (K.map (TopCat.ConstantSheaf.pushforwardHom M a).hom y)) =
      gI (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a
        (cellConstant (TopCat.of CutInterval) M).obj t
        (K.map (TopCat.ConstantSheaf.pushforwardHom M a).hom y)) :=
    ConcreteCategory.congr_hom (stalkPushforward_natural a (intervalSequence M).g.hom t)
      (K.map (TopCat.ConstantSheaf.pushforwardHom M a).hom y)
  have h5 : TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a (intervalSequence M).X₃.obj t
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj (intervalSequence M).X₃).presheaf.germ
        ⊤ (a t) True.intro (τ₃.hom.app (op ⊤) s)) =
      (intervalSequence M).X₃.presheaf.germ ⊤ t True.intro (τ₃.hom.app (op ⊤) s) :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} a
      (intervalSequence M).X₃.obj ⊤ t True.intro) (τ₃.hom.app (op ⊤) s)
  have h6 : (intervalSequence M).X₃.presheaf.germ ⊤ t True.intro (τ₃.hom.app (op ⊤) s) =
      gI (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a (cellConstant (TopCat.of CutInterval) M).obj t
        (K.map (TopCat.ConstantSheaf.pushforwardHom M a).hom y)) :=
    h5.symm.trans ((congrArg _ (h2.symm.trans ((congrArg (K.map τ₃.hom) h1.symm).trans h3))).trans h4)
  have h7 : @inv _ _ _ _ gI hI ((intervalSequence M).X₃.presheaf.germ ⊤ t True.intro
      (τ₃.hom.app (op ⊤) s)) = TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} a
        (cellConstant (TopCat.of CutInterval) M).obj t
        (K.map (TopCat.ConstantSheaf.pushforwardHom M a).hom y) :=
    (congrArg _ h6).trans (ConcreteCategory.congr_hom (@IsIso.hom_inv_id _ _ _ _ gI hI) _)
  exact (congrArg (TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutInterval) M t) h7).trans
    (pushforwardHom_stalkEquiv a M t y)

/-! ## Vertex values on the perimeter -/

/-- The vertices are distinct. -/
theorem cutVertex_injective : Function.Injective cutVertex := by
  intro i j h
  have := congrArg (fun z : CutCircle => z.val.val i) h
  simp only [cutVertex] at this
  by_contra hij
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
  exact one_ne_zero this

/-- The vertices are not on the open edges. -/
theorem cutVertex_not_mem_openEdges (i : Fin 3) : cutVertex i ∉ cutCircleOpenEdges :=
  fun h => h ⟨i, rfl⟩

/-- The values of a global section of the vertex sheaf at the three vertices. -/
def circleVertexValues (M : AddCommGrpCat.{0}) :
    (circleVertexSheaf M).obj.obj (op (⊤ : Opens (TopCat.of CutCircle))) →+ (Fin 3 → M) :=
  AddMonoidHom.pi fun i => closedComplementValue cutCircleOpenEdges M (cutVertex i)
    (cutVertex_not_mem_openEdges i)

/-- The vertex values determine a global section of the vertex sheaf, and take all values. -/
theorem circleVertexValues_bijective (M : AddCommGrpCat.{0}) :
    Function.Bijective (circleVertexValues M) := by
  let V := cutCircleOpenEdges
  let F := cellConstant (TopCat.of CutCircle) M
  have hiso : ∀ i : Fin 3, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
      (cutVertex i)).map (closedComplementUnit V F).hom) := fun i =>
    closedComplementUnit_stalk_outside V F _ (cutVertex_not_mem_openEdges i)
  have hsupp : ∀ x, x ∉ {x : TopCat.of CutCircle | x ∉ V} →
      IsZero ((circleVertexSheaf M).presheaf.stalk x) := fun x hx =>
    circleVertexSheaf_stalk M x (not_not.mp hx)
  have hvert : ∀ x : TopCat.of CutCircle, x ∉ V → ∃ i, x = cutVertex i := fun x hx => by
    obtain ⟨i, hi⟩ := not_not.mp hx
    exact ⟨i, hi.symm⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    apply globalSection_eq_zero_of_germ _ hsupp t
    rintro ⟨x, hx⟩
    obtain ⟨i, rfl⟩ := hvert x hx
    have hi : closedComplementValue V M (cutVertex i) (cutVertex_not_mem_openEdges i) t = 0 :=
      congrFun ht i
    have hinj : Function.Injective (@inv _ _ _ _ ((TopCat.Presheaf.stalkFunctor
        AddCommGrpCat.{0} (cutVertex i)).map (closedComplementUnit V F).hom) (hiso i)) :=
      ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1
    apply hinj
    apply (TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutCircle) M _).injective
    refine hi.trans ?_
    exact ((congrArg (TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutCircle) M _)
      (map_zero _)).trans (map_zero _)).symm
  · intro a
    have hfin : {x : TopCat.of CutCircle | x ∉ V}.Finite := by
      apply (Set.finite_range cutVertex).subset
      intro x hx
      obtain ⟨i, rfl⟩ := hvert x hx
      exact ⟨i, rfl⟩
    let idx : {x : TopCat.of CutCircle | x ∉ V} → Fin 3 := fun x => (hvert x.val x.property).choose
    have hidx : ∀ i : Fin 3, idx ⟨cutVertex i, cutVertex_not_mem_openEdges i⟩ = i := fun i =>
      cutVertex_injective (hvert (cutVertex i) (cutVertex_not_mem_openEdges i)).choose_spec.symm
    let c : ∀ x : {x : TopCat.of CutCircle | x ∉ V}, (circleVertexSheaf M).presheaf.stalk x.val :=
      fun x => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x.val).map
        (closedComplementUnit V F).hom
        ((TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutCircle) M x.val).symm (a (idx x)))
    obtain ⟨t, ht⟩ := exists_globalSection_germ_eq _ hfin hsupp c
    refine ⟨t, funext fun i => ?_⟩
    have hgerm := ht ⟨cutVertex i, cutVertex_not_mem_openEdges i⟩
    change TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutCircle) M (cutVertex i)
      (@inv _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
        (cutVertex i)).map (closedComplementUnit V F).hom) (hiso i)
        ((circleVertexSheaf M).presheaf.germ ⊤ (cutVertex i) True.intro t)) = a i
    have h2 := ConcreteCategory.congr_hom (@IsIso.hom_inv_id _ _ _ _ _ (hiso i))
      ((TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutCircle) M (cutVertex i)).symm
        (a (idx ⟨cutVertex i, cutVertex_not_mem_openEdges i⟩)))
    refine (congrArg (fun z => TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutCircle) M (cutVertex i)
      (@inv _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
        (cutVertex i)).map (closedComplementUnit V F).hom) (hiso i) z)) hgerm).trans ?_
    refine (congrArg (TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutCircle) M (cutVertex i)) h2).trans ?_
    refine (AddEquiv.apply_symm_apply _ _).trans ?_
    rw [hidx]

/-- The vertex values as an equivalence. -/
def circleVertexEquiv (M : AddCommGrpCat.{0}) :
    (circleVertexSheaf M).obj.obj (op (⊤ : Opens (TopCat.of CutCircle))) ≃+ (Fin 3 → M) :=
  AddEquiv.ofBijective _ (circleVertexValues_bijective M)

/-- The degree-zero class of the vertex sheaf with prescribed vertex values. -/
def circleVertexClass (M : AddCommGrpCat.{0}) :
    (Fin 3 → M) →+ CategoryTheory.Sheaf.H.{0} (circleVertexSheaf M) 0 :=
  (CategoryTheory.Sheaf.H.equiv₀ (circleVertexSheaf M) isTerminalTop).symm.toAddMonoidHom.comp
    (circleVertexEquiv M).symm.toAddMonoidHom

/-- The vertex values of the vertex class. -/
theorem circleVertexValues_class (M : AddCommGrpCat.{0}) (v : Fin 3 → M) (i : Fin 3) :
    closedComplementValue cutCircleOpenEdges M (cutVertex i) (cutVertex_not_mem_openEdges i)
      (CategoryTheory.Sheaf.H.equiv₀ (circleVertexSheaf M) isTerminalTop (circleVertexClass M v)) =
      v i := by
  change circleVertexValues M ((CategoryTheory.Sheaf.H.equiv₀ (circleVertexSheaf M) isTerminalTop)
    ((CategoryTheory.Sheaf.H.equiv₀ (circleVertexSheaf M) isTerminalTop).symm
      ((circleVertexEquiv M).symm v))) i = v i
  rw [AddEquiv.apply_symm_apply]
  exact congrFun ((circleVertexEquiv M).apply_symm_apply v) i

/-- Every degree-zero class of the vertex sheaf is a vertex class. -/
theorem circleVertexClass_surjective (M : AddCommGrpCat.{0}) :
    Function.Surjective (circleVertexClass M) := fun x =>
  ⟨circleVertexEquiv M (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop x), by
    change (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm ((circleVertexEquiv M).symm
      (circleVertexEquiv M _)) = x
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]⟩

/-- The vertex sheaf has no cohomology in positive degrees. -/
theorem circleVertexSheaf_vanishing (M : AddCommGrpCat.{0}) (n : ℕ) (hn : 0 < n) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (circleVertexSheaf M) n) := by
  classical
  apply TopCat.Sheaf.FiniteSupport.cohomology_subsingleton _
    (Finset.univ.image cutVertex : Finset (TopCat.of CutCircle)) _ n hn
  intro x hx
  apply circleVertexSheaf_stalk M x
  rintro ⟨i, rfl⟩
  exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-! ## Restricting the vertex sequence to an edge -/

/-- Closed-complement values only depend on the point. -/
theorem closedComplementValue_congr {Y : TopCat.{0}} (V : Opens Y) (M : AddCommGrpCat.{0})
    {p q : Y} (h : p = q) (hp : p ∉ V) (hq : q ∉ V)
    (s : (closedComplementSequence V (cellConstant Y M)).X₃.obj.obj (op (⊤ : Opens Y))) :
    closedComplementValue V M p hp s = closedComplementValue V M q hq s := by
  subst h; rfl

/-- A degree-zero class of the endpoint sheaf is the endpoint class of its endpoint values. -/
theorem intervalEndpointClass_values (M : AddCommGrpCat.{0})
    (z : CategoryTheory.Sheaf.H.{0} (intervalSequence M).X₃ 0) :
    intervalEndpointClass M (intervalEndpointValues M
      (CategoryTheory.Sheaf.H.equiv₀ (intervalSequence M).X₃ isTerminalTop z)) = z := by
  change (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm ((intervalEndpointEquiv M).symm
    (intervalEndpointEquiv M (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop z))) = z
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

/-- The constant sheaf on an edge has zero stalks on the other open edges. -/
theorem arcPushforward_stalk_other {e e' : Fin 3} (h : e ≠ e') (M : AddCommGrpCat.{0})
    (c : CutCircle) (hc : c ∈ cutArcInterior e') :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} c).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e true)).obj
        (cellConstant (TopCat.of CutInterval) M)).obj) := by
  apply pushforward_stalk_isZero_of_not_mem_range (arcMap e true)
    (orientedCutArc_isClosedEmbedding e true)
  rintro ⟨t, rfl⟩
  by_cases ht : t ∈ cutIntervalInterior
  · exact h (cutArcInterior_disjoint _ ((orientedCutArc_mem_iff e true t).mpr ht) hc)
  · obtain ⟨i, rfl⟩ := cutInterval_eq_endpoint ht
    fin_cases i
    · exact cutVertex_not_mem _ e' ((orientedCutArc_zero e true).symm ▸ hc)
    · exact cutVertex_not_mem _ e' ((orientedCutArc_one e true).symm ▸ hc)

/-- The counit of one arc restricted to another edge vanishes. -/
theorem arcToCircle_comp_arcRestriction_ne {e e' : Fin 3} (h : e ≠ e') (M : AddCommGrpCat.{0}) :
    arcToCircle e' true M ≫ arcRestriction e true M = 0 := by
  apply arcInteriorSheaf_hom_ext e' true M
  exact (restriction_isZero_of_stalk (cutArcInterior e') _
    (fun c hc => arcPushforward_stalk_other h M c hc)).eq_of_tgt _ _

/-- Restricting the arc sum to an edge is the projection to that arc followed by its
interval counit. -/
theorem circleArcMap_comp_arcRestriction (M : AddCommGrpCat.{0}) (e : Fin 3) :
    circleArcMap M ≫ arcRestriction e true M = circleArcπ M e ≫ arcInclusion e true M := by
  apply biproduct.hom_ext'
  intro e'
  rw [← Category.assoc, circleArcMap, biproduct.ι_desc, ← Category.assoc, circleArcπ]
  by_cases h : e' = e
  · subst h
    rw [biproduct.ι_π_self, Category.id_comp]
    exact arcToCircle_comp_arcRestriction e' true M
  · rw [biproduct.ι_π_ne _ h, zero_comp]
    exact arcToCircle_comp_arcRestriction_ne (Ne.symm h) M

/-- The interval sequence pushed forward along an edge. -/
abbrev edgeSequence (M : AddCommGrpCat.{0}) (e : Fin 3) (positive : Bool) :=
  (intervalSequence M).map (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive))

theorem edgeSequence_shortExact (M : AddCommGrpCat.{0}) (e : Fin 3) (positive : Bool) :
    (edgeSequence M e positive).ShortExact :=
  TopCat.FiniteClosedPushforward.pushforward_shortExact (arcMap e positive)
    (orientedCutArc_isClosedEmbedding e positive).isClosedMap
    (closedEmbedding_finite_fibres _ (orientedCutArc_isClosedEmbedding e positive))
    _ (closedComplementSequence_shortExact cutIntervalInterior _)

/-- The pushforward along an oriented edge of the restriction to the endpoints. -/
def edgeEndpointRestriction (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0}) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).obj
        (cellConstant (TopCat.of CutInterval) M) ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).obj
        (intervalSequence M).X₃ :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).map (intervalSequence M).g

theorem arcInclusion_comp_edgeEndpointRestriction (e : Fin 3) (positive : Bool)
    (M : AddCommGrpCat.{0}) :
    arcInclusion e positive M ≫ edgeEndpointRestriction e positive M = 0 :=
  (edgeSequence M e positive).zero

theorem circleEdge_cokernel_condition (M : AddCommGrpCat.{0}) (e : Fin 3) :
    circleArcMap M ≫ arcRestriction e true M ≫ edgeEndpointRestriction e true M = 0 := by
  rw [← Category.assoc, circleArcMap_comp_arcRestriction, Category.assoc,
    arcInclusion_comp_edgeEndpointRestriction, comp_zero]

/-- The map from the vertex sheaf to the endpoint sheaf of an edge induced on cokernels. -/
def circleEdgeVertexMap (M : AddCommGrpCat.{0}) (e : Fin 3) :
    circleVertexSheaf M ⟶ (edgeSequence M e true).X₃ :=
  (CokernelCofork.IsColimit.desc' (circleSequence_shortExact M).gIsCokernel _
    (circleEdge_cokernel_condition M e)).1

theorem circleEdgeVertexMap_comm (M : AddCommGrpCat.{0}) (e : Fin 3) :
    circleVertexUnit M ≫ circleEdgeVertexMap M e =
      arcRestriction e true M ≫ edgeEndpointRestriction e true M :=
  (CokernelCofork.IsColimit.desc' (circleSequence_shortExact M).gIsCokernel _
    (circleEdge_cokernel_condition M e)).2

/-- The restriction of the vertex sequence of the perimeter to an edge. -/
def circleEdgeRestriction (M : AddCommGrpCat.{0}) (e : Fin 3) :
    circleSequence M ⟶ edgeSequence M e true where
  τ₁ := circleArcπ M e
  τ₂ := arcRestriction e true M
  τ₃ := circleEdgeVertexMap M e
  comm₁₂ := (circleArcMap_comp_arcRestriction M e).symm
  comm₂₃ := (circleEdgeVertexMap_comm M e).symm

/-- On the edge `e`, the connecting map from vertex values `v` has interval coordinate
`v (e + 1) - v e`. -/
theorem circleArcCoordinates_boundary (M : AddCommGrpCat.{0}) (v : Fin 3 → M) (e : Fin 3) :
    circleArcCoordinates M (cohomologyBoundary (circleSequence_shortExact M) 0
      (circleVertexClass M v)) e = v (e + 1) - v e := by
  let a := arcMap e true
  have ha := (orientedCutArc_isClosedEmbedding e true).isClosedMap
  have hfin := closedEmbedding_finite_fibres a (orientedCutArc_isClosedEmbedding e true)
  let Ψ := circleEdgeRestriction M e
  let x := circleVertexClass M v
  have n1 := cohomologyBoundary_natural (circleSequence_shortExact M) (edgeSequence_shortExact M e true)
    Ψ 0 x
  let w := CategoryTheory.Sheaf.H.map Ψ.τ₃ 0 x
  let z := TopCat.FiniteClosedPushforward.cohomologyEquiv a ha hfin (intervalSequence M).X₃ 0 w
  have h1 : circleArcCoordinates M (cohomologyBoundary (circleSequence_shortExact M) 0 x) e =
      intervalInteriorCohomology M (cohomologyBoundary
        (closedComplementSequence_shortExact cutIntervalInterior
          (cellConstant (TopCat.of CutInterval) M)) 0 z) := by
    change intervalInteriorCohomology M (TopCat.FiniteClosedPushforward.cohomologyEquiv a ha hfin
      (cellInteriorExtension cutIntervalInterior M) 1
        (CategoryTheory.Sheaf.H.map Ψ.τ₁ 1 (cohomologyBoundary _ 0 x))) = _
    rw [← n1]
    exact congrArg (intervalInteriorCohomology M)
      (cohomologyEquiv_boundary a ha hfin _ (edgeSequence_shortExact M e true) 0 w)
  rw [h1, ← intervalEndpointClass_values M z, intervalInteriorCohomology_boundary]
  have e1 : CategoryTheory.Sheaf.H.equiv₀ (intervalSequence M).X₃ isTerminalTop z =
      (circleEdgeVertexMap M e).hom.app (op ⊤) (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop x) :=
    (cohomologyEquiv_equiv₀ a ha hfin _ w).trans
      (CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop Ψ.τ₃ x).symm
  have hv0 : a (cutIntervalEndpoint 0) = cutVertex e := orientedCutArc_zero e true
  have hv1 : a (cutIntervalEndpoint 1) = cutVertex (e + 1) := orientedCutArc_one e true
  have hval : ∀ (i : Fin 2) (j : Fin 3) (hj : a (cutIntervalEndpoint i) = cutVertex j),
      intervalEndpointValues M
        (CategoryTheory.Sheaf.H.equiv₀ (intervalSequence M).X₃ isTerminalTop z) i = v j := by
    intro i j hj
    have hat : a (cutIntervalEndpoint i) ∉ cutCircleOpenEdges := by
      rw [hj]; exact cutVertex_not_mem_openEdges j
    refine (congrArg (closedComplementValue cutIntervalInterior M (cutIntervalEndpoint i)
      (cutIntervalEndpoint_not_mem i)) e1).trans ?_
    refine (closedComplementValue_pushforward cutCircleOpenEdges M a (circleEdgeVertexMap M e)
      (circleEdgeVertexMap_comm M e) (cutIntervalEndpoint i) (cutIntervalEndpoint_not_mem i)
      hat _).trans ?_
    refine (closedComplementValue_congr cutCircleOpenEdges M hj hat
      (cutVertex_not_mem_openEdges j) _).trans ?_
    exact circleVertexValues_class M v j
  exact congrArg₂ (· - ·) (hval 1 (e + 1) hv1) (hval 0 e hv0)

/-! ## The circle coordinate -/

/-- The sum of the three arc coordinates. -/
def circleSum (M : AddCommGrpCat.{0}) : CategoryTheory.Sheaf.H.{0} (circleArcs M) 1 →+ M :=
  ∑ e : Fin 3, (Pi.evalAddMonoidHom (fun _ : Fin 3 => (M : Type)) e).comp (circleArcCoordinates M)

theorem circleSum_apply (M : AddCommGrpCat.{0}) (z : CategoryTheory.Sheaf.H.{0} (circleArcs M) 1) :
    circleSum M z = ∑ e, circleArcCoordinates M z e := by
  simp [circleSum]

/-- The sum of the coordinates of the class of one arc is its interval coordinate. -/
theorem circleSum_ι (M : AddCommGrpCat.{0}) (e : Fin 3)
    (y : CategoryTheory.Sheaf.H.{0} (arcInteriorSheaf e true M) 1) :
    circleSum M (CategoryTheory.Sheaf.H.map (circleArcι M e) 1 y) = arcInteriorCohomology e true M y := by
  refine (circleSum_apply M _).trans ?_
  refine (Finset.sum_eq_single e (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ e) h)).trans ?_
  · exact (circleArcCoordinates_ι M e b y).trans (if_neg (Ne.symm hb))
  · exact (circleArcCoordinates_ι M e e y).trans (if_pos rfl)

theorem circleSum_surjective (M : AddCommGrpCat.{0}) : Function.Surjective (circleSum M) := by
  intro m
  refine ⟨CategoryTheory.Sheaf.H.map (circleArcι M 0) 1 ((arcInteriorCohomology 0 true M).symm m), ?_⟩
  exact (circleSum_ι M 0 _).trans (AddEquiv.apply_symm_apply _ _)

/-- The image of the connecting map from the vertex classes is the kernel of the sum of the arc
coordinates: the cyclic differences of the vertex values. -/
theorem circleBoundary_range (M : AddCommGrpCat.{0}) :
    @Eq (AddSubgroup (CategoryTheory.Sheaf.H.{0} (circleArcs M) 1))
      (cohomologyBoundary (circleSequence_shortExact M) 0).range (circleSum M).ker := by
  have hcyc : ∀ v : Fin 3 → M, ∑ e : Fin 3, (v (e + 1) - v e) = 0 := by
    intro v
    rw [Fin.sum_univ_three]
    have h0 : (0 : Fin 3) + 1 = 1 := rfl
    have h1 : (1 : Fin 3) + 1 = 2 := rfl
    have h2 : (2 : Fin 3) + 1 = 0 := rfl
    rw [h0, h1, h2]
    abel
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := circleVertexClass_surjective M x
    exact AddMonoidHom.mem_ker.mpr ((circleSum_apply M _).trans
      ((Finset.sum_congr rfl fun e _ => circleArcCoordinates_boundary M v e).trans (hcyc v)))
  · intro hz
    have hz' : ∑ e, circleArcCoordinates M z e = 0 := (circleSum_apply M z).symm.trans hz
    rw [Fin.sum_univ_three] at hz'
    let w := circleArcCoordinates M z
    let v : Fin 3 → M := ![0, w 0, w 0 + w 1]
    refine ⟨circleVertexClass M v, (circleArcCoordinates_bijective M).1 ?_⟩
    funext e
    refine (circleArcCoordinates_boundary M v e).trans ?_
    fin_cases e
    · change w 0 - 0 = w 0; abel
    · change w 0 + w 1 - w 0 = w 1; abel
    · change (0 : M) - (w 0 + w 1) = w 2
      change w 0 + w 1 + w 2 = 0 at hz'
      rw [zero_sub, eq_neg_of_add_eq_zero_right hz']

/-- The arc counits are onto `H¹` of the constant perimeter sheaf. -/
theorem circleArcMap_cohomology_surjective (M : AddCommGrpCat.{0})
    (z : CategoryTheory.Sheaf.H.{0} (cellConstant (TopCat.of CutCircle) M) 1) :
    ∃ w : CategoryTheory.Sheaf.H.{0} (circleArcs M) 1,
      CategoryTheory.Sheaf.H.map (circleArcMap M) 1 w = z :=
  cohomologyMap_f_surjective (circleSequence_shortExact M) 1 (circleVertexSheaf_vanishing M 1 one_pos) z

/-- The kernel of the arc counits on `H¹` is the kernel of the sum of the arc coordinates. -/
theorem circleArcMap_cohomology_ker (M : AddCommGrpCat.{0}) :
    @Eq (AddSubgroup (CategoryTheory.Sheaf.H.{0} (circleArcs M) 1))
      (CategoryTheory.Sheaf.H.map (circleArcMap M) 1).ker (circleSum M).ker :=
  (cohomologyBoundary_range_eq_ker (circleSequence_shortExact M) 0).symm.trans (circleBoundary_range M)

/-- The circle coordinate as an additive map: the sum of the arc coordinates of any lift to the
arc sheaves. -/
def circleCoordinate (M : AddCommGrpCat.{0}) :
    CategoryTheory.Sheaf.H.{0} (cellConstant (TopCat.of CutCircle) M) 1 →+ M :=
  AddMonoidHom.liftOfSurjective (CategoryTheory.Sheaf.H.map (circleArcMap M) 1)
    (fun z => circleArcMap_cohomology_surjective M z) ⟨circleSum M, (circleArcMap_cohomology_ker M).le⟩

theorem circleCoordinate_arcs (M : AddCommGrpCat.{0})
    (z : CategoryTheory.Sheaf.H.{0} (circleArcs M) 1) :
    circleCoordinate M (CategoryTheory.Sheaf.H.map (circleArcMap M) 1 z) = circleSum M z :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z

theorem circleCoordinate_bijective (M : AddCommGrpCat.{0}) :
    Function.Bijective (circleCoordinate M) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, rfl⟩ := circleArcMap_cohomology_surjective M y
    have hz : z ∈ (circleSum M).ker := (circleCoordinate_arcs M z).symm.trans hy
    rw [← circleArcMap_cohomology_ker] at hz
    exact hz
  · intro m
    obtain ⟨z, hz⟩ := circleSum_surjective M m
    exact ⟨_, (circleCoordinate_arcs M z).trans hz⟩

/-- The first cohomology of the constant sheaf on the perimeter, with the coordinate in which
each positively oriented edge has coordinate one. -/
def circleCohomology (M : AddCommGrpCat.{0}) :
    CategoryTheory.Sheaf.H.{0} (cellConstant (TopCat.of CutCircle) M) 1 ≃+ M :=
  AddEquiv.ofBijective (circleCoordinate M) (circleCoordinate_bijective M)

/-- The circle coordinate of the image of a class of the arc sheaves is the sum of its arc
coordinates. -/
theorem circleCohomology_arcs (M : AddCommGrpCat.{0})
    (z : CategoryTheory.Sheaf.H.{0} (circleArcs M) 1) :
    circleCohomology M (CategoryTheory.Sheaf.H.map (circleArcMap M) 1 z) = circleSum M z :=
  circleCoordinate_arcs M z

/-- The positively oriented arc transfer. -/
theorem orientedArc_transfer_true (e : Fin 3) (M : AddCommGrpCat.{0}) (m : M) :
    circleCohomology M (CategoryTheory.Sheaf.H.map (arcToCircle e true M) 1
      ((arcInteriorCohomology e true M).symm m)) = m := by
  have h : arcToCircle e true M = circleArcι M e ≫ circleArcMap M :=
    (biproduct.ι_desc (fun e => arcToCircle e true M) e).symm
  have h2 : CategoryTheory.Sheaf.H.map (arcToCircle e true M) 1
      ((arcInteriorCohomology e true M).symm m) = CategoryTheory.Sheaf.H.map (circleArcMap M) 1
        (CategoryTheory.Sheaf.H.map (circleArcι M e) 1 ((arcInteriorCohomology e true M).symm m)) :=
    (congrArg (fun φ => CategoryTheory.Sheaf.H.map φ 1 ((arcInteriorCohomology e true M).symm m)) h).trans
      (cohomologyMap_comp _ _ 1 _)
  exact (congrArg (circleCohomology M) h2).trans ((circleCohomology_arcs M _).trans
    ((circleSum_ι M e _).trans (AddEquiv.apply_symm_apply _ _)))

/-! ## Reversal of the interval -/

/-- The reflection of the interval is an involution. -/
theorem cutIntervalReflection_apply_apply (t : CutInterval) :
    cutIntervalReflection (cutIntervalReflection t) = t :=
  unitInterval.symm_symm t

/-- The reflection preserves the interior of the interval. -/
theorem cutIntervalReflection_mem_iff (t : CutInterval) :
    cutIntervalReflection t ∈ cutIntervalInterior ↔ t ∈ cutIntervalInterior := by
  change 0 < ((unitInterval.symm t : CutInterval) : ℝ) ∧ ((unitInterval.symm t : CutInterval) : ℝ) < 1 ↔
    0 < (t : ℝ) ∧ (t : ℝ) < 1
  rw [unitInterval.coe_symm_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The reflection exchanges the endpoints. -/
theorem cutIntervalReflection_endpoint (i : Fin 2) :
    cutIntervalReflection (cutIntervalEndpoint i) = cutIntervalEndpoint (1 - i) := by
  fin_cases i
  · exact unitInterval.symm_zero
  · exact unitInterval.symm_one

/-- The interval sequence pushed forward along the reflection. -/
abbrev reflectedIntervalSequence (M : AddCommGrpCat.{0}) :=
  (intervalSequence M).map (TopCat.Sheaf.pushforward AddCommGrpCat.{0} cutIntervalReflection)

theorem reflectedIntervalSequence_shortExact (M : AddCommGrpCat.{0}) :
    (reflectedIntervalSequence M).ShortExact :=
  TopCat.FiniteClosedPushforward.pushforward_shortExact cutIntervalReflection
    cutIntervalReflection_isClosedEmbedding.isClosedMap
    (closedEmbedding_finite_fibres _ cutIntervalReflection_isClosedEmbedding)
    _ (closedComplementSequence_shortExact cutIntervalInterior _)

/-- The restriction of constant interval sheaves along the reflection. -/
abbrev reflectionRestriction (M : AddCommGrpCat.{0}) :
    cellConstant (TopCat.of CutInterval) M ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} cutIntervalReflection).obj
        (cellConstant (TopCat.of CutInterval) M) :=
  TopCat.ConstantSheaf.pushforwardHom M cutIntervalReflection

/-- The restriction of constant interval sheaves along the reflection is an isomorphism. -/
theorem reflectionRestriction_isIso (M : AddCommGrpCat.{0}) : IsIso (reflectionRestriction M) := by
  have hst : ∀ x : TopCat.of CutInterval, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (reflectionRestriction M).hom) := by
    intro x
    obtain ⟨y, rfl⟩ : ∃ y, cutIntervalReflection y = x :=
      ⟨cutIntervalReflection x, cutIntervalReflection_apply_apply x⟩
    exact pushforwardHom_stalk_isIso cutIntervalReflection
      cutIntervalReflection_isClosedEmbedding.isInducing M y
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst

/-- The interior extension followed by restriction along the reflection and the reflected
endpoint restriction vanishes. -/
theorem reflection_condition (M : AddCommGrpCat.{0}) :
    (intervalSequence M).f ≫ reflectionRestriction M ≫ (reflectedIntervalSequence M).g = 0 := by
  apply sheafHom_eq_zero_of_stalk
  intro t
  change (stalkAt t).map ((intervalSequence M).f ≫ reflectionRestriction M ≫
    (reflectedIntervalSequence M).g) = 0
  rw [(stalkAt t).map_comp]
  by_cases ht : t ∈ cutIntervalInterior
  · obtain ⟨y, rfl⟩ : ∃ y, cutIntervalReflection y = t :=
      ⟨cutIntervalReflection t, cutIntervalReflection_apply_apply t⟩
    have hy : y ∈ cutIntervalInterior := (cutIntervalReflection_mem_iff y).mp ht
    exact (pushforward_stalk_isZero_of_image cutIntervalReflection
      cutIntervalReflection_isClosedEmbedding _ y (intervalSequence_X₃_stalk M y hy)).eq_of_tgt _ _
  · exact (openExtension_stalk_outside cutIntervalInterior _ t ht).eq_of_src _ _

/-- The reflection of the interior extension of the interval. -/
def reflectionInterior (M : AddCommGrpCat.{0}) :
    (intervalSequence M).X₁ ⟶ (reflectedIntervalSequence M).X₁ :=
  ((reflectedIntervalSequence_shortExact M).fIsKernel.lift
    (KernelFork.ofι ((intervalSequence M).f ≫ reflectionRestriction M)
      ((Category.assoc _ _ _).trans (reflection_condition M))))

theorem reflectionInterior_comm (M : AddCommGrpCat.{0}) :
    reflectionInterior M ≫ (reflectedIntervalSequence M).f =
      (intervalSequence M).f ≫ reflectionRestriction M :=
  (reflectedIntervalSequence_shortExact M).fIsKernel.fac _ WalkingParallelPair.zero

/-- The reflection of the endpoint sheaf of the interval. -/
def reflectionEndpoints (M : AddCommGrpCat.{0}) :
    (intervalSequence M).X₃ ⟶ (reflectedIntervalSequence M).X₃ :=
  (CokernelCofork.IsColimit.desc' (closedComplementSequence_shortExact cutIntervalInterior
    (cellConstant (TopCat.of CutInterval) M)).gIsCokernel
    (reflectionRestriction M ≫ (reflectedIntervalSequence M).g) (reflection_condition M)).1

theorem reflectionEndpoints_comm (M : AddCommGrpCat.{0}) :
    (intervalSequence M).g ≫ reflectionEndpoints M =
      reflectionRestriction M ≫ (reflectedIntervalSequence M).g :=
  (CokernelCofork.IsColimit.desc' (closedComplementSequence_shortExact cutIntervalInterior
    (cellConstant (TopCat.of CutInterval) M)).gIsCokernel
    (reflectionRestriction M ≫ (reflectedIntervalSequence M).g) (reflection_condition M)).2

/-- The reflection of the interval as a morphism of short exact sequences. -/
def intervalReflection (M : AddCommGrpCat.{0}) :
    intervalSequence M ⟶ reflectedIntervalSequence M where
  τ₁ := reflectionInterior M
  τ₂ := reflectionRestriction M
  τ₃ := reflectionEndpoints M
  comm₁₂ := reflectionInterior_comm M
  comm₂₃ := (reflectionEndpoints_comm M).symm

/-- The endpoint values of the endpoint class with prescribed values. -/
theorem intervalEndpointValues_class (M : AddCommGrpCat.{0}) (b : Fin 2 → M) :
    intervalEndpointValues M (CategoryTheory.Sheaf.H.equiv₀ (intervalSequence M).X₃ isTerminalTop
      (intervalEndpointClass M b)) = b := by
  change intervalEndpointValues M ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop)
    ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm ((intervalEndpointEquiv M).symm b))) = b
  rw [AddEquiv.apply_symm_apply]
  exact (intervalEndpointEquiv M).apply_symm_apply b

/-- The reflection exchanges the two endpoint values of an endpoint class. -/
theorem intervalReflection_endpointClass (M : AddCommGrpCat.{0}) (b : Fin 2 → M) :
    TopCat.FiniteClosedPushforward.cohomologyEquiv cutIntervalReflection
        cutIntervalReflection_isClosedEmbedding.isClosedMap
        (closedEmbedding_finite_fibres _ cutIntervalReflection_isClosedEmbedding)
        (intervalSequence M).X₃ 0
        (CategoryTheory.Sheaf.H.map (reflectionEndpoints M) 0 (intervalEndpointClass M b)) =
      intervalEndpointClass M (fun i => b (1 - i)) := by
  let ha := cutIntervalReflection_isClosedEmbedding.isClosedMap
  let hfin := closedEmbedding_finite_fibres _ cutIntervalReflection_isClosedEmbedding
  let w := CategoryTheory.Sheaf.H.map (reflectionEndpoints M) 0 (intervalEndpointClass M b)
  let z := TopCat.FiniteClosedPushforward.cohomologyEquiv cutIntervalReflection ha hfin
    (intervalSequence M).X₃ 0 w
  change z = _
  refine (intervalEndpointClass_values M z).symm.trans (congrArg (intervalEndpointClass M) ?_)
  have e1 : CategoryTheory.Sheaf.H.equiv₀ (intervalSequence M).X₃ isTerminalTop z =
      (reflectionEndpoints M).hom.app (op ⊤)
        (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop (intervalEndpointClass M b)) :=
    (cohomologyEquiv_equiv₀ cutIntervalReflection ha hfin _ w).trans
      (CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop (reflectionEndpoints M) _).symm
  funext i
  refine (congrArg (closedComplementValue cutIntervalInterior M (cutIntervalEndpoint i)
    (cutIntervalEndpoint_not_mem i)) e1).trans ?_
  have hat : cutIntervalReflection (cutIntervalEndpoint i) ∉ cutIntervalInterior := by
    rw [cutIntervalReflection_endpoint]; exact cutIntervalEndpoint_not_mem _
  refine (closedComplementValue_pushforward cutIntervalInterior M cutIntervalReflection
    (reflectionEndpoints M) (reflectionEndpoints_comm M) (cutIntervalEndpoint i)
    (cutIntervalEndpoint_not_mem i) hat _).trans ?_
  refine (closedComplementValue_congr cutIntervalInterior M (cutIntervalReflection_endpoint i) hat
    (cutIntervalEndpoint_not_mem _) _).trans ?_
  exact congrFun (intervalEndpointValues_class M b) (1 - i)

/-- Reversing the interval negates its endpoint-difference coordinate. -/
theorem intervalReflection_sign (M : AddCommGrpCat.{0})
    (y : CategoryTheory.Sheaf.H.{0} (cellInteriorExtension cutIntervalInterior M) 1) :
    intervalInteriorCohomology M (TopCat.FiniteClosedPushforward.cohomologyEquiv
        cutIntervalReflection cutIntervalReflection_isClosedEmbedding.isClosedMap
        (closedEmbedding_finite_fibres _ cutIntervalReflection_isClosedEmbedding)
        (intervalSequence M).X₁ 1 (CategoryTheory.Sheaf.H.map (reflectionInterior M) 1 y)) =
      -intervalInteriorCohomology M y := by
  obtain ⟨b, rfl⟩ := intervalBoundaryMap_surjective M y
  let hS := closedComplementSequence_shortExact cutIntervalInterior
    (cellConstant (TopCat.of CutInterval) M)
  have n1 := cohomologyBoundary_natural hS (reflectedIntervalSequence_shortExact M)
    (intervalReflection M) 0 (intervalEndpointClass M b)
  change intervalInteriorCohomology M (TopCat.FiniteClosedPushforward.cohomologyEquiv _ _ _ _ 1
    (CategoryTheory.Sheaf.H.map (intervalReflection M).τ₁ 1
      (cohomologyBoundary hS 0 (intervalEndpointClass M b)))) =
    -intervalInteriorCohomology M (cohomologyBoundary hS 0 (intervalEndpointClass M b))
  rw [← n1]
  refine (congrArg (intervalInteriorCohomology M) (cohomologyEquiv_boundary cutIntervalReflection
    cutIntervalReflection_isClosedEmbedding.isClosedMap
    (closedEmbedding_finite_fibres _ cutIntervalReflection_isClosedEmbedding) hS
    (reflectedIntervalSequence_shortExact M) 0 _)).trans ?_
  refine (congrArg (fun x => intervalInteriorCohomology M (cohomologyBoundary hS 0 x))
    (intervalReflection_endpointClass M b)).trans ?_
  refine (intervalInteriorCohomology_boundary M _).trans ?_
  refine Eq.trans ?_ (congrArg Neg.neg (intervalInteriorCohomology_boundary M b)).symm
  change b 0 - b 1 = -(b 1 - b 0)
  abel

/-! ## The reversed arcs -/

/-- The reversal of an arc sheaf: the pushforward along the positive edge of the reflection of
the interval interior extension. -/
def arcReversal (e : Fin 3) (M : AddCommGrpCat.{0}) :
    arcInteriorSheaf e true M ⟶ arcInteriorSheaf e false M :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e true)).map (reflectionInterior M)

/-- Reversal is compatible with the extension counits of the two orientations. -/
theorem arcReversal_comp_arcToCircle (e : Fin 3) (M : AddCommGrpCat.{0}) :
    arcReversal e M ≫ arcToCircle e false M = arcToCircle e true M := by
  have hρ := reflectionRestriction_isIso M
  have hρ' : IsIso ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e true)).map
      (reflectionRestriction M)) := Functor.map_isIso _ _
  apply arcInteriorSheaf_hom_ext' e true M
  rw [arcToCircle_comp_arcRestriction]
  apply (cancel_mono ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e true)).map
    (reflectionRestriction M))).mp
  have hcomp : arcRestriction e true M ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
      (arcMap e true)).map (reflectionRestriction M) = arcRestriction e false M :=
    TopCat.ConstantSheaf.pushforwardHom_comp M cutIntervalReflection (arcMap e true)
  have hP := arcToCircle_comp_arcRestriction e false M
  have hcomm : arcReversal e M ≫ arcInclusion e false M = arcInclusion e true M ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e true)).map (reflectionRestriction M) :=
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e true)).map_comp _ _).symm.trans
      ((congrArg (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e true)).map
        (reflectionInterior_comm M)).trans
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e true)).map_comp _ _))
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (fun φ => arcReversal e M ≫ arcToCircle e false M ≫ φ) hcomp).trans
      ((congrArg (fun φ => arcReversal e M ≫ φ) hP).trans hcomm)))

/-- The finite closed pushforward equivalences compose. -/
theorem cohomologyEquiv_comp {X Y Z : TopCat.{0}} [T2Space X] [T2Space Y] (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsClosedMap f) (hff : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite)
    (hg : IsClosedMap g) (hgf : ∀ z : Z, (g ⁻¹' ({z} : Set Z)).Finite)
    (hfg : IsClosedMap (f ≫ g)) (hfgf : ∀ z : Z, ((f ≫ g) ⁻¹' ({z} : Set Z)).Finite)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) (n : ℕ)
    (w : CategoryTheory.Sheaf.H.{0} ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (f ≫ g)).obj F) n) :
    TopCat.FiniteClosedPushforward.cohomologyEquiv (f ≫ g) hfg hfgf F n w =
      TopCat.FiniteClosedPushforward.cohomologyEquiv f hf hff F n
        (TopCat.FiniteClosedPushforward.cohomologyEquiv g hg hgf
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj F) n w) := by
  apply (TopCat.FiniteClosedPushforward.cohomologyEquiv (f ≫ g) hfg hfgf F n).symm.injective
  rw [AddEquiv.symm_apply_apply, TopCat.FiniteClosedPushforward.cohomologyEquiv_symm_apply,
    ← TopCat.FiniteClosedPushforward.cohomologyForward_comp f g hf hff hg hgf hfg hfgf,
    TopCat.FiniteClosedPushforward.cohomologyForward_equiv]
  exact (TopCat.FiniteClosedPushforward.cohomologyForward_equiv g hg hgf
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj F) n w).symm

/-- Reversal negates the arc coordinate. -/
theorem arcReversal_coordinate (e : Fin 3) (M : AddCommGrpCat.{0})
    (y : CategoryTheory.Sheaf.H.{0} (arcInteriorSheaf e true M) 1) :
    arcInteriorCohomology e false M (CategoryTheory.Sheaf.H.map (arcReversal e M) 1 y) =
      -arcInteriorCohomology e true M y := by
  let hr := cutIntervalReflection_isClosedEmbedding.isClosedMap
  let hrf := closedEmbedding_finite_fibres _ cutIntervalReflection_isClosedEmbedding
  let ha := (orientedCutArc_isClosedEmbedding e true).isClosedMap
  let haf := closedEmbedding_finite_fibres (arcMap e true) (orientedCutArc_isClosedEmbedding e true)
  have h1 := cohomologyEquiv_comp cutIntervalReflection (arcMap e true) hr hrf ha haf
    (orientedCutArc_isClosedEmbedding e false).isClosedMap
    (closedEmbedding_finite_fibres (arcMap e false) (orientedCutArc_isClosedEmbedding e false))
    (cellInteriorExtension cutIntervalInterior M) 1
    (CategoryTheory.Sheaf.H.map (arcReversal e M) 1 y)
  have h2 := TopCat.FiniteClosedPushforward.cohomologyEquiv_naturality (arcMap e true) ha haf
    (reflectionInterior M) 1 y
  change intervalInteriorCohomology M (TopCat.FiniteClosedPushforward.cohomologyEquiv
    (cutIntervalReflection ≫ arcMap e true) _ _ (cellInteriorExtension cutIntervalInterior M) 1
      (CategoryTheory.Sheaf.H.map (arcReversal e M) 1 y)) = _
  rw [h1]
  refine (congrArg (fun x => intervalInteriorCohomology M (TopCat.FiniteClosedPushforward.cohomologyEquiv
    cutIntervalReflection hr hrf (cellInteriorExtension cutIntervalInterior M) 1 x)) h2).trans ?_
  exact intervalReflection_sign M _

/-- The oriented arc transfer: the extension counit of an oriented arc sends the interval
coordinate `m` to the circle coordinate `m` if the arc follows the cyclic order and `-m`
otherwise. -/
theorem orientedArc_transfer (e : Fin 3) (positive : Bool) (M : AddCommGrpCat.{0}) (m : M) :
    circleCohomology M (CategoryTheory.Sheaf.H.map (arcToCircle e positive M) 1
      ((arcInteriorCohomology e positive M).symm m)) = if positive then m else -m := by
  cases positive
  · let y := (arcInteriorCohomology e true M).symm (-m)
    have hy : CategoryTheory.Sheaf.H.map (arcReversal e M) 1 y =
        (arcInteriorCohomology e false M).symm m := by
      apply (arcInteriorCohomology e false M).injective
      exact (arcReversal_coordinate e M y).trans ((congrArg Neg.neg
        ((arcInteriorCohomology e true M).apply_symm_apply (-m))).trans
          ((neg_neg m).trans ((arcInteriorCohomology e false M).apply_symm_apply m).symm))
    have h2 : CategoryTheory.Sheaf.H.map (arcToCircle e false M) 1
        ((arcInteriorCohomology e false M).symm m) =
        CategoryTheory.Sheaf.H.map (arcToCircle e true M) 1 y :=
      (congrArg (CategoryTheory.Sheaf.H.map (arcToCircle e false M) 1) hy.symm).trans
        ((cohomologyMap_comp _ _ 1 y).symm.trans
          (congrArg (fun φ => CategoryTheory.Sheaf.H.map φ 1 y) (arcReversal_comp_arcToCircle e M)))
    exact (congrArg (circleCohomology M) h2).trans (orientedArc_transfer_true e M (-m))
  · exact orientedArc_transfer_true e M m

/-! ## Coefficient naturality and vanishing on the perimeter -/

/-- The canonical map from a constant sheaf to the pushforward of a constant sheaf is natural in
the coefficient group. -/
theorem pushforwardHom_coefficient {Y X : TopCat.{0}} (a : Y ⟶ X) {M N : AddCommGrpCat.{0}}
    (f : M ⟶ N) :
    cellConstantMap X f ≫ TopCat.ConstantSheaf.pushforwardHom N a =
      TopCat.ConstantSheaf.pushforwardHom M a ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).map (cellConstantMap Y f) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply CategoryTheory.sheafify_hom_ext (Opens.grothendieckTopology X) _ _
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} a).obj (cellConstant Y N)).property
  have hX := toSheafify_naturality (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).map f)
  have hY := toSheafify_naturality (Opens.grothendieckTopology Y) ((Functor.const (Opens Y)ᵒᵖ).map f)
  have hN := TopCat.ConstantSheaf.unit_pushforwardHom N a
  have hM := TopCat.ConstantSheaf.unit_pushforwardHom M a
  change TopCat.ConstantSheaf.unit X M ≫ (cellConstantMap X f).hom ≫
      (TopCat.ConstantSheaf.pushforwardHom N a).hom =
    TopCat.ConstantSheaf.unit X M ≫ (TopCat.ConstantSheaf.pushforwardHom M a).hom ≫
      (TopCat.Presheaf.pushforward AddCommGrpCat.{0} a).map (cellConstantMap Y f).hom
  have e1 : TopCat.ConstantSheaf.unit X M ≫ (cellConstantMap X f).hom =
      (Functor.const (Opens X)ᵒᵖ).map f ≫ TopCat.ConstantSheaf.unit X N := hX.symm
  have e2 : (Functor.const (Opens X)ᵒᵖ).map f ≫ TopCat.ConstantSheaf.rawPushforwardHom N a =
      TopCat.ConstantSheaf.rawPushforwardHom M a ≫
        (TopCat.Presheaf.pushforward AddCommGrpCat.{0} a).map ((Functor.const (Opens Y)ᵒᵖ).map f) :=
    rfl
  have e3 : TopCat.ConstantSheaf.unit Y M ≫ (cellConstantMap Y f).hom =
      (Functor.const (Opens Y)ᵒᵖ).map f ≫ TopCat.ConstantSheaf.unit Y N := hY.symm
  let P := TopCat.Presheaf.pushforward AddCommGrpCat.{0} a
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (TopCat.ConstantSheaf.pushforwardHom N a).hom) e1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((Functor.const (Opens X)ᵒᵖ).map f ≫ ·) hN).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ P.map (TopCat.ConstantSheaf.unit Y N)) e2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (TopCat.ConstantSheaf.rawPushforwardHom M a ≫ ·) (P.map_comp _ _).symm).trans ?_
  refine (congrArg (fun φ => TopCat.ConstantSheaf.rawPushforwardHom M a ≫ P.map φ) e3.symm).trans ?_
  refine (congrArg (TopCat.ConstantSheaf.rawPushforwardHom M a ≫ ·) (P.map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ P.map (cellConstantMap Y f).hom) hM.symm).trans ?_
  exact Category.assoc _ _ _

/-- The coefficient map on an arc sheaf. -/
def arcCoefficientMap (e : Fin 3) (positive : Bool) {M N : AddCommGrpCat.{0}} (f : M ⟶ N) :
    arcInteriorSheaf e positive M ⟶ arcInteriorSheaf e positive N :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).map
    (cellInteriorMap cutIntervalInterior f)

/-- Morphisms from an arc sheaf to a constant perimeter sheaf are determined by their
restriction to the arc. -/
theorem arcInteriorSheaf_hom_ext'' (e : Fin 3) (positive : Bool) {M N : AddCommGrpCat.{0}}
    {φ ψ : arcInteriorSheaf e positive M ⟶ cellConstant (TopCat.of CutCircle) N}
    (h : φ ≫ arcRestriction e positive N = ψ ≫ arcRestriction e positive N) : φ = ψ := by
  have := arcRestriction_restriction_isIso e positive N
  apply arcInteriorSheaf_hom_ext
  rw [← cancel_mono ((restriction (cutArcInterior e)).map (arcRestriction e positive N)),
    ← Functor.map_comp, ← Functor.map_comp, h]

/-- The arc counit is natural in the coefficient group. -/
theorem arcToCircle_natural (e : Fin 3) (positive : Bool) {M N : AddCommGrpCat.{0}} (f : M ⟶ N) :
    arcCoefficientMap e positive f ≫ arcToCircle e positive N =
      arcToCircle e positive M ≫ cellConstantMap (TopCat.of CutCircle) f := by
  apply arcInteriorSheaf_hom_ext'' e positive
  have h1 := (closedComplementSequenceMap cutIntervalInterior
    (cellConstantMap (TopCat.of CutInterval) f)).comm₁₂
  have h2 : arcCoefficientMap e positive f ≫ arcInclusion e positive N =
      arcInclusion e positive M ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (arcMap e positive)).map (cellConstantMap (TopCat.of CutInterval) f) :=
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).map_comp _ _).symm.trans
      ((congrArg (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).map h1).trans
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).map_comp _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (arcCoefficientMap e positive f ≫ ·)
    (arcToCircle_comp_arcRestriction e positive N)).trans (h2.trans ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (arcToCircle e positive M ≫ ·)
    (pushforwardHom_coefficient (arcMap e positive) f)).symm
  exact (congrArg (· ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e positive)).map
    (cellConstantMap (TopCat.of CutInterval) f)) (arcToCircle_comp_arcRestriction e positive M)).symm.trans
    (Category.assoc _ _ _)

/-- The coefficient map on the sum of the arc sheaves. -/
def circleArcsMap {M N : AddCommGrpCat.{0}} (f : M ⟶ N) : circleArcs M ⟶ circleArcs N :=
  biproduct.map fun e => arcCoefficientMap e true f

theorem circleArcι_comp_circleArcMap (M : AddCommGrpCat.{0}) (e : Fin 3) :
    circleArcι M e ≫ circleArcMap M = arcToCircle e true M :=
  biproduct.ι_desc _ _

theorem circleArcι_comp_circleArcsMap {M N : AddCommGrpCat.{0}} (f : M ⟶ N) (e : Fin 3) :
    circleArcι M e ≫ circleArcsMap f = arcCoefficientMap e true f ≫ circleArcι N e := by
  unfold circleArcι circleArcsMap
  exact biproduct.ι_map _ _

theorem circleArcsMap_comp {M N : AddCommGrpCat.{0}} (f : M ⟶ N) :
    circleArcsMap f ≫ circleArcMap N = circleArcMap M ≫ cellConstantMap (TopCat.of CutCircle) f := by
  apply biproduct.hom_ext'
  intro e
  have h1 : circleArcι M e ≫ circleArcsMap f ≫ circleArcMap N = arcCoefficientMap e true f ≫
      arcToCircle e true N :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ circleArcMap N)
      (circleArcι_comp_circleArcsMap f e)).trans ((Category.assoc _ _ _).trans
        (congrArg (arcCoefficientMap e true f ≫ ·) (circleArcι_comp_circleArcMap N e))))
  have h2 : circleArcι M e ≫ circleArcMap M ≫ cellConstantMap (TopCat.of CutCircle) f =
      arcToCircle e true M ≫ cellConstantMap (TopCat.of CutCircle) f :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ cellConstantMap (TopCat.of CutCircle) f)
      (circleArcι_comp_circleArcMap M e))
  exact h1.trans ((arcToCircle_natural e true f).trans h2.symm)

/-- The coefficient map of vertex sequences of the perimeter. -/
def circleSequenceMap {M N : AddCommGrpCat.{0}} (f : M ⟶ N) :
    circleSequence M ⟶ circleSequence N where
  τ₁ := circleArcsMap f
  τ₂ := cellConstantMap (TopCat.of CutCircle) f
  τ₃ := (closedComplementSequenceMap cutCircleOpenEdges (cellConstantMap (TopCat.of CutCircle) f)).τ₃
  comm₁₂ := circleArcsMap_comp f
  comm₂₃ := (closedComplementSequenceMap cutCircleOpenEdges
    (cellConstantMap (TopCat.of CutCircle) f)).comm₂₃

/-- The arc coordinates are natural in the coefficient group. -/
theorem arcInteriorCohomology_natural (e : Fin 3) (positive : Bool) {M N : AddCommGrpCat.{0}}
    (f : M ⟶ N) (y : CategoryTheory.Sheaf.H.{0} (arcInteriorSheaf e positive M) 1) :
    arcInteriorCohomology e positive N (CategoryTheory.Sheaf.H.map (arcCoefficientMap e positive f) 1 y) =
      f (arcInteriorCohomology e positive M y) := by
  exact (congrArg (intervalInteriorCohomology N)
    (TopCat.FiniteClosedPushforward.cohomologyEquiv_naturality (arcMap e positive)
      (orientedCutArc_isClosedEmbedding e positive).isClosedMap
      (closedEmbedding_finite_fibres (arcMap e positive) (orientedCutArc_isClosedEmbedding e positive))
      (cellInteriorMap cutIntervalInterior f) 1 y)).trans (intervalInteriorCohomology_natural f _)

/-- The sum of the arc coordinates is natural in the coefficient group. -/
theorem circleArcsMap_comp_circleArcπ {M N : AddCommGrpCat.{0}} (f : M ⟶ N) (e : Fin 3) :
    circleArcsMap f ≫ circleArcπ N e = circleArcπ M e ≫ arcCoefficientMap e true f := by
  unfold circleArcπ circleArcsMap
  exact biproduct.map_π _ e

theorem circleArcCoordinates_natural {M N : AddCommGrpCat.{0}} (f : M ⟶ N)
    (z : CategoryTheory.Sheaf.H.{0} (circleArcs M) 1) (e : Fin 3) :
    circleArcCoordinates N (CategoryTheory.Sheaf.H.map (circleArcsMap f) 1 z) e =
      f (circleArcCoordinates M z e) := by
  have h2 : CategoryTheory.Sheaf.H.map (circleArcπ N e) 1
      (CategoryTheory.Sheaf.H.map (circleArcsMap f) 1 z) =
      CategoryTheory.Sheaf.H.map (arcCoefficientMap e true f) 1
        (CategoryTheory.Sheaf.H.map (circleArcπ M e) 1 z) :=
    (cohomologyMap_comp _ _ 1 z).symm.trans
      ((congrArg (fun φ => CategoryTheory.Sheaf.H.map φ 1 z)
        (circleArcsMap_comp_circleArcπ f e)).trans (cohomologyMap_comp _ _ 1 z))
  exact (congrArg (arcInteriorCohomology e true N) h2).trans
    (arcInteriorCohomology_natural e true f _)

/-- The sum of the arc coordinates is natural in the coefficient group. -/
theorem circleSum_natural {M N : AddCommGrpCat.{0}} (f : M ⟶ N)
    (z : CategoryTheory.Sheaf.H.{0} (circleArcs M) 1) :
    circleSum N (CategoryTheory.Sheaf.H.map (circleArcsMap f) 1 z) = f (circleSum M z) :=
  (circleSum_apply N _).trans ((Finset.sum_congr rfl fun e _ =>
    circleArcCoordinates_natural f z e).trans ((map_sum (ConcreteCategory.hom f) _ _).symm.trans
      (congrArg f (circleSum_apply M z)).symm))

/-- Naturality of the circle coordinate, for a class with a given lift to the arc sheaves. -/
theorem circleCohomology_natural_of_lift {M N : AddCommGrpCat.{0}} (f : M ⟶ N)
    (z : CategoryTheory.Sheaf.H.{0} (cellConstant (TopCat.of CutCircle) M) 1)
    (w : CategoryTheory.Sheaf.H.{0} (circleArcs M) 1)
    (hw : CategoryTheory.Sheaf.H.map (circleArcMap M) 1 w = z) :
    circleCohomology N (CategoryTheory.Sheaf.H.map (cellConstantMap (TopCat.of CutCircle) f) 1 z) =
      f (circleCohomology M z) := by
  have h : CategoryTheory.Sheaf.H.map (cellConstantMap (TopCat.of CutCircle) f) 1
      (CategoryTheory.Sheaf.H.map (circleArcMap M) 1 w) =
      CategoryTheory.Sheaf.H.map (circleArcMap N) 1 (CategoryTheory.Sheaf.H.map (circleArcsMap f) 1 w) :=
    (cohomologyMap_comp (circleArcMap M) (cellConstantMap (TopCat.of CutCircle) f) 1 w).symm.trans
      ((congrArg (fun φ => CategoryTheory.Sheaf.H.map φ 1 w) (circleArcsMap_comp f).symm).trans
        (cohomologyMap_comp (circleArcsMap f) (circleArcMap N) 1 w))
  refine (congrArg (fun z => circleCohomology N
    (CategoryTheory.Sheaf.H.map (cellConstantMap (TopCat.of CutCircle) f) 1 z)) hw.symm).trans ?_
  refine (congrArg (circleCohomology N) h).trans ?_
  refine (circleCohomology_arcs N _).trans ?_
  refine (circleSum_natural f w).trans ?_
  exact congrArg f ((circleCohomology_arcs M w).symm.trans (congrArg (circleCohomology M) hw))

/-- The circle coordinate is natural in the coefficient group. -/
theorem circleCohomology_natural {M N : AddCommGrpCat.{0}} (f : M ⟶ N)
    (z : CategoryTheory.Sheaf.H.{0} (cellConstant (TopCat.of CutCircle) M) 1) :
    circleCohomology N (CategoryTheory.Sheaf.H.map (cellConstantMap (TopCat.of CutCircle) f) 1 z) =
      f (circleCohomology M z) :=
  circleCohomology_natural_of_lift f z _ (circleArcMap_cohomology_surjective M z).choose_spec

/-- The constant sheaf on the perimeter has no cohomology above degree one. -/
theorem circleCohomology_vanishing (M : AddCommGrpCat.{0}) (n : ℕ) (hn : 1 < n) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (cellConstant (TopCat.of CutCircle) M) n) := by
  have h3 := circleVertexSheaf_vanishing M n (by omega)
  have h1 := circleArcs_vanishing M n hn
  constructor
  intro y y'
  have hz : ∀ y : CategoryTheory.Sheaf.H.{0} (cellConstant (TopCat.of CutCircle) M) n, y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := cohomology_exact_two (circleSequence_shortExact M) y
      (@Subsingleton.elim _ h3 _ _)
    exact hx.symm.trans ((congrArg (CategoryTheory.Sheaf.H.map (circleSequence M).f n)
      (@Subsingleton.elim _ h1 x 0)).trans (map_zero _))
  exact (hz y).trans (hz y').symm

/-! ## The disc -/

/-- The cohomology isomorphism induced by an isomorphism of sheaves. -/
def cohomologyIsoEquiv {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat.{0} X} (e : F ≅ G)
    (n : ℕ) : CategoryTheory.Sheaf.H.{0} F n ≃+ CategoryTheory.Sheaf.H.{0} G n where
  toFun := CategoryTheory.Sheaf.H.map e.hom n
  invFun := CategoryTheory.Sheaf.H.map e.inv n
  left_inv x := (cohomologyMap_comp _ _ n x).symm.trans
    ((congrArg (fun φ => CategoryTheory.Sheaf.H.map φ n x) e.hom_inv_id).trans (cohomologyMap_id n x))
  right_inv x := (cohomologyMap_comp _ _ n x).symm.trans
    ((congrArg (fun φ => CategoryTheory.Sheaf.H.map φ n x) e.inv_hom_id).trans (cohomologyMap_id n x))
  map_add' := map_add _

theorem cohomologyIsoEquiv_apply {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat.{0} X} (e : F ≅ G)
    (n : ℕ) (x : CategoryTheory.Sheaf.H.{0} F n) :
    cohomologyIsoEquiv e n x = CategoryTheory.Sheaf.H.map e.hom n x :=
  rfl

/-- A point of the triangle off its interior lies on the perimeter. -/
theorem cutDisc_mem_boundary (x : CutDisc) (hx : x ∉ cutDiscInterior) : ∃ i, x.val i = 0 := by
  by_contra h
  exact hx fun i => lt_of_le_of_ne (x.property.1 i) (fun h' => not_exists.mp h i h'.symm)

/-- The interior of the triangle misses the perimeter. -/
theorem cutDiscInterior_not_mem_range (x : CutDisc) (hx : x ∈ cutDiscInterior) :
    x ∉ Set.range cutBoundaryInclusion := by
  rintro ⟨c, rfl⟩
  obtain ⟨i, hi⟩ := c.property
  exact lt_irrefl _ (hi ▸ hx i)

/-- The boundary sequence of the triangle. -/
abbrev discSequence (M : AddCommGrpCat.{0}) :=
  closedComplementSequence cutDiscInterior (cellConstant (TopCat.of CutDisc) M)

theorem discSequence_shortExact (M : AddCommGrpCat.{0}) : (discSequence M).ShortExact :=
  closedComplementSequence_shortExact cutDiscInterior _

/-- Restriction of the constant triangle sheaf to the perimeter. -/
abbrev discBoundaryRestriction (M : AddCommGrpCat.{0}) :
    cellConstant (TopCat.of CutDisc) M ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} cutBoundaryInclusion).obj
        (cellConstant (TopCat.of CutCircle) M) :=
  TopCat.ConstantSheaf.pushforwardHom M cutBoundaryInclusion

theorem discBoundary_condition (M : AddCommGrpCat.{0}) :
    (discSequence M).f ≫ discBoundaryRestriction M = 0 := by
  apply sheafHom_eq_zero_of_stalk
  intro x
  change (stalkAt x).map ((discSequence M).f ≫ discBoundaryRestriction M) = 0
  refine ((stalkAt x).map_comp _ _).trans ?_
  by_cases hx : x ∈ cutDiscInterior
  · exact (pushforward_stalk_isZero_of_not_mem_range cutBoundaryInclusion
      cutBoundaryInclusion_closedEmbedding _ x (cutDiscInterior_not_mem_range x hx)).eq_of_tgt _ _
  · exact (openExtension_stalk_outside cutDiscInterior _ x hx).eq_of_src _ _

/-- The comparison of the closed-complement sheaf of the triangle with the pushforward of the
constant perimeter sheaf, induced on cokernels by restriction of constant sheaves. -/
def discBoundaryMap (M : AddCommGrpCat.{0}) :
    (discSequence M).X₃ ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} cutBoundaryInclusion).obj
      (cellConstant (TopCat.of CutCircle) M) :=
  (CokernelCofork.IsColimit.desc' (discSequence_shortExact M).gIsCokernel
    (discBoundaryRestriction M) (discBoundary_condition M)).1

theorem discBoundaryMap_comm (M : AddCommGrpCat.{0}) :
    (discSequence M).g ≫ discBoundaryMap M = discBoundaryRestriction M :=
  (CokernelCofork.IsColimit.desc' (discSequence_shortExact M).gIsCokernel
    (discBoundaryRestriction M) (discBoundary_condition M)).2

theorem discBoundaryMap_isIso (M : AddCommGrpCat.{0}) : IsIso (discBoundaryMap M) := by
  have hst : ∀ x : TopCat.of CutDisc, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (discBoundaryMap M).hom) := by
    intro x
    by_cases hx : x ∈ cutDiscInterior
    · exact isIso_of_source_target_iso_zero _
        (closedComplement_pushforward_stalk_inside cutDiscInterior _ x hx).isoZero
        (pushforward_stalk_isZero_of_not_mem_range cutBoundaryInclusion
          cutBoundaryInclusion_closedEmbedding _ x (cutDiscInterior_not_mem_range x hx)).isoZero
    · obtain ⟨i, hi⟩ := cutDisc_mem_boundary x hx
      let c : CutCircle := ⟨x, i, hi⟩
      have hc : cutBoundaryInclusion c = x := rfl
      have hg := closedComplementUnit_stalk_outside cutDiscInterior
        (cellConstant (TopCat.of CutDisc) M) x hx
      have hρ := pushforwardHom_stalk_isIso cutBoundaryInclusion
        cutBoundaryInclusion_closedEmbedding.isInducing M c
      have h := congrArg (fun φ => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map φ.hom)
        (discBoundaryMap_comm M)
      have hcomp : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
          (discSequence M).g.hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
            (discBoundaryMap M).hom) := by
        rw [← Functor.map_comp]
        exact (congrArg IsIso h).mpr hρ
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hg hcomp
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst

/-- The closed-complement sheaf of the triangle is the pushforward of the constant perimeter
sheaf. -/
def discBoundarySheafIso (M : AddCommGrpCat.{0}) :
    (closedComplementSequence cutDiscInterior (cellConstant (TopCat.of CutDisc) M)).X₃ ≅
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} cutBoundaryInclusion).obj
        (cellConstant (TopCat.of CutCircle) M) :=
  @asIso _ _ _ _ (discBoundaryMap M) (discBoundaryMap_isIso M)

/-- The perimeter cohomology of the closed-complement sheaf of the triangle, in any degree. -/
def discBoundaryCohomologyIn (M : AddCommGrpCat.{0}) (n : ℕ) :
    CategoryTheory.Sheaf.H.{0}
      (closedComplementSequence cutDiscInterior (cellConstant (TopCat.of CutDisc) M)).X₃ n ≃+
        CategoryTheory.Sheaf.H.{0} (cellConstant (TopCat.of CutCircle) M) n :=
  (cohomologyIsoEquiv (discBoundarySheafIso M) n).trans
    (TopCat.FiniteClosedPushforward.cohomologyEquiv cutBoundaryInclusion
      cutBoundaryInclusion_closedEmbedding.isClosedMap
      (closedEmbedding_finite_fibres _ cutBoundaryInclusion_closedEmbedding)
      (cellConstant (TopCat.of CutCircle) M) n)

/-- The first perimeter cohomology of the closed-complement sheaf of the triangle. -/
def discBoundaryCohomology (M : AddCommGrpCat.{0}) :
    CategoryTheory.Sheaf.H.{0}
      (closedComplementSequence cutDiscInterior (cellConstant (TopCat.of CutDisc) M)).X₃ 1 ≃+
        CategoryTheory.Sheaf.H.{0} (cellConstant (TopCat.of CutCircle) M) 1 :=
  discBoundaryCohomologyIn M 1

/-- The disc coefficient class: the connecting map of the boundary sequence applied to the
circle class with coordinate `m`. -/
def discCoefficientClass (M : AddCommGrpCat.{0}) :
    M →+ CategoryTheory.Sheaf.H.{0} (cellInteriorExtension cutDiscInterior M) 2 :=
  (cohomologyBoundary (closedComplementSequence_shortExact cutDiscInterior
      (cellConstant (TopCat.of CutDisc) M)) 1).comp
    ((discBoundaryCohomology M).symm.toAddMonoidHom.comp (circleCohomology M).symm.toAddMonoidHom)

/-- The constant triangle sheaf has no cohomology in positive degrees. -/
theorem discConstant_vanishing (M : AddCommGrpCat.{0}) (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (discSequence M).X₂ (n + 1)) :=
  TopCat.SingularCochainSheaf.constantSheafCohomology_succ_subsingleton_of_contractible
    (TopCat.of CutDisc) M cutDisc_locallyContractible n

/-- The connecting map of the boundary sequence of the triangle is bijective in degree one. -/
theorem discBoundary_bijective (M : AddCommGrpCat.{0}) :
    Function.Bijective (cohomologyBoundary (discSequence_shortExact M) 1) := by
  have h1 := discConstant_vanishing M 0
  have h2 := discConstant_vanishing M 1
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, hy⟩ := cohomology_exact_three (discSequence_shortExact M) x hx
    rw [← hy, @Subsingleton.elim _ h1 y 0, map_zero]
  · intro z
    exact cohomology_exact_one (discSequence_shortExact M) z (@Subsingleton.elim _ h2 _ _)

theorem discCoefficientClass_bijective (M : AddCommGrpCat.{0}) :
    Function.Bijective (discCoefficientClass M) :=
  (discBoundary_bijective M).comp
    ((discBoundaryCohomology M).symm.bijective.comp (circleCohomology M).symm.bijective)

/-- The second cohomology of the interior extension on the triangle, with the coordinate
inverse to the disc coefficient class. -/
def discInteriorCohomology (M : AddCommGrpCat.{0}) :
    CategoryTheory.Sheaf.H.{0} (cellInteriorExtension cutDiscInterior M) 2 ≃+ M :=
  (AddEquiv.ofBijective (discCoefficientClass M) (discCoefficientClass_bijective M)).symm

theorem discInteriorCohomology_class (M : AddCommGrpCat.{0}) (m : M) :
    discInteriorCohomology M (discCoefficientClass M m) = m :=
  (AddEquiv.ofBijective (discCoefficientClass M) (discCoefficientClass_bijective M)).symm_apply_apply m

/-- The perimeter is connected: it is the union of three edges, consecutive ones meeting at a
vertex. -/
theorem cutCircle_connected : ConnectedSpace CutCircle := by
  have hrange : ∀ e : Fin 3, _root_.IsConnected (Set.range (cutArc e)) := fun e =>
    isConnected_range (cutArc e).continuous
  have hcover : Set.range (cutArc 0) ∪ Set.range (cutArc 1) ∪ Set.range (cutArc 2) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    rcases cutCircle_vertex_or_edge z with ⟨i, rfl⟩ | ⟨e, he⟩
    · fin_cases i
      · exact Or.inl (Or.inl ⟨0, cutArc_zero 0⟩)
      · exact Or.inl (Or.inr ⟨0, cutArc_zero 1⟩)
      · exact Or.inr ⟨0, cutArc_zero 2⟩
    · obtain ⟨t, _, ht⟩ := exists_orientedCutArc_eq e true z he
      fin_cases e
      · exact Or.inl (Or.inl ⟨t, ht⟩)
      · exact Or.inl (Or.inr ⟨t, ht⟩)
      · exact Or.inr ⟨t, ht⟩
  have h01 : (Set.range (cutArc 0) ∩ Set.range (cutArc 1)).Nonempty :=
    ⟨cutVertex 1, ⟨1, cutArc_one 0⟩, ⟨0, cutArc_zero 1⟩⟩
  have h12 : ((Set.range (cutArc 0) ∪ Set.range (cutArc 1)) ∩ Set.range (cutArc 2)).Nonempty :=
    ⟨cutVertex 2, Or.inr ⟨1, cutArc_one 1⟩, ⟨0, cutArc_zero 2⟩⟩
  have hconn := _root_.IsConnected.union h12 (_root_.IsConnected.union h01 (hrange 0) (hrange 1))
    (hrange 2)
  rw [hcover] at hconn
  exact connectedSpace_iff_univ.mpr hconn

/-- On the triangle, the restriction of constant global sections to the closed complement is
injective. -/
theorem discRestriction_zero_injective (M : AddCommGrpCat.{0}) :
    Function.Injective (CategoryTheory.Sheaf.H.map (discSequence M).g 0) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hD : ConnectedSpace (TopCat.of CutDisc) := inferInstanceAs (ConnectedSpace CutDisc)
  obtain ⟨m, hm⟩ := cellConstant_global_surjective (TopCat.of CutDisc) M
    (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop y)
  have e1 : (discSequence M).g.hom.app (op ⊤)
      ((TopCat.ConstantSheaf.unit (TopCat.of CutDisc) M).app (op ⊤) m) = 0 :=
    (congrArg ((discSequence M).g.hom.app (op ⊤)) hm).trans
      ((CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop (discSequence M).g y).trans
        ((congrArg (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop) hy).trans (map_zero _)))
  have e2 := congrArg (fun ψ => ψ.hom.app (op ⊤)
    ((TopCat.ConstantSheaf.unit (TopCat.of CutDisc) M).app (op ⊤) m)) (discBoundaryMap_comm M)
  have e3 : (TopCat.ConstantSheaf.unit (TopCat.of CutCircle) M).app
      (op ((Opens.map cutBoundaryInclusion).obj ⊤)) m = 0 :=
    (TopCat.ConstantSheaf.pushforwardHom_app_unit M cutBoundaryInclusion ⊤ m).symm.trans
      (e2.symm.trans ((congrArg ((discBoundaryMap M).hom.app (op ⊤)) e1).trans (map_zero _)))
  have hm0 : m = 0 :=
    TopCat.ConstantSheaf.unit_app_injective (TopCat.of CutCircle) M
      ((Opens.map cutBoundaryInclusion).obj ⊤) ⟨cutVertex 0, Set.mem_univ _⟩
      (e3.trans (map_zero _).symm)
  apply (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).injective
  exact hm.symm.trans ((congrArg _ hm0).trans ((map_zero _).trans (map_zero _).symm))

/-- On the triangle, every global section of the closed-complement sheaf is the restriction of a
constant section. -/
theorem discRestriction_zero_surjective (M : AddCommGrpCat.{0}) :
    Function.Surjective (CategoryTheory.Sheaf.H.map (discSequence M).g 0) := by
  intro x
  have hC : ConnectedSpace (TopCat.of CutCircle) := cutCircle_connected
  have hiso := discBoundaryMap_isIso M
  let s := CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop x
  obtain ⟨m, hm⟩ := TopCat.ConstantSheaf.unit_app_surjective (TopCat.of CutCircle) M
    ((Opens.map cutBoundaryInclusion).obj ⊤) (by
      change _root_.IsPreconnected (cutBoundaryInclusion ⁻¹' Set.univ)
      rw [Set.preimage_univ]; exact isPreconnected_univ)
    ((discBoundaryMap M).hom.app (op ⊤) s)
  have e2 := congrArg (fun ψ => ψ.hom.app (op ⊤)
    ((TopCat.ConstantSheaf.unit (TopCat.of CutDisc) M).app (op ⊤) m)) (discBoundaryMap_comm M)
  have e3 : (discBoundaryMap M).hom.app (op ⊤) ((discSequence M).g.hom.app (op ⊤)
      ((TopCat.ConstantSheaf.unit (TopCat.of CutDisc) M).app (op ⊤) m)) =
      (discBoundaryMap M).hom.app (op ⊤) s :=
    e2.trans ((TopCat.ConstantSheaf.pushforwardHom_app_unit M cutBoundaryInclusion ⊤ m).trans hm)
  have hinj : Function.Injective ((discBoundaryMap M).hom.app (op ⊤)) := by
    intro a b hab
    have hi := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op ⊤))
      (@IsIso.hom_inv_id _ _ _ _ (discBoundaryMap M) hiso))
    exact (hi a).symm.trans ((congrArg _ hab).trans (hi b))
  have e4 := hinj e3
  refine ⟨(CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm
    ((TopCat.ConstantSheaf.unit (TopCat.of CutDisc) M).app (op ⊤) m), ?_⟩
  refine (CategoryTheory.Sheaf.H.equiv₀_symm_naturality isTerminalTop (discSequence M).g _).trans ?_
  exact (congrArg _ e4).trans ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm_apply_apply x)

/-- The interior extension on the triangle has cohomology only in degree two. -/
theorem discInterior_vanishing (M : AddCommGrpCat.{0}) (n : ℕ) (hn : n ≠ 2) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (cellInteriorExtension cutDiscInterior M) n) := by
  let hS := discSequence_shortExact M
  rcases n with _ | _ | _ | k
  · constructor
    intro x y
    apply cohomologyMap_f_zero_injective hS
    apply discRestriction_zero_injective M
    exact (@cohomologyMap_f_g _ (discSequence M) 0 x).trans
      (@cohomologyMap_f_g _ (discSequence M) 0 y).symm
  · constructor
    intro x y
    have h1 := discConstant_vanishing M 0
    have hz : ∀ z : CategoryTheory.Sheaf.H.{0} (discSequence M).X₁ 1, z = 0 := by
      intro z
      obtain ⟨w, hw⟩ := cohomology_exact_one hS z (@Subsingleton.elim _ h1 _ _)
      obtain ⟨v, hv⟩ := discRestriction_zero_surjective M w
      rw [← hw, ← hv]
      exact cohomologyBoundary_map_g hS v
    exact (hz x).trans (hz y).symm
  · exact absurd rfl hn
  · constructor
    intro x y
    have h3 := discConstant_vanishing M (k + 2)
    have hcv := circleCohomology_vanishing M (k + 2) (by omega)
    have hc : Subsingleton (CategoryTheory.Sheaf.H.{0} (discSequence M).X₃ (k + 2)) :=
      (discBoundaryCohomologyIn M (k + 2)).injective.subsingleton
    have hz : ∀ z : CategoryTheory.Sheaf.H.{0} (discSequence M).X₁ (k + 3), z = 0 := by
      intro z
      obtain ⟨w, hw⟩ := cohomology_exact_one hS z (@Subsingleton.elim _ h3 _ _)
      rw [← hw, @Subsingleton.elim _ hc w 0, map_zero]
    exact (hz x).trans (hz y).symm

/-- The coefficient map of the closed-complement sheaves of the triangle. -/
abbrev discEndpointMap {M N : AddCommGrpCat.{0}} (f : M ⟶ N) :
    (discSequence M).X₃ ⟶ (discSequence N).X₃ :=
  (closedComplementSequenceMap cutDiscInterior (cellConstantMap (TopCat.of CutDisc) f)).τ₃

theorem discBoundaryMap_natural {M N : AddCommGrpCat.{0}} (f : M ⟶ N) :
    discEndpointMap f ≫ discBoundaryMap N =
      discBoundaryMap M ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} cutBoundaryInclusion).map
        (cellConstantMap (TopCat.of CutCircle) f) := by
  have he := (discSequence_shortExact M).epi_g
  apply (cancel_epi (discSequence M).g).mp
  have h1 : (discSequence M).g ≫ discEndpointMap f =
      cellConstantMap (TopCat.of CutDisc) f ≫ (discSequence N).g :=
    (closedComplementSequenceMap cutDiscInterior (cellConstantMap (TopCat.of CutDisc) f)).comm₂₃.symm
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ discBoundaryMap N) h1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (cellConstantMap (TopCat.of CutDisc) f ≫ ·) (discBoundaryMap_comm N)).trans ?_
  refine (pushforwardHom_coefficient cutBoundaryInclusion f).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} cutBoundaryInclusion).map
    (cellConstantMap (TopCat.of CutCircle) f)) (discBoundaryMap_comm M).symm

theorem discBoundaryCohomology_natural {M N : AddCommGrpCat.{0}} (f : M ⟶ N)
    (x : CategoryTheory.Sheaf.H.{0} (discSequence M).X₃ 1) :
    discBoundaryCohomology N (CategoryTheory.Sheaf.H.map (discEndpointMap f) 1 x) =
      CategoryTheory.Sheaf.H.map (cellConstantMap (TopCat.of CutCircle) f) 1
        (discBoundaryCohomology M x) := by
  have h1 : CategoryTheory.Sheaf.H.map (discBoundaryMap N) 1
      (CategoryTheory.Sheaf.H.map (discEndpointMap f) 1 x) =
      CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} cutBoundaryInclusion).map
        (cellConstantMap (TopCat.of CutCircle) f)) 1 (CategoryTheory.Sheaf.H.map (discBoundaryMap M) 1 x) :=
    (cohomologyMap_comp _ _ 1 x).symm.trans
      ((congrArg (fun φ => CategoryTheory.Sheaf.H.map φ 1 x) (discBoundaryMap_natural f)).trans
        (cohomologyMap_comp _ _ 1 x))
  exact (congrArg (TopCat.FiniteClosedPushforward.cohomologyEquiv cutBoundaryInclusion
      cutBoundaryInclusion_closedEmbedding.isClosedMap
      (closedEmbedding_finite_fibres _ cutBoundaryInclusion_closedEmbedding)
      (cellConstant (TopCat.of CutCircle) N) 1) h1).trans
    (TopCat.FiniteClosedPushforward.cohomologyEquiv_naturality cutBoundaryInclusion
      cutBoundaryInclusion_closedEmbedding.isClosedMap
      (closedEmbedding_finite_fibres _ cutBoundaryInclusion_closedEmbedding)
      (cellConstantMap (TopCat.of CutCircle) f) 1 _)

/-- The disc coefficient class is natural in the coefficient group. -/
theorem discCoefficientClass_natural {M N : AddCommGrpCat.{0}} (f : M ⟶ N) (m : M) :
    CategoryTheory.Sheaf.H.map (cellInteriorMap cutDiscInterior f) 2 (discCoefficientClass M m) =
      discCoefficientClass N (f m) := by
  have hc : CategoryTheory.Sheaf.H.map (cellConstantMap (TopCat.of CutCircle) f) 1
      ((circleCohomology M).symm m) = (circleCohomology N).symm (f m) := by
    apply (circleCohomology N).injective
    exact (circleCohomology_natural f _).trans ((congrArg f ((circleCohomology M).apply_symm_apply m)).trans
      ((circleCohomology N).apply_symm_apply (f m)).symm)
  have hb : ∀ y, CategoryTheory.Sheaf.H.map (discEndpointMap f) 1 ((discBoundaryCohomology M).symm y) =
      (discBoundaryCohomology N).symm (CategoryTheory.Sheaf.H.map (cellConstantMap (TopCat.of CutCircle) f) 1 y) := by
    intro y
    apply (discBoundaryCohomology N).injective
    exact (discBoundaryCohomology_natural f _).trans
      ((congrArg (CategoryTheory.Sheaf.H.map (cellConstantMap (TopCat.of CutCircle) f) 1)
        ((discBoundaryCohomology M).apply_symm_apply y)).trans
        ((discBoundaryCohomology N).apply_symm_apply _).symm)
  have hn := cohomologyBoundary_natural (discSequence_shortExact M) (discSequence_shortExact N)
    (closedComplementSequenceMap cutDiscInterior (cellConstantMap (TopCat.of CutDisc) f)) 1
    ((discBoundaryCohomology M).symm ((circleCohomology M).symm m))
  refine hn.symm.trans ?_
  refine (congrArg (cohomologyBoundary (discSequence_shortExact N) 1) (hb _)).trans ?_
  exact congrArg (fun y => cohomologyBoundary (discSequence_shortExact N) 1
    ((discBoundaryCohomology N).symm y)) hc

end TopCat.Sheaf.OrientedSurface
