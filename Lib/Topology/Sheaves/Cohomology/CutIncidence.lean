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
public import Lib.Topology.Sheaves.Cohomology.CutFaceEdge
public import Lib.Topology.Sheaves.Cohomology.CutCellCohomology

/-!
# The incidence of the faces and arcs of a three-puncture cut

For each closed face `Dᵢ` of a three-puncture cut, the map `F → (kᵢ)_* M_{Dᵢ}` of
`CutFaceEdge` is the middle component of a morphism from the face/edge sequence
`0 → A → F → E → 0` to the pushed-forward boundary sequence `0 → Aᵢ → (kᵢ)_* M_{Dᵢ} → Eᵢ → 0`
of the closed triangle.  By naturality of the connecting map, the face component `i` of the
connecting map `H¹(E) → H²(A)` is the connecting map of the boundary sequence of face `i`
applied to the image of the edge class.

The edge coefficient of arc `e` is read in the first face.  The first face meets the seam
through the reflection of its perimeter, so arc `e` is the reversed edge `-e - 1` of its
perimeter and the oriented-arc transfer gives the coordinate `-m`.  On the second face the
arc is the positive edge `e`, and the two cap sections differ along the arc by the label of
the arc, so the coordinate is `ρ(gₑ) m`.  The connecting map is therefore the relative
cellular coboundary with columns `(-m, ρ(gₑ) m)`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] TopCat.Sheaf.OrientedSurface.sheafHasFiniteBiproducts

universe u v w

namespace TopCat.Sheaf.OrientedSurface

open TopCat.Sheaf.OpenRestriction

/-! ## The pushed boundary sequences of the closed faces -/

/-- The boundary sequence of the closed triangle pushed forward along face `i`. -/
def cutDiscSequence {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (M : AddCommGrpCat.{0})
    (i : Fin 2) : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X) :=
  ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).mapShortComplex).obj
    (closedComplementSequence cutDiscInterior (cellConstant (TopCat.of CutDisc) M))

/-- The pushed boundary sequence of a closed face is short exact. -/
theorem cutDiscSequence_shortExact {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (i : Fin 2) : (cutDiscSequence U D M i).ShortExact :=
  cutDiscPushed_shortExact U D M i

/-- The morphism from the face/edge sequence to the pushed boundary sequence of face `i`:
the face projection, the closed-face map and its quotient. -/
def cutDiscSequenceDiagram {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2) :
    faceEdgeSequence U D L ⟶ cutDiscSequence U D (AddCommGrpCat.of M) i where
  τ₁ := faceProjection U D p hp e₀ L marking paths i
  τ₂ := cutDiscMap U D p hp e₀ L marking paths i
  τ₃ := edgeDiscMap U D p hp e₀ L marking paths i
  comm₁₂ := faceProjection_comm U D p hp e₀ L marking paths i
  comm₂₃ := (edgeDiscMap_comm U D p hp e₀ L marking paths i).symm

/-- The face component of the diagram is the face coordinate. -/
theorem cutDiscSequenceDiagram_face {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2)
    (z : CategoryTheory.Sheaf.H.{0} (faceSheaf U D L) 2) :
    discInteriorCohomology (AddCommGrpCat.of M)
      (faceCellCohomology U D (AddCommGrpCat.of M) i
        (CategoryTheory.Sheaf.H.map (cutDiscSequenceDiagram U D p hp e₀ L marking paths i).τ₁ 2 z)) =
          faceCohomology U D p hp e₀ L marking paths z i :=
  (faceCohomology_apply U D p hp e₀ L marking paths z i).symm

/-- The perimeter coordinate of the pushed boundary sheaf of face `i`. -/
def cutDiscBoundaryCoordinate {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (i : Fin 2) :
    CategoryTheory.Sheaf.H.{0} (cutDiscSequence U D M i).X₃ 1 ≃+ M :=
  (TopCat.FiniteClosedPushforward.cohomologyEquiv (TopCat.ofHom (D.face i))
      (D.face_closedEmbedding i).isClosedMap
      (closedEmbedding_finite_fibres _ (D.face_closedEmbedding i)) _ 1).trans
    ((discBoundaryCohomology M).trans (circleCohomology M))

/-- The connecting map of the pushed boundary sequence is the perimeter coordinate in the disc
coordinate. -/
theorem cutDiscBoundaryCoordinate_connecting {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (i : Fin 2)
    (z : CategoryTheory.Sheaf.H.{0} (cutDiscSequence U D M i).X₃ 1) :
    discInteriorCohomology M (faceCellCohomology U D M i
      (cohomologyBoundary (cutDiscSequence_shortExact U D M i) 1 z)) =
      cutDiscBoundaryCoordinate U D M i z := by
  let y := TopCat.FiniteClosedPushforward.cohomologyEquiv (TopCat.ofHom (D.face i))
    (D.face_closedEmbedding i).isClosedMap
    (closedEmbedding_finite_fibres _ (D.face_closedEmbedding i)) _ 1 z
  have h1 : faceCellCohomology U D M i (cohomologyBoundary (cutDiscSequence_shortExact U D M i) 1 z) =
      cohomologyBoundary (discSequence_shortExact M) 1 y :=
    cohomologyEquiv_boundary (TopCat.ofHom (D.face i)) (D.face_closedEmbedding i).isClosedMap
      (closedEmbedding_finite_fibres _ (D.face_closedEmbedding i)) (discSequence_shortExact M)
      (cutDiscSequence_shortExact U D M i) 1 z
  have h2 : cohomologyBoundary (discSequence_shortExact M) 1 y =
      discCoefficientClass M (cutDiscBoundaryCoordinate U D M i z) :=
    congrArg (cohomologyBoundary (discSequence_shortExact M) 1)
      (((discBoundaryCohomology M).symm_apply_apply y).symm.trans
        (congrArg (discBoundaryCohomology M).symm
          ((circleCohomology M).symm_apply_apply _).symm))
  exact (congrArg (discInteriorCohomology M) (h1.trans h2)).trans
    (discInteriorCohomology_class M _)

/-- Reassociation of four composites. -/
theorem comp_assoc₄ {C : Type*} [Category C] {a b c d e f : C} (A : a ⟶ b) (B : b ⟶ c) (C' : c ⟶ d)
    (D' : d ⟶ e) (E' : e ⟶ f) : (A ≫ B ≫ C' ≫ D') ≫ E' = A ≫ B ≫ C' ≫ D' ≫ E' := by
  simp only [Category.assoc]

/-! ## Pushforwards along equal maps and along embeddings -/

/-- Pushforward along equal maps. -/
def pushTransport {A B : TopCat.{0}} {k k' : A ⟶ B} (h : k = k') :
    TopCat.Sheaf.pushforward AddCommGrpCat.{0} k ≅ TopCat.Sheaf.pushforward AddCommGrpCat.{0} k' :=
  eqToIso (congrArg (TopCat.Sheaf.pushforward AddCommGrpCat.{0}) h)

/-- The finite closed pushforward comparison does not see the transport along equal maps. -/
theorem cohomologyEquiv_pushTransport {A B : TopCat.{0}} [T2Space A] {k k' : A ⟶ B} (h : k = k')
    (hk : IsClosedMap k) (hfk : ∀ b : B, (k ⁻¹' {b}).Finite)
    (hk' : IsClosedMap k') (hfk' : ∀ b : B, (k' ⁻¹' {b}).Finite)
    (Q : TopCat.Sheaf AddCommGrpCat.{0} A) (n : ℕ)
    (z : CategoryTheory.Sheaf.H.{0} ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj Q) n) :
    TopCat.FiniteClosedPushforward.cohomologyEquiv k' hk' hfk' Q n
        (CategoryTheory.Sheaf.H.map ((pushTransport h).hom.app Q) n z) =
      TopCat.FiniteClosedPushforward.cohomologyEquiv k hk hfk Q n z := by
  subst h
  exact congrArg _ (cohomologyMap_id n z)

/-- Values of constant-sheaf sections do not see the transport along equal maps. -/
theorem sectionValue_pushTransport {A B : TopCat.{0}} {k k' : A ⟶ B} (h : k = k')
    (N : AddCommGrpCat.{0}) (W : Opens B)
    (s : ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj (cellConstant A N)).obj.obj (op W))
    (t : A) (ht : k t ∈ W) (ht' : k' t ∈ W) :
    TopCat.ConstantSheaf.sectionValue ((Opens.map k').obj W)
      (((pushTransport h).hom.app (cellConstant A N)).hom.app (op W) s) ⟨t, ht'⟩ =
      TopCat.ConstantSheaf.sectionValue ((Opens.map k).obj W) s ⟨t, ht⟩ := by
  subst h
  rfl

/-- A morphism whose pushforward along an embedding is an isomorphism on the stalk at the image
of a point is an isomorphism on the stalk at that point. -/
theorem stalk_isIso_of_pushforward_isInducing {Y Z : TopCat.{0}} (k : Y ⟶ Z)
    (hk : Topology.IsInducing k) {G G' : TopCat.Sheaf AddCommGrpCat.{0} Y} (φ : G ⟶ G') (y : Y)
    (hy : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (k y)).map
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).map φ).hom)) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map φ.hom) := by
  have hnat := stalkPushforward_natural k φ.hom y
  have hP₁ := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := AddCommGrpCat.{0}) (f := k) hk G.obj y
  have hP₂ := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := AddCommGrpCat.{0}) (f := k) hk G'.obj y
  have hcomp : IsIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} k G.obj y ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map φ.hom) := by
    erw [← hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hy hP₂
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hP₁ hcomp

/-- For an embedding, the counit of sheaf pullback and pushforward is an isomorphism. -/
theorem pushforward_counit_isIso {Y Z : TopCat.{0}} (k : Y ⟶ Z) (hk : Topology.IsInducing k)
    (Q : TopCat.Sheaf AddCommGrpCat.{0} Y) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} k).counit.app Q) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} k
  have hst : ∀ y : Y, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (adj.counit.app Q).hom) := by
    intro y
    apply stalk_isIso_of_pushforward_isInducing k hk
    have hu := pullbackUnit_stalk_isIso k hk ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj Q) y
    let K := stalkAt (X := Z) (k y)
    have htri : K.map (adj.unit.app ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj Q)) ≫
        K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).map (adj.counit.app Q)) = 𝟙 _ :=
      (K.map_comp _ _).symm.trans ((congrArg K.map (adj.right_triangle_components Q)).trans
        (K.map_id _))
    have h1 : IsIso (K.map (adj.unit.app ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj Q))) := hu
    have h2 : IsIso (K.map (adj.unit.app ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj Q)) ≫
        K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).map (adj.counit.app Q))) := by
      rw [htri]; infer_instance
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 h2
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst

/-- Pushforward along an embedding is fully faithful. -/
def pushforwardFullyFaithful {Y Z : TopCat.{0}} (k : Y ⟶ Z) (hk : Topology.IsInducing k) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).FullyFaithful :=
  haveI : ∀ Q, IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} k).counit.app Q) :=
    pushforward_counit_isIso k hk
  haveI : IsIso (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} k).counit :=
    NatIso.isIso_of_isIso_app _
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} k).fullyFaithfulROfIsIsoCounit

/-! ## The arcs on the perimeters of the two faces -/

/-- The reflection of the perimeter carries edge `e` to the reversed edge `-e - 1`. -/
theorem cutReflection_cutArc (e : Fin 3) (t : CutInterval) :
    cutReflection (cutArc e t) = orientedCutArc (-e - 1) false t := by
  apply Subtype.ext; apply Subtype.ext; funext k
  rw [cutReflection_value, orientedCutArc_false_apply]
  change (1 - (t : ℝ)) * (if -k = e then 1 else 0) + (t : ℝ) * (if -k = e + 1 then 1 else 0) =
    (1 - (1 - (t : ℝ))) * (if k = -e - 1 then 1 else 0) +
      (1 - (t : ℝ)) * (if k = -e - 1 + 1 then 1 else 0)
  fin_cases e <;> fin_cases k <;> simp (config := { decide := true })

/-- The edge of the perimeter of face `i` over arc `e` of the seam: the reversed edge `-e - 1`
on the first face and the positive edge `e` on the second. -/
def cutPerimeterEdge (i : Fin 2) (e : Fin 3) : Fin 3 := if i = 0 then -e - 1 else e

/-- The orientation of the perimeter edge of face `i` over arc `e`. -/
def cutPerimeterSign (i : Fin 2) : Bool := if i = 0 then false else true

/-- The perimeter edge of face `i` over arc `e`, as a map of the interval into the triangle. -/
abbrev cutPerimeterArc (i : Fin 2) (e : Fin 3) : TopCat.of CutInterval ⟶ TopCat.of CutDisc :=
  TopCat.ofHom (orientedCutArc (cutPerimeterEdge i e) (cutPerimeterSign i)) ≫ cutBoundaryInclusion

/-- Arc `e` of the seam is the perimeter edge of face `i` followed by face `i`. -/
theorem arc_eq_perimeter {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2)
    (e : Fin 3) : TopCat.ofHom (D.arc U e) = cutPerimeterArc i e ≫ TopCat.ofHom (D.face i) := by
  ext t
  change D.seam (cutArc e t) = D.face i (cutBoundaryInclusion
    (orientedCutArc (cutPerimeterEdge i e) (cutPerimeterSign i) t))
  rw [D.face_boundary]
  fin_cases i
  · change D.seam (cutArc e t) = D.seam (cutReflection (orientedCutArc (-e - 1) false t))
    rw [← cutReflection_cutArc, cutReflection_cutReflection]
  · rfl

/-- A point of an arc is in `U` exactly when its parameter is interior. -/
theorem arc_mem_iff {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (e : Fin 3)
    (t : CutInterval) : D.arc U e t ∈ U ↔ t ∈ cutIntervalInterior := by
  change D.seam (cutArc e t) ∈ U ↔ _
  rw [D.seam_mem_iff, ← orientedCutArc_mem_iff e true]
  constructor
  · intro h
    by_contra ht
    obtain ⟨j, rfl⟩ := cutInterval_eq_endpoint ((orientedCutArc_mem_iff e true t).not.mp ht)
    fin_cases j
    · exact h e (cutArc_zero e)
    · exact h (e + 1) (cutArc_one e)
  · rintro h j hj
    rw [orientedCutArc_true, hj] at h
    exact cutVertex_not_mem j e h

/-- Values of constant-sheaf sections do not see the inverse transport along equal maps. -/
theorem sectionValue_pushTransport_inv {A B : TopCat.{0}} {k k' : A ⟶ B} (h : k = k')
    (N : AddCommGrpCat.{0}) (W : Opens B)
    (s : ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k').obj (cellConstant A N)).obj.obj (op W))
    (t : A) (ht : k t ∈ W) (ht' : k' t ∈ W) :
    TopCat.ConstantSheaf.sectionValue ((Opens.map k).obj W)
      (((pushTransport h).inv.app (cellConstant A N)).hom.app (op W) s) ⟨t, ht⟩ =
      TopCat.ConstantSheaf.sectionValue ((Opens.map k').obj W) s ⟨t, ht'⟩ := by
  subst h
  rfl

section Arcs

variable {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
  {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
  (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
  {M : Type} [AddCommGroup M] [DistribMulAction G M]
  (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
  (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
  (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i))

/-- The closed-face map of face `i` read along arc `e`: the constant sheaf of the triangle
restricted to the perimeter edge over the arc. -/
def cutArcRestriction (i : Fin 2) (e : Fin 3) :
    (TopCat.Sheaf.OpenRestriction.extension U).obj L ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).obj
        (cellConstant (TopCat.of CutInterval) (AddCommGrpCat.of M)) :=
  cutDiscMap U D p hp e₀ L marking paths i ≫
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
      (TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of M) (cutPerimeterArc i e)) ≫
    (pushTransport (arc_eq_perimeter U D i e)).inv.app
      (cellConstant (TopCat.of CutInterval) (AddCommGrpCat.of M))

omit [PathConnectedSpace E] in
/-- The value of the closed-face map along an arc: the value of the section of `L` at the lift
chosen by the sheet section of face `i`. -/
theorem cutArcRestriction_value (i : Fin 2) (e : Fin 3) (V : Opens (TopCat.of U))
    (t : L.obj.obj (op V)) (τ : CutInterval) (x : U) (hx : x ∈ V) (hτ : x.1 = D.arc U e τ) :
    TopCat.ConstantSheaf.sectionValue
        ((Opens.map (TopCat.ofHom (D.arc U e))).obj ((TopCat.Sheaf.OpenRestriction.openImage U).obj V))
        ((cutArcRestriction U D p hp e₀ L marking paths i e).hom.app
          (op ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)) ((extensionUnit U L).hom.app (op V) t))
        ⟨τ, ⟨x, hx, hτ⟩⟩ =
      (marking.hom.hom.app (op V) t).val ⟨cutSheetSection U D p hp e₀ paths i
        ⟨x, mem_cutSheetOpen_of_face U D i _ x
          (((ConcreteCategory.congr_hom (arc_eq_perimeter U D i e) τ).symm.trans hτ.symm))⟩, by
          rw [cutSheetSection_lifts U D p hp e₀ paths i]; exact hx⟩ := by
  have hz : D.face i (cutPerimeterArc i e τ) = x.1 :=
    (ConcreteCategory.congr_hom (arc_eq_perimeter U D i e) τ).symm.trans hτ.symm
  let s := (cutDiscMap U D p hp e₀ L marking paths i).hom.app
    (op ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)) ((extensionUnit U L).hom.app (op V) t)
  refine (sectionValue_pushTransport_inv (arc_eq_perimeter U D i e) (AddCommGrpCat.of M)
    ((TopCat.Sheaf.OpenRestriction.openImage U).obj V) _ τ ⟨x, hx, hτ⟩
    ⟨x, hx, hz.symm⟩).trans ?_
  refine (pushforwardHom_value (cutPerimeterArc i e)
    ((Opens.map (TopCat.ofHom (D.face i))).obj ((TopCat.Sheaf.OpenRestriction.openImage U).obj V))
    s τ ⟨x, hx, hz.symm⟩).trans ?_
  exact cutDiscMap_value U D p hp e₀ L marking paths i V t _ x hx hz

/-- Along arc `e` the two sheet sections differ by the inverse label of the arc. -/
theorem cutSheetSection_transition (e : Fin 3) (τ : CutInterval) (x : U) (hτ : x.1 = D.arc U e τ)
    (h₀ : x ∈ cutSheetOpen U D 0) (h₁ : x ∈ cutSheetOpen U D 1) :
    cutSheetSection U D p hp e₀ paths 0 ⟨x, h₀⟩ =
      (cutLabel U D p hp e₀ paths e)⁻¹ • cutSheetSection U D p hp e₀ paths 1 ⟨x, h₁⟩ := by
  have hτU : τ ∈ cutIntervalInterior := (arc_mem_iff U D e τ).mp (hτ ▸ x.2)
  let τ' : cutIntervalInterior := ⟨τ, hτU⟩
  have hx : ∀ i : Fin 2, cutCapInclusion U D i (cutArcInCap U D i e τ') = x := fun i =>
    Subtype.ext ((cutArcInCap_value U D i e τ').trans hτ.symm)
  have hs : ∀ i : Fin 2, ∀ (h : x ∈ cutSheetOpen U D i), cutSheetSection U D p hp e₀ paths i ⟨x, h⟩ =
      cutCapSection U D p hp e₀ paths i (cutArcInCap U D i e τ') := by
    intro i h
    refine Eq.trans ?_ (cutSheetSection_cap U D p hp e₀ paths i (cutArcInCap U D i e τ'))
    exact congrArg (cutSheetSection U D p hp e₀ paths i) (Subtype.ext (hx i).symm)
  rw [hs 0 h₀, hs 1 h₁]
  exact cutArcSection_transition U D p hp e₀ paths e τ'

/-- The closed-face maps of the two faces agree along arc `e` up to the inverse label of the
arc. -/
theorem cutArcRestriction_transition (e : Fin 3) :
    cutArcRestriction U D p hp e₀ L marking paths 0 e =
      cutArcRestriction U D p hp e₀ L marking paths 1 e ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).map
          (cellConstantMap (TopCat.of CutInterval)
            (AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom M (cutLabel U D p hp e₀ paths e)⁻¹))) := by
  apply extension_hom_ext
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  obtain ⟨V⟩ := V
  apply ConcreteCategory.hom_ext
  intro t
  apply constantSection_ext
  rintro ⟨τ, x, hx, hτ⟩
  have hτ' : x.1 = D.arc U e τ := hτ
  refine (cutArcRestriction_value U D p hp e₀ L marking paths 0 e V t τ x hx hτ').trans ?_
  refine Eq.trans ?_ (cellConstantMap_value _ _ _ _).symm
  refine Eq.trans ?_ (congrArg (DistribSMul.toAddMonoidHom M (cutLabel U D p hp e₀ paths e)⁻¹)
    (cutArcRestriction_value U D p hp e₀ L marking paths 1 e V t τ x hx hτ').symm)
  have h0 := mem_cutSheetOpen_of_face U D 0 _ x
    (((ConcreteCategory.congr_hom (arc_eq_perimeter U D 0 e) τ).symm.trans hτ'.symm))
  have h1 := mem_cutSheetOpen_of_face U D 1 _ x
    (((ConcreteCategory.congr_hom (arc_eq_perimeter U D 1 e) τ).symm.trans hτ'.symm))
  have htr := cutSheetSection_transition U D p hp e₀ paths e τ x hτ' h0 h1
  let u := marking.hom.hom.app (op V) t
  have hmem : p (cutSheetSection U D p hp e₀ paths 1 ⟨x, h1⟩) ∈ V := by
    rw [cutSheetSection_lifts U D p hp e₀ paths 1]; exact hx
  have hequiv := u.2 (cutLabel U D p hp e₀ paths e)⁻¹
    ⟨cutSheetSection U D p hp e₀ paths 1 ⟨x, h1⟩, hmem⟩
  refine Eq.trans ?_ hequiv
  exact congrArg u.val (Subtype.ext htr)

/-- The pushed closed complement of face `i` restricted to arc `e`: through the perimeter of the
triangle and its edge over the arc. -/
def edgeArcRestriction (i : Fin 2) (e : Fin 3) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).obj
      (closedComplementSequence cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))).X₃ ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).obj
        (cellConstant (TopCat.of CutInterval) (AddCommGrpCat.of M)) :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
      (discBoundaryMap (AddCommGrpCat.of M) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} cutBoundaryInclusion).map
          (arcRestriction (cutPerimeterEdge i e) (cutPerimeterSign i) (AddCommGrpCat.of M))) ≫
    (pushTransport (arc_eq_perimeter U D i e)).inv.app
      (cellConstant (TopCat.of CutInterval) (AddCommGrpCat.of M))

omit [PathConnectedSpace E] in
/-- The edge map followed by the restriction to an arc is the closed-face map restricted to the
arc. -/
theorem edgeDiscMap_comp_edgeArcRestriction (i : Fin 2) (e : Fin 3) :
    (faceEdgeSequence U D L).g ≫ edgeDiscMap U D p hp e₀ L marking paths i ≫
      edgeArcRestriction (M := M) U D i e = cutArcRestriction U D p hp e₀ L marking paths i e := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))
  have h1 : closedComplementUnit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M)) ≫
      discBoundaryMap (AddCommGrpCat.of M) ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        cutBoundaryInclusion).map (arcRestriction (cutPerimeterEdge i e) (cutPerimeterSign i)
          (AddCommGrpCat.of M)) =
      TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of M) (cutPerimeterArc i e) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (discBoundaryMap_comm (AddCommGrpCat.of M))).trans
      (TopCat.ConstantSheaf.pushforwardHom_comp (AddCommGrpCat.of M) _ cutBoundaryInclusion))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ edgeArcRestriction (M := M) U D i e)
    (edgeDiscMap_comm U D p hp e₀ L marking paths i)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (cutDiscMap U D p hp e₀ L marking paths i ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ _) ((P.map_comp _ _).symm.trans (congrArg P.map h1))

/-- The edge maps of the two faces agree along arc `e` up to the inverse label of the arc. -/
theorem edgeArcRestriction_transition (e : Fin 3) :
    edgeDiscMap U D p hp e₀ L marking paths 0 ≫ edgeArcRestriction (M := M) U D 0 e =
      edgeDiscMap U D p hp e₀ L marking paths 1 ≫ edgeArcRestriction (M := M) U D 1 e ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).map
          (cellConstantMap (TopCat.of CutInterval)
            (AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom M (cutLabel U D p hp e₀ paths e)⁻¹))) := by
  have hepi := (faceEdgeSequence_shortExact U D L).epi_g
  apply (cancel_epi (faceEdgeSequence U D L).g).mp
  refine (edgeDiscMap_comp_edgeArcRestriction U D p hp e₀ L marking paths 0 e).trans ?_
  refine (cutArcRestriction_transition U D p hp e₀ L marking paths e).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ _) (edgeDiscMap_comp_edgeArcRestriction U D p hp e₀ L marking paths 1 e).symm

/-- Edge cell `e`, included in the edge sheaf and lifted to the pushed arc sheaves, is the label
scaling followed by the inclusion of arc `e`. -/
theorem edgeSheafIso_edgeLift (e : Fin 3) :
    Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
      (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ edgeLift U D p hp e₀ L marking paths =
      (edgeCellScale U D e (cutLabel U D p hp e₀ paths e)).hom ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
          (circleArcι (AddCommGrpCat.of M) e) := by
  let := TopCat.Sheaf.pushforwardAdditive (TopCat.ofHom D.seam)
  have hl := edgeLift_isIso U D p hp e₀ L marking paths
  simp only [edgeSheafIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    biproduct.isoCoproduct_inv, Sigma.ι_desc_assoc, biproduct.mapIso_hom, biproduct.ι_map_assoc]
  change _ ≫ biproduct.ι _ e ≫ (((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
    (TopCat.ofHom D.seam)).mapBiproduct fun e => arcInteriorSheaf e true (AddCommGrpCat.of M)).inv ≫
      inv (edgeLift U D p hp e₀ L marking paths)) ≫ edgeLift U D p hp e₀ L marking paths = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Functor.mapBiproduct_inv]
  erw [biproduct.ι_desc]
  rfl

omit [PathConnectedSpace E] in
/-- On the second face the restriction to arc `e` of the edge map is the seam map restricted to
the positive edge `e` of the perimeter. -/
theorem edgeDiscMap_one_comp_edgeArcRestriction (e : Fin 3) :
    edgeDiscMap U D p hp e₀ L marking paths 1 ≫ edgeArcRestriction (M := M) U D 1 e =
      seamMap U D p hp e₀ L marking paths ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
          (arcRestriction e true (AddCommGrpCat.of M)) := by
  have he := pushforward_map_eqToHom (face_one_boundary_hom U D)
    (arcRestriction e true (AddCommGrpCat.of M))
  have he' : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (cutBoundaryInclusion ≫
      TopCat.ofHom (D.face 1))).map (arcRestriction e true (AddCommGrpCat.of M)) =
      eqToHom (congrArg (fun k => (TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj
        (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M))) (face_one_boundary_hom U D)) ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
        (arcRestriction e true (AddCommGrpCat.of M)) ≫
      eqToHom (congrArg (fun k => (TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (arcMap e true)).obj
          (cellConstant (TopCat.of CutInterval) (AddCommGrpCat.of M))))
        (face_one_boundary_hom U D)).symm := by
    rw [← Category.assoc, ← he, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  simp only [edgeArcRestriction, seamMap, Functor.map_comp, Category.assoc]
  change _ ≫ _ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (cutBoundaryInclusion ≫
      TopCat.ofHom (D.face 1))).map (arcRestriction e true (AddCommGrpCat.of M)) ≫ _ = _
  rw [he']
  simp only [pushTransport, eqToIso.inv, eqToHom_app]
  refine congrArg (edgeDiscMap U D p hp e₀ L marking paths 1 ≫ ·) (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))))

/-- On the second face, edge cell `e` restricted to arc `e` is the label scaling followed by the
pushed interval counit. -/
theorem edgeCell_comp_edgeArcRestriction_one (e : Fin 3) :
    Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
      (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ edgeDiscMap U D p hp e₀ L marking paths 1 ≫
        edgeArcRestriction (M := M) U D 1 e =
      (edgeCellScale U D e (cutLabel U D p hp e₀ paths e)).hom ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).map
          (intervalSequence (AddCommGrpCat.of M)).f := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)
  refine (congrArg (fun k => Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
    (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ k)
    (edgeDiscMap_one_comp_edgeArcRestriction U D p hp e₀ L marking paths e)).trans ?_
  refine (congrArg (fun k => Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
    (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ k ≫ P.map (arcRestriction e true (AddCommGrpCat.of M)))
    (edgeLift_comm U D p hp e₀ L marking paths).symm).trans ?_
  have h1 := edgeSheafIso_edgeLift U D p hp e₀ L marking paths e
  have h2 : P.map (circleArcι (AddCommGrpCat.of M) e) ≫ P.map (circleArcMap (AddCommGrpCat.of M)) ≫
      P.map (arcRestriction e true (AddCommGrpCat.of M)) =
      P.map (arcInclusion e true (AddCommGrpCat.of M)) :=
    (congrArg (_ ≫ ·) (P.map_comp _ _).symm).trans ((P.map_comp _ _).symm.trans (congrArg P.map
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (circleArcι_comp_circleArcMap _ e)).trans
        (arcToCircle_comp_arcRestriction e true _)))))
  calc Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
        (edgeSheafIso U D p hp e₀ L marking paths).hom ≫
          (edgeLift U D p hp e₀ L marking paths ≫ P.map (circleArcMap (AddCommGrpCat.of M))) ≫
            P.map (arcRestriction e true (AddCommGrpCat.of M))
      = (Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
          (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ edgeLift U D p hp e₀ L marking paths) ≫
            P.map (circleArcMap (AddCommGrpCat.of M)) ≫
              P.map (arcRestriction e true (AddCommGrpCat.of M)) := by
        simp only [Category.assoc]
    _ = (edgeCellScale U D e (cutLabel U D p hp e₀ paths e)).hom ≫
          P.map (circleArcι (AddCommGrpCat.of M) e) ≫ P.map (circleArcMap (AddCommGrpCat.of M)) ≫
            P.map (arcRestriction e true (AddCommGrpCat.of M)) := by
        exact (congrArg (· ≫ _) h1).trans (Category.assoc _ _ _)
    _ = _ := congrArg (_ ≫ ·) h2

/-- On the first face, edge cell `e` restricted to arc `e` is the pushed interval counit: the
label scaling of the edge identification is undone by the transition between the faces. -/
theorem edgeCell_comp_edgeArcRestriction_zero (e : Fin 3) :
    Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
      (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ edgeDiscMap U D p hp e₀ L marking paths 0 ≫
        edgeArcRestriction (M := M) U D 0 e =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).map
        (intervalSequence (AddCommGrpCat.of M)).f := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))
  let g := cutLabel U D p hp e₀ paths e
  let φg : AddCommGrpCat.of M ⟶ AddCommGrpCat.of M := AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom M g)
  let φg' : AddCommGrpCat.of M ⟶ AddCommGrpCat.of M :=
    AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom M g⁻¹)
  have hcomm : cellInteriorMap cutIntervalInterior φg ≫ (intervalSequence (AddCommGrpCat.of M)).f =
      (intervalSequence (AddCommGrpCat.of M)).f ≫ cellConstantMap (TopCat.of CutInterval) φg :=
    (closedComplementSequenceMap cutIntervalInterior (cellConstantMap (TopCat.of CutInterval) φg)).comm₁₂
  have hinv : cellConstantMap (TopCat.of CutInterval) φg ≫ cellConstantMap (TopCat.of CutInterval) φg' =
      𝟙 _ := by
    have : φg ≫ φg' = 𝟙 _ := by
      ext m
      change g⁻¹ • g • m = m
      exact inv_smul_smul g m
    exact ((constantSheaf (Opens.grothendieckTopology (TopCat.of CutInterval)) AddCommGrpCat.{0}).map_comp
      φg φg').symm.trans ((congrArg (constantSheaf (Opens.grothendieckTopology (TopCat.of CutInterval))
        AddCommGrpCat.{0}).map this).trans
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of CutInterval)) AddCommGrpCat.{0}).map_id _))
  have hscale : (edgeCellScale U D e g).hom = P.map (cellInteriorMap cutIntervalInterior φg) := rfl
  refine (congrArg (fun k => Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
    (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ k)
    (edgeArcRestriction_transition U D p hp e₀ L marking paths e)).trans ?_
  have h1 := edgeCell_comp_edgeArcRestriction_one U D p hp e₀ L marking paths e
  have h2 : (Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
      (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ edgeDiscMap U D p hp e₀ L marking paths 1 ≫
        edgeArcRestriction (M := M) U D 1 e) ≫ P.map (cellConstantMap (TopCat.of CutInterval) φg') =
      P.map (intervalSequence (AddCommGrpCat.of M)).f := by
    rw [h1, hscale]
    exact (Category.assoc _ _ _).trans ((congrArg (P.map (cellInteriorMap cutIntervalInterior φg) ≫ ·)
      (P.map_comp _ _).symm).trans ((P.map_comp _ _).symm.trans (congrArg P.map
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cellConstantMap (TopCat.of CutInterval) φg')
          hcomm).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hinv).trans
            (Category.comp_id _))))))))
  refine Eq.trans ?_ h2
  simp only [Category.assoc]
  rfl

end Arcs

/-- The perimeter of face `i` followed by face `i`. -/
abbrev cutFacePerimeter {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) :
    TopCat.of CutCircle ⟶ X :=
  cutBoundaryInclusion ≫ TopCat.ofHom (D.face i)

theorem cutFacePerimeter_isClosedEmbedding {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) : Topology.IsClosedEmbedding (cutFacePerimeter U D i) :=
  (D.face_closedEmbedding i).comp cutBoundaryInclusion_closedEmbedding

/-- The finite closed pushforward comparison does not see the inverse transport along equal
maps. -/
theorem cohomologyEquiv_pushTransport_inv {A B : TopCat.{0}} [T2Space A] {k k' : A ⟶ B} (h : k = k')
    (hk : IsClosedMap k) (hfk : ∀ b : B, (k ⁻¹' {b}).Finite)
    (hk' : IsClosedMap k') (hfk' : ∀ b : B, (k' ⁻¹' {b}).Finite)
    (Q : TopCat.Sheaf AddCommGrpCat.{0} A) (n : ℕ)
    (z : CategoryTheory.Sheaf.H.{0} ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k').obj Q) n) :
    TopCat.FiniteClosedPushforward.cohomologyEquiv k hk hfk Q n
        (CategoryTheory.Sheaf.H.map ((pushTransport h).inv.app Q) n z) =
      TopCat.FiniteClosedPushforward.cohomologyEquiv k' hk' hfk' Q n z := by
  subst h
  exact congrArg _ (cohomologyMap_id n z)

/-- The perimeter coordinate of the class pushed from an oriented arc: plus or minus the
interval coordinate of the arc class. -/
theorem perimeter_arc_coordinate {X : TopCat.{0}} (c : TopCat.of CutCircle ⟶ X)
    (hc : Topology.IsClosedEmbedding c) (f : Fin 3) (s : Bool) (M : AddCommGrpCat.{0})
    (hfc : Topology.IsClosedEmbedding (TopCat.ofHom (orientedCutArc f s) ≫ c))
    (y : CategoryTheory.Sheaf.H.{0}
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} c).obj (arcInteriorSheaf f s M)) 1) :
    circleCohomology M (TopCat.FiniteClosedPushforward.cohomologyEquiv c hc.isClosedMap
        (closedEmbedding_finite_fibres _ hc) _ 1
        (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} c).map
          (arcToCircle f s M)) 1 y)) =
      if s then intervalInteriorCohomology M (TopCat.FiniteClosedPushforward.cohomologyEquiv
          (TopCat.ofHom (orientedCutArc f s) ≫ c) hfc.isClosedMap
          (closedEmbedding_finite_fibres _ hfc) _ 1 y)
      else -intervalInteriorCohomology M (TopCat.FiniteClosedPushforward.cohomologyEquiv
          (TopCat.ofHom (orientedCutArc f s) ≫ c) hfc.isClosedMap
          (closedEmbedding_finite_fibres _ hfc) _ 1 y) := by
  let y' := TopCat.FiniteClosedPushforward.cohomologyEquiv c hc.isClosedMap
    (closedEmbedding_finite_fibres _ hc) _ 1 y
  have h1 := TopCat.FiniteClosedPushforward.cohomologyEquiv_naturality c hc.isClosedMap
    (closedEmbedding_finite_fibres _ hc) (arcToCircle f s M) 1 y
  have h2 : arcInteriorCohomology f s M y' =
      intervalInteriorCohomology M (TopCat.FiniteClosedPushforward.cohomologyEquiv
        (TopCat.ofHom (orientedCutArc f s) ≫ c) hfc.isClosedMap
        (closedEmbedding_finite_fibres _ hfc) _ 1 y) :=
    congrArg (intervalInteriorCohomology M) (cohomologyEquiv_comp (TopCat.ofHom (orientedCutArc f s)) c
      (orientedCutArc_isClosedEmbedding f s).isClosedMap
      (closedEmbedding_finite_fibres _ (orientedCutArc_isClosedEmbedding f s))
      hc.isClosedMap (closedEmbedding_finite_fibres _ hc) hfc.isClosedMap
      (closedEmbedding_finite_fibres _ hfc) _ 1 y).symm
  have h3 : y' = (arcInteriorCohomology f s M).symm (intervalInteriorCohomology M
      (TopCat.FiniteClosedPushforward.cohomologyEquiv (TopCat.ofHom (orientedCutArc f s) ≫ c)
        hfc.isClosedMap (closedEmbedding_finite_fibres _ hfc) _ 1 y)) := by
    rw [← h2, AddEquiv.symm_apply_apply]
  rw [h1]
  change circleCohomology M (CategoryTheory.Sheaf.H.map (arcToCircle f s M) 1 y') = _
  rw [h3, orientedArc_transfer]

/-- The perimeter coordinate of the image of a class under a morphism to the pushed boundary
sheaf of face `i`, through the perimeter of the face. -/
theorem cutDiscBoundaryCoordinate_map {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (i : Fin 2) {S : TopCat.Sheaf AddCommGrpCat.{0} X}
    (Ψ : S ⟶ (cutDiscSequence U D M i).X₃) (v : CategoryTheory.Sheaf.H.{0} S 1) :
    cutDiscBoundaryCoordinate U D M i (CategoryTheory.Sheaf.H.map Ψ 1 v) =
      circleCohomology M (TopCat.FiniteClosedPushforward.cohomologyEquiv (cutFacePerimeter U D i)
        (cutFacePerimeter_isClosedEmbedding U D i).isClosedMap
        (closedEmbedding_finite_fibres _ (cutFacePerimeter_isClosedEmbedding U D i)) _ 1
        (CategoryTheory.Sheaf.H.map (Ψ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
          (TopCat.ofHom (D.face i))).map (discBoundaryMap M)) 1 v)) := by
  refine congrArg (circleCohomology M) ?_
  have h1 := TopCat.FiniteClosedPushforward.cohomologyEquiv_naturality (TopCat.ofHom (D.face i))
    (D.face_closedEmbedding i).isClosedMap
    (closedEmbedding_finite_fibres _ (D.face_closedEmbedding i)) (discBoundaryMap M) 1
    (CategoryTheory.Sheaf.H.map Ψ 1 v)
  have h2 := cohomologyEquiv_comp cutBoundaryInclusion (TopCat.ofHom (D.face i))
    cutBoundaryInclusion_closedEmbedding.isClosedMap
    (closedEmbedding_finite_fibres _ cutBoundaryInclusion_closedEmbedding)
    (D.face_closedEmbedding i).isClosedMap
    (closedEmbedding_finite_fibres _ (D.face_closedEmbedding i))
    (cutFacePerimeter_isClosedEmbedding U D i).isClosedMap
    (closedEmbedding_finite_fibres _ (cutFacePerimeter_isClosedEmbedding U D i))
    (cellConstant (TopCat.of CutCircle) M) 1
    (CategoryTheory.Sheaf.H.map (Ψ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
      (TopCat.ofHom (D.face i))).map (discBoundaryMap M)) 1 v)
  refine Eq.trans ?_ h2.symm
  refine congrArg (TopCat.FiniteClosedPushforward.cohomologyEquiv cutBoundaryInclusion
    cutBoundaryInclusion_closedEmbedding.isClosedMap
    (closedEmbedding_finite_fibres _ cutBoundaryInclusion_closedEmbedding) _ 1) ?_
  refine h1.symm.trans ?_
  exact congrArg _ (cohomologyMap_comp _ _ 1 v).symm

/-- The edge class with a single coefficient: the endpoint-difference class of the edge cell
included in the edge sheaf. -/
theorem edgeCohomology_symm_single {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (e : Fin 3) (m : M) :
    (edgeCohomology U D p hp e₀ L marking paths).symm (Pi.single e m) =
      CategoryTheory.Sheaf.H.map (Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
        (edgeSheafIso U D p hp e₀ L marking paths).hom) 1
        ((edgeCellCohomology U D (AddCommGrpCat.of M) e).symm m) := by
  apply (edgeCohomology U D p hp e₀ L marking paths).injective
  rw [AddEquiv.apply_symm_apply]
  funext j
  let A := fun k : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) k
  let w := (edgeCellCohomology U D (AddCommGrpCat.of M) e).symm m
  have hc : (Sigma.ι A e ≫ (edgeSheafIso U D p hp e₀ L marking paths).hom) ≫
      edgeProjection U D p hp e₀ L marking paths j = biproduct.ι A e ≫ biproduct.π A j := by
    simp only [edgeProjection, Category.assoc, Iso.hom_inv_id_assoc, biproduct.isoCoproduct_inv,
      Sigma.ι_desc_assoc]
    rfl
  have h : CategoryTheory.Sheaf.H.map (edgeProjection U D p hp e₀ L marking paths j) 1
      (CategoryTheory.Sheaf.H.map (Sigma.ι A e ≫ (edgeSheafIso U D p hp e₀ L marking paths).hom) 1 w) =
      CategoryTheory.Sheaf.H.map (biproduct.π A j) 1 (CategoryTheory.Sheaf.H.map (biproduct.ι A e) 1 w) :=
    (cohomologyMap_comp _ _ 1 w).symm.trans ((congrArg (fun φ => CategoryTheory.Sheaf.H.map φ 1 w)
      hc).trans (cohomologyMap_comp _ _ 1 w))
  refine Eq.trans ?_ (edgeCohomology_apply U D p hp e₀ L marking paths _ j).symm
  refine Eq.trans ?_ (congrArg (edgeCellCohomology U D (AddCommGrpCat.of M) j) h).symm
  by_cases hje : j = e
  · subst hje
    refine Eq.trans ?_ (congrArg (edgeCellCohomology U D (AddCommGrpCat.of M) j)
      (cohomologyMap_ι_π_self A j 1 w)).symm
    exact (Pi.single_eq_same (M := fun _ : Fin 3 => M) j m).trans
      ((edgeCellCohomology U D (AddCommGrpCat.of M) j).apply_symm_apply m).symm
  · refine Eq.trans ?_ (congrArg (edgeCellCohomology U D (AddCommGrpCat.of M) j)
      (cohomologyMap_ι_π_ne A (Ne.symm hje) 1 w)).symm
    exact (Pi.single_eq_of_ne (M := fun _ : Fin 3 => M) hje m).trans (map_zero _).symm

section Arcs₂

variable {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
  {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
  (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
  {M : Type} [AddCommGroup M] [DistribMulAction G M]
  (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
  (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
  (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i))

/-- On the second face, edge cell `e` maps to the pushed perimeter sheaf by the label scaling
followed by the arc counit of the positive edge `e`, read on the seam. -/
theorem edgeCell_comp_edgeDiscMap_one (e : Fin 3) :
    Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
      (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ edgeDiscMap U D p hp e₀ L marking paths 1 ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face 1))).map
          (discBoundaryMap (AddCommGrpCat.of M)) =
      (edgeCellScale U D e (cutLabel U D p hp e₀ paths e)).hom ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
          (arcToCircle e true (AddCommGrpCat.of M)) ≫
        (pushTransport (face_one_boundary_hom U D)).inv.app
          (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M)) := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)
  have hs : edgeDiscMap U D p hp e₀ L marking paths 1 ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face 1))).map
        (discBoundaryMap (AddCommGrpCat.of M)) =
      seamMap U D p hp e₀ L marking paths ≫ (pushTransport (face_one_boundary_hom U D)).inv.app
        (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M)) := by
    simp only [seamMap, pushTransport, eqToIso.inv, eqToHom_app]
    exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
      (Category.comp_id _))).symm
  rw [hs, ← edgeLift_comm]
  have h1 := edgeSheafIso_edgeLift U D p hp e₀ L marking paths e
  have h2 : P.map (circleArcι (AddCommGrpCat.of M) e) ≫ P.map (circleArcMap (AddCommGrpCat.of M)) =
      P.map (arcToCircle e true (AddCommGrpCat.of M)) :=
    (P.map_comp _ _).symm.trans (congrArg P.map (circleArcι_comp_circleArcMap _ e))
  have ha : Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
      (edgeSheafIso U D p hp e₀ L marking paths).hom ≫
        (edgeLift U D p hp e₀ L marking paths ≫ P.map (circleArcMap (AddCommGrpCat.of M))) ≫
          (pushTransport (face_one_boundary_hom U D)).inv.app
            (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M)) =
      ((Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
        (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ edgeLift U D p hp e₀ L marking paths) ≫
          P.map (circleArcMap (AddCommGrpCat.of M))) ≫
            (pushTransport (face_one_boundary_hom U D)).inv.app
              (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M)) := by
    simp only [Category.assoc]
  exact ha.trans ((congrArg (fun k => (k ≫ P.map (circleArcMap (AddCommGrpCat.of M))) ≫
    (pushTransport (face_one_boundary_hom U D)).inv.app
      (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M))) h1).trans
    ((congrArg (· ≫ (pushTransport (face_one_boundary_hom U D)).inv.app
      (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M)))
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2))).trans (Category.assoc _ _ _)))

/-- On the first face, edge cell `e` maps to the pushed perimeter sheaf by the transport to the
perimeter edge over the arc followed by the arc counit of the reversed edge `-e - 1`. -/
theorem edgeCell_comp_edgeDiscMap_zero (e : Fin 3) :
    Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
      (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ edgeDiscMap U D p hp e₀ L marking paths 0 ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face 0))).map
          (discBoundaryMap (AddCommGrpCat.of M)) =
      (pushTransport (arc_eq_perimeter U D 0 e)).hom.app
          (cellInteriorExtension cutIntervalInterior (AddCommGrpCat.of M)) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (cutFacePerimeter U D 0)).map
          (arcToCircle (cutPerimeterEdge 0 e) (cutPerimeterSign 0) (AddCommGrpCat.of M)) := by
  let c := cutFacePerimeter U D 0
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} c
  let ff := pushforwardFullyFaithful c (cutFacePerimeter_isClosedEmbedding U D 0).isInducing
  let tr := pushTransport (arc_eq_perimeter U D 0 e)
  let G' := cellInteriorExtension cutIntervalInterior (AddCommGrpCat.of M)
  let f₀ := cutPerimeterEdge 0 e
  let s₀ := cutPerimeterSign 0
  let Ψ := Sigma.ι (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e ≫
      (edgeSheafIso U D p hp e₀ L marking paths).hom ≫ edgeDiscMap U D p hp e₀ L marking paths 0 ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face 0))).map
          (discBoundaryMap (AddCommGrpCat.of M))
  let Φ : P.obj (arcInteriorSheaf f₀ s₀ (AddCommGrpCat.of M)) ⟶
      P.obj (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M)) := tr.inv.app G' ≫ Ψ
  have hear : Ψ ≫ P.map (arcRestriction f₀ s₀ (AddCommGrpCat.of M)) =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).map
        (intervalSequence (AddCommGrpCat.of M)).f ≫
          tr.hom.app (cellConstant (TopCat.of CutInterval) (AddCommGrpCat.of M)) := by
    have k1 : edgeArcRestriction (M := M) U D 0 e ≫
        tr.hom.app (cellConstant (TopCat.of CutInterval) (AddCommGrpCat.of M)) =
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face 0))).map
          (discBoundaryMap (AddCommGrpCat.of M)) ≫ P.map (arcRestriction f₀ s₀ (AddCommGrpCat.of M)) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_app tr _)).trans
        ((Category.comp_id _).trans (Functor.map_comp _ _ _)))
    rw [← edgeCell_comp_edgeArcRestriction_zero U D p hp e₀ L marking paths e]
    refine (comp_assoc₄ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (comp_assoc₄ _ _ _ _ _).symm
    exact congrArg (fun k => _ ≫ _ ≫ _ ≫ k) k1.symm
  have hnat : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).map
        (intervalSequence (AddCommGrpCat.of M)).f ≫
          tr.hom.app (cellConstant (TopCat.of CutInterval) (AddCommGrpCat.of M)) =
      tr.hom.app G' ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (cutPerimeterArc 0 e ≫ TopCat.ofHom (D.face 0))).map (intervalSequence (AddCommGrpCat.of M)).f :=
    tr.hom.naturality (intervalSequence (AddCommGrpCat.of M)).f
  have hincl : P.map (arcInclusion f₀ s₀ (AddCommGrpCat.of M)) =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (cutPerimeterArc 0 e ≫ TopCat.ofHom (D.face 0))).map (intervalSequence (AddCommGrpCat.of M)).f :=
    rfl
  have hΦ : Φ ≫ P.map (arcRestriction f₀ s₀ (AddCommGrpCat.of M)) =
      P.map (arcInclusion f₀ s₀ (AddCommGrpCat.of M)) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (tr.inv.app G' ≫ ·) (hear.trans hnat)).trans ?_
    exact (Iso.inv_hom_id_app_assoc tr G' _).trans hincl.symm
  have hpre : ff.preimage Φ = arcToCircle f₀ s₀ (AddCommGrpCat.of M) := by
    apply arcInteriorSheaf_hom_ext' f₀ s₀ (AddCommGrpCat.of M)
    apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage, hΦ, arcToCircle_comp_arcRestriction]
  have hΨ : Ψ = tr.hom.app G' ≫ Φ := by
    exact (Iso.hom_inv_id_app_assoc tr G' Ψ).symm
  exact hΨ.trans ((congrArg (tr.hom.app G' ≫ ·) (ff.map_preimage Φ).symm).trans
    (congrArg (fun k => tr.hom.app G' ≫ P.map k) hpre))

end Arcs₂

/-- The perimeter coordinates of the image of an edge class: `-m` on the first face, where the arc
is the reversed perimeter edge and the coefficient is read, and `ρ(gₑ) m` on the second face,
where the arc is the positive perimeter edge and the coefficient is moved by the label. -/
theorem cutDiscSequenceDiagram_arc {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2) (e : Fin 3) (m : M) :
    cutDiscBoundaryCoordinate U D (AddCommGrpCat.of M) i
      (CategoryTheory.Sheaf.H.map (cutDiscSequenceDiagram U D p hp e₀ L marking paths i).τ₃ 1
        ((edgeCohomology U D p hp e₀ L marking paths).symm (Pi.single e m))) =
      if i = 0 then -m else (cutLabel U D p hp e₀ paths e) • m := by
  let A := fun k : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) k
  let w := (edgeCellCohomology U D (AddCommGrpCat.of M) e).symm m
  rw [edgeCohomology_symm_single]
  have h0 : CategoryTheory.Sheaf.H.map (cutDiscSequenceDiagram U D p hp e₀ L marking paths i).τ₃ 1
      (CategoryTheory.Sheaf.H.map (Sigma.ι A e ≫ (edgeSheafIso U D p hp e₀ L marking paths).hom) 1 w) =
      CategoryTheory.Sheaf.H.map ((Sigma.ι A e ≫ (edgeSheafIso U D p hp e₀ L marking paths).hom) ≫
        edgeDiscMap U D p hp e₀ L marking paths i) 1 w :=
    (cohomologyMap_comp _ _ 1 w).symm
  refine (congrArg (cutDiscBoundaryCoordinate U D (AddCommGrpCat.of M) i) h0).trans ?_
  refine (cutDiscBoundaryCoordinate_map U D (AddCommGrpCat.of M) i _ w).trans ?_
  have hassoc : ((Sigma.ι A e ≫ (edgeSheafIso U D p hp e₀ L marking paths).hom) ≫
      edgeDiscMap U D p hp e₀ L marking paths i) ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (TopCat.ofHom (D.face i))).map (discBoundaryMap (AddCommGrpCat.of M)) =
      Sigma.ι A e ≫ (edgeSheafIso U D p hp e₀ L marking paths).hom ≫
        edgeDiscMap U D p hp e₀ L marking paths i ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
          (TopCat.ofHom (D.face i))).map (discBoundaryMap (AddCommGrpCat.of M)) := by
    simp only [Category.assoc]
  refine (congrArg (fun k => circleCohomology (AddCommGrpCat.of M)
    (TopCat.FiniteClosedPushforward.cohomologyEquiv (cutFacePerimeter U D i)
      (cutFacePerimeter_isClosedEmbedding U D i).isClosedMap
      (closedEmbedding_finite_fibres _ (cutFacePerimeter_isClosedEmbedding U D i)) _ 1
        (CategoryTheory.Sheaf.H.map k 1 w))) hassoc).trans ?_
  fin_cases i
  · -- the first face: the reversed perimeter edge
    have hcl : Topology.IsClosedEmbedding (TopCat.ofHom (orientedCutArc (cutPerimeterEdge 0 e)
        (cutPerimeterSign 0)) ≫ cutFacePerimeter U D 0) :=
      (cutFacePerimeter_isClosedEmbedding U D 0).comp
        (orientedCutArc_isClosedEmbedding (cutPerimeterEdge 0 e) (cutPerimeterSign 0))
    let T₀ := (pushTransport (arc_eq_perimeter U D 0 e)).hom.app
      (cellInteriorExtension cutIntervalInterior (AddCommGrpCat.of M))
    have hE := edgeCell_comp_edgeDiscMap_zero U D p hp e₀ L marking paths e
    have h1 := perimeter_arc_coordinate (cutFacePerimeter U D 0)
      (cutFacePerimeter_isClosedEmbedding U D 0) (cutPerimeterEdge 0 e) (cutPerimeterSign 0)
      (AddCommGrpCat.of M) hcl (CategoryTheory.Sheaf.H.map T₀ 1 w)
    have h2 := cohomologyEquiv_pushTransport (arc_eq_perimeter U D 0 e)
      (arc_closedEmbedding U D e).isClosedMap
      (closedEmbedding_finite_fibres _ (arc_closedEmbedding U D e)) hcl.isClosedMap
      (closedEmbedding_finite_fibres _ hcl) (cellInteriorExtension cutIntervalInterior
        (AddCommGrpCat.of M)) 1 w
    refine (congrArg (fun k => circleCohomology (AddCommGrpCat.of M)
      (TopCat.FiniteClosedPushforward.cohomologyEquiv (cutFacePerimeter U D 0)
        (cutFacePerimeter_isClosedEmbedding U D 0).isClosedMap
        (closedEmbedding_finite_fibres _ (cutFacePerimeter_isClosedEmbedding U D 0)) _ 1
          (CategoryTheory.Sheaf.H.map k 1 w))) hE).trans ?_
    refine (congrArg (fun y => circleCohomology (AddCommGrpCat.of M)
      (TopCat.FiniteClosedPushforward.cohomologyEquiv (cutFacePerimeter U D 0)
        (cutFacePerimeter_isClosedEmbedding U D 0).isClosedMap
        (closedEmbedding_finite_fibres _ (cutFacePerimeter_isClosedEmbedding U D 0)) _ 1 y))
      (cohomologyMap_comp _ _ 1 w)).trans ?_
    refine h1.trans ?_
    change -intervalInteriorCohomology (AddCommGrpCat.of M) _ = -m
    exact congrArg Neg.neg ((congrArg (intervalInteriorCohomology (AddCommGrpCat.of M)) h2).trans
      ((edgeCellCohomology U D (AddCommGrpCat.of M) e).apply_symm_apply m))
  · -- the second face: the positive perimeter edge, moved by the label
    let g := cutLabel U D p hp e₀ paths e
    let scale := (edgeCellScale (M := M) U D e g).hom
    let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)
    let tr' := (pushTransport (face_one_boundary_hom U D)).inv.app
      (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M))
    have hcl : Topology.IsClosedEmbedding (TopCat.ofHom (orientedCutArc e true) ≫ TopCat.ofHom D.seam) :=
      D.seam_closedEmbedding.comp (orientedCutArc_isClosedEmbedding e true)
    have hE := edgeCell_comp_edgeDiscMap_one U D p hp e₀ L marking paths e
    have hmap : CategoryTheory.Sheaf.H.map (scale ≫ P.map (arcToCircle e true (AddCommGrpCat.of M)) ≫ tr') 1 w =
        CategoryTheory.Sheaf.H.map tr' 1 (CategoryTheory.Sheaf.H.map
          (P.map (arcToCircle e true (AddCommGrpCat.of M))) 1 (CategoryTheory.Sheaf.H.map scale 1 w)) :=
      (cohomologyMap_comp _ _ 1 w).trans (cohomologyMap_comp _ _ 1 _)
    have h1 := cohomologyEquiv_pushTransport_inv (face_one_boundary_hom U D)
      (cutFacePerimeter_isClosedEmbedding U D 1).isClosedMap
      (closedEmbedding_finite_fibres _ (cutFacePerimeter_isClosedEmbedding U D 1))
      D.seam_closedEmbedding.isClosedMap (closedEmbedding_finite_fibres _ D.seam_closedEmbedding)
      (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M)) 1
      (CategoryTheory.Sheaf.H.map (P.map (arcToCircle e true (AddCommGrpCat.of M))) 1
        (CategoryTheory.Sheaf.H.map scale 1 w))
    have h2 := perimeter_arc_coordinate (TopCat.ofHom D.seam) D.seam_closedEmbedding e true
      (AddCommGrpCat.of M) hcl (CategoryTheory.Sheaf.H.map scale 1 w)
    have h3 := edgeCellCohomology_natural U D (AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of M)
      (Y := AddCommGrpCat.of M) (DistribMulAction.toAddEquiv M g)).hom e w
    refine (congrArg (fun k => circleCohomology (AddCommGrpCat.of M)
      (TopCat.FiniteClosedPushforward.cohomologyEquiv (cutFacePerimeter U D 1)
        (cutFacePerimeter_isClosedEmbedding U D 1).isClosedMap
        (closedEmbedding_finite_fibres _ (cutFacePerimeter_isClosedEmbedding U D 1)) _ 1
          (CategoryTheory.Sheaf.H.map k 1 w))) hE).trans ?_
    refine (congrArg (fun y => circleCohomology (AddCommGrpCat.of M)
      (TopCat.FiniteClosedPushforward.cohomologyEquiv (cutFacePerimeter U D 1)
        (cutFacePerimeter_isClosedEmbedding U D 1).isClosedMap
        (closedEmbedding_finite_fibres _ (cutFacePerimeter_isClosedEmbedding U D 1)) _ 1 y)) hmap).trans ?_
    refine (congrArg (circleCohomology (AddCommGrpCat.of M)) h1).trans ?_
    refine h2.trans ?_
    change edgeCellCohomology U D (AddCommGrpCat.of M) e (CategoryTheory.Sheaf.H.map scale 1 w) =
      if (1 : Fin 2) = 0 then -m else g • m
    rw [if_neg (by decide)]
    exact h3.trans (congrArg (fun a => g • a)
      ((edgeCellCohomology U D (AddCommGrpCat.of M) e).apply_symm_apply m))

/-- The coboundary of a single edge of the relative cellular complex with two faces. -/
theorem cellularTopBoundary_single_cut {G M : Type} [Group G] [AddCommGroup M]
    [DistribMulAction G M] (label : Fin 3 → G) (e : Fin 3) (m : M) (i : Fin 2) :
    cellularTopBoundary (DistribMulAction.toAddAut G M) (fun _ : Fin 3 => (0 : Fin 2))
        (fun _ : Fin 3 => (1 : Fin 2)) label (Pi.single e m) i =
      if i = 0 then -m else label e • m := by
  change (∑ e', ((Pi.single (1 : Fin 2) ((DistribMulAction.toAddAut G M (label e')).toAdd
      ((Pi.single e m : Fin 3 → M) e')) : Fin 2 → M) -
      (Pi.single (0 : Fin 2) ((Pi.single e m : Fin 3 → M) e') : Fin 2 → M))) i = _
  rw [Finset.sum_apply, Finset.sum_eq_single e]
  · fin_cases i
    · simp
    · simp only [Pi.single_eq_same, Pi.sub_apply]
      simp
      rfl
  · intro e' _ he'
    simp [Pi.single_eq_of_ne he']
  · intro h; exact absurd (Finset.mem_univ e) h

/-- The connecting map of the face/edge sequence is the relative cellular coboundary with
columns `(-m, ρ(gₑ) m)`. -/
theorem faceEdge_connecting {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (z : Fin 3 → M) :
    faceCohomology U D p hp e₀ L marking paths
      (cohomologyBoundary (faceEdgeSequence_shortExact U D L) 1
        ((edgeCohomology U D p hp e₀ L marking paths).symm z)) =
      cellularTopBoundary (DistribMulAction.toAddAut G M)
        (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2))
        (cutLabel U D p hp e₀ paths) z := by
  let Φ : (Fin 3 → M) →+ (Fin 2 → M) :=
    (faceCohomology U D p hp e₀ L marking paths).toAddMonoidHom.comp
      ((cohomologyBoundary (faceEdgeSequence_shortExact U D L) 1).comp
        (edgeCohomology U D p hp e₀ L marking paths).symm.toAddMonoidHom)
  change Φ z = _
  have key : Φ = cellularTopBoundary (DistribMulAction.toAddAut G M)
      (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2)) (cutLabel U D p hp e₀ paths) := by
    apply AddMonoidHom.functions_ext
    intro e m
    funext i
    refine Eq.trans ?_ (cellularTopBoundary_single_cut (cutLabel U D p hp e₀ paths) e m i).symm
    let x := (edgeCohomology U D p hp e₀ L marking paths).symm (Pi.single e m)
    have hnat := cohomologyBoundary_natural (faceEdgeSequence_shortExact U D L)
      (cutDiscSequence_shortExact U D (AddCommGrpCat.of M) i)
      (cutDiscSequenceDiagram U D p hp e₀ L marking paths i) 1 x
    refine (cutDiscSequenceDiagram_face U D p hp e₀ L marking paths i _).symm.trans ?_
    refine (congrArg (fun y => discInteriorCohomology (AddCommGrpCat.of M)
      (faceCellCohomology U D (AddCommGrpCat.of M) i y)) hnat.symm).trans ?_
    refine (cutDiscBoundaryCoordinate_connecting U D (AddCommGrpCat.of M) i _).trans ?_
    exact cutDiscSequenceDiagram_arc U D p hp e₀ L marking paths i e m
  rw [key]

end TopCat.Sheaf.OrientedSurface
