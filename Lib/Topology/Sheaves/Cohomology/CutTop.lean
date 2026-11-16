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
public import Lib.Topology.Sheaves.Cohomology.ShortExactTopCokernel
public import Lib.Topology.Sheaves.Cohomology.ThreePunctureCutLabels
public import Lib.Topology.Sheaves.Cohomology.CutIncidence

/-!
# The top cohomology of a surface with a three-puncture cut

Let `U ⊆ X` be the complement of three points in a compact Hausdorff space, cut into two closed
faces glued along three arcs, and let `L` be a local system on `U` marked as the local system
of a principal cover with coefficients `M`.  In the face/edge sequence `0 → A → j_! L → E → 0`
the edge sheaf has no second cohomology, so `H²(j_! L)` is the cokernel of the connecting map
`H¹(E) → H²(A)`.  Under the face and edge coordinates `H²(A) ≅ M²` and `H¹(E) ≅ M³` this
connecting map is the relative cellular coboundary of the cut, so `H²(j_! L)` is the top
relative cellular cohomology of the cut.  The disc class of face `i` with coefficient `a`
corresponds to the cellular class of `a` on face `i`, and the comparison is natural in
equivariant coefficient maps.

Composing with the comparison of extension by zero and pushforward in top degree and the
quotient description of the cellular cohomology of the cut gives `H²(U, L) ≅ M_G`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace TopCat.Sheaf.OrientedSurface

/-- The class in `H²(j_! L)` of the disc of face `i` with coefficient `a`: the boundary class of
the closed triangle, pushed into the face and then into the extension by zero. -/
def cutDiscClass {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2) :
    M →+ CategoryTheory.Sheaf.H.{0} ((TopCat.Sheaf.OpenRestriction.extension U).obj L) 2 :=
  (CategoryTheory.Sheaf.H.map (faceCellToExtension U D p hp e₀ L marking paths i) 2).comp
      ((faceCellCohomology U D (AddCommGrpCat.of M) i).symm.toAddMonoidHom.comp
        (discCoefficientClass (AddCommGrpCat.of M)))

/-- The face coordinates carry the range of the connecting map of the face/edge sequence onto
the range of the relative cellular coboundary of the cut. -/
theorem cutBoundary_range_map {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) :
    (cellularTopBoundary (DistribMulAction.toAddAut G M)
        (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2))
        (cutLabel U D p hp e₀ paths)).range.map
      (faceCohomology U D p hp e₀ L marking paths).symm.toAddMonoidHom =
    (cohomologyBoundary (faceEdgeSequence_shortExact U D L) 1).range := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨(edgeCohomology U D p hp e₀ L marking paths).symm z, ?_⟩
    apply (faceCohomology U D p hp e₀ L marking paths).injective
    rw [faceEdge_connecting]
    exact ((faceCohomology U D p hp e₀ L marking paths).apply_symm_apply _).symm
  · rintro ⟨y, rfl⟩
    refine ⟨_, ⟨edgeCohomology U D p hp e₀ L marking paths y, rfl⟩, ?_⟩
    change (faceCohomology U D p hp e₀ L marking paths).symm _ = _
    apply (faceCohomology U D p hp e₀ L marking paths).injective
    rw [AddEquiv.apply_symm_apply, ← faceEdge_connecting U D p hp e₀ L marking paths]
    exact congrArg _ (congrArg _ (AddEquiv.symm_apply_apply _ y))

/-- The top relative cellular cohomology of the cut is `H²(j_! L)`: the face coordinates
identify the cokernel of the connecting map of the face/edge sequence with it, and the edge
sheaf has no second cohomology. -/
def cutCokernelEquiv {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) :
    cellularTopCohomology (DistribMulAction.toAddAut G M)
      (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2))
      (cutLabel U D p hp e₀ paths) ≃+ CategoryTheory.Sheaf.H.{0} ((TopCat.Sheaf.OpenRestriction.extension U).obj L) 2 :=
  (QuotientAddGroup.congr _ (cohomologyBoundary (faceEdgeSequence_shortExact U D L) 1).range
      (faceCohomology U D p hp e₀ L marking paths).symm
      (cutBoundary_range_map U D p hp e₀ L marking paths)).trans
    (topCokernelEquiv (faceEdgeSequence_shortExact U D L)
      (edgeCohomology_two_vanishes U D p hp e₀ L marking paths))

/-- The cokernel equivalence sends the class of face coordinates `z` to the image in
`H²(j_! L)` of the face class with coordinates `z`. -/
theorem cutCokernelEquiv_mk {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (z : Fin 2 → M) :
    cutCokernelEquiv U D p hp e₀ L marking paths (QuotientAddGroup.mk z) =
      CategoryTheory.Sheaf.H.map (faceEdgeSequence U D L).f 2
        ((faceCohomology U D p hp e₀ L marking paths).symm z) :=
  topCokernelEquiv_mk (faceEdgeSequence_shortExact U D L)
    (edgeCohomology_two_vanishes U D p hp e₀ L marking paths) _

/-- The comparison of `H²(j_! L)` with the top relative cellular cohomology of the cut. -/
def cutCellularComparison {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) :
    CategoryTheory.Sheaf.H.{0} ((TopCat.Sheaf.OpenRestriction.extension U).obj L) 2 ≃+
      cellularTopCohomology (DistribMulAction.toAddAut G M)
      (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2))
      (cutLabel U D p hp e₀ paths) :=
  (cutCokernelEquiv U D p hp e₀ L marking paths).symm

/-- The disc class of face `i` with coefficient `a` is the cellular class of `a` on face `i`. -/
theorem cutCellularComparison_disc {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2) (a : M) :
    cutCellularComparison U D p hp e₀ L marking paths (cutDiscClass U D p hp e₀ L marking paths i a) = QuotientAddGroup.mk (Pi.single i a) := by
  change (cutCokernelEquiv U D p hp e₀ L marking paths).symm _ = _
  rw [AddEquiv.symm_apply_eq, cutCokernelEquiv_mk, ← faceCohomology_single]
  exact (congrArg (fun g => CategoryTheory.Sheaf.H.map g 2 _) (Category.assoc _ _ _).symm).trans
    (cohomologyMap_comp _ _ 2 _)

/-- The top comparison `H²(U, L) ≅ M_G` of the cut: from the pushforward to the extension by
zero, to the top relative cellular cohomology of the cut, to the coinvariants. -/
def cutTopComparison {X : TopCat.{0}} [CompactSpace X] [T2Space X] (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) :
    CategoryTheory.Sheaf.H.{0}
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (TopCat.Sheaf.OpenRestriction.inclusion U)).obj L) 2 ≃+
      coinvariants (DistribMulAction.toAddAut G M) :=
  (extensionTopEquiv U L (D.punctureFinset U) (D.mem_open_iff U)).symm.trans
      ((cutCellularComparison U D p hp e₀ L marking paths).trans (cutQuotientEquiv U D p hp e₀ paths))

/-- The cellular comparison is natural in equivariant coefficient maps. -/
theorem cutCellularComparison_natural {X : TopCat.{0}} [CompactSpace X] [T2Space X] (U : Opens X)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (C : ThreePunctureCut X U) (paths : ∀ i : Fin 2, Path (p e₀) (C.faceCentre U i))
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (L L' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (marking' : L' ≅ PrincipalCoverLocalSystem.sheaf (M := N) p hp)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (f : L ⟶ L') (hmark : f ≫ marking'.hom = marking.hom ≫ principalCoefficientMap p hp φ hφ)
    (z : CategoryTheory.Sheaf.H.{0} ((TopCat.Sheaf.OpenRestriction.extension U).obj L) 2) :
    cutCellularComparison U C p hp e₀ L' marking' paths
      (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.extension U).map f) 2 z) =
    cellularCoefficientMap (DistribMulAction.toAddAut G M) (DistribMulAction.toAddAut G N) φ hφ
      (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2)) (cutLabel U C p hp e₀ paths)
      (cutCellularComparison U C p hp e₀ L marking paths z) := by
  obtain ⟨w, rfl⟩ := (cutCokernelEquiv U C p hp e₀ L marking paths).surjective z
  change (cutCokernelEquiv U C p hp e₀ L' marking' paths).symm _ =
    cellularCoefficientMap _ _ φ hφ _ _ _ ((cutCokernelEquiv U C p hp e₀ L marking paths).symm _)
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_eq]
  induction w using QuotientAddGroup.induction_on with
  | H y =>
  change _ = cutCokernelEquiv U C p hp e₀ L' marking' paths (QuotientAddGroup.mk fun i => φ (y i))
  rw [cutCokernelEquiv_mk, cutCokernelEquiv_mk]
  have hy : (fun i : Fin 2 => φ (y i)) =
      faceCohomology U C p hp e₀ L' marking' paths
        (CategoryTheory.Sheaf.H.map (faceEdgeSequenceMap U C f).τ₁ 2
          ((faceCohomology U C p hp e₀ L marking paths).symm y)) := by
    rw [faceCohomology_natural U C p hp e₀ paths L L' marking marking' φ hφ f hmark,
      AddEquiv.apply_symm_apply]
  rw [hy]
  exact (cohomologyMap_comp _ _ 2 _).symm.trans
    ((congrArg (fun g => CategoryTheory.Sheaf.H.map g 2 _) (faceEdgeSequenceMap U C f).comm₁₂.symm).trans
      ((cohomologyMap_comp _ _ 2 _).trans
        (congrArg (CategoryTheory.Sheaf.H.map (faceEdgeSequence U C L').f 2)
          (AddEquiv.symm_apply_apply _ _).symm)))

end TopCat.Sheaf.OrientedSurface
