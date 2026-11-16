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
public import Lib.Topology.Sheaves.Cohomology.CutTop

/-!
# Naturality of the top comparison of a three-puncture cut

The top comparison `H²(U, L) ≅ M_G` of a three-puncture cut is natural in morphisms of local
systems covering an equivariant coefficient map.  For a morphism `F ⟶ H` of sheaves on `X`
whose restriction to `U` covers an equivariant coefficient map, the comparison commutes with
the maps induced on `H²(U, -)` through the units `F ⟶ j_* j^* F`.  In particular this applies to
the morphisms given by pairing with a global section of a third sheaf, where the coefficient
map is pairing with an invariant element and the map on coinvariants is the induced left or
right pairing.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace TopCat.Sheaf.OrientedSurface

/-- The top comparison of a cut is natural in morphisms of marked local systems. -/
theorem cutTopComparison_natural {X : TopCat.{0}} [CompactSpace X] [T2Space X] (U : Opens X)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (C : ThreePunctureCut X U) (paths : ∀ i : Fin 2, Path (p e₀) (C.faceCentre U i))
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (L L' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (marking' : L' ≅ PrincipalCoverLocalSystem.sheaf (M := N) p hp)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (f : L ⟶ L') (hmark : f ≫ marking'.hom = marking.hom ≫ principalCoefficientMap p hp φ hφ)
    (z : CategoryTheory.Sheaf.H.{0} ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.Sheaf.OpenRestriction.inclusion U)).obj L) 2) :
    cutTopComparison U C p hp e₀ L' marking' paths
      (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.Sheaf.OpenRestriction.inclusion U)).map f) 2 z) =
    coinvariantMap (DistribMulAction.toAddAut G M) (DistribMulAction.toAddAut G N) φ hφ
      (cutTopComparison U C p hp e₀ L marking paths z) := by
  obtain ⟨x, rfl⟩ := (extensionTopEquiv U L (C.punctureFinset U) (C.mem_open_iff U)).surjective z
  have hcomp : CategoryTheory.Sheaf.H.map
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.Sheaf.OpenRestriction.inclusion U)).map f) 2
        (extensionTopEquiv U L (C.punctureFinset U) (C.mem_open_iff U) x) =
      extensionTopEquiv U L' (C.punctureFinset U) (C.mem_open_iff U)
        (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.extension U).map f) 2 x) :=
    (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm.trans
      ((congrArg (fun g => CategoryTheory.Sheaf.H.map g 2 x)
        (extensionToPushforward_natural U f).symm).trans (CategoryTheory.Sheaf.H.map_comp_apply _ _ _))
  rw [hcomp]
  change cutQuotientEquiv U C p hp e₀ paths (cutCellularComparison U C p hp e₀ L' marking' paths
      ((extensionTopEquiv U L' _ _).symm (extensionTopEquiv U L' _ _ _))) =
    coinvariantMap _ _ φ hφ (cutQuotientEquiv U C p hp e₀ paths (cutCellularComparison U C p hp e₀ L
      marking paths ((extensionTopEquiv U L _ _).symm (extensionTopEquiv U L _ _ x))))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
    cutCellularComparison_natural U p hp e₀ C paths L L' marking marking' φ hφ f hmark]
  exact topQuotientSum_natural (DistribMulAction.toAddAut G M) (DistribMulAction.toAddAut G N) φ hφ
    (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2)) (cutLabel U C p hp e₀ paths)
    (cutCellularComparison U C p hp e₀ L marking paths x)

/-- The top comparison of a cut commutes with a morphism of sheaves on the ambient space whose
restriction covers an equivariant coefficient map, read through the units `F ⟶ j_* j^* F`. -/
theorem cutTopComparison_restriction_natural {X : TopCat.{0}} [CompactSpace X] [T2Space X] (U : Opens X)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (C : ThreePunctureCut X U) (paths : ∀ i : Fin 2, Path (p e₀) (C.faceCentre U i))
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (F H : TopCat.Sheaf AddCommGrpCat.{0} X) (f : F ⟶ H)
    (marking : (TopCat.Sheaf.OpenRestriction.restriction U).obj F ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (marking' : (TopCat.Sheaf.OpenRestriction.restriction U).obj H ≅ PrincipalCoverLocalSystem.sheaf (M := N) p hp)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (hmark : (TopCat.Sheaf.OpenRestriction.restriction U).map f ≫ marking'.hom =
      marking.hom ≫ principalCoefficientMap p hp φ hφ)
    (z : CategoryTheory.Sheaf.H.{0} F 2) :
    cutTopComparison U C p hp e₀ _ marking' paths
      (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).app H) 2
        (CategoryTheory.Sheaf.H.map f 2 z)) =
    coinvariantMap (DistribMulAction.toAddAut G M) (DistribMulAction.toAddAut G N) φ hφ
      (cutTopComparison U C p hp e₀ _ marking paths
        (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).app F) 2 z)) := by
  have hunit : CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).app H) 2
      (CategoryTheory.Sheaf.H.map f 2 z) =
      CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
          (TopCat.Sheaf.OpenRestriction.inclusion U)).map
          ((TopCat.Sheaf.OpenRestriction.restriction U).map f)) 2
        (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).app F) 2 z) :=
    (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm.trans
      ((congrArg (fun g => CategoryTheory.Sheaf.H.map g 2 z)
        ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).naturality f)).trans
        (CategoryTheory.Sheaf.H.map_comp_apply _ _ _))
  rw [hunit]
  exact cutTopComparison_natural U p hp e₀ C paths _ _ marking marking' φ hφ _ hmark _

/-- Under the top comparison of a cut, pairing on the left with a global section whose
restriction covers pairing with an invariant element is the induced left pairing on
coinvariants. -/
theorem cutTopComparison_leftPairing {X : TopCat.{0}} [CompactSpace X] [T2Space X] (U : Opens X)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (C : ThreePunctureCut X U) (paths : ∀ i : Fin 2, Path (p e₀) (C.faceCentre U i))
    {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [DistribMulAction G M] [DistribMulAction G N] [DistribMulAction G P]
    (F F' H : TopCat.Sheaf AddCommGrpCat.{0} X)
    (μ : CategoryTheory.Sheaf.Leray.SingularComparison.SheafBilinear F' F H)
    (x : F'.obj.obj (op ⊤)) (x₀ : N) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (ν : N →+ M →+ P) (hν : ∀ (g : G) (a : N) (b : M), ν (g • a) (g • b) = g • ν a b)
    (marking : (TopCat.Sheaf.OpenRestriction.restriction U).obj F ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (marking' : (TopCat.Sheaf.OpenRestriction.restriction U).obj H ≅ PrincipalCoverLocalSystem.sheaf (M := P) p hp)
    (hmark : (TopCat.Sheaf.OpenRestriction.restriction U).map
      (CategoryTheory.Sheaf.Leray.SingularComparison.leftSectionMorphism F' F H μ x) ≫ marking'.hom =
      marking.hom ≫ principalCoefficientMap p hp (ν x₀)
        (leftCoefficient_equivariant (DistribMulAction.toAddAut G M) (DistribMulAction.toAddAut G N)
          (DistribMulAction.toAddAut G P) ν hν x₀ hx₀))
    (z : CategoryTheory.Sheaf.H.{0} F 2) :
    cutTopComparison U C p hp e₀ _ marking' paths
      (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).app H) 2
        (CategoryTheory.Sheaf.H.map
          (CategoryTheory.Sheaf.Leray.SingularComparison.leftSectionMorphism F' F H μ x) 2 z)) =
    coinvariantLeftPairing (DistribMulAction.toAddAut G M) (DistribMulAction.toAddAut G N)
      (DistribMulAction.toAddAut G P) ν hν x₀ hx₀
      (cutTopComparison U C p hp e₀ _ marking paths
        (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).app F) 2 z)) :=
  cutTopComparison_restriction_natural U p hp e₀ C paths F H _ marking marking' (ν x₀)
    (leftCoefficient_equivariant (DistribMulAction.toAddAut G M) (DistribMulAction.toAddAut G N)
      (DistribMulAction.toAddAut G P) ν hν x₀ hx₀) hmark z

/-- Under the top comparison of a cut, pairing on the right with a global section whose
restriction covers pairing with an invariant element is the induced right pairing on
coinvariants. -/
theorem cutTopComparison_rightPairing {X : TopCat.{0}} [CompactSpace X] [T2Space X] (U : Opens X)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (C : ThreePunctureCut X U) (paths : ∀ i : Fin 2, Path (p e₀) (C.faceCentre U i))
    {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [DistribMulAction G M] [DistribMulAction G N] [DistribMulAction G P]
    (F F' H : TopCat.Sheaf AddCommGrpCat.{0} X)
    (μ : CategoryTheory.Sheaf.Leray.SingularComparison.SheafBilinear F F' H)
    (x : F'.obj.obj (op ⊤)) (x₀ : N) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (ν : M →+ N →+ P) (hν : ∀ (g : G) (a : M) (b : N), ν (g • a) (g • b) = g • ν a b)
    (marking : (TopCat.Sheaf.OpenRestriction.restriction U).obj F ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (marking' : (TopCat.Sheaf.OpenRestriction.restriction U).obj H ≅ PrincipalCoverLocalSystem.sheaf (M := P) p hp)
    (hmark : (TopCat.Sheaf.OpenRestriction.restriction U).map
      (CategoryTheory.Sheaf.Leray.SingularComparison.rightSectionMorphism F F' H μ x) ≫ marking'.hom =
      marking.hom ≫ principalCoefficientMap p hp (rightCoefficient ν x₀)
        (rightCoefficient_equivariant (DistribMulAction.toAddAut G M) (DistribMulAction.toAddAut G N)
          (DistribMulAction.toAddAut G P) ν hν x₀ hx₀))
    (z : CategoryTheory.Sheaf.H.{0} F 2) :
    cutTopComparison U C p hp e₀ _ marking' paths
      (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).app H) 2
        (CategoryTheory.Sheaf.H.map
          (CategoryTheory.Sheaf.Leray.SingularComparison.rightSectionMorphism F F' H μ x) 2 z)) =
    coinvariantRightPairing (DistribMulAction.toAddAut G M) (DistribMulAction.toAddAut G N)
      (DistribMulAction.toAddAut G P) ν hν x₀ hx₀
      (cutTopComparison U C p hp e₀ _ marking paths
        (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).app F) 2 z)) :=
  cutTopComparison_restriction_natural U p hp e₀ C paths F H _ marking marking' (rightCoefficient ν x₀)
    (rightCoefficient_equivariant (DistribMulAction.toAddAut G M) (DistribMulAction.toAddAut G N)
      (DistribMulAction.toAddAut G P) ν hν x₀ hx₀) hmark z

end TopCat.Sheaf.OrientedSurface
