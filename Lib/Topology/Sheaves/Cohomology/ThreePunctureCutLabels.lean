/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Lib.Topology.Sheaves.FiniteClosedPushforward.Cohomology
public import Lib.Topology.Sheaves.Cohomology.ShortExactAcyclicQuotient
public import Lib.Topology.Sheaves.Cohomology.MayerVietorisVanishing
public import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
public import Lib.AlgebraicTopology.SingularCochains.Vanishing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Lib.Topology.Sheaves.Cohomology.ThreePunctureCutCover
public import Lib.Topology.Sheaves.Cohomology.SurfaceCoinvariants

/-!
# Labels of a three-puncture cut and the top quotient

For a three-puncture cut with path-connected complement `U` and a path-connected principal cover
of `U` with group `G`, choose the path to the centre of the second face as the path to the centre
of the first face followed by the crossing of arc `0`.  For these tree paths the label of arc `0`
is `1`, so the two faces are joined by an edge of trivial label, and the labels generate `G`:
the crossing loops generate the fundamental group and every deck element is the endpoint of a
lifted loop, since the cover is path connected.

For arbitrary face paths, let `hᵢ` carry the end of the old lifted face path to the end of the
new one.  Uniqueness and equivariance of lifts give `g'ₑ = h₁ gₑ h₀⁻¹`.  The re-twisting of the
two-face, three-edge labelled graph by `h` then transfers the bijectivity of the transport sum
from the tree paths to arbitrary paths.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace TopCat.Sheaf.OrientedSurface

/-- The tree paths: a chosen path to the centre of the first face, followed by the crossing of
arc `0` for the second face. -/
def cutTreePaths {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) [PathConnectedSpace U]
    (x₀ : U) : ∀ i : Fin 2, Path x₀ (D.faceCentre U i)
  | 0 => PathConnectedSpace.somePath x₀ (D.faceCentre U 0)
  | 1 => (PathConnectedSpace.somePath x₀ (D.faceCentre U 0)).trans (cutCrossing U D 0)

/-- The tree path to the second face goes through the first face and the crossing of arc `0`. -/
theorem cutTreePaths_one {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    [PathConnectedSpace U] (x₀ : U) :
    cutTreePaths U D x₀ 1 = (cutTreePaths U D x₀ 0).trans (cutCrossing U D 0) :=
  rfl

/-- For the tree paths, the label of arc `0` is trivial. -/
theorem cutTreeLabel_zero {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    [PathConnectedSpace U] :
    cutLabel U D p hp e₀ (cutTreePaths U D (p e₀)) 0 = 1 := by
  have hend := cutLabel_lift_endpoint U D p hp e₀ (cutTreePaths U D (p e₀)) 0
  set γ := (cutTreePaths U D (p e₀) 0).trans (cutCrossing U D 0)
  have h₁ : (γ : C(unitInterval, U)) 0 = p e₀ := path_zero_eq' _ rfl
  have hloop : hp.isCoveringMap.liftPath (cutLoop U D p hp e₀ (cutTreePaths U D (p e₀)) 0) e₀
      (by simp) 1 = e₀ := by
    have h := liftPath_trans_one' hp.isCoveringMap γ γ.symm e₀ (path_zero_eq' _ rfl) h₁
      (path_zero_eq' _ (liftPath_apply_one' hp.isCoveringMap _ _ _).symm)
    rw [liftPath_symm_one'] at h
    exact h
  rw [hloop] at hend
  have := hp.isCancelSMul
  have h1 : (cutLabel U D p hp e₀ (cutTreePaths U D (p e₀)) 0)⁻¹ = 1 :=
    IsCancelSMul.right_cancel _ _ e₀ (hend.symm.trans (one_smul G e₀).symm)
  exact inv_eq_one.mp h1

/-- For the tree paths, arc `0` joins the two faces by an edge of trivial label. -/
theorem cutTreeLabel_connected {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    [PathConnectedSpace U] :
    ∀ i j : Fin 2, Relation.ReflTransGen
      (fun a b => ∃ e : Fin 3, cutLabel U D p hp e₀ (cutTreePaths U D (p e₀)) e = 1 ∧
        ((0 = a ∧ 1 = b) ∨ (0 = b ∧ 1 = a))) i j := by
  have h0 := cutTreeLabel_zero U D p hp e₀
  intro i j
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨0, h0, Or.inl ⟨rfl, rfl⟩⟩
  · exact Relation.ReflTransGen.single ⟨0, h0, Or.inr ⟨rfl, rfl⟩⟩
  · exact Relation.ReflTransGen.refl

/-- For the tree paths, the loop of arc `e` is the based loop of `e`. -/
theorem cutTreeLoop_eq {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    [PathConnectedSpace U] (e : Fin 3) :
    (Path.Homotopic.Quotient.mk (cutLoop U D p hp e₀ (cutTreePaths U D (p e₀)) e) :
      FundamentalGroup U (p e₀)) =
      cutBasedLoop U D (p e₀) (cutTreePaths U D (p e₀) 0) e := by
  change Path.Homotopic.Quotient.mk (((cutTreePaths U D (p e₀) 0).trans (cutCrossing U D e)).trans
    ((cutTreePaths U D (p e₀) 0).trans (cutCrossing U D 0)).symm) = _
  simp only [cutBasedLoop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    quot_symm_trans, Path.Homotopic.Quotient.trans_assoc]

/-- For the tree paths, the labels generate the group of the cover. -/
theorem cutTreeLabel_generates {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    [PathConnectedSpace U] :
    Subgroup.closure (Set.range (cutLabel U D p hp e₀ (cutTreePaths U D (p e₀)))) = ⊤ := by
  set paths := cutTreePaths U D (p e₀)
  set K := Subgroup.closure (Set.range (cutLabel U D p hp e₀ paths))
  set φ := hp.fundamentalGroupToMulOpposite (⟨e₀, rfl⟩ : p ⁻¹' {p e₀})
  have hbased : ∀ e, (φ (cutBasedLoop U D (p e₀) (paths 0) e)).unop =
      (cutLabel U D p hp e₀ paths e)⁻¹ := by
    intro e
    rw [← cutTreeLoop_eq U D p hp e₀ e, cutLabel, inv_inv]
    rfl
  have hall : ∀ γ, (φ γ).unop ∈ K := by
    intro γ
    have hγ : γ ∈ Subgroup.closure (Set.range (cutBasedLoop U D (p e₀) (paths 0))) := by
      rw [cutBasedLoop_generates]; trivial
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      rw [hbased]
      exact K.inv_mem (Subgroup.subset_closure ⟨e, rfl⟩)
    | one =>
      rw [map_one, MulOpposite.unop_one]
      exact K.one_mem
    | mul x y _ _ hx hy =>
      rw [map_mul, MulOpposite.unop_mul]
      exact K.mul_mem hy hx
    | inv x _ hx =>
      rw [map_inv, MulOpposite.unop_inv]
      exact K.inv_mem hx
  rw [eq_top_iff]
  intro g _
  obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective (⟨e₀, rfl⟩ : p ⁻¹' {p e₀})
    (MulOpposite.op g)
  have := hall γ
  rwa [hγ] at this

/-- Changing the face paths changes the labels by `g'ₑ = h₁ gₑ h₀⁻¹`, where `hᵢ` carries the end of
the old lifted face path to the end of the new one. -/
theorem cutLabel_path_change {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths paths' : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) :
    ∃ h : Fin 2 → G, (∀ i, hp.isCoveringMap.liftPath (paths' i) e₀ (by simp) 1 =
      h i • hp.isCoveringMap.liftPath (paths i) e₀ (by simp) 1) ∧
      ∀ e, cutLabel U D p hp e₀ paths' e = h 1 * cutLabel U D p hp e₀ paths e * (h 0)⁻¹ := by
  have hz : ∀ i, (paths i : C(unitInterval, U)) 0 = p e₀ := fun i => path_zero_eq' _ rfl
  have hz' : ∀ i, (paths' i : C(unitInterval, U)) 0 = p e₀ := fun i => path_zero_eq' _ rfl
  have hfib : ∀ i, ∃ k : G, k • hp.isCoveringMap.liftPath (paths i) e₀ (hz i) 1 =
      hp.isCoveringMap.liftPath (paths' i) e₀ (hz' i) 1 := fun i =>
    hp.apply_eq_iff_mem_orbit.1
      (by rw [liftPath_apply_one' hp.isCoveringMap, liftPath_apply_one' hp.isCoveringMap])
  choose h hh using hfib
  refine ⟨h, fun i => (hh i).symm, fun e => ?_⟩
  set A := hp.isCoveringMap.liftPath (paths 0) e₀ (hz 0) 1
  set F := hp.isCoveringMap.liftPath (paths 1) e₀ (hz 1) 1
  have hA : p A = D.faceCentre U 0 := liftPath_apply_one' hp.isCoveringMap _ _ _
  have hc : (cutCrossing U D e : C(unitInterval, U)) 0 = p A := path_zero_eq' _ hA.symm
  have key := cutCrossing_lift_endpoint U D p hp e₀ paths e
  have key' := cutCrossing_lift_endpoint U D p hp e₀ paths' e
  rw [liftPath_trans_one' hp.isCoveringMap _ _ e₀ _ (hz 0) hc] at key
  rw [liftPath_trans_one' hp.isCoveringMap _ _ e₀ _ (hz' 0)
      (path_zero_eq' _ (liftPath_apply_one' hp.isCoveringMap _ _ _).symm),
    liftPath_point_congr' hp.isCoveringMap _ (hh 0).symm _
      (path_zero_eq' _ (by rw [hp.map_smul, hA])),
    liftPath_smul_one' hp _ A (h 0) hc, key, ← hh 1, smul_smul, smul_smul] at key'
  have hrel : (cutLabel U D p hp e₀ paths' e)⁻¹ * h 1 =
      h 0 * (cutLabel U D p hp e₀ paths e)⁻¹ := by
    have := hp.isCancelSMul
    exact IsCancelSMul.right_cancel _ _ F key'.symm
  calc cutLabel U D p hp e₀ paths' e
      = ((cutLabel U D p hp e₀ paths' e)⁻¹ * h 1 * (h 1)⁻¹)⁻¹ := by group
    _ = h 1 * cutLabel U D p hp e₀ paths e * (h 0)⁻¹ := by rw [hrel]; group

/-- The transport sum identifies the top cellular group of the labelled cut graph with the
coinvariants, for arbitrary face paths. -/
theorem cutQuotientSum_bijective {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i))
    {M : Type} [AddCommGroup M] [DistribMulAction G M] :
    Function.Bijective (topQuotientSum (DistribMulAction.toAddAut G M)
      (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2))
      (cutLabel U D p hp e₀ paths)) := by
  have : PathConnectedSpace U := hp.surjective.pathConnectedSpace hp.continuous
  set tree := cutTreePaths U D (p e₀)
  have hbij := topQuotientSum_bijective (DistribMulAction.toAddAut G M)
    (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2)) (cutLabel U D p hp e₀ tree)
    (cutTreeLabel_connected U D p hp e₀) (cutTreeLabel_generates U D p hp e₀)
  obtain ⟨h, -, hlab⟩ := cutLabel_path_change U D p hp e₀ tree paths
  have hL : cutLabel U D p hp e₀ paths =
      fun e => h ((fun _ : Fin 3 => (1 : Fin 2)) e) * cutLabel U D p hp e₀ tree e *
        (h ((fun _ : Fin 3 => (0 : Fin 2)) e))⁻¹ := funext hlab
  rw [hL]
  set R := cellularTopRetwist (DistribMulAction.toAddAut G M) (fun _ : Fin 3 => (0 : Fin 2))
    (fun _ : Fin 3 => (1 : Fin 2)) (cutLabel U D p hp e₀ tree) h
  have key : (topQuotientSum (DistribMulAction.toAddAut G M) (fun _ : Fin 3 => (0 : Fin 2))
      (fun _ : Fin 3 => (1 : Fin 2))
      (fun e => h ((fun _ : Fin 3 => (1 : Fin 2)) e) * cutLabel U D p hp e₀ tree e *
        (h ((fun _ : Fin 3 => (0 : Fin 2)) e))⁻¹) : _ → _) =
      (topQuotientSum (DistribMulAction.toAddAut G M) (fun _ : Fin 3 => (0 : Fin 2))
        (fun _ : Fin 3 => (1 : Fin 2)) (cutLabel U D p hp e₀ tree)) ∘ R.symm := by
    funext y
    rw [Function.comp_apply, ← topQuotientSum_retwist (DistribMulAction.toAddAut G M)
      (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2)) (cutLabel U D p hp e₀ tree) h
      (R.symm y), AddEquiv.apply_symm_apply]
  rw [key]
  exact hbij.comp R.symm.bijective

/-- The transport sum as an equivalence of the top cellular group of the labelled cut graph with
the coinvariants. -/
def cutQuotientEquiv {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i))
    {M : Type} [AddCommGroup M] [DistribMulAction G M] :
    cellularTopCohomology (DistribMulAction.toAddAut G M)
      (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2))
      (cutLabel U D p hp e₀ paths) ≃+ coinvariants (DistribMulAction.toAddAut G M) :=
  AddEquiv.ofBijective (topQuotientSum (DistribMulAction.toAddAut G M)
      (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2))
      (cutLabel U D p hp e₀ paths)) (cutQuotientSum_bijective U D p hp e₀ paths)

end TopCat.Sheaf.OrientedSurface
