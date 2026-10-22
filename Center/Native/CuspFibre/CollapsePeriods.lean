/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.GraphWinding
import Center.Native.CuspFibre.CollapseEdges
import Lib.AlgebraicTopology.SingularHomology.GraphCylinder

/-!
# Periods of the theta graph

The graph chain `a(β) = -β₀ e₀ + (β₀ - β₁) e₁ + β₁ e₂` of the theta graph is a cycle whose image in
the base torus has the class `β ∈ ℤ² ≅ H₁(T_B)` (`collapseBaseChain_class`).  Its coefficients are
the characters `θ_k(B₀ β)` (`collapseBaseChain_character`).  The two loops `e₁ - e₀` and
`e₂ - e₁` have lifts of displacement `(1, 0)` and `(0, 1)` (`collapseBaseEdge_g`,
`collapseBaseEdge_u`).  The same chain in the graph itself maps to `β` (`collapseGraphChain_class`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2 _root_.SingularChains _root_.SingularMayerVietoris

/-- The graph chain of a class `β` of the base torus. -/
def collapseBaseChain [ModelHypotheses] (β : L) : Chains TB 1 :=
  -(β 0) • simplexChain TB 1 (collapseBaseEdge 0) +
  (β 0 - β 1) • simplexChain TB 1 (collapseBaseEdge 1) +
  (β 1) • simplexChain TB 1 (collapseBaseEdge 2)

/-- The `k`-th edge of the theta graph as a path of the base torus. -/
def basePath [ModelHypotheses] (k : Fin 3) :
    Path (collapseBaseEdge k (stdSimplexHomeomorphUnitInterval.symm 0))
      (collapseBaseEdge k (stdSimplexHomeomorphUnitInterval.symm 1)) where
  toFun t := collapseBaseEdge k (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

theorem simplexChain_collapseBaseEdge [ModelHypotheses] (k : Fin 3) :
    simplexChain TB 1 (collapseBaseEdge k) = pathChain (basePath k) := by
  rw [pathChain]
  congr 1
  ext1 x
  exact congrArg (collapseBaseEdge k) (stdSimplexHomeomorphUnitInterval.symm_apply_apply x).symm

/-- The `k`-th edge, reparametrized to start and end at the vertices of the edge `0`. -/
def basePath' [ModelHypotheses] (k : Fin 3) :
    Path (collapseBaseEdge 0 (stdSimplexHomeomorphUnitInterval.symm 0))
      (collapseBaseEdge 0 (stdSimplexHomeomorphUnitInterval.symm 1)) :=
  (basePath k).cast (collapseBaseEdge_endpoints k).1.symm (collapseBaseEdge_endpoints k).2.symm

theorem boundary_simplexChain_collapseBaseEdge [ModelHypotheses] (k : Fin 3) :
    ((singularComplex TB).d 1 0).hom (simplexChain TB 1 (collapseBaseEdge k)) =
      pointChain (collapseBaseEdge 0 (stdSimplexHomeomorphUnitInterval.symm 1)) -
        pointChain (collapseBaseEdge 0 (stdSimplexHomeomorphUnitInterval.symm 0)) := by
  rw [simplexChain_collapseBaseEdge]
  change boundaryOne TB _ = _
  rw [boundaryOne_pathChain, (collapseBaseEdge_endpoints k).1, (collapseBaseEdge_endpoints k).2]

theorem collapseBaseChain_cycle [ModelHypotheses] (β : L) :
  ((singularComplex TB).d 1 0).hom (collapseBaseChain β) = 0 := by
  rw [collapseBaseChain]
  simp only [map_add, map_zsmul, boundary_simplexChain_collapseBaseEdge]
  rw [← add_zsmul, ← add_zsmul, show -β 0 + (β 0 - β 1) + β 1 = 0 by ring, zero_zsmul]

/-! ### The two basic loops -/

/-- The lift of the `k`-th edge as a path of `ℝ²`. -/
def liftPath [ModelHypotheses] (k : Fin 3) : Path (collapseBaseLift k 0) (collapseBaseLift k 1) where
  toFun := collapseBaseLift k
  continuous_toFun := (collapseBaseLift k).continuous
  source' := rfl
  target' := rfl

theorem liftPath_projection [ModelHypotheses] (k : Fin 3) (t : unitInterval) :
    _root_.PeriodTorusHigherHomology.coordinateProjection 2 (liftPath k t) = basePath' k t :=
  collapseBaseLift_projection k t

theorem projection_trans {a b c : Fin 2 → ℝ} {A B C : TB} (p : Path a b) (q : Path b c)
    (P : Path A B) (Q : Path B C)
    (hp : ∀ t, _root_.PeriodTorusHigherHomology.coordinateProjection 2 (p t) = P t)
    (hq : ∀ t, _root_.PeriodTorusHigherHomology.coordinateProjection 2 (q t) = Q t) (t : unitInterval) :
    _root_.PeriodTorusHigherHomology.coordinateProjection 2 ((p.trans q) t) = (P.trans Q) t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> simp [hp, hq]

/-- The class of a difference of two edges is the displacement of a lift of the loop. -/
theorem edgeDifference_class [ModelHypotheses] (j k : Fin 3) (v : Fin 2 → ℤ)
    (Λ : C(unitInterval, Fin 2 → ℝ))
    (hl : ∀ t, _root_.PeriodTorusHigherHomology.coordinateProjection 2 (Λ t) =
      ((basePath' j).trans (basePath' k).symm) t)
    (hv : Λ 1 - Λ 0 = fun i => (v i : ℝ))
    (h : ((singularComplex TB).d 1 (1 - 1)).hom
      (simplexChain TB 1 (collapseBaseEdge j) - simplexChain TB 1 (collapseBaseEdge k)) = 0) :
    ModuleHomology.cycleClass (singularComplex TB) 1
      (ModuleHomology.mkCycle (singularComplex TB) 1
        (simplexChain TB 1 (collapseBaseEdge j) - simplexChain TB 1 (collapseBaseEdge k)) h) =
      _root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 v := by
  rw [← SingularHomology.GraphCylinder.loop_class_of_lift 2 _ ((basePath' j).trans (basePath' k).symm)
    Λ v hl hv]
  apply homologyToChainClass_injective
  have h1 : homologyToChainClass TB (ModuleHomology.cycleClass (singularComplex TB) 1
      (ModuleHomology.mkCycle (singularComplex TB) 1
        (simplexChain TB 1 (collapseBaseEdge j) - simplexChain TB 1 (collapseBaseEdge k)) h)) =
      chainClass TB (simplexChain TB 1 (collapseBaseEdge j) - simplexChain TB 1 (collapseBaseEdge k)) :=
    homologyToChainClass_cycleClass TB _
  rw [h1, homologyToChainClass_loopHomologyClass, pathClass_trans, pathClass_symm, basePath',
    basePath', pathClass_cast, pathClass_cast, map_sub, simplexChain_collapseBaseEdge,
    simplexChain_collapseBaseEdge, sub_eq_add_neg]
  rfl

theorem edgeDifference_cycle [ModelHypotheses] (j k : Fin 3) :
    ((singularComplex TB).d 1 (1 - 1)).hom
      (simplexChain TB 1 (collapseBaseEdge j) - simplexChain TB 1 (collapseBaseEdge k)) = 0 := by
  change ((singularComplex TB).d 1 0).hom _ = 0
  rw [map_sub, boundary_simplexChain_collapseBaseEdge, boundary_simplexChain_collapseBaseEdge, sub_self]

theorem collapseBaseEdge_g [ModelHypotheses] : ∃ h,
  ModuleHomology.cycleClass (singularComplex TB) 1
    (ModuleHomology.mkCycle (singularComplex TB) 1
      (simplexChain TB 1 (collapseBaseEdge 1) - simplexChain TB 1 (collapseBaseEdge 0)) h) =
        _root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 ![1,0] := by
  have e1 : collapseBaseLift 1 1 = collapseBaseLift 0 1 := by
    rw [collapseBaseLift_one, collapseBaseLift_one]; rfl
  let Λ := (liftPath 1).trans ((liftPath 0).symm.cast e1 rfl)
  refine ⟨edgeDifference_cycle 1 0, edgeDifference_class 1 0 ![1,0] Λ.toContinuousMap ?_ ?_ _⟩
  · intro t
    refine projection_trans _ _ _ _ (liftPath_projection 1) (fun t => ?_) t
    exact liftPath_projection 0 _
  · change Λ 1 - Λ 0 = _
    rw [Λ.target, Λ.source, collapseBaseLift_zero, collapseBaseLift_zero]
    funext i; fin_cases i <;> norm_num

theorem collapseBaseEdge_u [ModelHypotheses] : ∃ h,
  ModuleHomology.cycleClass (singularComplex TB) 1
    (ModuleHomology.mkCycle (singularComplex TB) 1
      (simplexChain TB 1 (collapseBaseEdge 2) - simplexChain TB 1 (collapseBaseEdge 1)) h) =
        _root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 ![0,1] := by
  let c : Fin 2 → ℝ := ![0, 1]
  let tr : C(Fin 2 → ℝ, Fin 2 → ℝ) := ⟨fun x => x + c, continuous_id.add continuous_const⟩
  have e1 : collapseBaseLift 2 1 = collapseBaseLift 1 1 + c := by
    rw [collapseBaseLift_one, collapseBaseLift_one]
    funext i; fin_cases i <;> norm_num [c, Matrix.cons_val_two]
  let Λ := (liftPath 2).trans (((liftPath 1).map tr.continuous).symm.cast e1 rfl)
  refine ⟨edgeDifference_cycle 2 1, edgeDifference_class 2 1 ![0,1] Λ.toContinuousMap ?_ ?_ _⟩
  · intro t
    refine projection_trans _ _ _ _ (liftPath_projection 2) (fun t => ?_) t
    change _root_.PeriodTorusHigherHomology.coordinateProjection 2 (collapseBaseLift 1 _ + c) = _
    rw [show c = fun i => (((![0, 1] : Fin 2 → ℤ) i : ℤ) : ℝ) by
      funext i; fin_cases i <;> simp [c], coordinateProjection_add_int]
    exact liftPath_projection 1 _
  · change Λ 1 - Λ 0 = _
    rw [Λ.target, Λ.source]
    change collapseBaseLift 1 0 + c - collapseBaseLift 2 0 = _
    rw [collapseBaseLift_zero, collapseBaseLift_zero]
    funext i; fin_cases i <;> simp [c]

/-! ### The graph cycle -/

theorem collapseBaseChain_character [ModelHypotheses] (β : L) :
  collapseBaseChain β = ∑ k : Fin 3, thetaCharacter k (B0 *ᵥ β) • simplexChain TB 1 (collapseBaseEdge k) := by
  rw [collapseBaseChain, Fin.sum_univ_three]
  simp [thetaCharacter, B0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  abel_nf

theorem collapseBaseChain_class [ModelHypotheses] (β : L) :
  ModuleHomology.cycleClass (singularComplex TB) 1
    (ModuleHomology.mkCycle (singularComplex TB) 1 (collapseBaseChain β) (collapseBaseChain_cycle β)) =
      _root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 β := by
  obtain ⟨hg, eg⟩ := collapseBaseEdge_g
  obtain ⟨hu, eu⟩ := collapseBaseEdge_u
  have hz : ModuleHomology.mkCycle (singularComplex TB) 1 (collapseBaseChain β) (collapseBaseChain_cycle β) =
      β 0 • ModuleHomology.mkCycle (singularComplex TB) 1
        (simplexChain TB 1 (collapseBaseEdge 1) - simplexChain TB 1 (collapseBaseEdge 0)) hg +
      β 1 • ModuleHomology.mkCycle (singularComplex TB) 1
        (simplexChain TB 1 (collapseBaseEdge 2) - simplexChain TB 1 (collapseBaseEdge 1)) hu := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ModuleHomology.mkCycle, collapseBaseChain]
    rw [sub_zsmul, zsmul_sub, zsmul_sub, neg_zsmul]
    abel
  rw [hz, map_add, map_zsmul, map_zsmul, eg, eu, ← map_zsmul, ← map_zsmul, ← map_add]
  congr 1
  funext i
  fin_cases i <;> simp

theorem sum_thetaCharacter (w : L) : ∑ k : Fin 3, thetaCharacter k w = 0 := by
  rw [Fin.sum_univ_three]
  simp [thetaCharacter]

def collapseGraphChain [ModelHypotheses] (β : L) : Chains collapseGraph 1 :=
  ∑ k : Fin 3, thetaCharacter k (B0 *ᵥ β) • pathChain (collapseGraphEdge k)

theorem collapseGraphChain_cycle [ModelHypotheses] (β : L) :
  ((singularComplex collapseGraph).d 1 0).hom (collapseGraphChain β) = 0 := by
  rw [collapseGraphChain, map_sum]
  change ∑ k : Fin 3, boundaryOne collapseGraph
    (thetaCharacter k (B0 *ᵥ β) • pathChain (collapseGraphEdge k)) = 0
  simp only [map_zsmul, boundaryOne_pathChain]
  have h := sum_thetaCharacter (B0 *ᵥ β)
  rw [Fin.sum_univ_three] at h
  rw [Fin.sum_univ_three, ← add_zsmul, ← add_zsmul, h, zero_zsmul]

theorem pathChain_collapseGraphEdge [ModelHypotheses] (k : Fin 3) :
    pathChain ((collapseGraphEdge k).map (inclusion collapseGraph).continuous) =
      simplexChain TB 1 (collapseBaseEdge k) := by
  rw [pathChain]
  congr 1
  ext1 x
  exact congrArg (collapseBaseEdge k) (stdSimplexHomeomorphUnitInterval.symm_apply_apply x)

theorem collapseGraphChain_class [ModelHypotheses] (β : L) :
  Hmap (inclusion collapseGraph) 1
    (ModuleHomology.cycleClass (singularComplex collapseGraph) 1
      (ModuleHomology.mkCycle (singularComplex collapseGraph) 1
        (collapseGraphChain β) (collapseGraphChain_cycle β))) =
    _root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 β := by
  rw [← collapseBaseChain_class β]
  change (HomologicalComplex.homologyMap (singularChainMap (inclusion collapseGraph)) 1).hom _ = _
  rw [ModuleHomology.homologyMap_cycleClass]
  congr 1
  apply Subtype.ext
  rw [ModuleHomology.mapCycles_val]
  change inducedChain (inclusion collapseGraph) 1 (collapseGraphChain β) = collapseBaseChain β
  rw [collapseGraphChain, map_sum, collapseBaseChain_character]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, inducedChain_pathChain, pathChain_collapseGraphEdge]

end Geometry.Toric.A2
