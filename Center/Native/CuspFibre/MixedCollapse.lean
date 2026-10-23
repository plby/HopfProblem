/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.MixedCycles
import Lib.Geometry.Toric.A2.HomologySurjectivity
import Lib.Geometry.Toric.A2.MixedCycleCoordinates
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Center.Native.CuspFibre.CollapseCoordinates
import Center.Native.CuspFibre.CollapseEdges
import Center.Native.CuspFibre.CollapsePeriods
import Center.Native.CuspFibre.CollapseSeparation
import Lib.AlgebraicTopology.SingularHomology.GraphCylinder
import Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder
import Lib.AlgebraicTopology.SingularHomology.Relative.Disconnected

/-!
# The mixed collapse

The collapse `c : F = T_B × T_f → W` sends the mixed cycle `β × v` to

  `c_*(β × v) = ∑_k θ_k(B₀ β) θ_k(v) [D_k]`   (`mixedCycle_collapse`).

The base class `β` is represented by the graph cycle of the theta graph, the cross product is
natural in the base, and over the theta graph the collapse is a graph cylinder whose edges are
collapsed cylinders onto the double spheres `D_k` with angular characters `θ_k`; the graph
cylinder formula then computes the class.  The source coordinates are the geometric ones: in the
coordinates of `H₂(F) ≅ ⋀²ℤ⁴`, `β × v ↦ (0, β₀v₀, β₀v₁, β₁v₀, β₁v₁, 0)`, and the base and angular
subtori have coordinates `(1, 0, 0, 0, 0, 0)` and `(0, 0, 0, 0, 0, 1)`
(`Lib.Geometry.Toric.A2.MixedCycleCoordinates`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2 _root_.SingularChains _root_.SingularMayerVietoris _root_.RelativeSingularHomology
open SingularHomology.ProjectiveLineCylinder

theorem doubleClass_eq_sphere [ModelHypotheses] (k : Fin 3) :
  doubleClass k = Hmap (inclusion doubleLocus) 2 (Hmap (doubleSphere k) 2 positiveClass) := by
  apply (fibreHomologyCoordinates 2).injective
  rw [doubleClass, LinearEquiv.apply_symm_apply, ← projectiveLineClass_eq_positiveClass,
    fibreHomologyCoordinates_double]
  rfl

/-- The collapsed cylinder `D_k ∘ Φ_{θ_k(v)}` of the `k`-th edge. -/
def collapseStrip [ModelHypotheses] (k : Fin 3) (v : L) : C(unitInterval × AddCircle (1 : ℝ),D) :=
  (doubleSphere k).comp (polarMap (thetaCharacter k v))

private theorem doubleSphere_poles [ModelHypotheses] (k : Fin 3) :
    Set.MapsTo (doubleSphere k) poles ({tripleP,tripleQ} : Set D) := by
  rintro p (hp | hp)
  · rw [hp]; exact Or.inl (doubleSphere_endpoints k).1
  · rw [Set.mem_singleton_iff] at hp
    rw [hp]; exact Or.inr (doubleSphere_endpoints k).2

theorem collapseStrip_boundary [ModelHypotheses] (k : Fin 3) (v : L) :
  Set.MapsTo (collapseStrip k v) cylinderBoundary ({tripleP,tripleQ} : Set D) :=
  (doubleSphere_poles k).comp (polarMap_boundary _)

theorem collapseStrip_relative [ModelHypotheses] (k : Fin 3) (v : L) :
  relativeHomologyMap (collapseStrip k v) (collapseStrip_boundary k v) 2 cylinderClass =
    thetaCharacter k v • relativeProjectionHomologyMap ({tripleP,tripleQ} : Set D) 2
      (Hmap (doubleSphere k) 2 positiveClass) := by
  have e := relativeHomologyMap_comp_apply (polarMap (thetaCharacter k v)) (doubleSphere k)
    (polarMap_boundary _) (doubleSphere_poles k) (collapseStrip_boundary k v) 2 cylinderClass
  refine e.symm.trans ?_
  rw [polarMap_degree, map_zsmul]
  congr 1
  exact LinearMap.congr_fun
    (relativeHomologyMap_relativeProjectionHomologyMap (doubleSphere k) (doubleSphere_poles k) 2)
    positiveClass

/-! ### The collapse over the theta graph -/

/-- The collapse restricted to the theta graph times the angular torus. -/
def collapseGraphCollapse [ModelHypotheses] : C(collapseGraph × Tf,W) :=
  collapse.comp ((productF : C(TB × Tf,F)).comp
    ((inclusion collapseGraph).prodMap (ContinuousMap.id Tf)))

theorem collapseGraphCollapse_edge [ModelHypotheses] (k : Fin 3)
    (t : unitInterval) (y : Tf) :
  collapseGraphCollapse (collapseGraphEdge k t,y) =
    ((inclusion doubleLocus).comp (doubleSphere k))
      (polarMap 1 (t,torusCharacter 2 (collapseCharacterRow k) y)) :=
  collapse_edge_character k t y

theorem collapseGraphCollapse_vertex [ModelHypotheses] (j : Fin 2) :
  ∃ p : (↥({(tripleP : D).1,(tripleQ : D).1} : Set W)),
    ∀ y : Tf, collapseGraphCollapse (collapseGraphVertex j,y) = p.val := by
  fin_cases j
  · refine ⟨⟨(tripleP : D).1, Or.inl rfl⟩, fun y => ?_⟩
    change collapseGraphCollapse (collapseGraphEdge 0 0, y) = _
    rw [collapseGraphCollapse_edge, polarMap_zero_left]
    exact congrArg Subtype.val (doubleSphere_endpoints 0).1
  · refine ⟨⟨(tripleQ : D).1, Or.inr rfl⟩, fun y => ?_⟩
    change collapseGraphCollapse (collapseGraphEdge 0 1, y) = _
    rw [collapseGraphCollapse_edge, polarMap_one_left]
    exact congrArg Subtype.val (doubleSphere_endpoints 0).2

theorem mixedCycle_collapse [ModelHypotheses] (β v : L) :
  Hmap collapse 2 (mixedCycle β v) =
    ∑ k, (thetaCharacter k (B0 *ᵥ β) * thetaCharacter k v) • doubleClass k := by
  have hmix : Hmap collapseGraphCollapse 2
      (_root_.SingularHomology.crossProductHomology collapseGraph Tf 1
        (ModuleHomology.cycleClass (singularComplex collapseGraph) 1
          (ModuleHomology.mkCycle (singularComplex collapseGraph) 1
            (collapseGraphChain β) (collapseGraphChain_cycle β)))
        (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 v)) =
      ∑ k : Fin 3, (thetaCharacter k (B0 *ᵥ β) * ∑ i, collapseCharacterRow k i * v i) •
        Hmap ((inclusion doubleLocus).comp (doubleSphere k)) 2 positiveClass := by
    let := fibreEndpoints_discrete
    exact SingularHomology.GraphCylinder.mixed_cycle 2
      ({(tripleP : D).1,(tripleQ : D).1} : Set W)
      2 collapseGraphVertex (fun _ => 0) (fun _ => 1) collapseGraphEdge
      collapseGraph_isFiniteGraph (fun k => thetaCharacter k (B0 *ᵥ β))
      (collapseGraphChain_cycle β) collapseGraphCollapse collapseGraphCollapse_vertex
      (fun k => (inclusion doubleLocus).comp (doubleSphere k))
      doubleSphere_inclusion_embedding doubleSphere_inclusion_poles_ne collapseCharacterRow
      (by
        intro k
        have h := congrArg Subtype.val (doubleSphere_endpoints k).1
        change ((doubleSphere k zeroPole : D) : W) ∈ ({(tripleP : D).1,(tripleQ : D).1} : Set W)
        rw [show ((doubleSphere k zeroPole : D) : W) = (tripleP : D).1 from h]
        exact Set.mem_insert _ _)
      (by
        intro k
        have h := congrArg Subtype.val (doubleSphere_endpoints k).2
        change ((doubleSphere k infinityPole : D) : W) ∈ ({(tripleP : D).1,(tripleQ : D).1} : Set W)
        rw [show ((doubleSphere k infinityPole : D) : W) = (tripleQ : D).1 from h]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
      collapseGraphCollapse_edge v
  have hbase := SingularHomology.GraphCylinder.replace_base_cycle (inclusion collapseGraph)
    (collapse.comp (productF : C(TB × Tf, F)))
    (ModuleHomology.cycleClass (singularComplex collapseGraph) 1
      (ModuleHomology.mkCycle (singularComplex collapseGraph) 1
        (collapseGraphChain β) (collapseGraphChain_cycle β)))
    (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 β)
    (_root_.PeriodTorusHigherHomology.coordinateH1Equiv 2 v) (collapseGraphChain_class β)
  rw [← productF_crossProduct_mixedCycle, ← _root_.SingularHomology.singularHomologyMap_comp_apply, hbase]
  refine hmix.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [collapseCharacter_row, doubleClass_eq_sphere, _root_.SingularHomology.singularHomologyMap_comp_apply]

end Geometry.Toric.A2
