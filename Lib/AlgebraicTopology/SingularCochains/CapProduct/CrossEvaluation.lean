/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing

/-!
# Cup products against edge cross products

A degree-one cocycle vanishes on every constant edge, and every formal simplex of the recursive
edge cross product `E_q(v, w)` starts at a vertex with first coordinate `v₀`.  These two
normalizations give the cup–cross evaluation `(pr_X^* a ∪ pr_Y^* b)(u × z) = a(u) b(z)` for a
degree-one cocycle `a`, on chains and on homology.

## Main results

* `SingularIntegralCohomology.oneCocycle_constantEdge`
* `SingularIntegralCohomology.formalEdgeCrossProduct_firstVertex`
-/

noncomputable section
universe u v w
open CategoryTheory AlgebraicTopology
open scoped BigOperators Matrix DirectSum TensorProduct
open Topology
open scoped ContinuousMap

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-- A degree-one cocycle vanishes on a constant edge: its coboundary on the constant triangle is
`a(e) - a(e) + a(e)`. -/
theorem oneCocycle_constantEdge (X : TopCat.{0})
    (a : SingularCapProduct.Cochain X 1) (ha : SingularCapProduct.coboundary 1 a = 0)
    (x : X) : a (TopCat.SingularSmallChains.simplexChain X 1 (ContinuousMap.const _ x)) = 0 := by
  have h := LinearMap.congr_fun ha (SingularChains.simplexChain X 2 (ContinuousMap.const _ x))
  rw [SingularCapProduct.coboundary_apply, LinearMap.zero_apply] at h
  have hb := SingularChains.boundaryTwo_simplex X (ContinuousMap.const _ x)
  erw [hb] at h
  simp only [ContinuousMap.const_comp, map_add, map_sub, sub_self, zero_add] at h
  exact h

open Classical in
/-- Every formal simplex of the recursive edge cross product starts at a vertex whose first
coordinate is the first vertex of the edge. -/
theorem formalEdgeCrossProduct_firstVertex {V : Type u} {W : Type v} (q : ℕ)
    (v : Fin 2 → V) (w : Fin (q+1) → W) (s : Fin (q+2) → V × W)
    (hs : s ∈ (SingularHomology.formalEdgeCrossProduct q
      (SingularMayerVietoris.formalSimplex v) (SingularMayerVietoris.formalSimplex w)).support) :
    (s 0).1 = v 0 := by
  cases q with
  | zero =>
    rw [SingularHomology.formalEdgeCrossProduct_zero_simplex_right,
      SingularMayerVietoris.formalMap_simplex] at hs
    have hs' : s = (fun x => (x, w 0)) ∘ v := by
      simpa [SingularMayerVietoris.formalSimplex] using hs
    subst hs'
    rfl
  | succ q =>
    rw [SingularHomology.formalEdgeCrossProduct_simplex_succ] at hs
    have hmem := Finsupp.mapDomain_support hs
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hmem
    rfl

end SingularIntegralCohomology

end
