/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Relative.Functoriality
public import Lib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Relative homology modulo a totally disconnected subspace

If `V ⊆ X` is a totally disconnected subspace (for instance a finite discrete set of points),
then `H₁(V) = H₂(V) = 0`, and the exact segment `H₂(V) → H₂(X) → H₂(X, V) → H₁(V)` of the pair
shows that the relative projection `H₂(X) → H₂(X, V)` is an isomorphism
(`absoluteRelativeTwoEquiv`).  It is natural for maps of pairs carrying `V` into another totally
disconnected subspace (`absoluteRelativeTwoEquiv_natural`).

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §2.1, the long exact sequence of a pair

## Tags

relative homology, totally disconnected, long exact sequence
-/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace RelativeSingularHomology
open _root_.RelativeSingularHomology _root_.SingularMayerVietoris

/-- For a totally disconnected subspace `V`, the relative projection `H₂(X) → H₂(X, V)`, as a
linear equivalence. -/
def absoluteRelativeTwoEquiv {X : Type} [TopologicalSpace X] (V : Set X)
    [TotallyDisconnectedSpace V] : SingularHomology X 2 ≃ₗ[ℤ] RelativeHomology X V 2 :=
  LinearEquiv.ofBijective (relativeProjectionHomologyMap V 2) <| by
    have h2 : Subsingleton (SingularHomology V 2) :=
      _root_.SingularHomology.totallyDisconnected_homology_subsingleton V 2 (by norm_num)
    have h1 : Subsingleton (SingularHomology V 1) :=
      _root_.SingularHomology.totallyDisconnected_homology_subsingleton V 1 (by norm_num)
    constructor
    · rw [← LinearMap.ker_eq_bot, ← pair_exact_at_space, LinearMap.range_eq_bot]
      ext a
      rw [Subsingleton.elim a 0, map_zero]
      rfl
    · rw [← LinearMap.range_eq_top]
      change LinearMap.range (relativeProjectionHomologyMap V (1 + 1)) = ⊤
      rw [pair_exact_at_pair, LinearMap.ker_eq_top]
      ext a
      exact Subsingleton.elim _ _

theorem absoluteRelativeTwoEquiv_apply {X : Type} [TopologicalSpace X] (V : Set X)
    [TotallyDisconnectedSpace V] (a : SingularHomology X 2) :
    absoluteRelativeTwoEquiv V a = relativeProjectionHomologyMap V 2 a := rfl

/-- The equivalence `absoluteRelativeTwoEquiv` is natural for maps of pairs. -/
theorem absoluteRelativeTwoEquiv_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (V : Set X) (V' : Set Y) [TotallyDisconnectedSpace V] [TotallyDisconnectedSpace V']
    (f : C(X,Y)) (hf : Set.MapsTo f V V') (a : SingularHomology X 2) :
    relativeHomologyMap f hf 2 (absoluteRelativeTwoEquiv V a) =
      absoluteRelativeTwoEquiv V' (singularHomologyMap f 2 a) :=
  LinearMap.congr_fun (relativeHomologyMap_relativeProjectionHomologyMap f hf 2) a

end RelativeSingularHomology
