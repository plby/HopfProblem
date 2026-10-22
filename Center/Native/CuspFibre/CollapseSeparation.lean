/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.DoubleHomology
import Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder

/-!
# Separation of the double locus

The cusp fibre `W` is Hausdorff, hence so are its double locus `D` and the three double spheres
`D_k`.  The two triple points `P ≠ Q` form a discrete subspace of `D` and of `W`, and so do their
preimages on each sphere.  Each double sphere `ℙ¹ → D → W` is an embedding (an injective map from
a compact space to a Hausdorff space) whose two poles go to the distinct points `P` and `Q`.
These are the separation hypotheses under which the relative computations modulo `{P, Q}` apply.
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2

theorem doubleLocus_t2 [ModelHypotheses] : T2Space D := inferInstance

theorem doubleSphere_range_t2 [ModelHypotheses] (k : Fin 3) : T2Space (Set.range (doubleSphere k)) :=
  inferInstance

/-- A two-point subspace of a Hausdorff space is discrete. -/
theorem pair_discrete {X : Type} [TopologicalSpace X] [T2Space X] (a b : X) :
    DiscreteTopology (↥({a, b} : Set X)) := by
  have : Finite (↥({a, b} : Set X)) := ((Set.finite_singleton b).insert a).to_subtype
  infer_instance

theorem doubleEndpoints_discrete [ModelHypotheses] : DiscreteTopology (↥({tripleP,tripleQ} : Set D)) :=
  pair_discrete _ _

theorem fibreEndpoints_discrete [ModelHypotheses] :
  DiscreteTopology (↥({(tripleP : D).1,(tripleQ : D).1} : Set W)) :=
  pair_discrete _ _

theorem sphereEndpoints_discrete [ModelHypotheses] (k : Fin 3) :
  DiscreteTopology (↥({p : CP 1 | doubleSphere k p = tripleP ∨ doubleSphere k p = tripleQ})) := by
  have hfin : Set.Finite {p : CP 1 | doubleSphere k p = tripleP ∨ doubleSphere k p = tripleQ} := by
    have h := ((Set.finite_singleton tripleQ).insert tripleP).preimage
      (doubleSphere_injective k).injOn
    exact h.subset fun p hp => hp
  have := hfin.to_subtype
  infer_instance

theorem doubleSphere_inclusion_embedding [ModelHypotheses] (k : Fin 3) :
  Topology.IsEmbedding ((inclusion doubleLocus).comp (doubleSphere k)) :=
  (((inclusion doubleLocus).comp (doubleSphere k)).continuous.isClosedEmbedding
    (Subtype.val_injective.comp (doubleSphere_injective k))).isEmbedding

theorem doubleSphere_inclusion_poles_ne [ModelHypotheses] (k : Fin 3) :
  ((inclusion doubleLocus).comp (doubleSphere k)) SingularHomology.ProjectiveLineCylinder.zeroPole ≠
    ((inclusion doubleLocus).comp (doubleSphere k)) SingularHomology.ProjectiveLineCylinder.infinityPole := by
  intro h
  apply tripleP_ne_tripleQ
  apply Subtype.ext
  rw [← (doubleSphere_endpoints k).1, ← (doubleSphere_endpoints k).2]
  exact h

end Geometry.Toric.A2
