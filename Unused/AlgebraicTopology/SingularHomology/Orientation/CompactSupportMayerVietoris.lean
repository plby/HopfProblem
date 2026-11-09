/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Orientation.CompactSupportMayerVietoris

/-!
# Unused lemmas on pullbacks along open embeddings

The unfolding of `compactPull` (`compactPull_apply`), the local classes of a pulled-back
orientation (`pullbackOrientation_cls`) and the characterization of a pulled-back orientation by
its local classes (`eq_pullbackOrientation`).  Moved verbatim from
`Lib.AlgebraicTopology.SingularHomology.Orientation.CompactSupportMayerVietoris`.
-/

open Set Function CategoryTheory Topology

@[expose] public noncomputable section

namespace PoincareDuality

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open ManifoldOrientation SingularCapProduct CochainCocycle TopologicalSpace
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

section Extension

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem compactPull_apply [T2Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) (k : ℕ)
    (J : Compacts X) (hmap : MapsTo f (J : Set X)ᶜ ((J.map f f.continuous : Compacts Y) : Set Y)ᶜ)
    (φ : RelativeCohomology Y ((J.map f f.continuous : Compacts Y) : Set Y)ᶜ k) :
    compactPull f hf k J φ = relativeCohomologyMap f hmap k φ := rfl

end Extension

section Orientation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {n : ℕ}

theorem pullbackOrientation_cls [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [T2Space Y]
    (f : C(X, Y)) (hf : IsOpenEmbedding f) (μ : Orientation Y n) (x : X)
    (hmap : MapsTo f {x}ᶜ {f x}ᶜ) :
    relativeHomologyMap f hmap n ((pullbackOrientation f hf μ).cls x) = μ.cls (f x) :=
  (localPull f hf x n).apply_symm_apply (μ.cls (f x))

/-- An orientation of `X` is the pullback of an orientation of `Y` along `f` as soon as the local
orientations correspond. -/
theorem eq_pullbackOrientation [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [T2Space Y]
    (f : C(X, Y)) (hf : IsOpenEmbedding f) (μ : Orientation Y n) (ν : Orientation X n)
    (h : ∀ x, localPull f hf x n (ν.cls x) = μ.cls (f x)) : ν = pullbackOrientation f hf μ := by
  have hcls : ν.cls = (pullbackOrientation f hf μ).cls := by
    funext x
    apply (localPull f hf x n).injective
    rw [h x]
    exact ((localPull f hf x n).apply_symm_apply (μ.cls (f x))).symm
  cases ν
  cases hp : pullbackOrientation f hf μ
  rw [hp] at hcls
  simp only at hcls
  subst hcls
  rfl

end Orientation

end PoincareDuality

end

#print axioms PoincareDuality.compactPull_apply
#print axioms PoincareDuality.pullbackOrientation_cls
#print axioms PoincareDuality.eq_pullbackOrientation
