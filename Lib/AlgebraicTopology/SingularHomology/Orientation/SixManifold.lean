/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityUnions

/-!
# Closed oriented six-manifolds with vanishing low homology

For a closed oriented `6`-manifold `M`, Poincaré duality `H^k(M) ≅ H_{6-k}(M)` and the universal
coefficient theorem `H^{q+1}(M) ≅ Hom(H_{q+1}(M), ℤ)` (valid when `H_q(M)` is projective) turn
vanishing of low (co)homology into vanishing of high homology (the accepted textbook P49):

* if `M` is path-connected and `H_1 = H_2 = 0`, then `H^1 = H^2 = 0`, so `H_5 = H_4 = 0`;
* if `H^1 = H^2 = H^3 = 0`, then `H_5 = H_4 = H_3 = 0`, hence `H^4 ≅ Hom(H_4, ℤ) = 0` and
  `H_2 ≅ H^4 = 0`;
* if `M` is path-connected and `H_1 = H_2 = H_3 = 0`, then `M` has the integral homology of `S^6`.

## Main results

* `PoincareDuality.sixManifold_highHomology_of_lowHomology`
* `PoincareDuality.sixManifold_middleHomology_of_lowCohomology`
* `PoincareDuality.sixManifold_sphereHomology`

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.1 (Theorem 3.2) and §3.3 (Theorem 3.30)

## Tags

Poincaré duality, six-manifold, homology sphere
-/

open Set CategoryTheory

@[expose] public noncomputable section

namespace PoincareDuality

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open ManifoldOrientation SingularCapProduct

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) M] [T2Space M]
  [CompactSpace M] [SecondCountableTopology M]

/-- Duality transports vanishing from `H^k(M)` to `H_{6-k}(M)`. -/
theorem sixManifold_homology_subsingleton_of_cohomology (μ : Orientation M 6) (k l : ℕ)
    (h : k + l = 6) (hk : Subsingleton (SingularCohomology M k)) :
    Subsingleton (SingularHomology M l) :=
  ((isPoincareDuality (by norm_num) μ).cohomologyEquiv k l h).symm.injective.subsingleton

/-- **High homology from low homology**: a closed, path-connected, oriented `6`-manifold with
`H_1 = H_2 = 0` has `H_4 = H_5 = 0`. -/
theorem sixManifold_highHomology_of_lowHomology [PathConnectedSpace M] (μ : Orientation M 6)
    (h1 : Subsingleton (SingularHomology M 1)) (h2 : Subsingleton (SingularHomology M 2)) :
    Subsingleton (SingularHomology M 4) ∧ Subsingleton (SingularHomology M 5) := by
  have : Module.Projective ℤ (SingularHomology M 0) :=
    projective_of_equiv_int (SingularHomology.connectedHomologyZeroEquiv M)
  have : Module.Projective ℤ (SingularHomology M 1) := projective_of_subsingleton
  exact ⟨sixManifold_homology_subsingleton_of_cohomology μ 2 4 rfl
      (cohomology_succ_subsingleton M 1 h2),
    sixManifold_homology_subsingleton_of_cohomology μ 1 5 rfl
      (cohomology_succ_subsingleton M 0 h1)⟩

/-- **Middle homology from low cohomology**: a closed oriented `6`-manifold with
`H^1 = H^2 = H^3 = 0` has `H_k = 0` for `1 < k < 6`. -/
theorem sixManifold_middleHomology_of_lowCohomology (μ : Orientation M 6)
    (h1 : Subsingleton (SingularCohomology M 1)) (h2 : Subsingleton (SingularCohomology M 2))
    (h3 : Subsingleton (SingularCohomology M 3)) :
    ∀ k : ℕ, 1 < k → k < 6 → Subsingleton (SingularHomology M k) := by
  have hH3 := sixManifold_homology_subsingleton_of_cohomology μ 3 3 rfl h3
  have hH4 := sixManifold_homology_subsingleton_of_cohomology μ 2 4 rfl h2
  have hH5 := sixManifold_homology_subsingleton_of_cohomology μ 1 5 rfl h1
  have : Module.Projective ℤ (SingularHomology M 3) := projective_of_subsingleton
  have hH2 := sixManifold_homology_subsingleton_of_cohomology μ 4 2 rfl
    (cohomology_succ_subsingleton M 3 hH4)
  intro k hk1 hk6
  obtain rfl | rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  exacts [hH2, hH3, hH4, hH5]

/-- **Closed six-manifolds with vanishing `H_1, H_2, H_3` are integral homology spheres**: a
closed, path-connected, oriented `6`-manifold with `H_1 = H_2 = H_3 = 0` has `H_0 ≅ ℤ`,
`H_6 ≅ ℤ` and `H_k = 0` for every other `k`. -/
theorem sixManifold_sphereHomology [PathConnectedSpace M] (μ : Orientation M 6)
    (h1 : Subsingleton (SingularHomology M 1)) (h2 : Subsingleton (SingularHomology M 2))
    (h3 : Subsingleton (SingularHomology M 3)) :
    Nonempty (SingularHomology M 0 ≃ₗ[ℤ] ℤ) ∧ Nonempty (SingularHomology M 6 ≃ₗ[ℤ] ℤ) ∧
      ∀ k : ℕ, k ≠ 0 → k ≠ 6 → Subsingleton (SingularHomology M k) := by
  obtain ⟨h4, h5⟩ := sixManifold_highHomology_of_lowHomology μ h1 h2
  refine ⟨⟨SingularHomology.connectedHomologyZeroEquiv M⟩,
    exists_homology_equiv_int (by norm_num) μ, fun k hk0 hk6 => ?_⟩
  rcases Nat.lt_or_ge 6 k with hlt | hle
  · exact homology_subsingleton_of_lt (M := M) (by norm_num) k hlt
  obtain rfl | rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  exacts [h1, h2, h3, h4, h5]

end PoincareDuality
