/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Lib.AlgebraicTopology.SingularHomology.FirstHurewicz
import Lib.AlgebraicTopology.SingularHomology.SimplyConnectedFirstHomology
import Lib.AlgebraicTopology.SingularHomology.Orientation.FundamentalClass
import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Surjectivity
import Center.Native.OpenCenter
import Center.Native.CuspShear
import Center.Native.Carrier

/-!
# The closed center family and the native carrier

The closed center of the paper is `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` (Construction 2.7): the open center
`X°` (`Center/Native/OpenCenter.lean`) with its cusp end, which is `MT(g₀) × (0, ε)`
(the mapping torus of `Center/Native/CuspShear.lean` times a collar), closed up by the toric
cusp cap `N₀` of Construction 2.5 through the standard transition `φ₀` precomposed with the
framing shear `s_ℓ` (`cuspShear ℓ`).

`ClosedCenter` records the geometric data of the family — a compact Hausdorff
second-countable family containing
`X°` as an open subset, with the smooth six-manifold structure of the zero member — and the
Prop-valued `ClosedCenter.Receipts` records the fundamental-group and homology conclusions of the
paper's §4 for that family.

`Center/Native/ClosedCenterGluing.lean` constructs a `ClosedCenter` from the cusp-cap data (the
glued family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀`), and `Center/Native/Placeholders.lean` bundles all
hypotheses and builds the native carrier.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Center.Native

/-- The closed center family `X_ℓ`, as data: the open center sits in each member as an open
subset with compact complement (the central fibre of the cusp cap), the members are compact
Hausdorff second-countable, and the zero member is a smooth six-manifold. These are the
geometric data of the paper's Constructions 2.5–2.7. -/
structure ClosedCenter where
  /-- The family `X_ℓ`. -/
  Space : ℤ → Type
  [topologicalSpace : ∀ ℓ, TopologicalSpace (Space ℓ)]
  [compactSpace : ∀ ℓ, CompactSpace (Space ℓ)]
  [t2Space : ∀ ℓ, T2Space (Space ℓ)]
  [secondCountableTopology : ∀ ℓ, SecondCountableTopology (Space ℓ)]
  /-- The open center inside `X_ℓ`. -/
  inclusion : ∀ ℓ, OpenCenter → Space ℓ
  inclusion_isOpenEmbedding : ∀ ℓ, Topology.IsOpenEmbedding (inclusion ℓ)
  /-- The complement of the open center is the central fibre `W` of the cusp cap: compact. -/
  isCompact_compl_range : ∀ ℓ, IsCompact (Set.range (inclusion ℓ))ᶜ
  /-- The real model of the smooth structure of the zero member. -/
  Model : Type
  [normedAddCommGroup : NormedAddCommGroup Model]
  [normedSpace : NormedSpace ℝ Model]
  [finiteDimensional : FiniteDimensional ℝ Model]
  finrank_model : Module.finrank ℝ Model = 6
  [chartedSpace : ChartedSpace Model (Space 0)]
  [isManifold : IsManifold 𝓘(ℝ, Model) ∞ (Space 0)]

attribute [instance] ClosedCenter.topologicalSpace ClosedCenter.compactSpace ClosedCenter.t2Space
  ClosedCenter.secondCountableTopology ClosedCenter.normedAddCommGroup ClosedCenter.normedSpace
  ClosedCenter.finiteDimensional ClosedCenter.chartedSpace ClosedCenter.isManifold

/-- A simply connected zero member has top integral homology isomorphic to `ℤ`. -/
theorem ClosedCenter.homologySix_of_simplyConnectedSpace (X : ClosedCenter)
    (h : SimplyConnectedSpace (X.Space 0)) :
    Nonempty (SingularMayerVietoris.SingularHomology (X.Space 0) 6 ≃ₗ[ℤ] ℤ) := by
  let := h
  let e : X.Model ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [X.finrank_model])
  let : ChartedSpace (EuclideanSpace ℝ (Fin 6)) X.Model :=
    e.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 6)) (X.Space 0) :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin 6)) X.Model (X.Space 0)
  exact ManifoldOrientation.exists_homology_equiv_int_of_simplyConnectedSpace (by norm_num)

/-- The fundamental-group and homology conclusions of the paper's §4 about the closed center. -/
structure ClosedCenter.Receipts (X : ClosedCenter) : Prop where
  /-- `π₁(X_0) = 1` (Prop. 4.2 at `ℓ₀ = 0`: van Kampen on `X° ∪ N₀`, the relations of
  `DeckGroup` and Lemma 2.6). -/
  simplyConnected_zero : SimplyConnectedSpace (X.Space 0)
  /-- A simply connected member has `ℓ = 0` (Prop. 4.2: `π₁(X_ℓ) ↠ ℤ/|p|`). -/
  ell_eq_zero_of_simplyConnected : ∀ ℓ, SimplyConnectedSpace (X.Space ℓ) → ℓ = 0
  /-- `H_k(X_0; ℤ) = 0` for `0 < k < 6` (Lemma 4.11 forward for `k ≤ 3`, Poincaré duality for
  `k = 4, 5`). -/
  homology_subsingleton :
    ∀ k, 0 < k → k < 6 → Subsingleton (SingularMayerVietoris.SingularHomology (X.Space 0) k)
  /-- `H₆(X_0; ℤ) ≅ ℤ` (orientation). -/
  homologySix : Nonempty (SingularMayerVietoris.SingularHomology (X.Space 0) 6 ≃ₗ[ℤ] ℤ)

/-- Homology vanishing in degrees `2` to `5` for the zero member. Simple connectivity gives
vanishing in degree `1` by Hurewicz and top integral homology isomorphic to `ℤ` by the
fundamental-class theorem for closed simply connected manifolds. -/
structure ClosedCenter.HomologyReceipts (X : ClosedCenter) : Prop where
  /-- `H_k(X_0; ℤ) = 0` for `2 ≤ k < 6` (Lemma 4.11 forward for `k ≤ 3`, Poincaré duality for
  `k = 4, 5`). -/
  homology_subsingleton :
    ∀ k, 1 < k → k < 6 → Subsingleton (SingularMayerVietoris.SingularHomology (X.Space 0) k)

/-- Simple connectivity gives `H₆(X_0; ℤ) ≅ ℤ` for the zero member. -/
theorem ClosedCenter.HomologyReceipts.homologySix {X : ClosedCenter} (_H : X.HomologyReceipts)
    (h : SimplyConnectedSpace (X.Space 0)) :
    Nonempty (SingularMayerVietoris.SingularHomology (X.Space 0) 6 ≃ₗ[ℤ] ℤ) :=
  X.homologySix_of_simplyConnectedSpace h

/-- The fundamental-group and homology conclusions for the closed family, with
`H₁(X_0) = 0` supplied by Hurewicz and `H₆(X_0; ℤ) ≅ ℤ` by the fundamental-class theorem. -/
theorem ClosedCenter.Receipts.of_homology (X : ClosedCenter)
    (h₁ : SimplyConnectedSpace (X.Space 0))
    (h₂ : ∀ ℓ, SimplyConnectedSpace (X.Space ℓ) → ℓ = 0) (H : X.HomologyReceipts) : X.Receipts :=
  ⟨h₁, h₂, fun k hk0 hk6 => by
    rcases Nat.lt_or_ge 1 k with hk | hk
    · exact H.homology_subsingleton k hk hk6
    · obtain rfl : k = 1 := by omega
      exact SingularMayerVietoris.singularHomology_one_subsingleton_of_simplyConnected (X.Space 0),
    H.homologySix h₁⟩

/-- The analytic realization of the paper's Interface 2.3, for the native zero member: a
complex atlas with `C¹` transitions modelled on `ℂ³`.  This is the hypothesis of the paper's
Corollary 1.2 and the content of the old proof's analytic threefold. -/
structure AnalyticRealization (X : ClosedCenter) where
  [chartedSpace : ChartedSpace (EuclideanSpace ℂ (Fin 3)) (X.Space 0)]
  [isManifold : letI := chartedSpace; IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 (X.Space 0)]

end Center.Native
