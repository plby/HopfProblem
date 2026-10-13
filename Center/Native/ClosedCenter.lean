/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Lib.AlgebraicTopology.SingularHomology.FirstHurewicz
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

**Placeholder.** The toric cap `N₀`, the identification of the cusp end of `X°` with
`MT(g₀) × (0, ε)` and the gluing are not constructed on this branch.  `ClosedCenter` records
what the circuit consumes of the result — a compact Hausdorff second-countable family containing
`X°` as an open subset, with the smooth six-manifold structure of the zero member — and the
Prop-valued `ClosedCenter.Receipts` records the fundamental-group and homology conclusions of the
paper's §4 for that family.  Every field is a hypothesis of the final theorem, listed with its
estimate in `Center/Native/PLACEHOLDERS.md`.

`Center/Native/ClosedCenterGluing.lean` constructs a `ClosedCenter` from the cusp-cap data (the
glued family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀`), and `Center/Native/Placeholders.lean` bundles all
hypotheses and builds the native carrier.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Center.Native

/-- The closed center family `X_ℓ`, as data: the open center sits in each member as an open
subset with compact complement (the central fibre of the cusp cap), the members are compact
Hausdorff second-countable, and the zero member is a smooth six-manifold.  See the module
docstring: this is the placeholder for the paper's Constructions 2.5–2.7. -/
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

/-- The conclusions of the paper's §4 about the closed center that the circuit consumes
(placeholders; see `Center/Native/PLACEHOLDERS.md`). -/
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

/-- `H₁(X; ℤ) = 0` for a simply connected space: the first Hurewicz theorem
(`Lib/AlgebraicTopology/SingularHomology/FirstHurewicz.lean`, `H₁(X) ≅ π₁(X)^{ab}`). -/
theorem SingularMayerVietoris.singularHomology_one_subsingleton_of_simplyConnected
    (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] :
    Subsingleton (SingularMayerVietoris.SingularHomology X 1) := by
  have hpc : PathConnectedSpace X := inferInstance
  obtain ⟨b⟩ := hpc.nonempty
  have h1 : Subsingleton (FundamentalGroup X b) :=
    ⟨fun a c => ((FundamentalGroup.simplyConnectedSpace_iff_eq_one b).mp ‹_› a).trans
      (((FundamentalGroup.simplyConnectedSpace_iff_eq_one b).mp ‹_› c).symm)⟩
  have h2 : Subsingleton (SingularChains.AbelianPi1 X b) := by
    refine ⟨fun a c => ?_⟩
    apply Additive.toMul.injective
    induction (Additive.toMul a) using QuotientGroup.induction_on with
    | _ a' =>
    induction (Additive.toMul c) using QuotientGroup.induction_on with
    | _ c' =>
    rw [Subsingleton.elim a' c']
  exact (SingularChains.firstHurewiczEquiv b).toEquiv.subsingleton_congr.mp h2

/-- The homology conclusions of the paper's §4 about the zero member that the circuit consumes,
after the fundamental-group conclusions have been derived
(`Center/Native/ClosedCenterFundamentalGroup.lean`): placeholders P7 (in degrees `2` to `5`;
degree `1` follows from `π₁(X_0) = 1` by Hurewicz) and P8. -/
structure ClosedCenter.HomologyReceipts (X : ClosedCenter) : Prop where
  /-- `H_k(X_0; ℤ) = 0` for `2 ≤ k < 6` (Lemma 4.11 forward for `k ≤ 3`, Poincaré duality for
  `k = 4, 5`). -/
  homology_subsingleton :
    ∀ k, 1 < k → k < 6 → Subsingleton (SingularMayerVietoris.SingularHomology (X.Space 0) k)
  /-- `H₆(X_0; ℤ) ≅ ℤ` (orientation). -/
  homologySix : Nonempty (SingularMayerVietoris.SingularHomology (X.Space 0) 6 ≃ₗ[ℤ] ℤ)

/-- The full receipts from the fundamental-group conclusions and the homology receipts:
`H₁(X_0) = 0` is Hurewicz. -/
theorem ClosedCenter.Receipts.of_homology (X : ClosedCenter)
    (h₁ : SimplyConnectedSpace (X.Space 0))
    (h₂ : ∀ ℓ, SimplyConnectedSpace (X.Space ℓ) → ℓ = 0) (H : X.HomologyReceipts) : X.Receipts :=
  ⟨h₁, h₂, fun k hk0 hk6 => by
    rcases Nat.lt_or_ge 1 k with hk | hk
    · exact H.homology_subsingleton k hk hk6
    · obtain rfl : k = 1 := by omega
      exact SingularMayerVietoris.singularHomology_one_subsingleton_of_simplyConnected (X.Space 0),
    H.homologySix⟩

/-- The analytic realization of the paper's Interface 2.3, for the native zero member: a
complex atlas with `C¹` transitions modelled on `ℂ³`.  This is the hypothesis of the paper's
Corollary 1.2 and the content of the old proof's analytic threefold; it is a placeholder here. -/
structure AnalyticRealization (X : ClosedCenter) where
  [chartedSpace : ChartedSpace (EuclideanSpace ℂ (Fin 3)) (X.Space 0)]
  [isManifold : letI := chartedSpace; IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 (X.Space 0)]

end Center.Native
