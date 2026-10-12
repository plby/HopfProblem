/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Center.Native.OpenCenter
import Center.Native.DeckGroupStructure
import Center.Native.DeckGroupProper
import Center.Native.CuspShear
import Center.Native.Carrier

/-!
# The closed center family and the native carrier

The closed center of the paper is `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` (Construction 2.7): the open center
`X°` (`Center/Native/OpenCenter.lean`) with its cusp end, which is `MT(M₀) × (0, ε)`
(the mapping torus of `Center/Native/CuspShear.lean` times a collar), closed up by the toric
cusp cap `N₀` of Construction 2.5 through the standard transition `φ₀` precomposed with the
framing shear `s_ℓ` (`cuspShear ℓ`).

**Placeholder.** The toric cap `N₀`, the identification of the cusp end of `X°` with
`MT(M₀) × (0, ε)` and the gluing are not constructed on this branch.  `ClosedCenter` records
what the circuit consumes of the result — a compact Hausdorff second-countable family containing
`X°` as an open subset, with the smooth six-manifold structure of the zero member — and the
Prop-valued `ClosedCenter.Receipts` records the fundamental-group and homology conclusions of the
paper's §4 for that family.  Every field is a hypothesis of the final theorem, listed with its
estimate in `Center/Native/PLACEHOLDERS.md`.

`Placeholders` bundles these with the open-center hypotheses and the `ℓ`-family of lower pages
with the paper's Corollary 4.10, and `nativeCarrier` turns a `Placeholders` into a
`Center.FamilyCarrier`, so that the generic circuit of `W4W1/CarrierCircuit.lean` (world 2 read on
the page of `X_ℓ`) applies to the native center.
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

/-- All hypotheses under which the native center runs the circuit.  Each field is a registered
placeholder of `Center/Native/PLACEHOLDERS.md`. -/
structure Placeholders where
  /-- The base statement behind freeness: a nontrivial element of `Γ` with a fixed point in `ℍ`
  is conjugate to a power of `a₁` or `a₂` (P1′). -/
  baseFixedPointConjugate : BaseFixedPointConjugate
  /-- The base statement behind proper discontinuity: `Γ` acts properly discontinuously and
  faithfully on `ℍ` (P2′). -/
  baseDiscreteness : BaseDiscreteness
  /-- The closed family (cusp cap and gluing). -/
  closed : ClosedCenter
  /-- The `π₁` and homology conclusions for the closed family. -/
  receipts : closed.Receipts
  /-- The lower page of `X_ℓ` for every `ℓ` (P9: the Leray page of `f : X_ℓ → S²`). -/
  page : ℤ → ThreeColumnPage.Data ℤ
  /-- Corollary 4.10 on those pages (P10: `d₂ = ×p`, bijective iff `p` is a unit iff `ℓ = 0`). -/
  lowerTransfer_iff : ∀ ℓ, ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero (page ℓ) ↔ ℓ = 0

/-- The open-center hypotheses (freeness and proper discontinuity) follow from the placeholders. -/
theorem Placeholders.openCenter (P : Placeholders) : OpenCenterHypotheses :=
  LatticeData.OpenCenterHypotheses.ofBaseStatements paperData P.baseFixedPointConjugate
    P.baseDiscreteness

/-- The native center as carrier data, given the placeholders. -/
def nativeCarrierData (P : Placeholders) : Center.CarrierData where
  Space := P.closed.Space
  Model := P.closed.Model
  finrank_model := P.closed.finrank_model
  simplyConnected_zero := P.receipts.simplyConnected_zero
  ell_eq_zero_of_simplyConnected := P.receipts.ell_eq_zero_of_simplyConnected
  homology_subsingleton := P.receipts.homology_subsingleton
  homologySixEquiv := Classical.choice P.receipts.homologySix

/-- The native center as a carrier with its `ℓ`-family of pages, given the placeholders. -/
def nativeCarrier (P : Placeholders) : Center.FamilyCarrier where
  toCarrierData := nativeCarrierData P
  page := P.page
  lowerTransfer_iff := P.lowerTransfer_iff

@[simp] theorem nativeCarrier_Space (P : Placeholders) (ℓ : ℤ) :
    (nativeCarrier P).Space ℓ = P.closed.Space ℓ := rfl

@[simp] theorem nativeCarrier_page (P : Placeholders) (ℓ : ℤ) :
    (nativeCarrier P).page ℓ = P.page ℓ := rfl

/-- The analytic realization of the paper's Interface 2.3, for the native zero member: a
complex atlas with `C¹` transitions modelled on `ℂ³`.  This is the hypothesis of the paper's
Corollary 1.2 and the content of the old proof's analytic threefold; it is a placeholder here. -/
structure AnalyticRealization (X : ClosedCenter) where
  [chartedSpace : ChartedSpace (EuclideanSpace ℂ (Fin 3)) (X.Space 0)]
  [isManifold : letI := chartedSpace; IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 (X.Space 0)]

end Center.Native
