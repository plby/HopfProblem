/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterGluing
import Center.Native.LerayPage
import Center.Native.DeckGroupProper
import Center.Native.BaseFixedPoint

/-!
# The placeholders of the native center and the native carrier

`Placeholders` bundles every hypothesis under which the native center runs the world circuit
(`Center/Native/PLACEHOLDERS.md`):

* the base statement about `Δ(3,4,∞)` on `ℍ` (P2′: proper discontinuity), from which the open
  center is a covering quotient with `π₁(X°) = Γ̃` (freeness and faithfulness are proved);
* the cusp data (P3: a precisely invariant horoball, the open toric cap with its collar, the
  compact core) and the smooth structure of the zero member (P4), from which the
  closed family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` is built (`CuspData.toCuspCapData`,
  `CuspCapData.toClosedCenter`); the cusp end `φ₀` is the horoball quotient of
  `Center/Native/CuspEnd.lean`, and the topology of the gluing (the former P3′) is proved in
  `Center/Native/ClosedCenterGluing.lean` from P2′;
* the `π₁` and homology conclusions of the paper's §4 for the closed family (P5–P8);
* the packaging of the Leray page of `projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}` for every `ℓ` (P9: the
  page itself is the literal page two of `Center/Native/LerayPage.lean`) with the paper's
  Corollary 4.10 on it (P10).

`nativeCarrier` turns a `Placeholders` into a `Center.FamilyCarrier`, so that the generic circuit
of `W4W1/CarrierCircuit.lean` (world 2 read on the page of `X_ℓ`) applies to the native center.
-/

noncomputable section

namespace Center.Native

/-- All hypotheses under which the native center runs the circuit.  Each field is a registered
placeholder of `Center/Native/PLACEHOLDERS.md`. -/
structure Placeholders where
  /-- The single base statement: `Γ = Δ(3,4,∞)` acts properly discontinuously on `ℍ` (P2′).
  Freeness of the deck action (the former P1′) and faithfulness follow from it. -/
  baseDiscreteness : BaseDiscreteness
  /-- The precisely invariant horoball, the open toric cap with its collar, the compact core
  (P3). -/
  cusp : CuspData
  /-- The smooth six-manifold structure of the zero member (P4). -/
  smooth : cusp.toCuspCapData.SmoothZero
  /-- The `π₁` and homology conclusions for the closed family (P5–P8). -/
  receipts : (cusp.toCuspCapData.toClosedCenter
    (LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness)
    smooth).Receipts
  /-- The packaging of the lower Leray page of `projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}` for every
  `ℓ` (P9: rank-one coordinates on the six outer groups, vanishing of the two middle groups). -/
  packaging : ∀ ℓ, cusp.toCuspCapData.Packaging ℓ
  /-- Corollary 4.10 on those pages (P10: `d₂ = ×p`, bijective iff `p` is a unit iff `ℓ = 0`). -/
  lowerTransfer_iff : ∀ ℓ,
    ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero (packaging ℓ).page ↔ ℓ = 0

namespace Placeholders

/-- The open-center hypotheses (freeness and proper discontinuity) follow from the base
statement. -/
theorem openCenter (P : Placeholders) : OpenCenterHypotheses :=
  LatticeData.openCenterHypotheses_of_baseDiscreteness paperData P.baseDiscreteness

/-- The closed family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` built from the cusp data. -/
def closed (P : Placeholders) : ClosedCenter :=
  P.cusp.toCuspCapData.toClosedCenter P.openCenter P.smooth

@[simp] theorem closed_Space (P : Placeholders) (ℓ : ℤ) :
    P.closed.Space ℓ = P.cusp.toCuspCapData.Glued ℓ := rfl

/-- The projection `X_ℓ → ℍ/Γ ∪ {cusp}` of the closed family. -/
def projection (P : Placeholders) (ℓ : ℤ) : P.closed.Space ℓ → CompactBase :=
  P.cusp.toCuspCapData.projection ℓ

/-- The lower page of `X_ℓ`: the literal Leray page of `projection ℓ` with its packaging. -/
def page (P : Placeholders) (ℓ : ℤ) : ThreeColumnPage.Data ℤ := (P.packaging ℓ).page

end Placeholders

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

end Center.Native

end
