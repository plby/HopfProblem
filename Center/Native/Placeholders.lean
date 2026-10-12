/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterGluing
import Center.Native.DeckGroupProper

/-!
# The placeholders of the native center and the native carrier

`Placeholders` bundles every hypothesis under which the native center runs the world circuit
(`Center/Native/PLACEHOLDERS.md`):

* the two base statements about `Δ(3,4,∞)` on `ℍ` (P1′, P2′), from which the open center is a
  covering quotient with `π₁(X°) = Γ̃`;
* the cusp-cap data, the gluing hypotheses and the smooth structure of the zero member (P3, P3′,
  P4), from which the closed family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` is built
  (`CuspCapData.toClosedCenter`);
* the `π₁` and homology conclusions of the paper's §4 for the closed family (P5–P8);
* the `ℓ`-family of lower pages with the paper's Corollary 4.10 (P9, P10).

`nativeCarrier` turns a `Placeholders` into a `Center.FamilyCarrier`, so that the generic circuit
of `W4W1/CarrierCircuit.lean` (world 2 read on the page of `X_ℓ`) applies to the native center.
-/

noncomputable section

namespace Center.Native

/-- All hypotheses under which the native center runs the circuit.  Each field is a registered
placeholder of `Center/Native/PLACEHOLDERS.md`. -/
structure Placeholders where
  /-- The base statement behind freeness: a nontrivial element of `Γ` with a fixed point in `ℍ`
  is conjugate to a power of `a₁` or `a₂` (P1′). -/
  baseFixedPointConjugate : BaseFixedPointConjugate
  /-- The base statement behind proper discontinuity: `Γ` acts properly discontinuously and
  faithfully on `ℍ` (P2′). -/
  baseDiscreteness : BaseDiscreteness
  /-- The cusp end of `X°`, the toric cap and its collar, the compact core (P3). -/
  cusp : CuspCapData
  /-- Hausdorffness and second countability of the glued family, the open embedding of `X°`
  and compactness of its complement (P3′). -/
  gluing : cusp.GluingHypotheses
  /-- The smooth six-manifold structure of the zero member (P4). -/
  smooth : cusp.SmoothZero
  /-- The `π₁` and homology conclusions for the closed family (P5–P8). -/
  receipts : (cusp.toClosedCenter gluing smooth).Receipts
  /-- The lower page of `X_ℓ` for every `ℓ` (P9: the Leray page of `f : X_ℓ → S²`). -/
  page : ℤ → ThreeColumnPage.Data ℤ
  /-- Corollary 4.10 on those pages (P10: `d₂ = ×p`, bijective iff `p` is a unit iff `ℓ = 0`). -/
  lowerTransfer_iff : ∀ ℓ, ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero (page ℓ) ↔ ℓ = 0

namespace Placeholders

/-- The closed family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` built from the cusp-cap data. -/
def closed (P : Placeholders) : ClosedCenter := P.cusp.toClosedCenter P.gluing P.smooth

@[simp] theorem closed_Space (P : Placeholders) (ℓ : ℤ) : P.closed.Space ℓ = P.cusp.Glued ℓ := rfl

/-- The open-center hypotheses (freeness and proper discontinuity) follow from the base
statements. -/
theorem openCenter (P : Placeholders) : OpenCenterHypotheses :=
  LatticeData.OpenCenterHypotheses.ofBaseStatements paperData P.baseFixedPointConjugate
    P.baseDiscreteness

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
