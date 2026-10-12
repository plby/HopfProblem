/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterGluing
import Center.Native.LerayPage
import Center.Native.LowerPage
import Center.Native.ZeroCohomology
import Center.Native.BaseDiscrete
import Center.Native.DeckGroupProper
import Center.Native.BaseFixedPoint

/-!
# The placeholders of the native center and the native carrier

`Placeholders` bundles every hypothesis under which the native center runs the world circuit
(`Center/Native/PLACEHOLDERS.md`):

* nothing about the open center: the discreteness of `Δ(3,4,∞)` on `ℍ` (the former P2′) is proved
  (`Center/Native/BaseDiscrete.lean`), so the open center is a covering quotient with
  `π₁(X°) = Γ̃` outright (`openCenter`);
* the cusp data (P3: a precisely invariant horoball, the open toric cap with its collar, the
  compact core) and the smooth structure of the zero member (P4), from which the
  closed family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` is built (`CuspData.toCuspCapData`,
  `CuspCapData.toClosedCenter`); the cusp end `φ₀` is the horoball quotient of
  `Center/Native/CuspEnd.lean`, and the topology of the gluing (the former P3′) is proved in
  `Center/Native/ClosedCenterGluing.lean` from P2′;
* the `π₁` and homology conclusions of the paper's §4 for the closed family (P5–P8);
* the packaging of the Leray page of `projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}` (P9: the page itself is
  the literal page two of `Center/Native/LerayPage.lean`) with the paper's Corollary 4.10 on it
  (P10): at `ℓ = 0` both are **derived** (`Center/Native/LowerPage.lean`) from the three
  left-edge coordinates `sections` (rank-one coordinates on `H⁰(B, Rᵇ f_* ℤ)`, `b = 1, 2, 3`), the
  vanishing of `Hⁿ(X_0; ℤ)` for `1 ≤ n ≤ 4` (from the receipts P5, P7 and the manifold P4,
  `Center/Native/ZeroCohomology.lean`) and the two-sphere; for `ℓ ≠ 0` the packaging and the
  failure of the transfer are the placeholders `packagingNonzero`, `notTransfer`.

`nativeCarrier` turns a `Placeholders` into a `Center.FamilyCarrier`, so that the generic circuit
of `W4W1/CarrierCircuit.lean` (world 2 read on the page of `X_ℓ`) applies to the native center.
-/

noncomputable section

namespace Center.Native

/-- All hypotheses under which the native center runs the circuit.  Each field is a registered
placeholder of `Center/Native/PLACEHOLDERS.md`. -/
structure Placeholders where
  /-- The precisely invariant horoball, the open toric cap with its collar, the compact core
  (P3). -/
  cusp : CuspData
  /-- The smooth six-manifold structure of the zero member (P4). -/
  smooth : cusp.toCuspCapData.SmoothZero
  /-- The `π₁` and homology conclusions for the closed family (P5–P8). -/
  receipts : (cusp.toCuspCapData.toClosedCenter
    (LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness)
    smooth).Receipts
  /-- The left-edge coordinates of the lower page of `X_0` (P9 at `ℓ = 0`): rank-one coordinates
  on `H⁰(B, Rᵇ f_* ℤ)` for `b = 1, 2, 3`. -/
  sections : ∀ i : Fin 3, cusp.toCuspCapData.E₂ 0 0 i.succ ≃ₗ[ℤ] ℤ
  /-- The packaging of the lower Leray page of `projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}` for `ℓ ≠ 0`
  (P9: rank-one coordinates on the six outer groups, vanishing of the two middle groups). -/
  packagingNonzero : ∀ ℓ, ℓ ≠ 0 → cusp.toCuspCapData.Packaging ℓ
  /-- Corollary 4.10 for `ℓ ≠ 0` (P10: `d₂ = ×p` with `p = 12ℓ - 1` not a unit, so the lower
  transfer fails). -/
  notTransfer : ∀ ℓ (h : ℓ ≠ 0),
    ¬ ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero (packagingNonzero ℓ h).page

namespace Placeholders

/-- The open-center hypotheses (freeness and proper discontinuity), proved. -/
theorem openCenter (_P : Placeholders) : OpenCenterHypotheses :=
  LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness

/-- The closed family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` built from the cusp data. -/
def closed (P : Placeholders) : ClosedCenter :=
  P.cusp.toCuspCapData.toClosedCenter P.openCenter P.smooth

@[simp] theorem closed_Space (P : Placeholders) (ℓ : ℤ) :
    P.closed.Space ℓ = P.cusp.toCuspCapData.Glued ℓ := rfl

/-- The projection `X_ℓ → ℍ/Γ ∪ {cusp}` of the closed family. -/
def projection (P : Placeholders) (ℓ : ℤ) : P.closed.Space ℓ → CompactBase :=
  P.cusp.toCuspCapData.projection ℓ

/-- The inputs of the lower page of `X_0`: the left-edge coordinates, and the vanishing of
`Hⁿ(X_0; ℤ)` for `1 ≤ n ≤ 4` from the receipts (P5, P7) and the manifold structure (P4). -/
def zeroInputs (P : Placeholders) : P.cusp.toCuspCapData.PageInputs 0 where
  sections := P.sections
  totalVanishing n h1 h4 := P.receipts.sheafCohomology_subsingleton n h1 (by omega)

/-- The packaging of the lower Leray page of `projection ℓ` for every `ℓ`: derived from the
inputs at `ℓ = 0`, the placeholder for `ℓ ≠ 0`. -/
def packaging (P : Placeholders) (ℓ : ℤ) : P.cusp.toCuspCapData.Packaging ℓ :=
  if h : ℓ = 0 then h ▸ P.zeroInputs.packaging else P.packagingNonzero ℓ h

theorem packaging_zero (P : Placeholders) : P.packaging 0 = P.zeroInputs.packaging := by
  simp [packaging]

theorem packaging_of_ne (P : Placeholders) {ℓ : ℤ} (h : ℓ ≠ 0) :
    P.packaging ℓ = P.packagingNonzero ℓ h := by
  simp [packaging, h]

/-- The lower page of `X_ℓ`: the literal Leray page of `projection ℓ` with its packaging. -/
def page (P : Placeholders) (ℓ : ℤ) : ThreeColumnPage.Data ℤ := (P.packaging ℓ).page

/-- Corollary 4.10 on the page of `X_ℓ`: the lower transfer holds iff `ℓ = 0` — proved at
`ℓ = 0` from the inputs (`LowerPage.lean`), the placeholder `notTransfer` for `ℓ ≠ 0`. -/
theorem lowerTransfer_iff (P : Placeholders) (ℓ : ℤ) :
    ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero (P.packaging ℓ).page ↔ ℓ = 0 := by
  constructor
  · intro h
    by_contra hℓ
    rw [P.packaging_of_ne hℓ] at h
    exact P.notTransfer ℓ hℓ h
  · rintro rfl
    rw [P.packaging_zero]
    exact P.zeroInputs.lowerTransfer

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
