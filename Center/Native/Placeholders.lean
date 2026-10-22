/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricClosed
import Center.Native.NoTransfer

/-!
# Hypotheses for the native center and its carrier

`Placeholders` bundles homology vanishing in degrees `2` to `5` on the toric zero member,
rank-one coordinates on the three left-edge groups `H⁰(B, Rᵇ f_* ℤ)` for `b = 1, 2, 3`,
and a packaging of the lower Leray page at each nonzero framing.

The toric zero member is simply connected. Its top integral homology is isomorphic to `ℤ`
by `ClosedCenter.homologySix_of_simplyConnectedSpace`, using the fundamental-class theorem
for closed simply connected manifolds.

At zero framing, the homology conditions and the smooth manifold structure give vanishing
constant-sheaf cohomology in degrees `1` to `4` (`ZeroCohomology.lean`). Together with the
left-edge coordinates and the two-sphere base, this yields the packaged page and the lower
transfer (`LowerPage.lean`). At nonzero framing, torsion in `H₁(X_ℓ; ℤ)` gives nonzero
`H²(X_ℓ; ℤ)` by the universal coefficient theorem, contradicting the abutment consequence
of the lower transfer (`NoTransfer.lean`). Thus the lower transfer holds exactly at `ℓ = 0`.

`nativeCarrier` assembles these data into a `Center.FamilyCarrier`, whose pages are those of
the toric closed family `X_ℓ`. The recognition of `X_0` as the six-sphere uses only the homology
vanishing and the proved simple connectivity and smooth structure. The Leray-page hypotheses
enter the family circuit and its marked page descriptions. A complex atlas on `X_0` then
transports to the six-sphere along the recognition homeomorphism.
-/

noncomputable section

namespace Center.Native

/-- Homology and Leray-page hypotheses for the toric closed family
`X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` with cusp cap `toricCuspCap`. -/
structure Placeholders where
  /-- Homology vanishing in degrees `2` to `5` for the zero member. Its top integral homology
  is isomorphic to `ℤ` by simple connectivity and the fundamental-class theorem. -/
  homology : (toricCuspCap.toClosedCenter
    (LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness)
    toricSmoothZero).HomologyReceipts
  /-- The left-edge coordinates of the lower page of `X_0`: rank-one coordinates
  on `H⁰(B, Rᵇ f_* ℤ)` for `b = 1, 2, 3`, used in the family circuit. -/
  sections : ∀ i : Fin 3, toricCuspCap.E₂ 0 0 i.succ ≃ₗ[ℤ] ℤ
  /-- The packaging of the lower Leray page of `projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}` for `ℓ ≠ 0`
  (rank-one coordinates on the six outer groups, vanishing of the two middle groups), used
  in the family circuit. -/
  packagingNonzero : ∀ ℓ, ℓ ≠ 0 → toricCuspCap.Packaging ℓ

namespace Placeholders

/-- Corollary 4.10 for `ℓ ≠ 0`: the lower transfer fails on the page of `X_ℓ`. -/
theorem notTransfer (P : Placeholders) : ∀ ℓ (h : ℓ ≠ 0),
    ¬ ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero (P.packagingNonzero ℓ h).page :=
  toric_notTransfer_field P.packagingNonzero

/-- The open-center hypotheses (freeness and proper discontinuity), proved. -/
theorem openCenter (_P : Placeholders) : OpenCenterHypotheses :=
  LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness

/-- The closed family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` built from the toric cusp data, with the
smooth structure of the zero member. -/
def closed (P : Placeholders) : ClosedCenter :=
  toricCuspCap.toClosedCenter P.openCenter toricSmoothZero

@[simp] theorem closed_Space (P : Placeholders) (ℓ : ℤ) :
    P.closed.Space ℓ = toricCuspCap.Glued ℓ := rfl

/-- The fundamental-group and homology properties of the closed family:
`π₁(X_0) = 1` and `π₁(X_ℓ) = 1 → ℓ = 0` are **theorems**
(van Kampen with the cap's Lemma 2.6, `Center/Native/ClosedCenterFundamentalGroup.lean`); the
homology vanishing in degrees `2` to `5` is supplied by `homology`. Vanishing in degree `1`
follows by Hurewicz, and `H₆(X_0; ℤ) ≅ ℤ` follows by the fundamental-class theorem. -/
theorem receipts (P : Placeholders) : P.closed.Receipts :=
  ClosedCenter.Receipts.of_homology P.closed (CuspData.simplyConnectedSpace_zero toricCusp)
    (CuspData.ell_eq_zero_of_simplyConnected toricCusp) P.homology

/-- The projection `X_ℓ → ℍ/Γ ∪ {cusp}` of the closed family. -/
def projection (P : Placeholders) (ℓ : ℤ) : P.closed.Space ℓ → CompactBase :=
  toricCuspCap.projection ℓ

/-- The inputs of the lower page of `X_0`: the left-edge coordinates, and the vanishing of
`Hⁿ(X_0; ℤ)` for `1 ≤ n ≤ 4` from the fundamental-group and homology conditions and the
manifold structure. -/
def zeroInputs (P : Placeholders) : toricCuspCap.PageInputs 0 where
  sections := P.sections
  totalVanishing n h1 h4 := P.receipts.sheafCohomology_subsingleton n h1 (by omega)

/-- The packaging of the lower Leray page of `projection ℓ` for every `ℓ`: derived from the
inputs at `ℓ = 0`, and supplied by the packaging hypothesis for `ℓ ≠ 0`. -/
def packaging (P : Placeholders) (ℓ : ℤ) : toricCuspCap.Packaging ℓ :=
  if h : ℓ = 0 then h ▸ P.zeroInputs.packaging else P.packagingNonzero ℓ h

theorem packaging_zero (P : Placeholders) : P.packaging 0 = P.zeroInputs.packaging := by
  simp [packaging]

theorem packaging_of_ne (P : Placeholders) {ℓ : ℤ} (h : ℓ ≠ 0) :
    P.packaging ℓ = P.packagingNonzero ℓ h := by
  simp [packaging, h]

/-- The lower page of `X_ℓ`: the literal Leray page of `projection ℓ` with its packaging. -/
def page (P : Placeholders) (ℓ : ℤ) : ThreeColumnPage.Data ℤ := (P.packaging ℓ).page

/-- Corollary 4.10 on the page of `X_ℓ`: the lower transfer holds iff `ℓ = 0` — proved at
`ℓ = 0` from the inputs (`LowerPage.lean`), the theorem `notTransfer` (backward route) for `ℓ ≠ 0`. -/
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

/-- The native center as carrier data, under the homology and Leray-page hypotheses. -/
def nativeCarrierData (P : Placeholders) : Center.CarrierData where
  Space := P.closed.Space
  Model := P.closed.Model
  finrank_model := P.closed.finrank_model
  simplyConnected_zero := P.receipts.simplyConnected_zero
  ell_eq_zero_of_simplyConnected := P.receipts.ell_eq_zero_of_simplyConnected
  homology_subsingleton := P.receipts.homology_subsingleton
  homologySixEquiv := Classical.choice P.receipts.homologySix

/-- The native center as a carrier with its `ℓ`-family of pages, under the homology and
Leray-page hypotheses; the lower transfer on the page of the zero member is derived from the
inputs at `ℓ = 0`. -/
def nativeCarrier (P : Placeholders) : Center.FamilyCarrier where
  toCarrierData := nativeCarrierData P
  page := P.page
  lowerTransferAtZero := by
    change ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero (P.packaging 0).page
    rw [P.packaging_zero]
    exact P.zeroInputs.lowerTransfer

@[simp] theorem nativeCarrier_Space (P : Placeholders) (ℓ : ℤ) :
    (nativeCarrier P).Space ℓ = P.closed.Space ℓ := rfl

@[simp] theorem nativeCarrier_page (P : Placeholders) (ℓ : ℤ) :
    (nativeCarrier P).page ℓ = P.page ℓ := rfl

end Center.Native

end
