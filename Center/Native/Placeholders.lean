/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterGluing
import Center.Native.ClosedCenterFundamentalGroup
import Center.Native.LerayPage
import Center.Native.LowerPage
import Center.Native.ZeroCohomology
import Center.Native.BaseDiscrete
import Center.Native.DeckGroupProper
import Center.Native.BaseFixedPoint
import Center.Native.ToricCap.CuspData
import Center.Native.Smooth.ClosedCenter

/-!
# The placeholders of the native center and the native carrier

`Placeholders` bundles every hypothesis under which the native center runs the world circuit
(`Center/Native/PLACEHOLDERS.md`):

* nothing about the open center: the discreteness of `Δ(3,4,∞)` on `ℍ` (the former P2′) is proved
  (`Center/Native/BaseDiscrete.lean`), so the open center is a covering quotient with
  `π₁(X°) = Γ̃` outright (`openCenter`);
* nothing about the cusp data either: the open toric cap `N₀ = Y_{<1}/Λ̄` with its collar,
  projection and the receipt of Lemma 2.6 on its fundamental group (the former P3) is **built**
  (`Center/Native/ToricCap/`, `ToricCap.toricCuspDataHalf : CuspData`, the horoball radius
  `R = 1/2`); the closed family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` is built from it (`toricCusp`,
  `CuspData.toCuspCapData`, `CuspCapData.toClosedCenter`) with the smooth structure of the zero
  member (the former P4, **proved**: `Center/Native/Smooth/`, `toricSmoothZero`); the cusp end
  `φ₀` is the horoball quotient of `Center/Native/CuspEnd.lean`, and the topology of the gluing
  (the former P3′) is proved in `Center/Native/ClosedCenterGluing.lean`;
* the `π₁` conclusions of the paper's Proposition 4.2 (the former P5, P6) are **derived** by van
  Kampen from the cap's Lemma 2.6 (`Center/Native/ClosedCenterFundamentalGroup.lean`); the
  homology conclusions for the zero member (P7, P8) remain placeholders (`homology`);
* the packaging of the Leray page of `projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}` (P9: the page itself is
  the literal page two of `Center/Native/LerayPage.lean`) with the paper's Corollary 4.10 on it
  (P10): at `ℓ = 0` both are **derived** (`Center/Native/LowerPage.lean`) from the three
  left-edge coordinates `sections` (rank-one coordinates on `H⁰(B, Rᵇ f_* ℤ)`, `b = 1, 2, 3`), the
  vanishing of `Hⁿ(X_0; ℤ)` for `1 ≤ n ≤ 4` (from the receipts P5, P7 and the manifold structure,
  `Center/Native/ZeroCohomology.lean`) and the two-sphere; for `ℓ ≠ 0` the packaging and the
  failure of the transfer are the placeholders `packagingNonzero`, `notTransfer`.

`nativeCarrier` turns a `Placeholders` into a `Center.FamilyCarrier`, so that the generic circuit
of `W4W1/CarrierCircuit.lean` (world 2 read on the page of `X_ℓ`) applies to the native center.
-/

noncomputable section

namespace Center.Native

/-- The cusp data of the native center: the toric cusp cap of the paper's Construction 2.5 at
the horoball radius `R = 1/2` (`Center/Native/ToricCap/CuspData.lean`; the former placeholder
P3, now built, all fields proved). -/
def toricCusp : CuspData := ToricCap.toricCuspDataHalf

/-- The cusp-cap data of the native center: the horoball quotient at `R = 1/2` and the toric
cap. -/
abbrev toricCuspCap : CuspCapData := toricCusp.toCuspCapData

theorem toricCusp_R : toricCusp.R = 1 / 2 := rfl

theorem toricCusp_Cap : toricCusp.Cap = ToricCap.Cap := rfl

/-- The toric closed center `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` as a space, for every framing `ℓ`:
compact, Hausdorff, second countable (`Center/Native/ClosedCenterGluing.lean`). -/
abbrev ToricClosed (ℓ : ℤ) : Type := toricCuspCap.Glued ℓ

/-- The projection `X_ℓ → ℍ/Γ ∪ {cusp}` of the toric closed center (continuous). -/
abbrev toricProjection (ℓ : ℤ) : ToricClosed ℓ → CompactBase := toricCuspCap.projection ℓ

theorem continuous_toricProjection (ℓ : ℤ) : Continuous (toricProjection ℓ) :=
  toricCuspCap.continuous_projection ℓ

/-- `π₁(X_ℓ) ↠ ℤ/|12ℓ - 1|` for the toric closed center, with no hypothesis (the paper's
Proposition 4.2, `Center/Native/ClosedCenterFundamentalGroup.lean`). -/
theorem toric_fundamentalGroupCharacter_surjective (ℓ : ℤ) :
    Function.Surjective (CuspData.fundamentalGroupCharacter toricCusp ℓ) :=
  CuspData.fundamentalGroupCharacter_surjective toricCusp ℓ

/-- The toric zero member `X_0` is simply connected (the former P5, no hypothesis). -/
theorem toric_simplyConnectedSpace_zero : SimplyConnectedSpace (ToricClosed 0) :=
  CuspData.simplyConnectedSpace_zero toricCusp

/-- A simply connected member of the toric family is the zero member (the former P6, no
hypothesis). -/
theorem toric_ell_eq_zero_of_simplyConnected (ℓ : ℤ) (h : SimplyConnectedSpace (ToricClosed ℓ)) :
    ℓ = 0 :=
  CuspData.ell_eq_zero_of_simplyConnected toricCusp ℓ h

/-- All hypotheses under which the native center runs the circuit.  Each field is a registered
placeholder of `Center/Native/PLACEHOLDERS.md`; the family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` itself,
with the toric cap `N₀`, is built (`toricCuspCap`). -/
structure Placeholders where
  /-- The homology conclusions for the zero member (P7, P8). -/
  homology : (toricCuspCap.toClosedCenter
    (LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness)
    toricSmoothZero).HomologyReceipts
  /-- The left-edge coordinates of the lower page of `X_0` (P9 at `ℓ = 0`): rank-one coordinates
  on `H⁰(B, Rᵇ f_* ℤ)` for `b = 1, 2, 3`. -/
  sections : ∀ i : Fin 3, toricCuspCap.E₂ 0 0 i.succ ≃ₗ[ℤ] ℤ
  /-- The packaging of the lower Leray page of `projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}` for `ℓ ≠ 0`
  (P9: rank-one coordinates on the six outer groups, vanishing of the two middle groups). -/
  packagingNonzero : ∀ ℓ, ℓ ≠ 0 → toricCuspCap.Packaging ℓ
  /-- Corollary 4.10 for `ℓ ≠ 0` (P10: `d₂ = ×p` with `p = 12ℓ - 1` not a unit, so the lower
  transfer fails). -/
  notTransfer : ∀ ℓ (h : ℓ ≠ 0),
    ¬ ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero (packagingNonzero ℓ h).page

namespace Placeholders

/-- The open-center hypotheses (freeness and proper discontinuity), proved. -/
theorem openCenter (_P : Placeholders) : OpenCenterHypotheses :=
  LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness

/-- The closed family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` built from the toric cusp data, with the
smooth structure of the zero member. -/
def closed (P : Placeholders) : ClosedCenter :=
  toricCuspCap.toClosedCenter P.openCenter toricSmoothZero

@[simp] theorem closed_Space (P : Placeholders) (ℓ : ℤ) :
    P.closed.Space ℓ = toricCuspCap.Glued ℓ := rfl

/-- The receipts of the closed family: `π₁(X_0) = 1` and `π₁(X_ℓ) = 1 → ℓ = 0` are **theorems**
(van Kampen with the cap's Lemma 2.6, `Center/Native/ClosedCenterFundamentalGroup.lean`); the
homology receipts are the placeholder `homology`. -/
theorem receipts (P : Placeholders) : P.closed.Receipts :=
  ClosedCenter.Receipts.of_homology P.closed (CuspData.simplyConnectedSpace_zero toricCusp)
    (CuspData.ell_eq_zero_of_simplyConnected toricCusp) P.homology

/-- The projection `X_ℓ → ℍ/Γ ∪ {cusp}` of the closed family. -/
def projection (P : Placeholders) (ℓ : ℤ) : P.closed.Space ℓ → CompactBase :=
  toricCuspCap.projection ℓ

/-- The inputs of the lower page of `X_0`: the left-edge coordinates, and the vanishing of
`Hⁿ(X_0; ℤ)` for `1 ≤ n ≤ 4` from the receipts (former P5, P7) and the manifold structure
(former P4). -/
def zeroInputs (P : Placeholders) : toricCuspCap.PageInputs 0 where
  sections := P.sections
  totalVanishing n h1 h4 := P.receipts.sheafCohomology_subsingleton n h1 (by omega)

/-- The packaging of the lower Leray page of `projection ℓ` for every `ℓ`: derived from the
inputs at `ℓ = 0`, the placeholder for `ℓ ≠ 0`. -/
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
