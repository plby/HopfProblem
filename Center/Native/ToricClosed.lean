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
# The toric closed family `X_ℓ`, its projection and its `π₁` receipts

The cusp data of the native center is the toric cusp cap (`Center/Native/ToricCap/`), so the closed
family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀`, its projection to `ℍ/Γ ∪ {cusp}` and the fundamental-group
receipts of the paper's Proposition 4.2 are stated here with no hypothesis.  The placeholders
proper are in `Center/Native/Placeholders.lean`.  Facts, from `Center/Native/PLACEHOLDERS.md`:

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

end Center.Native

end
