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
# The toric closed family `X_ℓ`, its projection and its fundamental group

The cusp data is the toric cap `N₀ = Y_{<1}/Λ̄` at horoball radius `R = 1/2`
(`ToricCap.toricCuspDataHalf`). Gluing it to the open center along the collar with the framing
shear gives `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` and its continuous projection to `ℍ/Γ ∪ {cusp}`.
The zero member has the smooth structure `toricSmoothZero`.

Van Kampen with the cap's fundamental-group description gives the conclusions of the paper's
Proposition 4.2: `X_0` is simply connected, and a simply connected member must have `ℓ = 0`.
The charge character gives a surjection `π₁(X_ℓ) ↠ ℤ/|12ℓ - 1|`.

These constructions require no homology or Leray-page hypotheses. Such hypotheses are
specified separately in `Center/Native/Placeholders.lean` for the native carrier.
-/

noncomputable section

namespace Center.Native

/-- The cusp data of the native center: the toric cusp cap of the paper's Construction 2.5 at
the horoball radius `R = 1/2` (`Center/Native/ToricCap/CuspData.lean`). -/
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

/-- The toric zero member `X_0` is simply connected. -/
theorem toric_simplyConnectedSpace_zero : SimplyConnectedSpace (ToricClosed 0) :=
  CuspData.simplyConnectedSpace_zero toricCusp

/-- A simply connected member of the toric family is the zero member. -/
theorem toric_ell_eq_zero_of_simplyConnected (ℓ : ℤ) (h : SimplyConnectedSpace (ToricClosed ℓ)) :
    ℓ = 0 :=
  CuspData.ell_eq_zero_of_simplyConnected toricCusp ℓ h

/-- A member of the toric family is simply connected exactly when it is the zero member. -/
theorem toric_simplyConnected_iff (ℓ : ℤ) :
    SimplyConnectedSpace (ToricClosed ℓ) ↔ ℓ = 0 :=
  ⟨toric_ell_eq_zero_of_simplyConnected ℓ, fun h => by
    subst h; exact toric_simplyConnectedSpace_zero⟩

end Center.Native

end
