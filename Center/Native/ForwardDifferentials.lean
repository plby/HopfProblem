/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ForwardTargets

/-!
# The lower differentials of the forward page

The lower page-two differentials `d₂ : E₂^{0,b+1} → E₂^{2,b}` of the Leray spectral sequence of
`X_ℓ → ℍ/Γ ∪ {cusp}` are read in integral coordinates.  On the target side the coordinate of the
literal page-two group `E₂^{2,b}`, `b = 0, 1, 2`, is the target coordinate of `H²(B, F_b)`
transported along the identification of the page-two group with the literal Leray term.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace Center.Native.ForwardPage

open Center.Native

/-- The integral coordinate of the literal page-two target `E₂^{2,b}`, `b = 0, 1, 2`: the
identification with the Leray term `H²(B, F_b)` followed by the target coordinate. -/
def literalLowerTargetCoordinate (ℓ : ℤ)
    (T : ∀ i : Fin 4, nearbyTargetCohomology ℓ (targetDegree i) ≃+ targetCoinvariant i)
    (hρ : ∀ i : Fin 4, Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)) (i : Fin 3) :
    toricCuspCap.PageTwoTerm ℓ 2 i.castSucc ≃ₗ[ℤ] ℤ :=
  (toricCuspCap.pageTwoTermEquivLeray ℓ 2 i.castSucc).trans (lowerTargetCoordinate ℓ T hρ i)

end Center.Native.ForwardPage
