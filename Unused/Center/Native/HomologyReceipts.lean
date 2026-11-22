/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.HomologyReceipts

/-!
# Unused aliases of the homology receipts of the native zero member

Two declarations of `Center.Native.HomologyReceipts` that are definitionally equal to their
surviving terms and that nothing uses, moved verbatim: the bijectivity of the zero-framing
restriction units on `H²` (`restrictionUnit_H2_zero_bijective`, equal to
`Center.Native.ForwardPage.nativeH2Family 0`) and the nearby target comparisons
(`nearbyTargets_zero`, equal to `Center.Native.Homology.commonOrientationTargets_zero`).
-/

noncomputable section
set_option autoImplicit false
universe u v w uF uG
open CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace
open scoped ContinuousMap
attribute [local instance] HasDerivedCategory.standard
open Center.Native

namespace Center.Native.Homology

/-! ### The zero-framing restriction units on `H²` (textbook P024, P025a) -/

/-- At framing zero, for each of the four target degrees `b = 0, 1, 2, 4`, the restriction unit
`F_b ⟶ j_* j^* F_b` to the regular locus is bijective on `H²`. -/
theorem restrictionUnit_H2_zero_bijective : ∀ i : Fin 4, Function.Bijective (CategoryTheory.Sheaf.H.map (ForwardPage.restrictionUnit 0 (ForwardPage.targetDegree i)) 2) :=
  fun i => ForwardPage.restrictionUnitH2_bijective 0 (ForwardPage.targetDegree i)

/-- The nearby target comparisons `H²(B, j_* j^* F_b) ≅ (H^b(T⁴; ℤ))_Γ`, `b = 0, 1, 2, 4`, at
framing zero: the comparisons in the common base orientation. -/
def nearbyTargets_zero : ∀ i : Fin 4, ForwardPage.nearbyTargetCohomology 0 (ForwardPage.targetDegree i) ≃+ ForwardPage.targetCoinvariant i :=
  commonOrientationTargets_zero

example : restrictionUnit_H2_zero_bijective = ForwardPage.nativeH2Family 0 := rfl
example : nearbyTargets_zero = commonOrientationTargets_zero := rfl

#check @restrictionUnit_H2_zero_bijective
#print axioms restrictionUnit_H2_zero_bijective
#check @nearbyTargets_zero
#print axioms nearbyTargets_zero

end Center.Native.Homology
