/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CarrierCircuit
import W4W1.CenterNativeBridge
import W4W1.CenterBaseProjectiveDimensionConsumer
import W4W1.CenterBaseCohomologicalDimension

/-!
# The old analytic threefold as a `Center.Carrier`

The center family `W4W1.CenterFamily.CenterSpace ℓ` of the `W4W1` development is the old
proof's analytic threefold (`Hopf/Proof/LCP/GlobalAssembly`) re-glued with the paper's framing
shear at the cusp.  This module packages the receipts that the `W4W1` chain proves about it
into a `Center.Carrier`:

* the smooth structure is the real-analytic atlas `CenterFamily.chartedSpace 0`,
  `CenterFamily.centerSpace_zero_isSmoothRealManifold`, modelled on `ℂ × ComplexPlane₂`;
* `π₁`: `CenterNativeFundamentalGroup.zero_simplyConnectedSpace` (native van Kampen over the
  native cover) and `CenterResidualAssembly.ell_eq_zero_of_centerSpace_simplyConnected` (the
  residual character);
* homology: `CenterSphereCohomology.centerHomology_subsingleton` (degrees four and five
  native, degrees one to three imported from `Hopf/Proof/LCP/IntegralHomology` through
  `CenterFamily.zeroComparison`) and `centerHomologySixEquiv` (native);
* the page: `CenterBaseProjectiveDimensionConsumer.lowerPage` of the actual Leray spectral
  sequence of the zero-center projection, with its lower transfer
  `lowerTransferCondition_of_projectiveDimensionLT` from the base's cohomological dimension
  `CenterBaseCohomologicalDimension.baseUnitSheaf_hasProjectiveDimensionLT_three`.

`legacyCarrier_threeStepCircuit` recovers the circuit of `W4-W1-Solution.lean` from the
generic `Center.Carrier.threeStepCircuit`, statement for statement.
-/

open scoped Manifold ContDiff

set_option maxHeartbeats 1000000

namespace W4W1.LegacyCarrier

open W4W1.CenterBaseProjectiveDimensionConsumer (lowerPage)
open W4W1.CenterBaseCohomologicalDimension (baseUnitSheaf_hasProjectiveDimensionLT_three)

/-- The old analytic threefold family, with the receipts proved by `W4W1`, as carrier data. -/
noncomputable def legacyCarrierData : Center.CarrierData where
  Space ℓ := CenterFamily.CenterSpace ℓ
  topologicalSpace ℓ := inferInstanceAs (TopologicalSpace (CenterFamily.CenterSpace ℓ))
  Model := ℂ × ComplexPlane₂
  finrank_model := SpecialPeriods.Threefold.real_dimension
  chartedSpace := CenterFamily.chartedSpace 0
  isManifold := CenterFamily.centerSpace_zero_isSmoothRealManifold
  simplyConnected_zero := CenterNativeFundamentalGroup.zero_simplyConnectedSpace
  ell_eq_zero_of_simplyConnected :=
    CenterResidualAssembly.ell_eq_zero_of_centerSpace_simplyConnected
  homology_subsingleton := CenterSphereCohomology.centerHomology_subsingleton
  homologySixEquiv := CenterSphereCohomology.centerHomologySixEquiv

/-- The old analytic threefold family with its single (zero-member) page as a carrier.  It is
not a `Center.FamilyCarrier`: `W4W1` computes the Leray page of `X_ℓ` only at `ℓ = 0`. -/
noncomputable def legacyCarrier : Center.Carrier.{1} where
  toCarrierData := legacyCarrierData
  page := lowerPage baseUnitSheaf_hasProjectiveDimensionLT_three
  lowerTransfer :=
    CenterBaseProjectiveDimensionConsumer.lowerTransferCondition_of_projectiveDimensionLT
      baseUnitSheaf_hasProjectiveDimensionLT_three

theorem legacyCarrier_Space (ℓ : ℤ) :
    legacyCarrier.Space ℓ = CenterFamily.CenterSpace ℓ := rfl

theorem legacyCarrier_page :
    legacyCarrier.page = lowerPage baseUnitSheaf_hasProjectiveDimensionLT_three := rfl

/-- The circuit of `W4-W1-Solution.lean`, obtained from the generic carrier circuit. -/
theorem legacyCarrier_threeStepCircuit (ell : ℤ) :
    (W4W1.W4 ell → W4W1.W3 ell) ∧
    (W4W1.W3 ell → W4W1.W2 (W4W1.CenterFamily.CenterSpace ell)
      (lowerPage baseUnitSheaf_hasProjectiveDimensionLT_three)) ∧
    (W4W1.W2 (W4W1.CenterFamily.CenterSpace ell)
      (lowerPage baseUnitSheaf_hasProjectiveDimensionLT_three) →
      W4W1.W1 (W4W1.CenterFamily.CenterSpace ell)) ∧
    (W4W1.W1 (W4W1.CenterFamily.CenterSpace ell) →
      W4W1.W2 (W4W1.CenterFamily.CenterSpace ell)
        (lowerPage baseUnitSheaf_hasProjectiveDimensionLT_three)) ∧
    (W4W1.W2 (W4W1.CenterFamily.CenterSpace ell)
      (lowerPage baseUnitSheaf_hasProjectiveDimensionLT_three) → W4W1.W3 ell) ∧
    (W4W1.W3 ell → W4W1.W4 ell) := by
  rw [CenterNativeBridge.w4_iff, CenterNativeBridge.w3_iff]
  exact legacyCarrier.threeStepCircuit ell

end W4W1.LegacyCarrier
