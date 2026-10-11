/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Lib
import W4W1

/-!
# W4–W1 solution

Entry point for the three-step proof.  Reusable mathematics belongs in `Lib`; this file contains
only the proof-specific composition of the exported results.

What the circuit below reuses from the old proof (`Hopf/Proof/`), as of the review of
2026-10-11 (`CENTER_CONSTRUCTION_REVIEW_2026-10-11.md`) and the dependency closure of this
theorem:

* the carrier `CenterFamily.CenterSpace ℓ` is the old analytic threefold
  (`Hopf.Proof.LCP.GlobalAssembly`, `LocalModels`, `AnalyticFillings`, `CuspFilling`,
  `PeriodConstruction`) re-glued with the paper's framing shear at the cusp;
* the local fundamental-group and local-system receipts come from
  `Hopf.Proof.LCP.BoundaryTopology` and `Hopf.Proof.LCP.Specialization`;
* the vanishing of `H₁`, `H₂`, `H₃` of the zero center is imported from
  `Hopf.Proof.LCP.IntegralHomology` through `CenterFamily.zeroComparison`
  (`CenterSphereCohomology.centerHomology_subsingleton`); the lower page's transfer condition
  is derived from that vanishing through the abutment, not computed forward;
* the generic six-dimensional recognition theorem is `Hopf.Proof.Recognition`.

`Hopf.Final` is not in the closure.  The theorem is proved through the carrier interface
`Center.Carrier` (`Center/Native/Carrier.lean`): the `W4W1` receipts instantiate the interface
in `W4W1/LegacyCarrier.lean`, and the six arrows follow from the generic
`Center.Carrier.threeStepCircuit` (`W4W1/CarrierCircuit.lean`).  `W1` is a homeomorphism to the
six-sphere; no diffeomorphism is claimed.  The complex structure on the six-sphere is the
separate `CenterNativeComplexAtlas.mathoverflow_1973_native`, not exported here.

The final theorem is added only with a complete, elaborating proof.  This file deliberately
carries no admitted result or substitute axiom.
-/

open W4W1.CenterBaseProjectiveDimensionConsumer (lowerPage)
open W4W1.CenterBaseCohomologicalDimension (baseUnitSheaf_hasProjectiveDimensionLT_three)

namespace W4W1

/-- The six directed arrows of the circuit for each integer family parameter, on the lower
page of the zero center, obtained from the carrier interface instantiated by the old threefold.
`W1` is a homeomorphism to the topological six-sphere; no smooth or analytic realization and no
complex structure on the six-sphere is asserted here. -/
theorem threeStepCircuit (ell : ℤ) :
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
    (W4W1.W3 ell → W4W1.W4 ell) :=
  W4W1.LegacyCarrier.legacyCarrier_threeStepCircuit ell

end W4W1
