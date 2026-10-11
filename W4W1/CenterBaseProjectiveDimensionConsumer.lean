/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import W4W1.CenterLowerPage
import W4W1.WorldCircuitCoreB
import W4W1.OfficialSphereEndpoint

/-!
# The one-plug base-dimension consumer for the center circuit

All lower-page calculations are now complete once the constant integral sheaf on the actual
compactified base has projective dimension less than three.  That single receipt kills both

`H³(B,R¹f_*ℤ)` and `H⁴(B,R¹f_*ℤ)`.

The first vanishing makes the third lower differential monic and kills the remaining middle
term.  The second makes that differential epic.  Its resulting isomorphism transports the
already-released source coordinate to the final target, so no independent computation of
`H²(B,R²f_*ℤ)` is required.

This file deliberately consumes rather than proves the base projective-dimension statement.  It
packages the full `W4 → W3 → W2 → W1 → W2 → W3 → W4` circuit behind exactly that one input.
In particular, its `W3 → W2` edge is assembled directly from the low-level simple-connectivity
and spectral-sequence receipts and does not invoke the named `W1 → W2` edge below.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory
open CategoryTheory.Sheaf.Leray

namespace W4W1.CenterBaseProjectiveDimensionConsumer

/-- The actual compactified triangle base. -/
abbrev Base := W4W1.CenterR0H2Coordinate.Base

/-- The constant integral sheaf representing global sections on the actual base. -/
abbrev BaseUnitSheaf : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Base) :=
  TopCat.ConstantSheaf.integralSheaf (TopCat.of Base)

/-- The genuine first higher direct-image sheaf of the zero-center projection. -/
abbrev R1 : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Base) :=
  higherDirectImageSheaf
    (W4W1.CenterPageEntrance.centerProjection 0)
    (W4W1.CenterPageEntrance.integralCoefficients 0) 1

/-- Projective dimension less than three for the base unit sheaf kills the cohomology of every
coefficient sheaf in every degree at least three. -/
theorem sheafCohomology_subsingleton_of_projectiveDimensionLT
    (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3)
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Base))
    (n : ℕ) (hn : 3 ≤ n) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} F n) := by
  let _ : HasProjectiveDimensionLT BaseUnitSheaf 3 := hpd
  exact HasProjectiveDimensionLT.subsingleton BaseUnitSheaf 3 n hn F

/-- The one base-dimension receipt kills `H³(B,R¹f_*ℤ)`. -/
theorem offAxisThreeOne_subsingleton_of_projectiveDimensionLT
    (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    Subsingleton W4W1.CenterThirdDifferential.OffAxisThreeOne := by
  change Subsingleton (CategoryTheory.Sheaf.H.{0} R1 3)
  exact sheafCohomology_subsingleton_of_projectiveDimensionLT hpd R1 3 (by omega)

/-- The same base-dimension receipt kills `H⁴(B,R¹f_*ℤ)`. -/
theorem offAxisFourOne_subsingleton_of_projectiveDimensionLT
    (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    Subsingleton W4W1.CenterThirdDifferential.OffAxisFourOne := by
  change Subsingleton (CategoryTheory.Sheaf.H.{0} R1 4)
  exact sheafCohomology_subsingleton_of_projectiveDimensionLT hpd R1 4 (by omega)

/-- The completed lower-page data obtained from the single base-dimension receipt. -/
def lowerPagePackaging (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    W4W1.CenterLowerPage.RemainingPackaging :=
  W4W1.CenterLowerPage.RemainingPackaging.ofOffAxisThreeOneAndFourOne
    (offAxisThreeOne_subsingleton_of_projectiveDimensionLT hpd)
    (offAxisFourOne_subsingleton_of_projectiveDimensionLT hpd)

/-- The literal lower page of the zero-center spectral sequence, fully normalized from the
single base-dimension receipt. -/
abbrev lowerPage (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    ThreeColumnPage.Data ℤ :=
  (lowerPagePackaging hpd).page

/-- Projective dimension less than three completes all three lower-transfer assertions. -/
theorem lowerTransferCondition_of_projectiveDimensionLT
    (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    W4W1.LowerTransferCondition (lowerPage hpd) :=
  (lowerPagePackaging hpd).lowerTransferCondition_of_offAxisThreeOne_subsingleton
    (offAxisThreeOne_subsingleton_of_projectiveDimensionLT hpd)

/-- The forward middle circuit edge from the single base-dimension receipt.  Its proof uses only
the van Kampen simple-connectivity receipt and the literal lower-page calculation. -/
theorem w3_to_w2_of_projectiveDimensionLT
    (ell : ℤ) (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    W4W1.W3 ell →
      W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) (lowerPage hpd) :=
  (lowerPagePackaging hpd).w3_to_w2_of_offAxisThreeOne_subsingleton ell
    (offAxisThreeOne_subsingleton_of_projectiveDimensionLT hpd)

/-- The reverse middle edge: a `W1` homeomorphism supplies simple connectivity, while the same
base-dimension receipt supplies the already-independent lower-transfer condition. -/
theorem w1_to_w2_of_projectiveDimensionLT
    (ell : ℤ) (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    W4W1.W1 (W4W1.CenterFamily.CenterSpace ell) →
      W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) (lowerPage hpd) := by
  intro hW1
  exact ⟨W4W1.OfficialSphereEndpoint.simplyConnectedSpace_of_w1 hW1,
    lowerTransferCondition_of_projectiveDimensionLT hpd⟩

/-- Conditional only on projective dimension less than three for the base unit sheaf, all six
arrows of the center world circuit hold on one literal lower page. -/
theorem fullCircuit_of_projectiveDimensionLT
    (ell : ℤ) (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    (W4W1.W4 ell → W4W1.W3 ell) ∧
    (W4W1.W3 ell →
      W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) (lowerPage hpd)) ∧
    (W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) (lowerPage hpd) →
      W4W1.W1 (W4W1.CenterFamily.CenterSpace ell)) ∧
    (W4W1.W1 (W4W1.CenterFamily.CenterSpace ell) →
      W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) (lowerPage hpd)) ∧
    (W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) (lowerPage hpd) →
      W4W1.W3 ell) ∧
    (W4W1.W3 ell → W4W1.W4 ell) := by
  exact ⟨W4W1.WorldCircuit.w4_to_w3 ell,
    w3_to_w2_of_projectiveDimensionLT ell hpd,
    W4W1.WorldCircuit.w2_to_w1 ell (lowerPage hpd),
    w1_to_w2_of_projectiveDimensionLT ell hpd,
    W4W1.CenterResidualAssembly.w2_to_w3 ell (lowerPage hpd),
    W4W1.WorldCircuit.w3_to_w4 ell⟩

/-! ## Equivalences derived only after the six directed arrows -/

/-- The two outer arithmetic worlds are equivalent. -/
theorem w4_iff_w3 (ell : ℤ) : W4W1.W4 ell ↔ W4W1.W3 ell :=
  ⟨W4W1.WorldCircuit.w4_to_w3 ell, W4W1.WorldCircuit.w3_to_w4 ell⟩

/-- Under the single base-dimension receipt, residual unimodularity is equivalent to simple
connectivity plus the literal lower-transfer assertions. -/
theorem w3_iff_w2_of_projectiveDimensionLT
    (ell : ℤ) (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    W4W1.W3 ell ↔
      W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) (lowerPage hpd) :=
  ⟨w3_to_w2_of_projectiveDimensionLT ell hpd,
    W4W1.CenterResidualAssembly.w2_to_w3 ell (lowerPage hpd)⟩

/-- Under the same receipt, the lower-page world is equivalent to the official topological
sphere endpoint. -/
theorem w2_iff_w1_of_projectiveDimensionLT
    (ell : ℤ) (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) (lowerPage hpd) ↔
      W4W1.W1 (W4W1.CenterFamily.CenterSpace ell) :=
  ⟨W4W1.WorldCircuit.w2_to_w1 ell (lowerPage hpd),
    w1_to_w2_of_projectiveDimensionLT ell hpd⟩

/-- All three adjacent world equivalences, derived after and only from the six directed arrows. -/
theorem allWorldsEquivalent_of_projectiveDimensionLT
    (ell : ℤ) (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    (W4W1.W4 ell ↔ W4W1.W3 ell) ∧
    (W4W1.W3 ell ↔
      W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) (lowerPage hpd)) ∧
    (W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) (lowerPage hpd) ↔
      W4W1.W1 (W4W1.CenterFamily.CenterSpace ell)) :=
  ⟨w4_iff_w3 ell, w3_iff_w2_of_projectiveDimensionLT ell hpd,
    w2_iff_w1_of_projectiveDimensionLT ell hpd⟩

/-- The arithmetic unit-charge world is equivalent to the official sphere endpoint once the
single base-dimension receipt is supplied. -/
theorem w4_iff_w1_of_projectiveDimensionLT
    (ell : ℤ) (hpd : HasProjectiveDimensionLT BaseUnitSheaf 3) :
    W4W1.W4 ell ↔ W4W1.W1 (W4W1.CenterFamily.CenterSpace ell) :=
  (w4_iff_w3 ell).trans
    ((w3_iff_w2_of_projectiveDimensionLT ell hpd).trans
      (w2_iff_w1_of_projectiveDimensionLT ell hpd))

end W4W1.CenterBaseProjectiveDimensionConsumer
