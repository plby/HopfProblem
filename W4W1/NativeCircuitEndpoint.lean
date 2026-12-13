/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.NativeCircuit
import Center.Native.HomologyReceipts

/-!
# The three-step circuit of the native family, with no hypothesis

`native_raw_threeStepCircuit` and `native_raw_w2_iff` (`W4W1/NativeCircuit.lean`) take two
arguments about the native zero member `X₀`: its homology receipts
`closedCenter.HomologyReceipts` and a nontrivial `E₂^{0,3}` of its Leray page. Both are landed
with no hypothesis in `Center/Native/HomologyReceipts.lean`:

* `Center.Native.closedCenter_homologyReceipts`: `H_k(X₀; ℤ) = 0` for `2 ≤ k < 6`;
* `Center.Native.Homology.sourceCoordinates_zero`: the source coordinates `E₂^{0,b} ≃ ℤ` at
  framing zero, for `b = 1, 2, 3`.

Hence:

* `pageTwo_zeroThree_nontrivial_zero`: the literal `E₂^{0,3}` of the zero member is nontrivial;
* `native_raw_threeStepCircuit_native`: the six directed arrows
  `W4 ℓ → W3 ℓ → RawW2 ℓ → W1 (X_ℓ) → RawW2 ℓ → W3 ℓ → W4 ℓ` for every cusp framing `ℓ`;
* `native_raw_w2_iff_native`: raw world 2 holds exactly at `ℓ = 0`.

None of the three takes a `Placeholders` argument or any other hypothesis. This module is not
imported by `W4W1/NativeEndpoint.lean`, whose import set is unchanged.
-/

namespace Center.Native

/-- The literal `E₂^{0,3}` of the native zero member is nontrivial: it is `ℤ` by the source
coordinate `Homology.sourceCoordinates_zero 2`. -/
theorem pageTwo_zeroThree_nontrivial_zero :
    Nontrivial (toricCuspCap.PageTwoTerm 0 0 3) :=
  toricCuspCap.pageTwo_zeroThree_nontrivial_of_sections 0 (Homology.sourceCoordinates_zero 2)

/-- The six arrows of the raw circuit for the native family, with no hypothesis: world 2 is
simple connectivity together with the raw lower transfer, which holds at zero framing. -/
theorem native_raw_threeStepCircuit_native (ℓ : ℤ) :
    (W4 ℓ → W3 ℓ) ∧ (W3 ℓ → CuspCapData.RawW2 toricCuspCap ℓ) ∧
    (CuspCapData.RawW2 toricCuspCap ℓ → W1 (ToricClosed ℓ)) ∧
    (W1 (ToricClosed ℓ) → CuspCapData.RawW2 toricCuspCap ℓ) ∧
    (CuspCapData.RawW2 toricCuspCap ℓ → W3 ℓ) ∧ (W3 ℓ → W4 ℓ) :=
  native_raw_threeStepCircuit closedCenter_homologyReceipts pageTwo_zeroThree_nontrivial_zero ℓ

/-- Raw world 2 of the native family holds exactly at zero framing, with no hypothesis. -/
theorem native_raw_w2_iff_native (ℓ : ℤ) :
    CuspCapData.RawW2 toricCuspCap ℓ ↔ ℓ = 0 :=
  native_raw_w2_iff closedCenter_homologyReceipts pageTwo_zeroThree_nontrivial_zero ℓ

end Center.Native
