/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.NativeHomologyEndpoint
import Center.Native.HomologyReceipts
import Center.Native.Complex.NativeRealization

/-!
# The six-sphere endpoint of the native center, with no hypothesis

`mathoverflow_1973_of_native_homology` (`W4W1/NativeHomologyEndpoint.lean`) gives a complex atlas
with `C¹` transitions on the standard six-sphere from two inputs about the native zero member `X₀`:
its homology receipts `closedCenter.HomologyReceipts` and an analytic realization
`AnalyticRealization closedCenter`. Both are now landed with no hypothesis (a theorem and a definition):

* `Center.Native.closedCenter_homologyReceipts` (`Center/Native/HomologyReceipts.lean`):
  `H_k(X₀; ℤ) = 0` for `2 ≤ k < 6`;
* `Center.Native.Complex.FixedCarrier.nativeAnalyticRealization`
  (`Center/Native/Complex/NativeRealization.lean`): the two-cover complex atlas on `X₀` itself.

Hence:

* `mathoverflow_1973_native`: the statement of `Mathoverflow1973.mathoverflow_1973`, with the
  abbreviation `unitSphere 6` unfolded to `Metric.sphere (0 : EuclideanSpace ℝ (Fin (6 + 1))) 1`;
* `native_w1_zero_native`: the native zero member is homeomorphic to the six-sphere.

Neither theorem takes a `Placeholders` argument or any other hypothesis. The imports contain
neither `Hopf`, `Shared.Proof.LCP`, `Unused` nor `W4W1.Legacy`.
-/

open scoped Manifold

namespace Center.Native

/-- The native zero member `X₀` is homeomorphic to the six-sphere: its homology vanishes in
degrees two to five by `closedCenter_homologyReceipts`, and it is simply connected. -/
theorem native_w1_zero_native : W1 (closedCenter.Space 0) :=
  native_w1_zero_of_homology closedCenter_homologyReceipts

/-- The standard six-sphere carries a complex atlas modelled on `EuclideanSpace ℂ (Fin 3)` with
`C¹` transitions. The homology receipts of the native zero member are
`closedCenter_homologyReceipts` and its analytic realization is
`Complex.FixedCarrier.nativeAnalyticRealization`; no placeholder remains. Distinct from the old-carrier
`W4W1.CenterNativeComplexAtlas.mathoverflow_1973_native`, which transports the atlas of
`CenterFamily.CenterSpace 0` and is neither imported nor in this theorem's closure. -/
theorem mathoverflow_1973_native :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (6 + 1))) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (6 + 1))) 1) :=
  mathoverflow_1973_of_native_homology closedCenter_homologyReceipts
    Complex.FixedCarrier.nativeAnalyticRealization

end Center.Native
