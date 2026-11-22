/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz

The statement of the final result is adapted from the Formal Conjectures
formalization of MathOverflow question 1973:
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Mathoverflow/1973.lean
Copyright 2025 The Formal Conjectures Authors.
-/

import W4W1.NativeEndpoint

/-!
# Mathoverflow 1973, from the native center

The statement of `Challenge.lean`, with its definition of `unitSphere`, proved by
`Center.Native.mathoverflow_1973_native`: the native zero member `X₀` has its homology receipts
(`Center.Native.closedCenter_homologyReceipts`) and its two-cover complex atlas
(`Center.Native.Complex.FixedCarrier.nativeAnalyticRealization`), is homeomorphic to the
six-sphere, and the atlas is transported along that homeomorphism. The imports contain neither
`Hopf`, `Shared.Proof.LCP`, `Unused` nor `W4W1.Legacy`.
-/
open scoped Manifold
namespace Mathoverflow1973

/-- The unit `n`-sphere, defined as `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
abbrev unitSphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/--
Does the 6-sphere admit a complex structure, i.e. an atlas of holomorphically compatible charts
relating it to `EuclideanSpace ℂ (Fin 3)`?
-/
theorem mathoverflow_1973 :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3)) (unitSphere 6),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 (unitSphere 6) :=
  Center.Native.mathoverflow_1973_native

end Mathoverflow1973

#print axioms Mathoverflow1973.mathoverflow_1973
-- 'Mathoverflow1973.mathoverflow_1973' depends on axioms: [propext, Classical.choice, Quot.sound]
