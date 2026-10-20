/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CarrierCircuit
import Center.Native.Placeholders
import Center.Native.AnalyticRealization
import Lib.Geometry.Manifold.ChartedSpace.Transport

/-!
# The circuit and the six-sphere endpoint for the native center

For the native center of `Center/Native/` under its registered placeholders
(`Center.Native.Placeholders`, see `Center/Native/PLACEHOLDERS.md`):

* `native_threeStepCircuit`: the six directed arrows `W4 → W3 → W2 → W1 → W2 → W3 → W4`, with
  world 2 read on the page of `X_ℓ` (`W2 → W3` goes through the transfer conjunct, the paper's
  backward Corollary 4.10); `native_w2_iff`: world 2 holds exactly at `ℓ = 0`;
* `native_w1_zero`: the native zero center is homeomorphic to the six-sphere;
* `mathoverflow_1973_of_native`: with the analytic realization of the paper's Interface 2.3
  as a further hypothesis, the statement of `Challenge.lean`: the six-sphere carries a complex
  atlas with `C¹` transitions;
* `mathoverflow_1973_of_identification`: the same with the realization supplied by the old
  threefold through an identification of the zero members (`Center/Native/AnalyticRealization.lean`).

Nothing from `Hopf/` enters the closure (the six-dimensional recognition used by `W2 → W1` is
`Shared/Proof/Recognition/SixSphere.lean`).
-/

open scoped Manifold ContDiff

namespace Center.Native

/-- The six arrows of the circuit for the native center, under the placeholders; world 2 is read
on the page of `X_ℓ` (`P.page ℓ`). -/
theorem native_threeStepCircuit (P : Placeholders) (ℓ : ℤ) :
    (W4 ℓ → W3 ℓ) ∧
    (W3 ℓ → W2 (P.closed.Space ℓ) (P.page ℓ)) ∧
    (W2 (P.closed.Space ℓ) (P.page ℓ) → W1 (P.closed.Space ℓ)) ∧
    (W1 (P.closed.Space ℓ) → W2 (P.closed.Space ℓ) (P.page ℓ)) ∧
    (W2 (P.closed.Space ℓ) (P.page ℓ) → W3 ℓ) ∧
    (W3 ℓ → W4 ℓ) :=
  (nativeCarrier P).threeStepCircuit ℓ

/-- World 2 of the native center holds exactly for the source framing. -/
theorem native_w2_iff (P : Placeholders) (ℓ : ℤ) :
    W2 (P.closed.Space ℓ) (P.page ℓ) ↔ ℓ = 0 :=
  (nativeCarrier P).w2_iff ℓ

/-- The native zero center is homeomorphic to the six-sphere, under the placeholders. -/
theorem native_w1_zero (P : Placeholders) : W1 (P.closed.Space 0) :=
  (nativeCarrier P).w1_zero

/-- The statement of `Challenge.lean` for the native center: under the placeholders and the
analytic realization of the zero member, the standard six-sphere carries a complex atlas modelled
on `EuclideanSpace ℂ (Fin 3)` with `C¹` transitions. -/
theorem mathoverflow_1973_of_native (P : Placeholders) (A : AnalyticRealization P.closed) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) := by
  let h : P.closed.Space 0 ≃ₜ SixSphere := Classical.choice (native_w1_zero P)
  let := A.chartedSpace
  let := A.isManifold
  let := ManifoldAtlasTransport.chartedSpace (H := EuclideanSpace ℂ (Fin 3)) h
  exact ⟨_, ManifoldAtlasTransport.isManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 h⟩

/-- The statement of `Challenge.lean` under the placeholders and an identification of the native
zero center with the old threefold, whose complex atlas supplies the analytic realization. -/
theorem mathoverflow_1973_of_identification (P : Placeholders) (I : ZeroIdentification) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
  mathoverflow_1973_of_native P I.analyticRealization

end Center.Native
