/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.Complex.NativeRealization
import W4W1.NativeCircuit

/-!
# A constructed realization at the topological endpoint

Under the homology and Leray-page hypotheses, the analytic realization of the closed center by the
carried atlas of any local analytic data, in particular the constructed realization of an
admissible constant and the native realization, gives a complex atlas with `C¹` transitions on
the standard six-sphere.
-/

noncomputable section
open scoped Manifold ContDiff

namespace Center.Native.Complex.FixedCarrier

/-- The six-sphere carries a complex atlas from the realization of local analytic data. -/
theorem nativeSphereOfData (P : Center.Native.Placeholders) (D : AnalyticCenterData) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
  Center.Native.mathoverflow_1973_of_native P D.analyticRealization

/-- The six-sphere carries a complex atlas from the constructed realization of an admissible
constant. -/
theorem nativeSphereOfConstructed (P : Center.Native.Placeholders)
    (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
  Center.Native.mathoverflow_1973_of_native P (constructedAnalyticRealization c hc)

/-- The six-sphere carries a complex atlas from the native realization. -/
theorem nativeSphere (P : Center.Native.Placeholders) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
  Center.Native.mathoverflow_1973_of_native P nativeAnalyticRealization

-- The literal application of the existing endpoint to the native realization.
example (P : Center.Native.Placeholders) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
  Center.Native.mathoverflow_1973_of_native P nativeAnalyticRealization

end Center.Native.Complex.FixedCarrier
end
