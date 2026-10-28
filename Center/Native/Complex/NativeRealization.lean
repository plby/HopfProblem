/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FixedCarrierAtlas
import Center.Native.ClosedCenterData

/-!
# The native analytic realization

The carried atlas of local analytic data is a complex threefold structure on the fixed carrier
`X₀ = closedCenter.Space 0` itself, so it is an analytic realization of the closed center. For an
admissible constant this is the constructed realization, and for the explicit admissible constant
the native realization.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry

/-- The analytic realization of the closed center by the carried atlas. -/
def AnalyticCenterData.analyticRealization (D : AnalyticCenterData) : AnalyticRealization closedCenter :=
  { chartedSpace := D.atlas, isManifold := D.manifold }

/-- The realization carries the atlas of the data. -/
theorem AnalyticCenterData.analyticRealization_atlas (D : AnalyticCenterData) :
    D.analyticRealization.chartedSpace = D.atlas := rfl

/-- The analytic realization of the closed center for an admissible constant. -/
def constructedAnalyticRealization (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    AnalyticRealization closedCenter := (constructedAnalyticCenterData c hc).analyticRealization

/-- The constructed realization carries the constructed atlas. -/
theorem constructedAnalyticRealization_atlas (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    (constructedAnalyticRealization c hc).chartedSpace=constructedAtlas c hc := rfl

/-- The native analytic realization of the closed center, for the explicit admissible constant. -/
def nativeAnalyticRealization : AnalyticRealization closedCenter :=
  constructedAnalyticRealization selectedParameter selectedParameter_admissible

/-- The native realization is the realization of the selected data. -/
theorem nativeAnalyticRealization_eq :
    nativeAnalyticRealization=selectedAnalyticCenterData.analyticRealization := rfl

end Center.Native.Complex.FixedCarrier
end
