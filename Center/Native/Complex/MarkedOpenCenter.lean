/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.MarkedPeriods
import Center.Native.Complex.PeriodOpenCenter

/-!
# The constructed open center

For an admissible constant `c` the open center carries the complex atlas of the C3 period family
`constructedPeriodInput c hc`, and the base projection is holomorphic onto the coarse base.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry

/-- The complex atlas of the open center given by the constructed period family. -/
def markedOpenAtlas (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) : Atlas E₃ OpenCenter :=
  Center.Native.Complex.constructedOpenAtlas c hc

theorem markedOpenAtlas_eq (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    markedOpenAtlas c hc=Center.Native.Complex.constructedOpenAtlas c hc := rfl

/-- The base projection of the constructed open center is holomorphic. -/
theorem markedOpen_projection (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    Hol (markedOpenAtlas c hc).charts Center.Native.Complex.coarseBaseAtlas.charts baseProjection :=
  Center.Native.Complex.open_projection_holomorphic _

end Center.Native.Complex.FixedCarrier

end
