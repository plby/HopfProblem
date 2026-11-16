/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.CuspFibre.CollapseEdges

/-!
# A deleted declaration of the collapse edges, restored

`coordinateProjection_eq_iff`, two points of `ℝ²` have the same image in the torus `ℝ²/ℤ²` iff
they differ by an integral vector, as it stood in `Center.Native.CuspFibre.CollapseEdges` when the
collapse-formula packet was completed, restored here verbatim (receipt: `Center/reports/native/CF2-STAGE6.md`, "Integration review fixes").  It is the case `n = 2` of
`PeriodTorusHigherHomology.coordinateProjection_eq_iff`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2
open SingularHomology.ProjectiveLineCylinder

theorem coordinateProjection_eq_iff (a b : Fin 2 → ℝ) :
    _root_.PeriodTorusHigherHomology.coordinateProjection 2 a =
        _root_.PeriodTorusHigherHomology.coordinateProjection 2 b ↔
      ∃ n : Fin 2 → ℤ, a - b = fun i => (n i : ℝ) := by
  rw [← sub_eq_zero, ← map_sub, _root_.PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff]

end Geometry.Toric.A2

end

#print axioms Geometry.Toric.A2.coordinateProjection_eq_iff
