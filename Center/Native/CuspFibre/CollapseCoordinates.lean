/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.Collapse

/-!
# Collapse coordinates of the base polygon

The base map of the normalized positive polygon is the coordinate projection of its linear
coordinates `G⁻¹(X, Y)`: a point `h` of the polygon is sent to the class of `baseCoord h` in the
base torus `T_B = ℝ² / ℤ²`.  Together with the retained pointwise collapse equations
`collapse_polar` and `collapse_strata`, this is the coordinate description of the collapse over
the polygon used for the edge and polygon computations.
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2

/-- The base map of the polygon is the coordinate projection of its linear coordinates. -/
theorem baseHexagon_eq_coordinateProjection [ModelHypotheses] (h : Hexagon) :
    baseHexagon h = _root_.PeriodTorusHigherHomology.coordinateProjection 2 (baseCoord h) := by
  show baseProjection (normalization h.1) = _
  rw [← polarSurface_zero h]
  exact baseProjection_polarQ h 0

end Geometry.Toric.A2
