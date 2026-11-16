/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.Complex.Geometry
import Unused.Lib.Analysis.Complex.StripCompactification

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

/-- The straightening of the closed native half-tile onto the closed half-strip of width `π`. -/
def nativeHalfStrip : HalfStripStraightening (nativeTriangleChamber : Set UpperHalfPlane) where
  closed := Center.Native.halfTile
  map := Center.Native.stripAngle
  width := Real.pi
  width_pos := Real.pi_pos
  embedding := nativeStripAngle_embedding
  closed_iff := Center.Native.mem_halfTile_iff_stripAngle
  open_iff := nativeTriangleChamber_stripAngle
  surjective := Center.Native.exists_stripAngle_eq
  closure_eq := nativeTriangleChamber_closure


end Center.Native.Complex
end

#print axioms Center.Native.Complex.nativeHalfStrip
