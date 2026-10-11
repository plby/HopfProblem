/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Lib.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedSphere
import W4W1.Worlds

/-!
# Simple connectivity from the topological sphere endpoint

This adapter consumes a supplied `W1` homeomorphism and transports the standard sphere's
simple connectivity. It does not construct a sphere endpoint or import the old finished
recognition. It claims neither a diffeomorphism nor a complex structure on the six-sphere.
-/

open scoped EuclideanSpace

namespace W4W1.OfficialSphereEndpoint

/-- Any carrier satisfying the linked topological `W1` endpoint is simply connected. -/
theorem simplyConnectedSpace_of_w1 {X : Type*} [TopologicalSpace X]
    (h : W1 X) : SimplyConnectedSpace X := by
  let _ : SimplyConnectedSpace SixSphere :=
    EuclideanSphere.simplyConnectedSpace 4
  exact h.some.toHomotopyEquiv.simplyConnectedSpace

end W4W1.OfficialSphereEndpoint
