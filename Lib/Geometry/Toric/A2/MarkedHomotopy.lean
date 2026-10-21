/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Homotopy.Basic
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.Marking
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.PolarFamily
import Lib.Geometry.Toric.A2.Retraction
import Lib.Topology.Homotopy.LocalCollapse.Retraction

/-!
# The collapse and the marking are homotopic

The central fibre `W` lies in every tube `{|t| < ε}` of the cap; the collapse of the nearby torus
onto `W`, followed by this inclusion, is homotopic in the tube to the marking of the nearby fibre
through the polar family.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-- The inclusion of the central fibre into the tube `{|t| < ε}`. -/
def fibreIntoTube (ε : ℝ) (hε : 0<ε) : C(W,TubeAt ε) := ⟨fun w => ⟨w.1,by rw [w.2,norm_zero]; exact hε⟩,by fun_prop⟩

end Geometry.Toric.A2
