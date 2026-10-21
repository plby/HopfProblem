/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.MarkedHomotopy
import Lib.Geometry.Toric.A2.Marking
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.PolarFamily
import Lib.Geometry.Toric.A2.Retraction
import Lib.Topology.Homotopy.LocalCollapse.Retraction

/-!
# Specialization through the Clemens retraction

The Clemens retraction of a small tube `{|t| < ε}` onto the central fibre `W` is the endpoint of
the compatible retraction homotopy; the specialization of a cohomology class of `W` to the nearby
fibre is its pullback along the retraction followed by the marking.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-- The Clemens retraction of the tube `{|t| < ε}` onto the central fibre: the endpoint of the
retraction homotopy. -/
def clemensToW [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε≤clemensRetraction.bound) : C(TubeAt ε,W) :=
  ⟨fun x => ⟨clemensRetraction.homotopy (1,x.1), by
      have h := clemensRetraction.endpoint x.1 (lt_of_lt_of_le x.2 hε.2)
      exact norm_eq_zero.mp h⟩,
    Continuous.subtype_mk
      (clemensRetraction.homotopy.continuous.comp (continuous_const.prodMk continuous_subtype_val)) _⟩

theorem clemensToW_endpoint [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε≤clemensRetraction.bound) (x : TubeAt ε) :
  (clemensToW ε hε x).1 = clemensRetraction.homotopy (1,x.1) := rfl

end Geometry.Toric.A2
