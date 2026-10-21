/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Covering.Basic
import Lib.Geometry.Manifold.Collar.CornerLevel
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.PositivePart

/-!
# The polar family over the positive ray

A polar family is a continuous family `F × [0, ε₀) → Cap` of maps of the nearby torus with height
`t = r`, which at `r = 0` is the collapse onto the central fibre and at positive `r` is a
homeomorphism onto the fibre `{t = r}`: multiplying the positive collar parametrization of the
positive part by the fibre torus.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-- A continuous family of maps `F → Cap` over `[0, bound)` with height the parameter, the
collapse at `0` and homeomorphisms onto the fibres at positive parameters. -/
structure PolarFamily [ModelHypotheses] where
  bound : ℝ
  positive : 0<bound
  small : bound<1
  map : C(F × Set.Ico (0:ℝ) bound,Cap)
  height : ∀ x r, q (map (x,r)) = (r.1:ℂ)
  zero : ∀ x, map (x,⟨0,le_rfl,positive⟩) = (collapse x).1
  positive_homeo : ∀ r : Set.Ioo (0:ℝ) bound,
    IsHomeomorph (fun x : F => (⟨map (x,⟨r.1,r.2.1.le,r.2.2⟩),height x _⟩ : {p : Cap // q p=(r.1:ℂ)}))

end Geometry.Toric.A2
