/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Homotopy.Equiv
import Lib.Geometry.Toric.A2.LocalTopology
import Lib.Geometry.Toric.A2.Model
import Lib.Topology.Homotopy.LocalCollapse.Retraction
import Lib.Topology.Homotopy.NormalCrossingCollapse

/-!
# The Clemens retraction of the standard `A₂` cap

In the quotient charts of the cap the height is a product of coordinates, so every point of
the central fibre has a local collapse of `|t|` (`coordinateProduct_localCollapse`); the inner
cap `{|t| ≤ 1/2}` is compact, so these combine to one homotopy `H : Cap × [0,1] → Cap` with

  `H(x,0) = x`, `H(w,s) = w` for `w ∈ W`, `|t(H(x,s))| ≤ |t(x)|`, `H(x,1) ∈ W` for `|t(x)| < η`,

for some `η < 1/2` (`clemensRetraction`, `clemensRetraction_small`).  For every `0 < ε ≤ η` its
restriction is a strong deformation retraction of the tube `{|t| < ε}` onto `W` whose homotopy
inverse is the inclusion.

## Main definitions

* `Geometry.Toric.A2.clemensRetraction`: the compatible retraction of `|q|` on the cap.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-- The modulus of the height as a continuous function on the cap. -/
abbrev capModulus : C(Cap,ℝ) := ⟨fun x => ‖q x‖,q.continuous.norm⟩

/-- Every point of the central fibre has a local collapse of the modulus of the height. -/
theorem exists_localCollapse_capModulus [ModelHypotheses] (p : Cap) (hp : capModulus p = 0) :
    ∃ A : LocalCollapse.Collapse capModulus, p ∈ A.collapseSet := by
  obtain ⟨e, he, hq⟩ := exists_chart_mem p
  exact coordinateProduct_localCollapse q p (norm_eq_zero.mp hp) e he hq

/-- The compatible retraction of the cap onto the central fibre exists with bound below `1/2`. -/
theorem exists_clemensRetraction [ModelHypotheses] :
    ∃ R : CompatibleRetraction capModulus, R.bound < 1/2 :=
  compatibleRetraction_of_local capModulus (fun x => norm_nonneg (q x)) (1/2) (by norm_num)
    ModelHypotheses.compact_inner exists_localCollapse_capModulus

def clemensRetraction [ModelHypotheses] : CompatibleRetraction (⟨fun x => ‖q x‖,q.continuous.norm⟩ : C(Cap,ℝ)) :=
  Classical.choose exists_clemensRetraction

theorem clemensRetraction_small [ModelHypotheses] : clemensRetraction.bound < 1/2 :=
  Classical.choose_spec exists_clemensRetraction

end Geometry.Toric.A2
