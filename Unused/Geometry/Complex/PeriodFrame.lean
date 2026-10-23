/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodFrame

/-!
# Unused declarations of `Lib.Geometry.Complex.PeriodFrame`

Moved here verbatim from `Lib/Geometry/Complex/PeriodFrame.lean`: membership in the holomorphic
groupoid of a model space (`ComplexManifold.mem_contDiffGroupoid_iff` states the same for all
orders).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E B]
  [IsManifold 𝓘(ℂ, E) 1 B]

/-- Membership in the holomorphic groupoid of a model space. -/
theorem mem_contDiffGroupoid_iff_contDiffOn {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {e : OpenPartialHomeomorph X X} :
    e ∈ contDiffGroupoid 1 𝓘(ℂ, X) ↔ ContDiffOn ℂ 1 e e.source ∧ ContDiffOn ℂ 1 e.symm e.target := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp [contDiffPregroupoid]

end

end ComplexGeometry

end

#print axioms ComplexGeometry.mem_contDiffGroupoid_iff_contDiffOn
