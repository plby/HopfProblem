/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.CuspFibre.CollapseSeparation

/-!
# A deleted declaration of the collapse separation, restored

`pair_discrete`, a two-point subspace of a Hausdorff space is discrete, as it stood in
`Center.Native.CuspFibre.CollapseSeparation` when the collapse-formula packet was completed,
restored here verbatim (receipt: `Center/reports/native/CF2-STAGE6.md`, "Integration review fixes").  Its statement is found by instance search.
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2

/-- A two-point subspace of a Hausdorff space is discrete. -/
theorem pair_discrete {X : Type} [TopologicalSpace X] [T2Space X] (a b : X) :
    DiscreteTopology (↥({a, b} : Set X)) := by
  have : Finite (↥({a, b} : Set X)) := ((Set.finite_singleton b).insert a).to_subtype
  infer_instance

end Geometry.Toric.A2

end

#print axioms Geometry.Toric.A2.pair_discrete
