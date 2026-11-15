/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.SingularCochains.RelativeCup

/-!
# A deleted declaration of the relative cup product, restored

`unitInterval_contractibleSpace`, the contractibility of the unit interval as it stood in
`Lib.AlgebraicTopology.SingularCochains.RelativeCup`, restored here verbatim (receipt: `Center/reports/native/CF2-STAGE6.md`, "Integration review fixes").  It
duplicates `unitInterval.contractibleSpace`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicTopology Topology
open scoped BigOperators Matrix ContinuousMap
open SingularIntegralCohomology RelativeSingularCohomology

namespace RelativeSingularCohomology

instance unitInterval_contractibleSpace : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

end RelativeSingularCohomology

end

#print axioms RelativeSingularCohomology.unitInterval_contractibleSpace
