/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.MappingTorus.RelativeCohomology

/-!
# Unused face identities of the mapping-torus cup product

The back face of `Δ^q` in `Δ^(0+q)` is the identity (`backFun_zero`, `backFace_zero`), moved
verbatim from `Lib.Topology.MappingTorus.RelativeCohomology`; nothing uses them since the unit law
`cupProduct_one` comes from `SingularIntegralCohomology.unitClass_cup`.
-/

open SingularCapProduct
namespace MappingTorusCohomology

theorem backFun_zero (q : ℕ) (h : 0 + q = q) : backFun 0 q q h = id :=
  funext fun i => Fin.ext (by rw [val_backFun]; simp)

theorem backFace_zero (q : ℕ) (h : 0 + q = q) : backFace 0 q q h = ContinuousMap.id _ := by
  rw [SingularCapProduct.backFace, backFun_zero, simplexMap_id]

#check @backFun_zero
#print axioms backFun_zero
#check @backFace_zero
#print axioms backFace_zero

end MappingTorusCohomology
