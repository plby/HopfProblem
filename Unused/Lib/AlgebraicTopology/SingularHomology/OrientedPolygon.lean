/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.SingularHomology.OrientedPolygon

/-!
# A deleted declaration of the oriented polygon, restored

`contractibleSpace_square`, the contractibility of the square `I²` as it stood in
`Lib.AlgebraicTopology.SingularHomology.OrientedPolygon` when the collapse-formula packet was
completed, restored here verbatim (receipt: `Center/reports/native/CF2-STAGE6.md`, "Integration review fixes").  It duplicates
`unitInterval.pi_contractibleSpace`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace SingularHomology.OrientedPolygon
open _root_.SingularChains _root_.SingularMayerVietoris _root_.RelativeSingularHomology

instance contractibleSpace_square : ContractibleSpace Square := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, ⟨?_⟩⟩
  refine
    { toFun := fun p i => ⟨(1 - p.1.1) * (p.2 i).1 + p.1.1 * (1 / 2), ?_⟩
      continuous_toFun := by
        refine continuous_pi fun i => Continuous.subtype_mk ?_ _
        fun_prop
      map_zero_left := fun x => by funext i; apply Subtype.ext; simp
      map_one_left := fun x => by funext i; apply Subtype.ext; simp }
  have h1 := p.1.2.1; have h2 := p.1.2.2; have h3 := (p.2 i).2.1; have h4 := (p.2 i).2.2
  constructor <;> nlinarith

end SingularHomology.OrientedPolygon

end

#print axioms SingularHomology.OrientedPolygon.contractibleSpace_square
