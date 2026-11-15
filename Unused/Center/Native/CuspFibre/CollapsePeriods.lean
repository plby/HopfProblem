/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.CuspFibre.CollapsePeriods

/-!
# A deleted declaration of the collapse periods, restored

`projection_trans`, lifts of two paths of the torus `T_B = ℝ²/ℤ²` concatenate to a lift of their
concatenation, as it stood in `Center.Native.CuspFibre.CollapsePeriods` when the collapse-formula
packet was completed, restored here verbatim (receipt: `Center/reports/native/CF2-STAGE6.md`, "Integration review fixes").
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2 _root_.SingularChains _root_.SingularMayerVietoris

theorem projection_trans {a b c : Fin 2 → ℝ} {A B C : TB} (p : Path a b) (q : Path b c)
    (P : Path A B) (Q : Path B C)
    (hp : ∀ t, _root_.PeriodTorusHigherHomology.coordinateProjection 2 (p t) = P t)
    (hq : ∀ t, _root_.PeriodTorusHigherHomology.coordinateProjection 2 (q t) = Q t) (t : unitInterval) :
    _root_.PeriodTorusHigherHomology.coordinateProjection 2 ((p.trans q) t) = (P.trans Q) t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> simp [hp, hq]

end Geometry.Toric.A2

end

#print axioms Geometry.Toric.A2.projection_trans
