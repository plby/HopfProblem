/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.MappingTorus.RadialTranslation

/-!
# Unused constant correction of a radial lift

If a vector-valued lift `b` of a radial family of translation sections has constant defect
`d = t - M t` with `t ∈ Λ`, then `b - t` is an exactly covariant lift of the same family
(`relative_corrective_constant`); nothing uses it.  Moved verbatim from
`Lib.Topology.MappingTorus.RadialTranslation` (receipt `Lib/reports/algebra-K4/ALGEBRA-K4-STAGE6.md`,
"Amendment 2026-10-27").
-/

noncomputable section
set_option autoImplicit false
open Set

namespace MappingTorus.RadialTranslation
section
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A lift with constant defect `t - M t`, `t ∈ Λ`, becomes exactly covariant after subtracting
`t`, without changing its class in the torus. -/
theorem relative_corrective_constant (D : MappingTorus.LatticeModel.Data E)
    (b : C(ℝ × Radius,E)) (d t : D.lattice)
    (hb : ∀ s r, b (s+1,r) - D.monodromy (b (s,r)) = d)
    (hd : d = t - D.integral t) :
    (∀ s r, b (s+1,r) - t = D.monodromy (b (s,r) - t)) ∧
    (∀ s r, D.lattice.mkQ (b (s,r) - t) = D.lattice.mkQ (b (s,r))) := by
  refine ⟨fun s r => ?_, fun s r => ?_⟩
  · have h := hb s r
    rw [hd, Submodule.coe_sub, D.integral_apply] at h
    rw [← sub_eq_zero] at h
    rw [map_sub, ← sub_eq_zero, ← h]
    abel
  · have ht : D.lattice.mkQ (t : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).2 t.2
    rw [map_sub, ht, sub_zero]

end
end MappingTorus.RadialTranslation

#print axioms MappingTorus.RadialTranslation.relative_corrective_constant
