/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.UnitInterval

/-!
# Locally contractible spaces are locally connected

The track of a null-homotopy of the inclusion of a small neighbourhood is a preconnected
neighbourhood (`locallyConnectedSpace_of_locallyContractible`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace

namespace Geometry.Toric.A2

/-- A locally contractible space is locally connected: the track of a null-homotopy of the
inclusion of a small neighbourhood is a preconnected neighbourhood. -/
theorem locallyConnectedSpace_of_locallyContractible {X : Type*} [TopologicalSpace X]
    (h : LocallyContractibleSpace X) : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨V, hVU, hV, c, H⟩ := h x U hU
  obtain ⟨H⟩ := H
  let path : V → Set X := fun v => (fun t : unitInterval => ((H (t, v) : U) : X)) '' univ
  refine ⟨⋃ v, path v, ?_, ?_, ?_⟩
  · refine Filter.mem_of_superset hV ?_
    intro v hv
    refine mem_iUnion.mpr ⟨⟨v, hv⟩, ⟨0, mem_univ _, ?_⟩⟩
    show ((H (0, ⟨v, hv⟩) : U) : X) = v
    rw [H.apply_zero]
    rfl
  · refine isPreconnected_iUnion ⟨(c : X), ?_⟩ ?_
    · refine mem_iInter.mpr fun v => ⟨1, mem_univ _, ?_⟩
      show ((H (1, v) : U) : X) = c
      rw [H.apply_one]
      rfl
    · intro v
      exact isPreconnected_univ.image _
        (continuous_subtype_val.comp (H.continuous.comp (Continuous.prodMk continuous_id
          continuous_const))).continuousOn
  · intro y hy
    obtain ⟨v, hv⟩ := mem_iUnion.mp hy
    obtain ⟨t, -, rfl⟩ := hv
    exact (H (t, v)).2

end Geometry.Toric.A2
