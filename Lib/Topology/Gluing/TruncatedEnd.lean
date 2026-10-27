/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Maps.Basic

/-!
# Truncated ends of an embedded collar

Let `e : A × (0, 1) → O` be an embedding of a collar over a compact space into a Hausdorff space.
If one truncated end `e(A × (0, ρ])` is closed, then every truncated end `e(A × (0, r])` is
closed: it lies in the union of `e(A × (0, ρ])` and the compact image `e(A × [ρ, r])`, and its
closure points in the range of `e` pull back to the closed set `A × (0, r]`.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace RadialCap
section
universe u v

/-- If one truncated end of an embedded collar over a compact space is closed, all are. -/
theorem isClosed_truncated_end {A : Type u} [TopologicalSpace A] [CompactSpace A]
    {O : Type v} [TopologicalSpace O] [T2Space O]
    (e : A × Set.Ioo (0 : ℝ) 1 → O) (he : Topology.IsEmbedding e)
    (rho : ℝ) (hrho : 0 < rho) (hrho1 : rho < 1)
    (hclosed : IsClosed (e '' {z | (z.2 : ℝ) ≤ rho}))
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    IsClosed (e '' {z | (z.2 : ℝ) ≤ r}) := by
  have hT : IsClosed {z : A × Set.Ioo (0 : ℝ) 1 | (z.2 : ℝ) ≤ r} :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  let K := {z : A × Set.Ioo (0 : ℝ) 1 | rho ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ r}
  have hK : IsCompact K := by
    have hK' : K = Set.univ ×ˢ ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) ⁻¹' Set.Icc rho r) := by
      ext z
      simp [K]
    rw [hK']
    refine isCompact_univ.prod ?_
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe,
      Set.inter_eq_left.mpr]
    · exact isCompact_Icc
    · intro x hx
      exact ⟨lt_of_lt_of_le hrho hx.1, lt_of_le_of_lt hx.2 hr1⟩
  have hKc : IsClosed (e '' K) := (hK.image he.continuous).isClosed
  refine closure_subset_iff_isClosed.mp fun y hy => ?_
  have hsub : e '' {z | (z.2 : ℝ) ≤ r} ⊆ e '' {z | (z.2 : ℝ) ≤ rho} ∪ e '' K := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : (z.2 : ℝ) ≤ rho
    · exact Or.inl ⟨z, h, rfl⟩
    · exact Or.inr ⟨z, ⟨(not_le.mp h).le, hz⟩, rfl⟩
  have hy' := closure_minimal hsub (hclosed.union hKc) hy
  obtain ⟨z, rfl⟩ : y ∈ Set.range e := by
    rcases hy' with ⟨z, -, rfl⟩ | ⟨z, -, rfl⟩ <;> exact ⟨z, rfl⟩
  have hz : z ∈ closure {z : A × Set.Ioo (0 : ℝ) 1 | (z.2 : ℝ) ≤ r} := by
    rw [he.closure_eq_preimage_closure_image]
    exact hy
  rw [hT.closure_eq] at hz
  exact ⟨z, hz, rfl⟩

end
end RadialCap
