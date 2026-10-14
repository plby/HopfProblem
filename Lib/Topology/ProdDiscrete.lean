/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib

/-!
# Open and closed sets in a product with a discrete factor

A subset of `ι × X` with `ι` discrete is open (closed) iff all its slices `Prod.mk i ⁻¹' S` are
(`isOpen_prod_discrete_iff`, `isClosed_prod_discrete_iff`).

(Promoted verbatim from `Center/Native/ToricCap/Threefold.lean`, 2026-10-14; the namespace
`Center.Native.ToricCap` was dropped.)
-/

open Set Topology

/-! ## Products with a discrete factor -/

/-- A subset of a product with a discrete first factor is open iff all its slices are. -/
theorem isOpen_prod_discrete_iff {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (S : Set (ι × X)) : IsOpen S ↔ ∀ i, IsOpen (Prod.mk i ⁻¹' S) := by
  constructor
  · intro h i; exact h.preimage (Continuous.prodMk continuous_const continuous_id)
  · intro h
    have : S = ⋃ i, {i} ×ˢ (Prod.mk i ⁻¹' S) := by
      ext ⟨i, x⟩; simp
    rw [this]
    exact isOpen_iUnion fun i => (isOpen_discrete _).prod (h i)

theorem isClosed_prod_discrete_iff {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (S : Set (ι × X)) : IsClosed S ↔ ∀ i, IsClosed (Prod.mk i ⁻¹' S) := by
  rw [← isOpen_compl_iff, isOpen_prod_discrete_iff]
  simp only [Set.preimage_compl, isOpen_compl_iff]
