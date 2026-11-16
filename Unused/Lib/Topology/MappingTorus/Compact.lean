/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module
public import Lib.Topology.MappingTorus.Basic

/-!
# Compactness of mapping tori

Every point of the mapping torus of a homeomorphism `f` has a representative with time in
`[0, 1]`, obtained by subtracting the integer part of its time (`compact_fundamental_cylinder`).
Hence the mapping torus of a homeomorphism of a compact space is compact (`compact_torus`).

Nothing in the project uses these declarations; the file is moved verbatim from `Lib.Topology.MappingTorus.Compact`
(receipt `Lib/reports/algebra-K4/ALGEBRA-K4-STAGE6.md`, "Amendment 2026-10-27").
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MappingTorus
section
universe u
variable {X : Type u} [TopologicalSpace X] [CompactSpace X]

/-- The cylinder `[0, 1] × X` maps onto the mapping torus. -/
theorem compact_fundamental_cylinder (f : X ≃ₜ X) :
    MappingTorus.mk f '' (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set X)) = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨⟨t, x⟩, rfl⟩ := MappingTorus.mk_surjective f z
  refine ⟨deck f (-⌊t⌋) (t, x), ⟨⟨?_, ?_⟩, Set.mem_univ _⟩, mk_deck f _ _⟩
  · change 0 ≤ t + ((-⌊t⌋ : ℤ) : ℝ)
    push_cast
    linarith [Int.floor_le t]
  · change t + ((-⌊t⌋ : ℤ) : ℝ) ≤ 1
    push_cast
    linarith [Int.lt_floor_add_one t]

/-- The mapping torus of a homeomorphism of a compact space is compact. -/
theorem compact_torus (f : X ≃ₜ X) : CompactSpace (MappingTorus.Torus f) := by
  refine ⟨?_⟩
  rw [← compact_fundamental_cylinder f]
  exact (isCompact_Icc.prod isCompact_univ).image (MappingTorus.mk_continuous f)

end
end MappingTorus

#print axioms MappingTorus.compact_torus
#print axioms MappingTorus.compact_fundamental_cylinder
