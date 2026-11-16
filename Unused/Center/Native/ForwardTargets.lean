/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.ForwardTargets
import Batteries.Tactic.OpenPrivate

/-!
# Unused lemmas of the forward-page target maps

The three definitional values of the coefficient classes (`nativeCoefficientClass_one`,
`_two`, `_three`) and a second proof that the volume relations vanish (`volumeRelations_eq_bot'`,
a duplicate of `Center.Native.ForwardLattice.volumeRelations_eq_bot`), private lemmas of
`Center.Native.ForwardTargets` that nothing uses, moved verbatim; the private helpers they read
are opened with `open private`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace Center.Native.ForwardPage

open Center.Native PeriodTorusHigherHomology SingularMayerVietoris

open private oneCoords twoCoords topValue from Center.Native.ForwardTargets

private theorem nativeCoefficientClass_one (z : TorusCohomology 1) :
    nativeCoefficientClass 1 z =
      (QuotientAddGroup.mk (oneCoords z) : (Fin 4 → ℤ) ⧸ ForwardLattice.oneCoinvariantRelations) :=
  rfl

private theorem nativeCoefficientClass_two (z : TorusCohomology 2) :
    nativeCoefficientClass 2 z =
      (QuotientAddGroup.mk (twoCoords z) : (Fin 6 → ℤ) ⧸ ForwardLattice.twoCoinvariantRelations) :=
  rfl

private theorem volumeRelations_eq_bot' : ForwardLattice.volumeRelations = ⊥ := by
  have h₁ : T₁.det = 1 := by decide
  have h₂ : T₂.det = 1 := by decide
  rw [ForwardLattice.volumeRelations, AddSubgroup.closure_eq_bot_iff]
  rintro z ⟨a, b, rfl⟩
  simp [h₁, h₂]

private theorem nativeCoefficientClass_three (z : TorusCohomology 4) :
    nativeCoefficientClass 3 z =
      (QuotientAddGroup.mk (topValue z) : ℤ ⧸ ForwardLattice.volumeRelations) :=
  rfl

#print axioms nativeCoefficientClass_one
#print axioms nativeCoefficientClass_two
#print axioms volumeRelations_eq_bot'
#print axioms nativeCoefficientClass_three

end Center.Native.ForwardPage

end
