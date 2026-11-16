/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.LinearAlgebra.SquareZero.Quotient

/-!
# Unused saturation predicate for integral submodules

The predicate `Saturated S`: every vector with a nonzero integral multiple in `S` lies in `S`.
It is `AddSubmonoid.NSMulSaturated S.toAddSubgroup.toAddSubmonoid`
(`AddSubgroup.saturated_iff_zsmul`), and nothing uses it.  Moved verbatim from
`Lib.LinearAlgebra.SquareZero.Quotient` (receipt `Lib/reports/algebra-K1/ALGEBRA-K1-STAGE6.md`,
"Amendment packet 2026-10-26").
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

/-- A subgroup is saturated if it contains every vector having a nonzero multiple in it. -/
def Saturated (S : Submodule ℤ K) : Prop :=
  ∀ (n : ℤ), n ≠ 0 → ∀ x : K, n • x ∈ S → x ∈ S

end MarkedLatticeExtension

end

#print axioms MarkedLatticeExtension.Saturated
