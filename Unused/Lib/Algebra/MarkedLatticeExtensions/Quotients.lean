/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Algebra.MarkedLatticeExtensions.Quotients

/-!
# Unused defining equations of the lattice tori

The value of the circle lift on a real number (`circleLift_mk`) and the second component of the
inverse of the splitting homeomorphism `T_K × ℝ/ℤ ≃ T_L` (`torusProductHomeomorph_symm_snd`),
both by definition; nothing uses them.  Moved verbatim from
`Lib.Algebra.MarkedLatticeExtensions.Quotients` (receipt
`Lib/reports/algebra-K1/ALGEBRA-K1-STAGE6.md`).
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

theorem circleLift_mk (s : L) (r : ℝ) :
    circleLift s (r : AddCircle (1 : ℝ)) = torusMk (r • latticeInclusion s) := rfl

theorem torusProductHomeomorph_symm_snd [Module.Free ℤ K] [Module.Finite ℤ K]
    [Module.Free ℤ L] [Module.Finite ℤ L] (E : MarkedExtension G K L I) (s : L)
    (hs : E.rightHom s = 1) (x : LatticeTorus L) :
    ((torusProductHomeomorph E s hs).symm x).2 = torusCharacter E.rightHom x := rfl

end MarkedLatticeExtension

end

#print axioms MarkedLatticeExtension.circleLift_mk
#print axioms MarkedLatticeExtension.torusProductHomeomorph_symm_snd
