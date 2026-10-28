/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.ProjectorExchangeCore
import Lib.RepresentationTheory.KernelObstruction
import Center.Native.Algebra.NoetherComplement.BaseData

/-!
# The full monodromy does not factor through `SL₂(ℤ)`

The killed word `a₁ a₂² a₁⁻¹ a₂⁻²` acts trivially on the core but by a nontrivial unipotent on the
full cohomology lattice (`full_killed_word_matrix`). Hence neither full representation factors
through the coordinate representation, not even up to conjugation (`full_nonfactorization`,
`full_functorial_obstruction`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native Module
open scoped BigOperators

open _root_.Center.Native.ProjectorExchangeCore

/-- The full monodromy of the killed word. -/
theorem full_killed_word_matrix :
    (cohomologyRep nativeKilledWord : M4) = !![1,0,6,-6;0,1,0,1;0,0,1,0;0,0,0,1] ∧
    cohomologyRep nativeKilledWord ≠ 1 ∧ homologyRep nativeKilledWord ≠ 1 := by
  have hT : (cohomologyRep nativeKilledWord : M4) = !![1,0,6,-6;0,1,0,1;0,0,1,0;0,0,0,1] := by
    simp only [nativeKilledWord, map_mul, map_inv, map_pow, cohomologyRep_a₁, cohomologyRep_a₂,
      Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    decide
  have hTne : cohomologyRep nativeKilledWord ≠ 1 := by
    intro h
    have := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 4) ℤ => (u : M4)) h
    simp only [hT, Units.val_one] at this
    revert this
    decide
  refine ⟨hT, hTne, fun h => hTne ?_⟩
  apply Units.ext
  have := homologyRep_transpose_mul_cohomologyRep nativeKilledWord
  rw [h, Units.val_one, Matrix.transpose_one, Matrix.one_mul] at this
  rw [this, Units.val_one]

/-- Neither full representation factors through the coordinate representation. -/
theorem full_nonfactorization :
    (¬ ∃ F : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 4) ℤ,
      cohomologyRep = F.comp nativeCoordinateRep) ∧
    (¬ ∃ F : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 4) ℤ,
      homologyRep = F.comp nativeCoordinateRep) :=
  ⟨MonoidHom.no_factor_of_kernel_witness nativeCoordinateRep cohomologyRep nativeKilledWord
      native_killed_word.2.2.1 full_killed_word_matrix.2.1,
    MonoidHom.no_factor_of_kernel_witness nativeCoordinateRep homologyRep nativeKilledWord
      native_killed_word.2.2.1 full_killed_word_matrix.2.2⟩

/-- The full cohomology representation does not factor through the coordinate representation up
to conjugation. -/
theorem full_functorial_obstruction
    (F : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 4) ℤ)
    (c : Matrix.GeneralLinearGroup (Fin 4) ℤ) :
    ¬ ∀ g : Γ, cohomologyRep g = c * F (nativeCoordinateRep g) * c⁻¹ :=
  MonoidHom.functorial_kernel_obstruction nativeCoordinateRep cohomologyRep nativeKilledWord
    native_killed_word.2.2.1 full_killed_word_matrix.2.1 F c

end
end Center.Native.Algebra.NoetherComplement
