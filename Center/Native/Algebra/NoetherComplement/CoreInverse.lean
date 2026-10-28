/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.ProjectorExchangeCore

/-!
# The primitive inverse construction

The nilpotent `n = g₃ g₄ - 1` has the primitive range `ℤ ū`, complemented by its image `ℤ w̄`
under `g₄`, and the pair is recovered as `P = n g₄`, `F = g₄ (2 n g₄ - 1)`
(`native_primitive_inverse`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native Module
open scoped BigOperators

open _root_.Center.Native.ProjectorExchangeCore

private theorem apply_basis (f : Module.End ℤ U_V) (j : Fin 2) :
    f (basisV j) = ∑ i, LinearMap.toMatrix basisV basisV f i j • basisV i := by
  conv_lhs => rw [← Matrix.toLin_toMatrix basisV basisV f]
  rw [Matrix.toLin_self]

private theorem n_basis : n (basisV 0) = 0 ∧ n (basisV 1) = basisV 0 := by
  constructor <;>
  · rw [apply_basis, Fin.sum_univ_two, native_pair_matrices.2.2]
    simp

private theorem g4_basis : g4 (basisV 0) = basisV 1 := by
  rw [apply_basis, Fin.sum_univ_two, native_matrices.2.1]
  simp

private theorem range_n : LinearMap.range n = Submodule.span ℤ {basisV 0} := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have hz : z = basisV.repr z 0 • basisV 0 + basisV.repr z 1 • basisV 1 := by
      conv_lhs => rw [← basisV.sum_repr z]
      rw [Fin.sum_univ_two]
    rw [hz, map_add, map_smul, map_smul, n_basis.1, n_basis.2, smul_zero, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨basisV 1, n_basis.2⟩

/-- The range of the nilpotent, its complement and the recovery formulas. -/
theorem native_primitive_inverse :
    LinearMap.range n = Submodule.span ℤ {basisV 0} ∧
    NoZeroSMulDivisors ℤ (U_V ⧸ LinearMap.range n) ∧
    IsCompl (LinearMap.range n) ((LinearMap.range n).map g4) ∧
    P = n * g4 ∧ F = g4 * (2 * (n * g4) - 1) := by
  refine ⟨range_n, ?_, ?_, rfl, rfl⟩
  · have h := (_root_.ProjectorExchange.exchangeBasis_matrices nativePair rangeBasisV).2.2
    have hspan : Submodule.span ℤ {((rangeBasisV 0 : LinearMap.range nativePair.P) : U_V)} =
        Submodule.span ℤ {basisV 0} := by
      congr 2
      exact rangeBasisV_apply.1
    rw [range_n, ← hspan]
    exact h
  · rw [range_n, Submodule.map_span, Set.image_singleton, g4_basis]
    exact _root_.ProjectorExchange.isCompl_span_basis_fin_two basisV

end
end Center.Native.Algebra.NoetherComplement
