/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.ProjectorExchangeCore
import Center.Native.Algebra.NoetherComplement.CoreFlag
import Center.Native.Algebra.SquareZeroQuotient

/-!
# Values of the nilpotents

The full cohomology nilpotent sends `δ ↦ γ` and `w ↦ -u`; the core nilpotent has rank one while
`K` has rank three; `A₁ w̃` is not in the range of the full homology nilpotent; and, `K` having odd
rank, it carries no projector–exchange pair (`nilpotent_values`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native Module
open scoped BigOperators

open _root_.Center.Native.ProjectorExchangeCore

private theorem apply_basis' (f : Module.End ℤ U_V) (j : Fin 2) :
    f (basisV j) = ∑ i, LinearMap.toMatrix basisV basisV f i j • basisV i := by
  conv_lhs => rw [← Matrix.toLin_toMatrix basisV basisV f]
  rw [Matrix.toLin_self]

private theorem range_n' : LinearMap.range n = Submodule.span ℤ {basisV 0} := by
  have h0 : n (basisV 0) = 0 := by
    rw [apply_basis', Fin.sum_univ_two, native_pair_matrices.2.2]; simp
  have h1 : n (basisV 1) = basisV 0 := by
    rw [apply_basis', Fin.sum_univ_two, native_pair_matrices.2.2]; simp
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have hz : z = basisV.repr z 0 • basisV 0 + basisV.repr z 1 • basisV 1 := by
      conv_lhs => rw [← basisV.sum_repr z]
      rw [Fin.sum_univ_two]
    rw [hz, map_add, map_smul, map_smul, h0, h1, smul_zero, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨basisV 1, h1⟩

/-- The values of the nilpotents and the parity obstruction on `K`. -/
theorem nilpotent_values :
    N_V ![0,0,0,1] = vγ ∧ N_V ![0,0,1,0] = -![0,1,0,0] ∧
    Module.finrank ℤ (LinearMap.range n) = 1 ∧ Module.finrank ℤ K = 3 ∧
    (A₁.mulVec ew) ∉ LinearMap.range N_Lambda ∧
    ¬ Nonempty (_root_.ProjectorExchange.Pair (Module.End ℤ K)) := by
  have hK : Module.finrank ℤ K = 3 := by
    change Module.finrank ℤ (LinearMap.ker γ) = 3
    rw [Module.finrank_eq_card_basis kernelBasis, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, hK, ?_, ?_⟩
  · rw [N_V, Matrix.toLin'_apply]
    funext i; fin_cases i <;> simp [T₀, vγ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rw [N_V, Matrix.toLin'_apply]
    funext i; fin_cases i <;> simp [T₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · have hli : LinearIndependent ℤ (basisV ∘ ![0]) :=
      basisV.linearIndependent.comp _ (by decide)
    have hr : ({basisV 0} : Set U_V) = Set.range (basisV ∘ ![0]) := by
      ext z
      simp [eq_comm]
    rw [range_n', hr, finrank_span_eq_card hli, Fintype.card_fin]
  · rintro ⟨x, hx⟩
    have h := congrFun hx 1
    rw [N_Lambda, Matrix.toLin'_apply] at h
    simp [M₀, A₁, ew, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h
  · rintro ⟨s⟩
    have : Module.Free ℤ K := Module.Free.of_basis kernelBasis
    have heven := (_root_.ProjectorExchange.rank_obstruction s).1
    rw [hK] at heven
    exact absurd heven (by decide)

end
end Center.Native.Algebra.NoetherComplement
