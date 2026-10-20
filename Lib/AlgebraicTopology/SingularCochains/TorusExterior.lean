/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing
import Lib.AlgebraicTopology.SingularCochains.CapProduct.CrossEvaluation

/-!
# The integral cohomology ring of the torus as an exterior algebra

The coordinate sub-tori `ι_J : Tʳ → Tⁿ` for increasing tuples `J`, their classes `z_J` forming a
basis of `H_r(Tⁿ)`, the character classes `α(v) = χ_v^* e`, their squares and anticommutation, the
algebra map `κ : Λ(ℤⁿ) → H*(Tⁿ)` from the universal property of the exterior algebra, the
integral Kronecker matrix `⟨a_I, z_J⟩ = δ_{IJ}`, and the resulting graded isomorphism
`Λ*(ℤⁿ) ≅ H*(Tⁿ; ℤ)` (Hatcher, Example 3.16), with its naturality in integer matrices and
determinantal periods.
-/

noncomputable section
universe u v w
open CategoryTheory AlgebraicTopology
open scoped BigOperators Matrix DirectSum TensorProduct
open Topology
open scoped ContinuousMap

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-! ## Coordinate sub-tori and the homology basis -/

/-- The increasing tuple of the coordinate sub-torus with Pascal index `i`: omitting the first
coordinate shifts a smaller tuple, using it prepends `0`. -/
def coordinateEmbedding : (n r : ℕ) → Fin (n.choose r) → (Fin r ↪o Fin n)
  | _, 0, _ => OrderEmbedding.ofIsEmpty
  | 0, _ + 1, i => Fin.elim0 i
  | n + 1, r + 1, i =>
    match PeriodTorusHigherHomology.binomialPascalIndexEquiv n r i with
    | Sum.inl j => (coordinateEmbedding n (r + 1) j).trans (Fin.succOrderEmb n)
    | Sum.inr j => OrderEmbedding.ofStrictMono
        (Fin.cons 0 (Fin.succ ∘ coordinateEmbedding n r j)) (by
          intro a b hab
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => exact absurd hab (lt_irrefl _)
            | succ b => simp [Fin.succ_pos]
          | succ a =>
            induction b using Fin.cases with
            | zero => exact absurd hab (Fin.succ_pos a).not_gt
            | succ b =>
              simp only [Fin.cons_succ, Function.comp_apply, Fin.succ_lt_succ_iff]
              exact (coordinateEmbedding n r j).strictMono (Fin.succ_lt_succ_iff.mp hab))

theorem coordinateEmbedding_omit (n r : ℕ) (j : Fin (n.choose (r + 1))) (a : Fin (r + 1)) :
    coordinateEmbedding (n + 1) (r + 1)
        ((PeriodTorusHigherHomology.binomialPascalIndexEquiv n r).symm (Sum.inl j)) a =
      (coordinateEmbedding n (r + 1) j a).succ := by
  rw [coordinateEmbedding, Equiv.apply_symm_apply]
  rfl

theorem coordinateEmbedding_take_zero (n r : ℕ) (j : Fin (n.choose r)) :
    coordinateEmbedding (n + 1) (r + 1)
        ((PeriodTorusHigherHomology.binomialPascalIndexEquiv n r).symm (Sum.inr j)) 0 = 0 := by
  rw [coordinateEmbedding, Equiv.apply_symm_apply]
  rfl

theorem coordinateEmbedding_take_succ (n r : ℕ) (j : Fin (n.choose r)) (a : Fin r) :
    coordinateEmbedding (n + 1) (r + 1)
        ((PeriodTorusHigherHomology.binomialPascalIndexEquiv n r).symm (Sum.inr j)) a.succ =
      (coordinateEmbedding n r j a).succ := by
  rw [coordinateEmbedding, Equiv.apply_symm_apply]
  rfl

/-- The coordinate tuples of the Pascal indices are pairwise distinct. -/
theorem coordinateEmbedding_injective : ∀ (n r : ℕ), Function.Injective (coordinateEmbedding n r)
  | _, 0 => fun i i' _ => Fin.ext (by
    have h1 := i.isLt
    have h2 := i'.isLt
    simp only [Nat.choose_zero_right] at h1 h2
    omega)
  | 0, _ + 1 => fun i => Fin.elim0 i
  | n + 1, r + 1 => by
    intro i i' h
    obtain ⟨s, rfl⟩ := (PeriodTorusHigherHomology.binomialPascalIndexEquiv n r).symm.surjective i
    obtain ⟨s', rfl⟩ := (PeriodTorusHigherHomology.binomialPascalIndexEquiv n r).symm.surjective i'
    congr 1
    rcases s with j | j <;> rcases s' with j' | j'
    · congr 1
      apply coordinateEmbedding_injective n (r + 1)
      ext a
      have := congrArg (fun J : Fin (r + 1) ↪o Fin (n + 1) => J a) h
      simp only [coordinateEmbedding_omit, Fin.succ_inj] at this
      rw [this]
    · have := congrArg (fun J : Fin (r + 1) ↪o Fin (n + 1) => J 0) h
      simp only [coordinateEmbedding_omit, coordinateEmbedding_take_zero] at this
      exact absurd this (Fin.succ_ne_zero _)
    · have := congrArg (fun J : Fin (r + 1) ↪o Fin (n + 1) => J 0) h
      simp only [coordinateEmbedding_omit, coordinateEmbedding_take_zero] at this
      exact absurd this.symm (Fin.succ_ne_zero _)
    · congr 1
      apply coordinateEmbedding_injective n r
      ext a
      have := congrArg (fun J : Fin (r + 1) ↪o Fin (n + 1) => J a.succ) h
      simp only [coordinateEmbedding_take_succ, Fin.succ_inj] at this
      rw [this]

/-- The Pascal enumeration of the increasing `r`-tuples in `Fin n`. -/
def coordinateIndexEquiv (n r : ℕ) : Fin (n.choose r) ≃ (Fin r ↪o Fin n) :=
  Equiv.ofBijective (coordinateEmbedding n r)
    ((coordinateEmbedding_injective n r).bijective_of_nat_card_le (by
      rw [Nat.card_congr Set.powersetCard.ofFinEmbEquiv, Set.powersetCard.card, Nat.card_eq_fintype_card,
        Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]))

/-- The matrix of a Pascal coordinate sub-torus is the `0/1` matrix of its tuple. -/
theorem coordinateTorusMatrix_eq : ∀ (n r : ℕ) (i : Fin (n.choose r)),
    PeriodTorusHigherHomology.coordinateTorusMatrix n r i =
      fun j a => if j = coordinateEmbedding n r i a then 1 else 0
  | 0, 0, _ => by ext j; exact Fin.elim0 j
  | n + 1, 0, _ => by ext j a; exact Fin.elim0 a
  | 0, _ + 1, i => Fin.elim0 i
  | n + 1, r + 1, i => by
    obtain ⟨s, rfl⟩ := (PeriodTorusHigherHomology.binomialPascalIndexEquiv n r).symm.surjective i
    rcases s with j | j
    · rw [PeriodTorusHigherHomology.coordinateTorusMatrix_omit, coordinateTorusMatrix_eq n (r + 1) j]
      ext k a
      simp only [coordinateEmbedding_omit]
      induction k using Fin.cases with
      | zero => simp [PeriodTorusHigherHomology.omitHeadMatrix, (Fin.succ_ne_zero _).symm]
      | succ k => simp [PeriodTorusHigherHomology.omitHeadMatrix, Fin.succ_inj]
    · rw [PeriodTorusHigherHomology.coordinateTorusMatrix_take, coordinateTorusMatrix_eq n r j]
      ext k a
      induction k using Fin.cases with
      | zero =>
        induction a using Fin.cases with
        | zero => simp [PeriodTorusHigherHomology.takeHeadMatrix, coordinateEmbedding_take_zero]
        | succ a =>
          simp [PeriodTorusHigherHomology.takeHeadMatrix, coordinateEmbedding_take_succ,
            (Fin.succ_ne_zero _).symm]
      | succ k =>
        induction a using Fin.cases with
        | zero =>
          simp [PeriodTorusHigherHomology.takeHeadMatrix, coordinateEmbedding_take_zero,
            Fin.succ_ne_zero]
        | succ a =>
          simp [PeriodTorusHigherHomology.takeHeadMatrix, coordinateEmbedding_take_succ, Fin.succ_inj]

/-- The coordinate sub-torus `ι_J : Tʳ → Tⁿ`, inserting coordinates in the positions `J`. -/
def coordinateSubtorus {n r : ℕ} (J : Fin r ↪o Fin n) : torus r ⟶ torus n :=
  torusMap (fun j a => if j = J a then 1 else 0)

/-- The coordinate sub-torus class `z_J = (ι_J)_* u_r`. -/
def coordinateClass {n r : ℕ} (J : Fin r ↪o Fin n) : Hom (torus n) r :=
  pushforward (coordinateSubtorus J) r (PeriodTorusHigherHomology.productTorusTopClass r)

theorem coordinateIndexEquiv_map (n r : ℕ) (i : Fin (n.choose r)) :
    TopCat.ofHom (PeriodTorusHigherHomology.coordinateTorusMap n r i) =
      coordinateSubtorus (coordinateIndexEquiv n r i) := by
  rw [PeriodTorusHigherHomology.coordinateTorusMap_eq_torusMatrixMap, coordinateTorusMatrix_eq]
  rfl

/-- The basis of `H_r(Tⁿ)` by the coordinate sub-torus classes. -/
def coordinateHomologyBasis (n r : ℕ) :
    Module.Basis (Fin r ↪o Fin n) ℤ (Hom (torus n) r) :=
  (PeriodTorusHigherHomology.coordinateTorusBasis n r).reindex (coordinateIndexEquiv n r)

theorem coordinateHomologyBasis_apply (n r : ℕ) (J : Fin r ↪o Fin n) :
    coordinateHomologyBasis n r J = coordinateClass J := by
  obtain ⟨i, rfl⟩ := (coordinateIndexEquiv n r).surjective J
  rw [coordinateClass, ← coordinateIndexEquiv_map]
  erw [Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    PeriodTorusHigherHomology.coordinateTorusBasis_apply]
  rfl

end SingularIntegralCohomology

end
