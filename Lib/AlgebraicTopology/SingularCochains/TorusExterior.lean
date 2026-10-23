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

/-! ## The character marking in degree one -/

/-- The row matrix of an integer vector. -/
def rowMatrix {n : ℕ} (v : Fin n → ℤ) : Matrix (Fin 1) (Fin n) ℤ := fun _ j => v j

/-- The character `χ_v` is the matrix map of its row followed by `T¹ ≅ S¹`. -/
theorem character_eq_comp {n : ℕ} (v : Fin n → ℤ) :
    character v = torusMap (rowMatrix v) ≫ TopCat.ofHom ⟨circleTorusOne, circleTorusOne.continuous⟩ :=
  rfl

/-- The coordinate first homology `w ↦ [ℓ_w]` of the torus. -/
def torusH1 (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] Hom (torus n) 1 :=
  PeriodTorusHigherHomology.coordinateH1 n

/-- The positive loop class of the circle. -/
def circleLoop : Hom circle 1 :=
  SingularChains.loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop

theorem torusH1_surjective (n : ℕ) : Function.Surjective (torusH1 n) :=
  PeriodTorusHigherHomology.coordinateH1_surjective n

theorem pushforward_torusMap_torusH1 {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (w : Fin n → ℤ) :
    pushforward (torusMap L) 1 (torusH1 n w) = torusH1 m (L *ᵥ w) :=
  PeriodTorusHigherHomology.coordinateH1_matrix_natural L w

theorem pushforward_circleTorusOne :
    pushforward (TopCat.ofHom ⟨circleTorusOne, circleTorusOne.continuous⟩) 1
      (torusH1 1 (fun _ => 1)) = circleLoop :=
  circleTorusOne_positiveLoop

/-- Pushforward is functorial. -/
theorem pushforward_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (r : ℕ) :
    pushforward (f ≫ g) r = (pushforward g r).comp (pushforward f r) :=
  SingularHomology.singularHomologyMap_comp f.hom g.hom r

/-- Pushforward along the character on the coordinate first homology. -/
theorem pushforward_character_torusH1 {n : ℕ} (v w : Fin n → ℤ) :
    pushforward (character v) 1 (torusH1 n w) = (∑ j, v j * w j) • circleLoop := by
  have hrow : rowMatrix v *ᵥ w = (∑ j, v j * w j) • (fun _ : Fin 1 => (1 : ℤ)) := by
    funext i
    simp [rowMatrix, Matrix.mulVec, dotProduct]
  rw [character_eq_comp, pushforward_comp, LinearMap.comp_apply, pushforward_torusMap_torusH1, hrow,
    map_zsmul, map_zsmul, pushforward_circleTorusOne]

/-- The period of `χ_v^* e` on the coordinate loop class of `w` is `Σⱼ vⱼ wⱼ`. -/
theorem characterPullback_period (n : ℕ) (v w : Fin n → ℤ) :
    evaluation (torus n) 1 (pullback (character v) 1 circleGenerator) (torusH1 n w) =
      ∑ j, v j * w j := by
  rw [evaluation_natural, pushforward_character_torusH1, map_zsmul]
  have h1 : evaluation circle 1 circleGenerator circleLoop = 1 := circleGenerator_period
  rw [h1, smul_eq_mul, mul_one]

/-- Degree-one classes of the torus are determined by their periods on coordinate loops. -/
theorem torusCoh_one_ext {n : ℕ} {a b : Coh (torus n) 1}
    (h : ∀ w, evaluation (torus n) 1 a (torusH1 n w) = evaluation (torus n) 1 b (torusH1 n w)) :
    a = b := by
  apply (torusEvaluationEquiv n 1).injective
  rw [torusEvaluationEquiv_apply, torusEvaluationEquiv_apply]
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := torusH1_surjective n z
  exact h w

/-- The character marking `α_n(v) = χ_v^* e`, linear in `v` (P033). -/
def characterClass (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] Coh (torus n) 1 where
  toFun v := pullback (character v) 1 circleGenerator
  map_add' v v' := torusCoh_one_ext fun w => by
    rw [map_add, LinearMap.add_apply, characterPullback_period, characterPullback_period,
      characterPullback_period, ← Finset.sum_add_distrib]
    simp [add_mul]
  map_smul' k v := torusCoh_one_ext fun w => by
    rw [RingHom.id_apply, map_smul, LinearMap.smul_apply, characterPullback_period,
      characterPullback_period, smul_eq_mul, Finset.mul_sum]
    simp [mul_assoc]

theorem characterClass_apply (n : ℕ) (v : Fin n → ℤ) :
    characterClass n v = pullback (character v) 1 circleGenerator := rfl

theorem characterClass_torusH1 (n : ℕ) (v w : Fin n → ℤ) :
    evaluation (torus n) 1 (characterClass n v) (torusH1 n w) = ∑ j, v j * w j :=
  characterPullback_period n v w

theorem characterClass_period (n : ℕ) (v w : Fin n → ℤ) :
    evaluation (torus n) 1 (characterClass n v) (PeriodTorusHigherHomology.coordinateH1 n w) =
      ∑ j, v j * w j :=
  characterPullback_period n v w

theorem characterClass_bijective (n : ℕ) : Function.Bijective (characterClass n) := by
  constructor
  · intro v v' h
    funext j
    have := congrArg (fun a => evaluation (torus n) 1 a (torusH1 n (Pi.single j 1))) h
    simp only [characterClass_torusH1] at this
    simpa [Pi.single_apply] using this
  · intro a
    refine ⟨fun j => evaluation (torus n) 1 a (torusH1 n (Pi.single j 1)), ?_⟩
    apply torusCoh_one_ext
    intro w
    rw [characterClass_torusH1]
    conv_rhs => rw [pi_eq_sum_univ w, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, map_zsmul, smul_eq_mul, mul_comm]
    congr 2
    congr 1
    funext i
    simp [Pi.single_apply, eq_comm]

/-- The character marking is an isomorphism `ℤⁿ ≅ H¹(Tⁿ)`. -/
def characterClassEquiv (n : ℕ) : (Fin n → ℤ) ≃ₗ[ℤ] Coh (torus n) 1 :=
  LinearEquiv.ofBijective (characterClass n) (characterClass_bijective n)

theorem characterClassEquiv_apply (n : ℕ) (v : Fin n → ℤ) :
    characterClassEquiv n v = characterClass n v := rfl

/-- Degree-one naturality: `f_L^* α_m(v) = α_n(Lᵀ v)`. -/
theorem characterClass_natural {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (v : Fin m → ℤ) :
    pullback (torusMap L) 1 (characterClass m v) = characterClass n (L.transpose *ᵥ v) := by
  apply torusCoh_one_ext
  intro w
  rw [evaluation_natural, pushforward_torusMap_torusH1, characterClass_torusH1,
    characterClass_torusH1, Matrix.mulVec_transpose]
  exact Matrix.dotProduct_mulVec v L w

/-! ## Squares and anticommutation of characters -/

/-- `α(v) ∪ α(v) = χ_v^*(e ∪ e) = 0` (P034). -/
theorem characterClass_sq (n : ℕ) (v : Fin n → ℤ) :
    cup (torus n) 1 1 (characterClass n v) (characterClass n v) = 0 := by
  rw [characterClass_apply, ← pullback_cup, circleGenerator_sq, map_zero]

/-- Degree-one character classes anticommute, by polarizing the squares. -/
theorem characterClass_anticomm (n : ℕ) (v w : Fin n → ℤ) :
    cup (torus n) 1 1 (characterClass n v) (characterClass n w) =
      -cup (torus n) 1 1 (characterClass n w) (characterClass n v) := by
  have h := characterClass_sq n (v + w)
  simp only [map_add, LinearMap.add_apply, characterClass_sq, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

theorem characterClass_total_sq (n : ℕ) (v : Fin n → ℤ) :
    (DirectSum.lof ℤ ℕ (fun r => Coh (torus n) r) 1 (characterClass n v)) *
      (DirectSum.lof ℤ ℕ (fun r => Coh (torus n) r) 1 (characterClass n v)) = 0 := by
  change DirectSum.of (fun r => Coh (torus n) r) 1 (characterClass n v) *
    DirectSum.of (fun r => Coh (torus n) r) 1 (characterClass n v) = 0
  rw [DirectSum.of_mul_of]
  change DirectSum.of (fun r => Coh (torus n) r) (1 + 1)
    (cup (torus n) 1 1 (characterClass n v) (characterClass n v)) = 0
  rw [characterClass_sq, map_zero]

/-! ## The exterior algebra of `ℤⁿ` and its coordinate basis -/

/-- The basis `e_I` of `Λʳ(ℤⁿ)` indexed by increasing tuples. -/
def exteriorBasis (n r : ℕ) : Module.Basis (Fin r ↪o Fin n) ℤ (⋀[ℤ]^r (Fin n → ℤ)) :=
  ((Pi.basisFun ℤ (Fin n)).exteriorPower r).reindex Set.powersetCard.ofFinEmbEquiv.symm

theorem exteriorBasis_apply (n r : ℕ) (I : Fin r ↪o Fin n) :
    exteriorBasis n r I = exteriorPower.ιMulti ℤ r (fun j => Pi.single (I j) 1) := by
  rw [exteriorBasis, Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
  congr 1
  funext j
  simp [Pi.basisFun_apply]

/-! ## The universal graded marking map -/

/-- An ordered product of degree-one classes is homogeneous of degree equal to its length. -/
theorem list_prod_of_one_homogeneous (X : TopCat.{0}) :
    ∀ (r : ℕ) (a : Fin r → Coh X 1), ∃ y : Coh X r,
      (List.ofFn fun j => DirectSum.of (fun k => Coh X k) 1 (a j)).prod =
        DirectSum.of (fun k => Coh X k) r y
  | 0, _ => ⟨unitClass X, by rw [List.ofFn_zero, List.prod_nil]; rfl⟩
  | r + 1, a => by
    obtain ⟨y, hy⟩ := list_prod_of_one_homogeneous X r (fun j => a j.succ)
    refine ⟨Nat.add_comm 1 r ▸ cup X 1 r (a 0) y, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, hy, DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (Nat.add_comm 1 r)
      (cast_coh_heq X (Nat.add_comm 1 r) _).symm)

/-- The algebra map `κ : Λ(ℤⁿ) → H*(Tⁿ)` extending the character marking (P036). -/
def markingHom (n : ℕ) : ExteriorAlgebra ℤ (Fin n → ℤ) →ₐ[ℤ] Total (torus n) :=
  ExteriorAlgebra.lift ℤ ⟨(DirectSum.lof ℤ ℕ (fun r => Coh (torus n) r) 1).comp (characterClass n),
    characterClass_total_sq n⟩

theorem markingHom_generator (n : ℕ) (v : Fin n → ℤ) :
    markingHom n (ExteriorAlgebra.ι ℤ v) = DirectSum.of (fun r => Coh (torus n) r) 1 (characterClass n v) :=
  ExteriorAlgebra.lift_ι_apply ℤ _ (characterClass_total_sq n) v

/-- `κ` on a wedge of vectors is the ordered product of their character classes. -/
theorem markingHom_ιMulti (n r : ℕ) (v : Fin r → (Fin n → ℤ)) :
    markingHom n (ExteriorAlgebra.ιMulti ℤ r v) =
      (List.ofFn (fun j => DirectSum.of (fun k => Coh (torus n) k) 1 (characterClass n (v j)))).prod := by
  rw [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  exact congrArg _ (congrArg _ (funext fun j => markingHom_generator n (v j)))

/-- The degree-`r` restriction `κ_r : Λʳ(ℤⁿ) → Hʳ(Tⁿ)`. -/
def gradedMarkingHom (n r : ℕ) : (⋀[ℤ]^r (Fin n → ℤ)) →ₗ[ℤ] Coh (torus n) r :=
  (DirectSum.component ℤ ℕ (fun k => Coh (torus n) k) r).comp
    ((markingHom n).toLinearMap.comp (⋀[ℤ]^r (Fin n → ℤ)).subtype)

theorem gradedMarkingHom_coherence (n r : ℕ) (x : ⋀[ℤ]^r (Fin n → ℤ)) :
    DirectSum.of (fun k => Coh (torus n) k) r (gradedMarkingHom n r x) = markingHom n x.val := by
  have key : (DirectSum.lof ℤ ℕ (fun k => Coh (torus n) k) r).comp (gradedMarkingHom n r) =
      (markingHom n).toLinearMap.comp (⋀[ℤ]^r (Fin n → ℤ)).subtype := by
    apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun v => ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      exteriorPower.ιMulti_apply_coe, AlgHom.toLinearMap_apply]
    obtain ⟨y, hy⟩ := list_prod_of_one_homogeneous (torus n) r (fun j => characterClass n (v j))
    rw [gradedMarkingHom, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      exteriorPower.ιMulti_apply_coe, AlgHom.toLinearMap_apply, markingHom_ιMulti, hy,
      ← DirectSum.lof_eq_of ℤ, DirectSum.component.lof_self]
  exact LinearMap.congr_fun key x

/-- The ordered cup product `α(v₁) ∪ ⋯ ∪ α(vᵣ)`. -/
def orderedCup (n r : ℕ) (v : Fin r → (Fin n → ℤ)) : Coh (torus n) r :=
  gradedMarkingHom n r (exteriorPower.ιMulti ℤ r v)

theorem orderedCup_total (n r : ℕ) (v : Fin r → (Fin n → ℤ)) :
    DirectSum.of (fun k => Coh (torus n) k) r (orderedCup n r v) =
      (List.ofFn (fun j => DirectSum.of (fun k => Coh (torus n) k) 1 (characterClass n (v j)))).prod := by
  rw [orderedCup, gradedMarkingHom_coherence, exteriorPower.ιMulti_apply_coe, markingHom_ιMulti]

theorem orderedCup_gradedMarkingHom (n r : ℕ) (v : Fin r → (Fin n → ℤ)) :
    orderedCup n r v = gradedMarkingHom n r (exteriorPower.ιMulti ℤ r v) := rfl

/-! ## The top cup period -/

/-- A class transported along an equality of degrees has the same total image. -/
theorem of_cast_coh (X : TopCat.{0}) {m m' : ℕ} (h : m = m') (x : Coh X m) :
    DirectSum.of (fun k => Coh X k) m' (h ▸ x) = DirectSum.of (fun k => Coh X k) m x := by
  subst h; rfl

/-- The splitting `S × Tʳ ≅ Tʳ⁺¹` with the new circle in coordinate `0`. -/
def torusSplit (r : ℕ) : TopCat.of (circle × torus r) ⟶ torus (r + 1) :=
  TopCat.ofHom ((PeriodTorusHigherHomology.productTorusSuccHomeomorph r).symm :
    C(AddCircle (1 : ℝ) × PeriodTorusHigherHomology.ProductTorus r,
      PeriodTorusHigherHomology.ProductTorus (r + 1)))

theorem torusSplit_character_zero (r : ℕ) :
    torusSplit r ≫ character (Pi.single (0 : Fin (r+1)) (1 : ℤ)) = TopCat.ofHom ContinuousMap.fst := by
  ext x
  change ∑ j, (Pi.single (0 : Fin (r+1)) (1 : ℤ) : Fin (r+1) → ℤ) j •
    (Fin.cons x.1 x.2 : Fin (r+1) → AddCircle (1 : ℝ)) j = x.1
  rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul, Fin.cons_zero]

theorem torusSplit_character_succ (r : ℕ) (j : Fin r) :
    torusSplit r ≫ character (Pi.single j.succ (1 : ℤ)) =
      TopCat.ofHom ContinuousMap.snd ≫ character (Pi.single j (1 : ℤ)) := by
  ext x
  change ∑ k, (Pi.single j.succ (1 : ℤ) : Fin (r+1) → ℤ) k •
    (Fin.cons x.1 x.2 : Fin (r+1) → AddCircle (1 : ℝ)) k =
      ∑ k, (Pi.single j (1 : ℤ) : Fin r → ℤ) k • x.2 k
  rw [Fin.sum_univ_succ]
  simp [Pi.single_apply, Fin.succ_ne_zero]

/-- The top class pulls back along the splitting to the cross product form
`ω_{r+1} ↦ pr_S^* e ∪ pr_T^* ω_r`. -/
theorem pullback_torusSplit_topCup (r : ℕ) :
    pullback (torusSplit r) (r+1) (orderedCup (r+1) (r+1) (fun j => Pi.single j 1)) =
      Nat.add_comm 1 r ▸ cup (TopCat.of (circle × torus r)) 1 r
        (pullback (TopCat.ofHom ContinuousMap.fst) 1 circleGenerator)
        (pullback (TopCat.ofHom ContinuousMap.snd) r (orderedCup r r (fun j => Pi.single j 1))) := by
  apply DirectSum.of_injective (β := fun k => Coh (TopCat.of (circle × torus r)) k) (r+1)
  rw [of_cast_coh, ← totalPullback_of, orderedCup_total, map_list_prod, List.map_ofFn,
    List.ofFn_succ, List.prod_cons]
  change _ = DirectSum.of _ (1 + r) (GradedMonoid.GMul.mul _ _)
  rw [← DirectSum.of_mul_of, ← totalPullback_of (TopCat.ofHom ContinuousMap.snd), orderedCup_total,
    map_list_prod, List.map_ofFn]
  congr 1
  · change totalPullback (torusSplit r) (DirectSum.of _ 1 (characterClass (r+1) (Pi.single 0 1))) = _
    rw [totalPullback_of, characterClass_apply, ← LinearMap.comp_apply, ← pullback_comp,
      torusSplit_character_zero]
  · refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    change totalPullback (torusSplit r) (DirectSum.of _ 1 (characterClass (r+1) (Pi.single j.succ 1))) =
      totalPullback (TopCat.ofHom ContinuousMap.snd) (DirectSum.of _ 1 (characterClass r (Pi.single j 1)))
    rw [totalPullback_of, totalPullback_of, characterClass_apply, characterClass_apply,
      ← LinearMap.comp_apply, ← pullback_comp, ← LinearMap.comp_apply, ← pullback_comp,
      torusSplit_character_succ]

theorem topCup_period (r : ℕ) :
    evaluation (torus r) r (orderedCup r r (fun j => Pi.single j 1))
      (PeriodTorusHigherHomology.productTorusTopClass r) = 1 := by
  induction r with
  | zero =>
    rw [PeriodTorusHigherHomology.productTorusTopClass_zero]
    have h : orderedCup 0 0 (fun j => Pi.single j 1) = unitClass (torus 0) := by
      apply DirectSum.of_injective (β := fun k => Coh (torus 0) k) 0
      rw [orderedCup_total, List.ofFn_zero, List.prod_nil]
      rfl
    rw [h]
    exact unitClass_period (torus 0) 0
  | succ r ih =>
    rw [PeriodTorusHigherHomology.productTorusTopClass_succ_cross]
    change evaluation (torus (r+1)) (r+1) _ (pushforward (torusSplit r) (r+1)
      (SingularHomology.crossProductHomology circle (torus r) r circleLoop
        (PeriodTorusHigherHomology.productTorusTopClass r))) = 1
    refine (evaluation_natural (torusSplit r) (r+1) _ _).symm.trans ?_
    rw [pullback_torusSplit_topCup]
    refine (cup_cross_evaluation circle (torus r) r circleGenerator _ circleLoop _).trans ?_
    rw [ih, mul_one]
    exact circleGenerator_period

/-! ## The integral Kronecker matrix -/

/-- Ordered cup products are natural under matrix maps: `f_L^*(α(v₁) ∪ ⋯) = α(Lᵀv₁) ∪ ⋯`. -/
theorem orderedCup_natural {m n r : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (v : Fin r → (Fin m → ℤ)) :
    pullback (torusMap L) r (orderedCup m r v) = orderedCup n r (fun j => L.transpose *ᵥ v j) := by
  apply DirectSum.of_injective (β := fun k => Coh (torus n) k) r
  rw [← totalPullback_of, orderedCup_total, orderedCup_total, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  change totalPullback (torusMap L) (DirectSum.of _ 1 (characterClass m (v j))) = _
  rw [totalPullback_of, characterClass_natural]

/-- An ordered cup product with a zero factor vanishes. -/
theorem orderedCup_eq_zero_of_zero {n r : ℕ} (v : Fin r → (Fin n → ℤ)) (j : Fin r) (hj : v j = 0) :
    orderedCup n r v = 0 := by
  rw [orderedCup, AlternatingMap.map_coord_zero _ j hj, map_zero]

/-- Two increasing tuples of the same length whose images are nested are equal. -/
theorem orderEmbedding_eq_of_range_subset {n r : ℕ} {I J : Fin r ↪o Fin n}
    (h : ∀ j, I j ∈ Set.range J) : I = J := by
  rw [← OrderEmbedding.range_inj]
  have hsub : Finset.univ.map I.toEmbedding ⊆ Finset.univ.map J.toEmbedding := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨k, hk⟩ := h j
    exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, hk⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by simp)
  ext x
  have := congrArg (fun s : Finset (Fin n) => x ∈ s) heq
  simpa using this

/-- The `0/1` matrix of an increasing tuple. -/
def coordMatrix {n r : ℕ} (J : Fin r ↪o Fin n) : Matrix (Fin n) (Fin r) ℤ :=
  fun j a => if j = J a then 1 else 0

theorem coordinateSubtorus_eq {n r : ℕ} (J : Fin r ↪o Fin n) :
    coordinateSubtorus J = torusMap (coordMatrix J) := rfl

theorem orderedCup_coordinate_period (n r : ℕ) (I J : Fin r ↪o Fin n) :
    evaluation (torus n) r (orderedCup n r (fun j => Pi.single (I j) 1))
      (coordinateClass J) = if I = J then 1 else 0 := by
  rw [coordinateClass]
  refine (evaluation_natural _ _ _ _).symm.trans ?_
  rw [coordinateSubtorus_eq, orderedCup_natural]
  split_ifs with hIJ
  · subst hIJ
    have hv : (fun j => (coordMatrix I).transpose *ᵥ (Pi.single (I j) 1 : Fin n → ℤ)) =
        fun j => Pi.single j 1 := by
      funext j a
      simp [coordMatrix, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply,
        I.injective.eq_iff, eq_comm]
    rw [hv]
    exact topCup_period r
  · obtain ⟨j, hj⟩ : ∃ j, I j ∉ Set.range J := by
      by_contra hcon
      push_neg at hcon
      exact hIJ (orderEmbedding_eq_of_range_subset hcon)
    rw [orderedCup_eq_zero_of_zero _ j, map_zero]
    · rfl
    funext a
    simp only [coordMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = I j
    · subst hi
      rw [if_neg (fun h => hj ⟨a, h.symm⟩), zero_mul]
    · rw [Pi.single_eq_of_ne hi, mul_zero]

/-! ## The coherent exterior isomorphisms -/

instance finite_orderEmbedding (n r : ℕ) : Finite (Fin r ↪o Fin n) :=
  Finite.of_injective _ DFunLike.coe_injective

open Classical in
/-- The basis `a_I` of `Hʳ(Tⁿ)`: the evaluation-dual of the coordinate sub-torus basis (P039). -/
def coordinateCohomologyBasis (n r : ℕ) : Module.Basis (Fin r ↪o Fin n) ℤ (Coh (torus n) r) :=
  (coordinateHomologyBasis n r).dualBasis.map (torusEvaluationEquiv n r).symm

theorem coordinateCohomologyBasis_apply (n r : ℕ) (I : Fin r ↪o Fin n) :
    coordinateCohomologyBasis n r I = orderedCup n r (fun j => Pi.single (I j) 1) := by
  classical
  rw [coordinateCohomologyBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq,
    torusEvaluationEquiv_apply]
  refine (coordinateHomologyBasis n r).ext fun J => ?_
  rw [Module.Basis.dualBasis_apply_self, coordinateHomologyBasis_apply,
    orderedCup_coordinate_period]
  by_cases h : I = J
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem gradedMarkingHom_basis (n r : ℕ) (I : Fin r ↪o Fin n) :
    gradedMarkingHom n r (exteriorBasis n r I) = coordinateCohomologyBasis n r I := by
  rw [exteriorBasis_apply, coordinateCohomologyBasis_apply, orderedCup_gradedMarkingHom]

theorem gradedMarkingHom_bijective (n r : ℕ) : Function.Bijective (gradedMarkingHom n r) := by
  have h : gradedMarkingHom n r =
      ((exteriorBasis n r).equiv (coordinateCohomologyBasis n r) (Equiv.refl _)).toLinearMap :=
    (exteriorBasis n r).ext fun I => by
      rw [gradedMarkingHom_basis, LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply]
  rw [h]
  exact LinearEquiv.bijective _

def gradedMarking (n r : ℕ) : (⋀[ℤ]^r (Fin n → ℤ)) ≃ₗ[ℤ] Coh (torus n) r :=
  LinearEquiv.ofBijective (gradedMarkingHom n r) (gradedMarkingHom_bijective n r)

theorem gradedMarking_toLinearMap (n r : ℕ) :
    (gradedMarking n r).toLinearMap = gradedMarkingHom n r := rfl

/-- `κ` is the direct sum of its graded pieces through the exterior grading. -/
theorem markingHom_eq_sum (n : ℕ) (x : ExteriorAlgebra ℤ (Fin n → ℤ)) :
    markingHom n x = DirectSum.lmap (fun r => gradedMarkingHom n r)
      (DirectSum.decompose (fun r : ℕ => ⋀[ℤ]^r (Fin n → ℤ)) x) := by
  induction x using DirectSum.Decomposition.inductionOn (fun r : ℕ => ⋀[ℤ]^r (Fin n → ℤ)) with
  | zero => rw [map_zero, DirectSum.decompose_zero, map_zero]
  | homogeneous y =>
    rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of ℤ, DirectSum.lmap_lof,
      DirectSum.lof_eq_of, gradedMarkingHom_coherence]
  | add x y hx hy => rw [map_add, DirectSum.decompose_add, map_add, hx, hy]

theorem markingHom_bijective (n : ℕ) : Function.Bijective (markingHom n) := by
  have h : ⇑(markingHom n) = ⇑((DirectSum.decomposeLinearEquiv
      (fun r : ℕ => ⋀[ℤ]^r (Fin n → ℤ))).trans
      (DFinsupp.mapRange.linearEquiv (fun r => gradedMarking n r))) := by
    funext x
    rw [markingHom_eq_sum]
    rfl
  rw [h]
  exact LinearEquiv.bijective _

def marking (n : ℕ) : ExteriorAlgebra ℤ (Fin n → ℤ) ≃ₐ[ℤ] Total (torus n) :=
  AlgEquiv.ofBijective (markingHom n) (markingHom_bijective n)

theorem marking_toAlgHom (n : ℕ) : (marking n).toAlgHom = markingHom n := rfl

theorem marking_generator (n : ℕ) (v : Fin n → ℤ) :
    marking n (ExteriorAlgebra.ι ℤ v) =
      DirectSum.of (fun r => Coh (torus n) r) 1 (pullback (character v) 1 circleGenerator) :=
  markingHom_generator n v

theorem gradedMarking_product (n r : ℕ) (v : Fin r → (Fin n → ℤ)) :
    DirectSum.of (fun k => Coh (torus n) k) r (gradedMarking n r (exteriorPower.ιMulti ℤ r v)) =
      marking n ((List.ofFn (fun j => ExteriorAlgebra.ι ℤ (v j))).prod) :=
  gradedMarkingHom_coherence n r (exteriorPower.ιMulti ℤ r v)

theorem torusCoh_free (n r : ℕ) : Module.Free ℤ (Coh (torus n) r) :=
  Module.Free.of_basis (coordinateCohomologyBasis n r)

theorem torusCoh_finite (n r : ℕ) : Module.Finite ℤ (Coh (torus n) r) :=
  Module.Finite.of_basis (coordinateCohomologyBasis n r)

theorem torusCoh_finrank (n r : ℕ) : Module.finrank ℤ (Coh (torus n) r) = n.choose r := by
  rw [Module.finrank_eq_nat_card_basis (coordinateCohomologyBasis n r),
    Nat.card_congr Set.powersetCard.ofFinEmbEquiv, Set.powersetCard.card, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem torusCoh_subsingleton (n r : ℕ) (h : n < r) : Subsingleton (Coh (torus n) r) := by
  have : IsEmpty (Fin r ↪o Fin n) :=
    ⟨fun I => absurd (Fintype.card_le_of_injective I I.injective) (by simpa using h)⟩
  exact (coordinateCohomologyBasis n r).repr.toEquiv.injective.subsingleton

theorem marked_period {n r : ℕ} (I J : Fin r ↪o Fin n) :
    evaluation (torus n) r (gradedMarking n r (exteriorPower.ιMulti ℤ r (fun j => Pi.single (I j) 1)))
      (coordinateClass J) = if I = J then 1 else 0 :=
  orderedCup_coordinate_period n r I J

/-! ## Determinantal periods -/

/-- The period of an ordered cup product of `r` characters on the top class of `Tʳ` is the
determinant of the character vectors. -/
theorem orderedCup_top_period (r : ℕ) (w : Fin r → (Fin r → ℤ)) :
    evaluation (torus r) r (orderedCup r r w) (PeriodTorusHigherHomology.productTorusTopClass r) =
      Matrix.det (Matrix.of w) := by
  let f : (Fin r → ℤ) [⋀^Fin r]→ₗ[ℤ] ℤ :=
    ((evaluation (torus r) r).flip (PeriodTorusHigherHomology.productTorusTopClass r) ∘ₗ
      gradedMarkingHom r r).compAlternatingMap (exteriorPower.ιMulti ℤ r)
  have hf : ∀ w, f w = evaluation (torus r) r (orderedCup r r w)
      (PeriodTorusHigherHomology.productTorusTopClass r) := fun _ => rfl
  have h1 : f (Pi.basisFun ℤ (Fin r)) = 1 := by
    rw [hf]
    have : (⇑(Pi.basisFun ℤ (Fin r)) : Fin r → Fin r → ℤ) = fun j => Pi.single j 1 := by
      funext j
      exact Pi.basisFun_apply ℤ (Fin r) j
    rw [this]
    exact topCup_period r
  rw [← hf, AlternatingMap.eq_smul_basis_det (Pi.basisFun ℤ (Fin r)) f, AlternatingMap.smul_apply,
    h1, one_smul, Pi.basisFun_det_apply]

theorem determinant_period (n r : ℕ) (v : Fin r → (Fin n → ℤ)) (J : Fin r ↪o Fin n) :
    evaluation (torus n) r (gradedMarking n r (exteriorPower.ιMulti ℤ r v))
      (coordinateClass J) = Matrix.det (fun a b => v a (J b)) := by
  change evaluation (torus n) r (orderedCup n r v) (coordinateClass J) = _
  rw [coordinateClass]
  refine (evaluation_natural _ _ _ _).symm.trans ?_
  rw [coordinateSubtorus_eq, orderedCup_natural, orderedCup_top_period]
  congr 1
  ext a b
  simp [Matrix.of_apply, coordMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-! ## Naturality of the marking -/

theorem marking_natural {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ)
    (x : ExteriorAlgebra ℤ (Fin m → ℤ)) :
    totalPullback (torusMap L) (marking m x) =
      marking n (ExteriorAlgebra.map (Matrix.toLin' L.transpose) x) := by
  have key : (totalPullback (torusMap L)).comp (markingHom m) =
      (markingHom n).comp (ExteriorAlgebra.map (Matrix.toLin' L.transpose)) := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      ExteriorAlgebra.map_apply_ι, markingHom_generator, totalPullback_of, Matrix.toLin'_apply]
    exact congrArg _ (characterClass_natural L v)
  exact AlgHom.congr_fun key x

theorem gradedMarking_natural {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (r : ℕ)
    (x : ⋀[ℤ]^r (Fin m → ℤ)) :
    pullback (torusMap L) r (gradedMarking m r x) =
      gradedMarking n r (exteriorPower.map r (Matrix.toLin' L.transpose) x) := by
  have key : (pullback (torusMap L) r).comp (gradedMarkingHom m r) =
      (gradedMarkingHom n r).comp (exteriorPower.map r (Matrix.toLin' L.transpose)) := by
    apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun v => ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti]
    rw [← orderedCup_gradedMarkingHom, ← orderedCup_gradedMarkingHom, orderedCup_natural]
    rfl
  exact LinearMap.congr_fun key x

/-! ## Pontryagin products of period loops -/

/-- The image of the top class of `Tʳ` under the matrix map with columns `w₀, …, w_{r-1}`. -/
def periodProduct (n r : ℕ) (w : Fin r → (Fin n → ℤ)) : Hom (torus n) r :=
  pushforward (torusMap (fun i j => w j i)) r (PeriodTorusHigherHomology.productTorusTopClass r)

/-- The matrix with columns `w₀, …, w_{r-1}`. -/
def colMatrix {n r : ℕ} (w : Fin r → (Fin n → ℤ)) : Matrix (Fin n) (Fin r) ℤ := fun i j => w j i

theorem periodProduct_eq (n r : ℕ) (w : Fin r → (Fin n → ℤ)) :
    periodProduct n r w = SingularMayerVietoris.singularHomologyMap
      (PeriodTorusHigherHomology.torusMatrixMap (colMatrix w)) r
      (PeriodTorusHigherHomology.productTorusTopClass r) := rfl

theorem periodProduct_zero (n : ℕ) (w : Fin 0 → (Fin n → ℤ)) :
    periodProduct n 0 w = SingularHomology.pointClass (0 : torus n) := by
  rw [periodProduct_eq, PeriodTorusHigherHomology.productTorusTopClass_zero]
  refine (SingularHomology.singularHomologyMap_pointClass _ _).trans ?_
  congr 1

/-- The Pontryagin product with the class of the origin is the identity on `H₁`. -/
theorem pontryagin_product_pointClass_zero (G : Type) [TopologicalSpace G] [AddCommGroup G]
    [IsTopologicalAddGroup G] (a : SingularMayerVietoris.SingularHomology G 1) :
    PeriodTorusHigherHomologyPontryagin.product G 0 a (SingularHomology.pointClass (0 : G)) = a := by
  rw [PeriodTorusHigherHomologyPontryagin.product_apply, SingularHomology.crossProductHomology_pointClass_right,
    ← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp]
  have h : (PeriodTorusHigherHomologyPontryagin.additionMap G).comp
      (SingularHomology.crossInsertRight (0 : G)) = ContinuousMap.id _ := by
    ext x
    exact add_zero x
  rw [h, SingularHomology.singularHomologyMap_id]
  rfl

theorem periodProduct_succ (n r : ℕ) (w : Fin (r+1) → (Fin n → ℤ)) :
    periodProduct n (r+1) w = PeriodTorusHigherHomologyPontryagin.product (torus n) r
      (PeriodTorusHigherHomology.coordinateH1 n (w 0)) (periodProduct n r (fun j => w j.succ)) := by
  rw [periodProduct_eq, PeriodTorusHigherHomology.productTorusTopClass_succ_product,
    PeriodTorusHigherHomologyPontryagin.product_natural _
      (PeriodTorusHigherHomology.torusMatrixMap_add (colMatrix w))]
  congr 1
  · rw [SingularMayerVietoris.singularHomologyMap_one,
      PeriodTorusHigherHomology.torusMatrixMap_coordinatePeriodHomology,
      PeriodTorusHigherHomology.coordinateH1_apply]
    congr 3
    funext i
    simp [colMatrix, Matrix.mulVec, dotProduct, Pi.single_apply]
  · rw [← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp, periodProduct_eq]
    congr 2
    ext x i
    change ∑ j, colMatrix w i j • (Fin.cons 0 x : Fin (r+1) → AddCircle (1 : ℝ)) j =
      ∑ j, colMatrix (fun j => w j.succ) i j • x j
    rw [Fin.sum_univ_succ]
    simp [colMatrix]

theorem periodProduct_coordinate (n r : ℕ) (J : Fin r ↪o Fin n) :
    periodProduct n r (fun j => Pi.single (J j) 1) = coordinateClass J := by
  rw [periodProduct, coordinateClass, coordinateSubtorus]
  congr 2
  congr 1
  funext i j
  simp [Pi.single_apply]

theorem periodProduct_evaluation (n r : ℕ) (v w : Fin r → (Fin n → ℤ)) :
    evaluation (torus n) r (gradedMarking n r (exteriorPower.ιMulti ℤ r v)) (periodProduct n r w) =
      Matrix.det (fun a b => ∑ j, v a j * w b j) := by
  change evaluation (torus n) r (orderedCup n r v) (pushforward (torusMap (colMatrix w)) r _) = _
  refine (evaluation_natural _ _ _ _).symm.trans ?_
  rw [orderedCup_natural, orderedCup_top_period]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, colMatrix]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem wedgeTwo_period (v w : Fin 2 → (Fin 4 → ℤ)) :
    evaluation (torus 4) 2 (gradedMarking 4 2 (exteriorPower.ιMulti ℤ 2 v))
      (PeriodTorusHigherHomology.coordinateTorusWedgeTwo (exteriorPower.ιMulti ℤ 2 w)) =
      Matrix.det (fun a b => ∑ j, v a j * w b j) := by
  have h : PeriodTorusHigherHomology.coordinateTorusWedgeTwo (exteriorPower.ιMulti ℤ 2 w) =
      periodProduct 4 2 w := by
    rw [PeriodTorusHigherHomology.coordinateTorusWedgeTwo_apply_ιMulti_periodLoops, periodProduct_succ,
      periodProduct_succ, periodProduct_zero, pontryagin_product_pointClass_zero,
      PeriodTorusHigherHomology.coordinateH1_apply, PeriodTorusHigherHomology.coordinateH1_apply]
    rfl
  rw [h]
  exact periodProduct_evaluation 4 2 v w

theorem wedgeThree_period (v w : Fin 3 → (Fin 4 → ℤ)) :
    evaluation (torus 4) 3 (gradedMarking 4 3 (exteriorPower.ιMulti ℤ 3 v))
      (PeriodTorusHigherHomology.coordinateTorusWedgeThree (exteriorPower.ιMulti ℤ 3 w)) =
      Matrix.det (fun a b => ∑ j, v a j * w b j) := by
  have h : PeriodTorusHigherHomology.coordinateTorusWedgeThree (exteriorPower.ιMulti ℤ 3 w) =
      periodProduct 4 3 w := by
    rw [PeriodTorusHigherHomology.coordinateTorusWedgeThree_apply_ιMulti_periodLoops,
      PeriodTorusHigherHomologyPontryagin.tripleProduct_apply, periodProduct_succ, periodProduct_succ,
      periodProduct_succ, periodProduct_zero, pontryagin_product_pointClass_zero,
      PeriodTorusHigherHomology.coordinateH1_apply, PeriodTorusHigherHomology.coordinateH1_apply,
      PeriodTorusHigherHomology.coordinateH1_apply]
    rfl
  rw [h]
  exact periodProduct_evaluation 4 3 v w

theorem torusFour_ranks :
    (List.ofFn (fun r : Fin 5 => Module.finrank ℤ (Coh (torus 4) r))) = [1,4,6,4,1] := by
  simp only [torusCoh_finrank]
  decide

/-! ## Evaluation coordinates and short ordered cups -/

/-- The coordinates of a class in the coordinate cohomology basis are its periods on the coordinate
sub-torus classes. -/
theorem coordinateCohomologyBasis_repr (n r : ℕ) (x : Coh (torus n) r) (I : Fin r ↪o Fin n) :
    (coordinateCohomologyBasis n r).repr x I = evaluation (torus n) r x (coordinateClass I) := by
  rw [coordinateCohomologyBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Module.Basis.dualBasis_repr, LinearEquiv.symm_symm, torusEvaluationEquiv_apply,
    coordinateHomologyBasis_apply]

/-- The empty ordered cup is the unit class. -/
theorem orderedCup_zero (n : ℕ) (v : Fin 0 → (Fin n → ℤ)) :
    orderedCup n 0 v = unitClass (torus n) := by
  apply DirectSum.of_injective (β := fun k => Coh (torus n) k) 0
  rw [orderedCup_total]
  simp only [List.ofFn_zero, List.prod_nil]
  rfl

/-- The ordered cup of two characters is their cup product. -/
theorem orderedCup_two (n : ℕ) (v : Fin 2 → (Fin n → ℤ)) :
    orderedCup n 2 v = cup (torus n) 1 1 (characterClass n (v 0)) (characterClass n (v 1)) := by
  apply DirectSum.of_injective (β := fun k => Coh (torus n) k) 2
  rw [orderedCup_total]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one]
  rw [DirectSum.of_mul_of]
  rfl

/-- The ordered cup of three characters is their left-associated cup product. -/
theorem orderedCup_three (n : ℕ) (v : Fin 3 → (Fin n → ℤ)) :
    orderedCup n 3 v = cup (torus n) 2 1 (cup (torus n) 1 1 (characterClass n (v 0))
      (characterClass n (v 1))) (characterClass n (v 2)) := by
  apply DirectSum.of_injective (β := fun k => Coh (torus n) k) 3
  rw [orderedCup_total]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [← mul_assoc, DirectSum.of_mul_of, DirectSum.of_mul_of]
  rfl

/-- The ordered cup of four characters is their left-associated cup product. -/
theorem orderedCup_four (n : ℕ) (v : Fin 4 → (Fin n → ℤ)) :
    orderedCup n 4 v = cup (torus n) 3 1 (cup (torus n) 2 1 (cup (torus n) 1 1
      (characterClass n (v 0)) (characterClass n (v 1))) (characterClass n (v 2)))
      (characterClass n (v 3)) := by
  apply DirectSum.of_injective (β := fun k => Coh (torus n) k) 4
  rw [orderedCup_total]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [← mul_assoc, ← mul_assoc, DirectSum.of_mul_of, DirectSum.of_mul_of, DirectSum.of_mul_of]
  rfl

/-- The ordered cup product of coordinate characters is the corresponding coordinate cohomology
class. -/
theorem orderedCup_evaluation_coordinates (n r : ℕ) (I : Fin r ↪o Fin n) :
    (coordinateCohomologyBasis n r).repr (orderedCup n r (fun j => Pi.single (I j) 1))=
      Finsupp.single I 1 := by
  rw [← coordinateCohomologyBasis_apply, Module.Basis.repr_self]

end SingularIntegralCohomology

end
