/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing

/-!
# Graded commutativity of the singular cup product

The Alexander–Whitney diagonal `D : C(X) → C(X) ⊗ C(X)`, `D(σ) = Σᵢ σ[0,…,i] ⊗ σ[i,…,r]`,
the signed switch `τ(u ⊗ v) = (-1)^{ij} v ⊗ u`, and a natural chain homotopy `K` between `D`
and `τ D`, built degree by degree on the identity simplices of the standard simplices with the
cone contraction of a simplex.  Evaluating `D - τ D = dK + K∂` on a pair of cocycles gives
`a ∪ b = (-1)^{pq} b ∪ a` on cohomology (Hatcher, Theorem 3.11).

## Main results

* `SingularIntegralCohomology.tensorDiagonal`, `tensorSwap`, `tensorEvaluate_diagonal`.
* `SingularIntegralCohomology.simplexContraction`, `simplexTensorContraction`: the cone
  contraction of a standard simplex and of its tensor square.
* `SingularIntegralCohomology.tensorDiagonalHomotopy`: the natural homotopy `D ≃ τ D`.
* `SingularIntegralCohomology.cup_graded_comm`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.2, Theorem 3.11 and Lemma 3.6
-/

noncomputable section
universe u v w
open CategoryTheory AlgebraicTopology
open scoped BigOperators Matrix DirectSum TensorProduct
open Topology
open scoped ContinuousMap

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-- The tensor square `C(X) ⊗ C(X)` of the integral singular chain complex. -/
abbrev tensorChains (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  HomologicalComplex.tensorObj (chains X) (chains X)

section TensorBasics

open MonoidalCategory

variable (X : TopCat.{0})

/-- The differential of the tensor square on a pure tensor:
`d(u ⊗ v) = du ⊗ v + (-1)^i u ⊗ dv`. -/
theorem tensor_d_tmul (i j n n' : ℕ) (h : i + j = n)
    (u : (chains X).X i) (v : (chains X).X j) :
    (tensorChains X).d n n'
      (HomologicalComplex.ιTensorObj (chains X) (chains X) i j n h (u ⊗ₜ[ℤ] v)) =
    HomologicalComplex.ιMapBifunctorOrZero (chains X) (chains X) (curriedTensor _) _ (i-1) j n'
        (((chains X).d i (i-1)) u ⊗ₜ[ℤ] v) +
      (-1 : ℤ)^i • HomologicalComplex.ιMapBifunctorOrZero (chains X) (chains X) (curriedTensor _) _
        i (j-1) n' (u ⊗ₜ[ℤ] ((chains X).d j (j-1)) v) := by
  have key : HomologicalComplex.ιTensorObj (chains X) (chains X) i j n h ≫ (tensorChains X).d n n' =
      HomologicalComplex.mapBifunctor.d₁ (chains X) (chains X) (curriedTensor _) _ i j n' +
        HomologicalComplex.mapBifunctor.d₂ (chains X) (chains X) (curriedTensor _) _ i j n' := by
    rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
  have k2 := ConcreteCategory.congr_hom key (u ⊗ₜ[ℤ] v)
  rw [ConcreteCategory.comp_apply] at k2
  rw [k2]
  change (HomologicalComplex.mapBifunctor.d₁ (chains X) (chains X) (curriedTensor _) _ i j n' +
        HomologicalComplex.mapBifunctor.d₂ (chains X) (chains X) (curriedTensor _) _ i j n').hom
      (u ⊗ₜ[ℤ] v) = _
  rw [ModuleCat.hom_add, LinearMap.add_apply]
  congr 1
  · cases i with
    | zero =>
      rw [HomologicalComplex.mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp)]
      rw [(chains X).shape 0 (0-1) (by simp)]
      simp
    | succ i =>
      rw [HomologicalComplex.mapBifunctor.d₁_eq' _ _ _ _ (show (ComplexShape.down ℕ).Rel (i+1) i
        from rfl)]
      simp
  · cases j with
    | zero =>
      rw [HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp)]
      rw [(chains X).shape 0 (0-1) (by simp)]
      simp
      first
        | exact (smul_zero ((-1 : ℤ) ^ i)).symm
        | exact (zsmul_zero ((-1 : ℤ) ^ i)).symm
    | succ j =>
      rw [HomologicalComplex.mapBifunctor.d₂_eq' _ _ _ _ _ (show (ComplexShape.down ℕ).Rel (j+1) j
        from rfl)]
      simp [Units.smul_def]

/-- Integer multiples of zero vanish in the tensor square. -/
theorem smul_zero_tensor (k : ℤ) (n : ℕ) : k • (0 : (tensorChains X).X n) = 0 := by
  first
    | exact smul_zero k
    | exact zsmul_zero k

theorem tensor_d_tmul_succ_succ (i j n : ℕ) (h : i + 1 + (j + 1) = n + 1)
    (u : (chains X).X (i+1)) (v : (chains X).X (j+1)) :
    (tensorChains X).d (n+1) n
      (HomologicalComplex.ιTensorObj (chains X) (chains X) (i+1) (j+1) (n+1) h (u ⊗ₜ[ℤ] v)) =
    HomologicalComplex.ιTensorObj (chains X) (chains X) i (j+1) n (by omega)
        (((chains X).d (i+1) i) u ⊗ₜ[ℤ] v) +
      (-1 : ℤ)^(i+1) • HomologicalComplex.ιTensorObj (chains X) (chains X) (i+1) j n (by omega)
        (u ⊗ₜ[ℤ] ((chains X).d (j+1) j) v) := by
  rw [tensor_d_tmul, HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ (i+1-1) (j+1) n (show i+1-1+(j+1) = n by omega),
    HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ (i+1) (j+1-1) n (show i+1+(j+1-1) = n by omega)]
  rfl

theorem tensor_d_tmul_zero_succ (j n : ℕ) (h : 0 + (j + 1) = n + 1)
    (u : (chains X).X 0) (v : (chains X).X (j+1)) :
    (tensorChains X).d (n+1) n
      (HomologicalComplex.ιTensorObj (chains X) (chains X) 0 (j+1) (n+1) h (u ⊗ₜ[ℤ] v)) =
    HomologicalComplex.ιTensorObj (chains X) (chains X) 0 j n (by omega)
        (u ⊗ₜ[ℤ] ((chains X).d (j+1) j) v) := by
  rw [tensor_d_tmul, (chains X).shape 0 (0-1) (by simp),
    HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ 0 (j+1-1) n (show 0+(j+1-1) = n by omega)]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, map_zero, zero_add,
    pow_zero, one_smul]
  rfl

theorem tensor_d_tmul_succ_zero (i n : ℕ) (h : i + 1 + 0 = n + 1)
    (u : (chains X).X (i+1)) (v : (chains X).X 0) :
    (tensorChains X).d (n+1) n
      (HomologicalComplex.ιTensorObj (chains X) (chains X) (i+1) 0 (n+1) h (u ⊗ₜ[ℤ] v)) =
    HomologicalComplex.ιTensorObj (chains X) (chains X) i 0 n (by omega)
        (((chains X).d (i+1) i) u ⊗ₜ[ℤ] v) := by
  rw [tensor_d_tmul, (chains X).shape 0 (0-1) (by simp),
    HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ (i+1-1) 0 n (show i+1-1+0 = n by omega)]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, map_zero]
  rw [smul_zero_tensor, add_zero]
  rfl

/-- Evaluation of a pair of cochains on a pure tensor, after identifying the bidegrees. -/
def pairEval {i j p q : ℕ} (hp : i = p) (hq : j = q)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q) :
    (chains X).X i ⊗ (chains X).X j ⟶ ModuleCat.of ℤ ℤ := by
  subst hp; subst hq
  exact ModuleCat.MonoidalCategory.tensorLift (fun u v => a u * b v)
    (fun u u' v => (congrArg (· * b v) (a.map_add u u')).trans (add_mul _ _ _))
    (fun r u v => (congrArg (· * b v) (a.map_smul r u)).trans (smul_mul_assoc _ _ _))
    (fun u v v' => (congrArg (a u * ·) (b.map_add v v')).trans (mul_add _ _ _))
    (fun r u v => (congrArg (a u * ·) (b.map_smul r v)).trans (mul_smul_comm _ _ _))

theorem pairEval_tmul {i j p q : ℕ} (hp : i = p) (hq : j = q)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q)
    (u : (chains X).X i) (v : (chains X).X j) :
    pairEval X hp hq a b (u ⊗ₜ[ℤ] v) = a (hp ▸ u) * b (hq ▸ v) := by
  subst hp; subst hq; rfl

/-- The summands of the evaluation of a pair of cochains on the tensor square. -/
def tensorEvalSummand (p q : ℕ) (a : SingularCapProduct.Cochain X p)
    (b : SingularCapProduct.Cochain X q) (i j : ℕ) :
    (chains X).X i ⊗ (chains X).X j ⟶ ModuleCat.of ℤ ℤ :=
  if hp : i = p then if hq : j = q then pairEval X hp hq a b else 0 else 0

/-- Evaluation of a pair of cochains of degrees `p, q` on the degree-`n` tensor square: the
product of the values on the bidegree-`(p, q)` component. -/
def tensorEval (p q n : ℕ) (a : SingularCapProduct.Cochain X p)
    (b : SingularCapProduct.Cochain X q) : (tensorChains X).X n →ₗ[ℤ] ℤ :=
  (HomologicalComplex.mapBifunctorDesc (K₁ := chains X) (K₂ := chains X) (F := curriedTensor _)
    (c := ComplexShape.down ℕ) (j := n)
    (fun i j _ => tensorEvalSummand X p q a b i j)).hom

theorem tensorEval_tmul (p q n i j : ℕ) (h : i + j = n)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q)
    (u : (chains X).X i) (v : (chains X).X j) :
    tensorEval X p q n a b
      (HomologicalComplex.ιTensorObj (chains X) (chains X) i j n h (u ⊗ₜ[ℤ] v)) =
    if hp : i = p then if hq : j = q then a (hp ▸ u) * b (hq ▸ v) else 0 else 0 := by
  have key := ConcreteCategory.congr_hom (HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := chains X) (K₂ := chains X) (F := curriedTensor _) (c := ComplexShape.down ℕ) (j := n)
    (fun i j _ => tensorEvalSummand X p q a b i j) i j h) (u ⊗ₜ[ℤ] v)
  rw [ConcreteCategory.comp_apply] at key
  refine key.trans ?_
  unfold tensorEvalSummand
  split_ifs with hp hq
  · exact pairEval_tmul X hp hq a b u v
  · rfl
  · rfl

/-- `tensorEval` vanishes on the summand inclusion-or-zero away from the bidegree `(p, q)`. -/
theorem tensorEval_ιOrZero_tmul (p q n i j : ℕ)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q)
    (u : (chains X).X i) (v : (chains X).X j) :
    tensorEval X p q n a b
      (HomologicalComplex.ιMapBifunctorOrZero (chains X) (chains X) (curriedTensor _) _ i j n
        (u ⊗ₜ[ℤ] v)) =
    if _ : i + j = n then
      (if hp : i = p then if hq : j = q then a (hp ▸ u) * b (hq ▸ v) else 0 else 0) else 0 := by
  split_ifs with h hp hq
  · rw [HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h]
    exact (tensorEval_tmul X p q n i j h a b u v).trans (by rw [dif_pos hp, dif_pos hq])
  · rw [HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h]
    exact (tensorEval_tmul X p q n i j h a b u v).trans (by rw [dif_pos hp, dif_neg hq])
  · rw [HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h]
    exact (tensorEval_tmul X p q n i j h a b u v).trans (by rw [dif_neg hp])
  · rw [HomologicalComplex.ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h]
    simp

/-- The evaluation of a pair of cochains on a boundary, on a pure tensor. -/
theorem tensorEval_d_tmul (p q n i j : ℕ) (h : i + j = n + 1)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q)
    (u : (chains X).X i) (v : (chains X).X j) :
    tensorEval X p q n a b ((tensorChains X).d (n+1) n
      (HomologicalComplex.ιTensorObj (chains X) (chains X) i j (n+1) h (u ⊗ₜ[ℤ] v))) =
    tensorEval X (p+1) q (n+1) (SingularCapProduct.coboundary p a) b
        (HomologicalComplex.ιTensorObj (chains X) (chains X) i j (n+1) h (u ⊗ₜ[ℤ] v)) +
      (-1 : ℤ)^p * tensorEval X p (q+1) (n+1) a (SingularCapProduct.coboundary q b)
        (HomologicalComplex.ιTensorObj (chains X) (chains X) i j (n+1) h (u ⊗ₜ[ℤ] v)) := by
  rcases i with _ | i <;> rcases j with _ | j
  · omega
  · rw [tensor_d_tmul_zero_succ, tensorEval_tmul, tensorEval_tmul, tensorEval_tmul]
    by_cases hp : 0 = p
    · subst hp
      by_cases hq : j = q
      · subst hq
        simp
        exact Or.inl rfl
      · simp [hq]
    · simp [hp, Ne.symm hp]
  · rw [tensor_d_tmul_succ_zero, tensorEval_tmul, tensorEval_tmul, tensorEval_tmul]
    by_cases hp : i = p
    · subst hp
      by_cases hq : 0 = q
      · subst hq
        simp
        exact Or.inl rfl
      · simp [hq]
    · simp [hp]
  · rw [tensor_d_tmul_succ_succ, map_add, map_zsmul, tensorEval_tmul, tensorEval_tmul,
      tensorEval_tmul, tensorEval_tmul]
    by_cases hp : i = p
    · subst hp
      by_cases hq : j + 1 = q
      · subst hq
        simp
        exact Or.inl rfl
      · simp [hq]
    · by_cases hp' : i + 1 = p
      · subst hp'
        by_cases hq : j = q
        · subst hq
          simp
          exact Or.inl rfl
        · simp [hq]
      · simp [hp, hp']


/-- Two linear functionals on the tensor square agree when they agree on pure tensors of every
bidegree. -/
theorem tensorChains_linearMap_ext {n : ℕ} {f g : (tensorChains X).X n →ₗ[ℤ] ℤ}
    (h : ∀ (i j : ℕ) (hij : i + j = n) (u : (chains X).X i) (v : (chains X).X j),
      f (HomologicalComplex.ιTensorObj (chains X) (chains X) i j n hij (u ⊗ₜ[ℤ] v)) =
        g (HomologicalComplex.ιTensorObj (chains X) (chains X) i j n hij (u ⊗ₜ[ℤ] v))) :
    f = g := by
  have key : (ModuleCat.ofHom f : (tensorChains X).X n ⟶ ModuleCat.of ℤ ℤ) = ModuleCat.ofHom g := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro u v
    exact h i j hij u v
  exact congrArg ModuleCat.Hom.hom key

/-- The evaluation of a pair of cochains on a boundary is the evaluation of their coboundaries:
`(a ⊗ b)(d w) = (δa ⊗ b)(w) + (-1)^p (a ⊗ δb)(w)`. -/
theorem tensorEval_d (p q n : ℕ)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q)
    (w : (tensorChains X).X (n+1)) :
    tensorEval X p q n a b ((tensorChains X).d (n+1) n w) =
      tensorEval X (p+1) q (n+1) (SingularCapProduct.coboundary p a) b w +
        (-1 : ℤ)^p * tensorEval X p (q+1) (n+1) a (SingularCapProduct.coboundary q b) w := by
  have key : (tensorEval X p q n a b).comp ((tensorChains X).d (n+1) n).hom =
      tensorEval X (p+1) q (n+1) (SingularCapProduct.coboundary p a) b +
        (-1 : ℤ)^p • tensorEval X p (q+1) (n+1) a (SingularCapProduct.coboundary q b) := by
    apply tensorChains_linearMap_ext
    intro i j hij u v
    exact tensorEval_d_tmul X p q n i j hij a b u v
  exact LinearMap.congr_fun key w

/-- A pure-tensor element of `Cᵢ(X) ⊗ Cⱼ(X)` on which every product of two cochains vanishes is
zero: the products of coordinate functionals of the simplex bases are the coordinates of the
tensor basis. -/
theorem tensor_eq_zero_of_pairEval {i j : ℕ}
    (t : (MonoidalCategory.tensorObj ((chains X).X i) ((chains X).X j) : ModuleCat.{0} ℤ))
    (h : ∀ (a : SingularCapProduct.Cochain X i) (b : SingularCapProduct.Cochain X j),
      pairEval X rfl rfl a b t = 0) : t = 0 := by
  let ei := TopCat.SingularSmallChains.chainsEquivFinsupp X i
  let ej := TopCat.SingularSmallChains.chainsEquivFinsupp X j
  let φ : (MonoidalCategory.tensorObj ((chains X).X i) ((chains X).X j) : ModuleCat.{0} ℤ) ≃ₗ[ℤ]
      (TopCat.SingularSmallChains.SingularSimplex X i ×
        TopCat.SingularSmallChains.SingularSimplex X j →₀ ℤ) :=
    (TensorProduct.congr ei ej).trans (finsuppTensorFinsupp' ℤ _ _)
  have hk : ∀ (k : TopCat.SingularSmallChains.SingularSimplex X i ×
      TopCat.SingularSmallChains.SingularSimplex X j) (t' : (MonoidalCategory.tensorObj
        ((chains X).X i) ((chains X).X j) : ModuleCat.{0} ℤ)),
      φ t' k = pairEval X rfl rfl ((Finsupp.lapply k.1).comp ei.toLinearMap)
        ((Finsupp.lapply k.2).comp ej.toLinearMap) t' := by
    intro k t'
    have hlin : (Finsupp.lapply k).comp φ.toLinearMap =
        (pairEval X rfl rfl ((Finsupp.lapply k.1).comp ei.toLinearMap)
          ((Finsupp.lapply k.2).comp ej.toLinearMap)).hom := by
      apply TensorProduct.ext'
      intro u v
      refine (finsuppTensorFinsupp'_apply_apply ℤ _ _ (ei u) (ej v) k.1 k.2).trans ?_
      exact (pairEval_tmul X rfl rfl ((Finsupp.lapply k.1).comp ei.toLinearMap)
        ((Finsupp.lapply k.2).comp ej.toLinearMap) u v).symm
    exact LinearMap.congr_fun hlin t'
  apply φ.injective
  rw [map_zero]
  ext k
  rw [hk, Finsupp.zero_apply]
  exact h _ _

/-- The summand of the projection of the tensor square onto bidegree `(p, q)`. -/
def summandProj (p q i j : ℕ) :
    (chains X).X i ⊗ (chains X).X j ⟶ (chains X).X p ⊗ (chains X).X q :=
  if hp : i = p then if hq : j = q then eqToHom (by subst hp; subst hq; rfl) else 0 else 0

/-- The projection of the degree-`n` tensor square onto its bidegree-`(p, q)` summand. -/
def tensorProj (p q n : ℕ) : (tensorChains X).X n ⟶ (chains X).X p ⊗ (chains X).X q :=
  HomologicalComplex.mapBifunctorDesc (K₁ := chains X) (K₂ := chains X) (F := curriedTensor _)
    (c := ComplexShape.down ℕ) (j := n) (fun i j _ => summandProj X p q i j)

theorem ι_tensorProj (p q n i j : ℕ) (h : i + j = n) :
    HomologicalComplex.ιTensorObj (chains X) (chains X) i j n h ≫ tensorProj X p q n =
      summandProj X p q i j :=
  HomologicalComplex.ι_mapBifunctorDesc _ i j h

/-- The degree-`n` tensor square is the sum of its bidegree summands. -/
theorem sum_tensorProj (n : ℕ) :
    ∑ p : Fin (n+1), tensorProj X p (n - p) n ≫
      HomologicalComplex.ιTensorObj (chains X) (chains X) p (n - p) n
        (show p.val + (n - p.val) = n by have := p.isLt; omega) = 𝟙 _ := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  change i + j = n at h
  rw [Preadditive.comp_sum, Category.comp_id]
  simp only [← Category.assoc, ι_tensorProj]
  rw [Finset.sum_eq_single ⟨i, by omega⟩]
  · unfold summandProj
    have hj : j = n - i := by omega
    subst hj
    simp
  · intro b _ hb
    unfold summandProj
    rw [dif_neg (fun hi => hb (Fin.ext hi.symm)), Limits.zero_comp]
  · intro hb
    exact absurd (Finset.mem_univ _) hb

/-- Evaluation of a pair of cochains factors through the projection onto their bidegree. -/
theorem tensorEval_eq_tensorProj (p q n : ℕ)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q)
    (x : (tensorChains X).X n) :
    tensorEval X p q n a b x = pairEval X rfl rfl a b (tensorProj X p q n x) := by
  have key : (ModuleCat.ofHom (tensorEval X p q n a b) : (tensorChains X).X n ⟶ _) =
      tensorProj X p q n ≫ pairEval X rfl rfl a b := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    rw [← Category.assoc, ι_tensorProj]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro u v
    change tensorEval X p q n a b (HomologicalComplex.ιTensorObj (chains X) (chains X) i j n h
      (u ⊗ₜ[ℤ] v)) = _
    rw [tensorEval_tmul]
    unfold summandProj
    by_cases hp : i = p
    · subst hp
      by_cases hq : j = q
      · subst hq
        simp only [dite_true, eqToHom_refl]
        exact (pairEval_tmul X rfl rfl a b u v).symm
      · simp [hq]
    · simp [hp]
  exact ConcreteCategory.congr_hom key x

/-- Elements of the tensor square are separated by the evaluations of pairs of cochains. -/
theorem tensorChains_ext {n : ℕ} {x y : (tensorChains X).X n}
    (h : ∀ (p q : ℕ), p + q = n → ∀ (a : SingularCapProduct.Cochain X p)
      (b : SingularCapProduct.Cochain X q), tensorEval X p q n a b x = tensorEval X p q n a b y) :
    x = y := by
  rw [← sub_eq_zero]
  have hz : ∀ p : Fin (n+1), tensorProj X p (n - p) n (x - y) = 0 := by
    intro p
    apply tensor_eq_zero_of_pairEval
    intro a b
    rw [← tensorEval_eq_tensorProj, map_sub, h p (n - p) (by have := p.isLt; omega), sub_self]
  have hsum := ConcreteCategory.congr_hom (sum_tensorProj X n) (x - y)
  rw [CategoryTheory.id_apply] at hsum
  rw [← hsum]
  change (∑ p : Fin (n+1), tensorProj X p (n - p) n ≫
      HomologicalComplex.ιTensorObj (chains X) (chains X) p (n - p) n
        (show p.val + (n - p.val) = n by have := p.isLt; omega)).hom (x - y) = 0
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [hz p, map_zero]

end TensorBasics

section Diagonal

open MonoidalCategory

variable (X : TopCat.{0})

/-- The singular chain map of a continuous map on a simplex generator. -/
theorem chainMap_simplexChain {Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex X n) :
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f).f n
        (TopCat.SingularSmallChains.simplexChain X n σ) =
      TopCat.SingularSmallChains.simplexChain Y n (f.hom.comp σ) :=
  TopCat.SingularSmallChains.Barycentric.inducedChain_simplex f.hom n σ

/-- The Alexander–Whitney diagonal of a singular simplex, `Σᵢ σ[0,…,i] ⊗ σ[i,…,n]`. -/
def diagonalSimplex (n : ℕ) (σ : TopCat.SingularSmallChains.SingularSimplex X n) :
    (tensorChains X).X n :=
  ∑ i : Fin (n+1), HomologicalComplex.ιTensorObj (chains X) (chains X) i (n - i) n
    (show i.val + (n - i.val) = n by have := i.isLt; omega)
    (TopCat.SingularSmallChains.simplexChain X i
        (σ.comp (SingularCapProduct.frontFace i (n - i) n (by have := i.isLt; omega))) ⊗ₜ[ℤ]
      TopCat.SingularSmallChains.simplexChain X (n - i)
        (σ.comp (SingularCapProduct.backFace i (n - i) n (by have := i.isLt; omega))))

/-- The Alexander–Whitney diagonal on degree-`n` chains. -/
def diagonalChain (n : ℕ) : (chains X).X n →ₗ[ℤ] (tensorChains X).X n :=
  TopCat.SingularSmallChains.chainLift X n (diagonalSimplex X n)

theorem diagonalChain_simplex (n : ℕ) (σ : TopCat.SingularSmallChains.SingularSimplex X n) :
    diagonalChain X n (TopCat.SingularSmallChains.simplexChain X n σ) = diagonalSimplex X n σ :=
  TopCat.SingularSmallChains.chainLift_simplex X n _ σ

/-- Evaluating a pair of cochains on the diagonal is their cup product. -/
theorem tensorEval_diagonalChain (p q n : ℕ) (h : p + q = n)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q)
    (c : (chains X).X n) :
    tensorEval X p q n a b (diagonalChain X n c) = SingularCapProduct.cupChain p q n h a b c := by
  have key : (tensorEval X p q n a b).comp (diagonalChain X n) =
      SingularCapProduct.cupChain p q n h a b := by
    refine TopCat.SingularSmallChains.chainMap_ext X n fun σ => ?_
    rw [LinearMap.comp_apply, diagonalChain_simplex]
    refine Eq.trans ?_ (SingularCapProduct.cupChain_simplexChain p q n h a b σ).symm
    rw [diagonalSimplex, map_sum, Finset.sum_eq_single ⟨p, by omega⟩]
    · rw [tensorEval_tmul]
      have hq : n - p = q := by omega
      rw [dif_pos rfl, dif_pos hq]
      subst hq
      rfl
    · intro i _ hi
      rw [tensorEval_tmul, dif_neg (fun hp => hi (Fin.ext hp))]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  exact LinearMap.congr_fun key c

/-- The Alexander–Whitney diagonal is a chain map: tested against all pairs of cochains this is
the Leibniz formula for the cup product. -/
theorem diagonalChain_d (n : ℕ) (c : (chains X).X (n+1)) :
    (tensorChains X).d (n+1) n (diagonalChain X (n+1) c) =
      diagonalChain X n ((chains X).d (n+1) n c) := by
  apply tensorChains_ext
  intro p q hpq a b
  subst hpq
  rw [tensorEval_d, tensorEval_diagonalChain X (p+1) q (p+q+1) (by omega),
    tensorEval_diagonalChain X p (q+1) (p+q+1) (by omega), tensorEval_diagonalChain X p q (p+q) rfl]
  have hL := SingularCapProduct.coboundary_cupChain p q a b
  exact (LinearMap.congr_fun hL c).symm

/-- The Alexander–Whitney diagonal `C(X) → C(X) ⊗ C(X)`. -/
def tensorDiagonal (X : TopCat.{0}) : chains X ⟶ tensorChains X where
  f n := ModuleCat.ofHom (diagonalChain X n)
  comm' := by
    rintro i j (rfl : j + 1 = i)
    ext c
    change (tensorChains X).d (j+1) j (diagonalChain X (j+1) c) =
      diagonalChain X j ((chains X).d (j+1) j c)
    exact diagonalChain_d X j c

theorem tensorDiagonal_f_apply (n : ℕ) (c : (chains X).X n) :
    (tensorDiagonal X).f n c = diagonalChain X n c := rfl

end Diagonal

section Swap

open MonoidalCategory

variable (X : TopCat.{0})

/-- The tensor product of two chain maps on a pure tensor. -/
theorem tensorHom_tmul {Y : TopCat.{0}} (f g : chains X ⟶ chains Y) (i j n : ℕ) (h : i + j = n)
    (u : (chains X).X i) (v : (chains X).X j) :
    (HomologicalComplex.tensorHom f g).f n
        (HomologicalComplex.ιTensorObj (chains X) (chains X) i j n h (u ⊗ₜ[ℤ] v)) =
      HomologicalComplex.ιTensorObj (chains Y) (chains Y) i j n h (f.f i u ⊗ₜ[ℤ] g.f j v) := by
  have key := ConcreteCategory.congr_hom
    (HomologicalComplex.ι_mapBifunctorMap f g (curriedTensor _) (ComplexShape.down ℕ) i j n h)
    (u ⊗ₜ[ℤ] v)
  rw [ConcreteCategory.comp_apply] at key
  refine key.trans ?_
  rfl

/-- The summands of the signed switch `u ⊗ v ↦ (-1)^{ij} v ⊗ u`. -/
def swapSummand (n i j : ℕ) (h : i + j = n) :
    (chains X).X i ⊗ (chains X).X j ⟶ (tensorChains X).X n :=
  ((-1 : ℤ)^(i*j)) • ((β_ ((chains X).X i) ((chains X).X j)).hom ≫
    HomologicalComplex.ιTensorObj (chains X) (chains X) j i n (by omega))

/-- The signed switch in degree `n`. -/
def swapChain (n : ℕ) : (tensorChains X).X n ⟶ (tensorChains X).X n :=
  HomologicalComplex.mapBifunctorDesc (K₁ := chains X) (K₂ := chains X) (F := curriedTensor _)
    (c := ComplexShape.down ℕ) (j := n) (fun i j h => swapSummand X n i j h)

theorem swapChain_tmul (n i j : ℕ) (h : i + j = n) (u : (chains X).X i) (v : (chains X).X j) :
    swapChain X n (HomologicalComplex.ιTensorObj (chains X) (chains X) i j n h (u ⊗ₜ[ℤ] v)) =
      (-1 : ℤ)^(i*j) • HomologicalComplex.ιTensorObj (chains X) (chains X) j i n (by omega)
        (v ⊗ₜ[ℤ] u) := by
  have key := ConcreteCategory.congr_hom (HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := chains X) (K₂ := chains X) (F := curriedTensor _) (c := ComplexShape.down ℕ) (j := n)
    (fun i j h => swapSummand X n i j h) i j h) (u ⊗ₜ[ℤ] v)
  rw [ConcreteCategory.comp_apply] at key
  refine key.trans ?_
  rfl

theorem neg_one_pow_mul_succ (a b : ℕ) :
    (-1 : ℤ)^(a * (b+1)) = (-1)^a * (-1)^(a*b) := by
  rw [← pow_add]; congr 1; ring

theorem neg_one_pow_succ_mul (a b : ℕ) :
    (-1 : ℤ)^((a+1) * b) = (-1)^b * (-1)^(a*b) := by
  rw [← pow_add]; congr 1; ring

/-- The sign bookkeeping of the switch against the differential. -/
theorem swap_sign_identity {M : Type*} [AddCommGroup M] (A B : M) (i j : ℕ) :
    (-1 : ℤ)^((i + 1) * (j + 1)) • (A + (-1 : ℤ)^(j+1) • B) =
      (-1 : ℤ)^(i * (j + 1)) • B + (-1 : ℤ)^(i+1) • (-1 : ℤ)^((i+1)*j) • A := by
  have e1 : (-1 : ℤ)^((i + 1) * (j + 1)) = (-1)^(i+1) * (-1)^((i+1)*j) :=
    neg_one_pow_mul_succ (i+1) j
  have e2 : (-1 : ℤ)^((i + 1) * (j + 1)) * (-1)^(j+1) = (-1)^(i * (j+1)) := by
    rw [neg_one_pow_succ_mul i (j+1), mul_comm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul]
  rw [← e2, smul_add, smul_smul, smul_smul, e1, add_comm]

/-- The signed switch commutes with the differential of the tensor square. -/
theorem swapChain_d (n : ℕ) (w : (tensorChains X).X (n+1)) :
    (tensorChains X).d (n+1) n (swapChain X (n+1) w) = swapChain X n ((tensorChains X).d (n+1) n w) := by
  have key : swapChain X (n+1) ≫ (tensorChains X).d (n+1) n =
      (tensorChains X).d (n+1) n ≫ swapChain X n := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    change i + j = n + 1 at h
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro u v
    change (tensorChains X).d (n+1) n (swapChain X (n+1)
      (HomologicalComplex.ιTensorObj (chains X) (chains X) i j (n+1) h (u ⊗ₜ[ℤ] v))) =
      swapChain X n ((tensorChains X).d (n+1) n
        (HomologicalComplex.ιTensorObj (chains X) (chains X) i j (n+1) h (u ⊗ₜ[ℤ] v)))
    rw [swapChain_tmul, map_zsmul]
    rcases i with _ | i <;> rcases j with _ | j
    · omega
    · rw [tensor_d_tmul_succ_zero, tensor_d_tmul_zero_succ, swapChain_tmul]
      simp
    · rw [tensor_d_tmul_zero_succ, tensor_d_tmul_succ_zero, swapChain_tmul]
      simp
    · rw [tensor_d_tmul_succ_succ, tensor_d_tmul_succ_succ, map_add, map_zsmul, swapChain_tmul,
        swapChain_tmul]
      exact swap_sign_identity _ _ i j
  exact ConcreteCategory.congr_hom key w

/-- The signed switch `τ(u ⊗ v) = (-1)^{ij} v ⊗ u` of the tensor square. -/
def tensorSwap (X : TopCat.{0}) : tensorChains X ⟶ tensorChains X where
  f n := swapChain X n
  comm' := by
    rintro i j (rfl : j + 1 = i)
    ext w
    exact swapChain_d X j w

theorem tensorSwap_tmul (X : TopCat.{0}) (p q : ℕ)
    (a : (chains X).X p) (b : (chains X).X q) :
    (tensorSwap X).f (p+q)
      (HomologicalComplex.ιTensorObj (chains X) (chains X) p q (p+q) rfl (a ⊗ₜ[ℤ] b)) =
    (-1 : ℤ)^(p*q) • HomologicalComplex.ιTensorObj (chains X) (chains X) q p (p+q)
      (Nat.add_comm q p) (b ⊗ₜ[ℤ] a) :=
  swapChain_tmul X (p+q) p q rfl a b

/-- The signed switch is natural. -/
theorem tensorSwap_natural {Y : TopCat.{0}} (f : chains X ⟶ chains Y) (n : ℕ)
    (w : (tensorChains X).X n) :
    (HomologicalComplex.tensorHom f f).f n ((tensorSwap X).f n w) =
      (tensorSwap Y).f n ((HomologicalComplex.tensorHom f f).f n w) := by
  have key : (tensorSwap X).f n ≫ (HomologicalComplex.tensorHom f f).f n =
      (HomologicalComplex.tensorHom f f).f n ≫ (tensorSwap Y).f n := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    change i + j = n at h
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro u v
    change (HomologicalComplex.tensorHom f f).f n (swapChain X n
      (HomologicalComplex.ιTensorObj (chains X) (chains X) i j n h (u ⊗ₜ[ℤ] v))) =
      swapChain Y n ((HomologicalComplex.tensorHom f f).f n
        (HomologicalComplex.ιTensorObj (chains X) (chains X) i j n h (u ⊗ₜ[ℤ] v)))
    rw [swapChain_tmul, map_zsmul, tensorHom_tmul, tensorHom_tmul, swapChain_tmul]
  exact ConcreteCategory.congr_hom key w

end Swap

section Evaluate

variable (X : TopCat.{0})

theorem tensorDiagonal_natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f) ≫ tensorDiagonal Y =
      tensorDiagonal X ≫ HomologicalComplex.tensorHom
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f)
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f) := by
  ext n : 2
  refine TopCat.SingularSmallChains.chainMap_ext X n fun σ => ?_
  change diagonalChain Y n ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).map f).f n (TopCat.SingularSmallChains.simplexChain X n σ)) =
    (HomologicalComplex.tensorHom
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f)
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f)).f n
      (diagonalChain X n (TopCat.SingularSmallChains.simplexChain X n σ))
  rw [chainMap_simplexChain, diagonalChain_simplex, diagonalChain_simplex, diagonalSimplex,
    diagonalSimplex, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensorHom_tmul, chainMap_simplexChain, chainMap_simplexChain, ContinuousMap.comp_assoc,
    ContinuousMap.comp_assoc]

/-- Evaluation of a pair of cochains of degrees `p, q` on the degree-`(p+q)` tensor square. -/
def tensorEvaluate (X : TopCat.{0}) (p q : ℕ)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q) :
    (tensorChains X).X (p+q) →ₗ[ℤ] ℤ :=
  tensorEval X p q (p+q) a b

theorem tensorEvaluate_tmul (X : TopCat.{0}) (p q i j : ℕ) (h : i+j=p+q)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q)
    (u : (chains X).X i) (v : (chains X).X j) :
    tensorEvaluate X p q a b
      (HomologicalComplex.ιTensorObj (chains X) (chains X) i j (p+q) h (u ⊗ₜ[ℤ] v)) =
    if hp : i = p then if hq : j = q then a (hp ▸ u) * b (hq ▸ v) else 0 else 0 :=
  tensorEval_tmul X p q (p+q) i j h a b u v

theorem tensorEvaluate_diagonal (X : TopCat.{0}) (p q : ℕ)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q)
    (c : (chains X).X (p+q)) :
    tensorEvaluate X p q a b ((tensorDiagonal X).f (p+q) c) =
      SingularCapProduct.cupChain p q (p+q) rfl a b c :=
  tensorEval_diagonalChain X p q (p+q) rfl a b c

end Evaluate

/-! ## The cone contraction of a standard simplex -/

/-- The standard simplex `Δᵐ` as a space. -/
abbrev simplexSpace (m : ℕ) : TopCat.{0} := TopCat.of (stdSimplex ℝ (Fin (m+1)))

section Cone

/-- The first vertex `o` of the standard simplex. -/
def firstVertex (m : ℕ) : stdSimplex ℝ (Fin (m+1)) := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩

/-- Cone coordinates `(τ, s) ↦ (τ, (1 - τ) s)` of `Δ^{q+1}` over `Δ^q`. -/
def coneCoord (q : ℕ) (x : unitInterval × stdSimplex ℝ (Fin (q+1))) : stdSimplex ℝ (Fin (q+2)) :=
  ⟨Fin.cons (x.1 : ℝ) (fun j => (1 - (x.1 : ℝ)) * x.2.val j), by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using x.1.2.1
      · simpa using mul_nonneg (sub_nonneg.2 x.1.2.2) (x.2.2.1 j)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.mul_sum, x.2.2.2]
      ring⟩

theorem coneCoord_val_zero (q : ℕ) (x : unitInterval × stdSimplex ℝ (Fin (q+1))) :
    (coneCoord q x).val 0 = x.1 := rfl

theorem coneCoord_val_succ (q : ℕ) (x : unitInterval × stdSimplex ℝ (Fin (q+1))) (j : Fin (q+1)) :
    (coneCoord q x).val j.succ = (1 - (x.1 : ℝ)) * x.2.val j := rfl

theorem continuous_coneCoord (q : ℕ) : Continuous (coneCoord q) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact continuous_subtype_val.comp continuous_fst
  · simp only [Fin.cons_succ]
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))

/-- Every point of `Δ^{q+1}` has cone coordinates. -/
theorem exists_cone_preimage (q : ℕ) (t : stdSimplex ℝ (Fin (q+2))) :
    ∃ s : stdSimplex ℝ (Fin (q+1)), ∀ j : Fin (q+1), (1 - t.val 0) * s.val j = t.val j.succ := by
  have hsum : t.val 0 + ∑ j : Fin (q+1), t.val j.succ = 1 := by
    rw [← Fin.sum_univ_succ]; exact t.2.2
  by_cases h1 : t.val 0 = 1
  · refine ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩, fun j => ?_⟩
    rw [h1, sub_self, zero_mul]
    have hz : ∑ j : Fin (q+1), t.val j.succ = 0 := by linarith
    exact ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => t.2.1 k.succ)).mp hz j
      (Finset.mem_univ _)).symm
  · have hpos : 0 < 1 - t.val 0 := by
      have : t.val 0 ≤ 1 := by
        have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => t.2.1 (Fin.succ k)); linarith
      exact sub_pos.2 (lt_of_le_of_ne this h1)
    refine ⟨⟨fun j => t.val j.succ / (1 - t.val 0), fun j => div_nonneg (t.2.1 _) hpos.le, ?_⟩,
      fun j => ?_⟩
    · rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
      linarith
    · change (1 - t.val 0) * (t.val j.succ / (1 - t.val 0)) = _
      field_simp

theorem coneCoord_surjective (q : ℕ) : Function.Surjective (coneCoord q) := by
  intro t
  obtain ⟨s, hs⟩ := exists_cone_preimage q t
  have h0 : 0 ≤ t.val 0 := t.2.1 0
  have h1 : t.val 0 ≤ 1 := by
    have := t.2.2
    rw [Fin.sum_univ_succ] at this
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => t.2.1 (Fin.succ k)); linarith
  refine ⟨(⟨t.val 0, h0, h1⟩, s), Subtype.ext (funext fun i => ?_)⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact hs j

/-- The cone coordinates as a continuous map. -/
def coneCoordMap (q : ℕ) : C(unitInterval × stdSimplex ℝ (Fin (q+1)), stdSimplex ℝ (Fin (q+2))) :=
  ⟨coneCoord q, continuous_coneCoord q⟩

theorem isQuotientMap_coneCoord (q : ℕ) : Topology.IsQuotientMap (coneCoordMap q) :=
  IsClosedMap.isQuotientMap (continuous_coneCoord q).isClosedMap (continuous_coneCoord q)
    (coneCoord_surjective q)

/-- The cone point `τ o + (1 - τ) σ(s)`. -/
def coneValue (m q : ℕ) (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) q)
    (x : unitInterval × stdSimplex ℝ (Fin (q+1))) : stdSimplex ℝ (Fin (m+1)) :=
  ⟨(x.1 : ℝ) • Pi.single 0 1 + (1 - (x.1 : ℝ)) • (σ x.2).val,
    convex_stdSimplex ℝ (Fin (m+1)) (single_mem_stdSimplex ℝ 0) (σ x.2).2 x.1.2.1
      (sub_nonneg.2 x.1.2.2) (by ring)⟩

theorem continuous_coneValue (m q : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) q) :
    Continuous (coneValue m q σ) := by
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp continuous_fst).smul continuous_const).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (σ.continuous.comp continuous_snd)))

theorem coneValue_factorsThrough (m q : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) q) :
    Function.FactorsThrough (coneValue m q σ) (coneCoord q) := by
  intro x y hxy
  have h0 : (x.1 : ℝ) = y.1 := congrArg (fun t => t.val 0) hxy
  apply Subtype.ext
  change (x.1 : ℝ) • _ + (1 - (x.1 : ℝ)) • (σ x.2).val = (y.1 : ℝ) • _ + (1 - (y.1 : ℝ)) • (σ y.2).val
  by_cases h1 : (x.1 : ℝ) = 1
  · rw [← h0, h1, sub_self, zero_smul, zero_smul]
  · have hs : x.2 = y.2 := by
      apply Subtype.ext
      funext j
      have hj := congrArg (fun t => t.val j.succ) hxy
      change (1 - (x.1 : ℝ)) * x.2.val j = (1 - (y.1 : ℝ)) * y.2.val j at hj
      rw [← h0] at hj
      exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm h1)) hj
    rw [h0, hs]

end Cone

/-- The cone `t ↦ t₀ o + (1 - t₀) σ(t₁/(1-t₀), …)` of a singular simplex of `Δᵐ` to its first
vertex. -/
def coneSimplex (m q : ℕ) (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) q) :
    TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) (q+1) :=
  (isQuotientMap_coneCoord q).lift ⟨coneValue m q σ, continuous_coneValue m q σ⟩
    (coneValue_factorsThrough m q σ)

theorem coneSimplex_apply (m q : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) q)
    (t : stdSimplex ℝ (Fin (q+2))) (s : stdSimplex ℝ (Fin (q+1)))
    (hs : ∀ j : Fin (q+1), (1 - t.val 0) * s.val j = t.val j.succ) :
    (coneSimplex m q σ t).val = t.val 0 • Pi.single 0 1 + (1 - t.val 0) • (σ s).val := by
  have h0 : 0 ≤ t.val 0 := t.2.1 0
  have h1 : t.val 0 ≤ 1 := by
    have := t.2.2
    rw [Fin.sum_univ_succ] at this
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => t.2.1 (Fin.succ k)); linarith
  have ht : t = coneCoord q (⟨t.val 0, h0, h1⟩, s) := by
    refine Subtype.ext (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact (hs j).symm
  have key := congrArg (fun g : C(unitInterval × stdSimplex ℝ (Fin (q+1)), stdSimplex ℝ (Fin (m+1))) =>
    (g (⟨t.val 0, h0, h1⟩, s)).val)
    ((isQuotientMap_coneCoord q).lift_comp ⟨coneValue m q σ, continuous_coneValue m q σ⟩
      (coneValue_factorsThrough m q σ))
  rw [ht]
  exact key

section ConeFaces

theorem face_val_self (n : ℕ) (i : Fin (n + 2)) (s : stdSimplex ℝ (Fin (n+1))) :
    (TopCat.SingularSmallChains.simplexFace n i s).val i = 0 :=
  TopCat.SingularSmallChains.Barycentric.simplexFace_apply_self n i s

theorem face_val_succAbove (n : ℕ) (i : Fin (n + 2)) (s : stdSimplex ℝ (Fin (n+1)))
    (k : Fin (n+1)) :
    (TopCat.SingularSmallChains.simplexFace n i s).val (i.succAbove k) = s.val k :=
  TopCat.SingularSmallChains.Barycentric.simplexFace_apply_succAbove n i s k

/-- The coordinates of a point of the standard simplex sum to one, so each is at most one. -/
theorem stdSimplex_val_le_one {k : ℕ} (t : stdSimplex ℝ (Fin (k+1))) (i : Fin (k+1)) :
    t.val i ≤ 1 := by
  have h := t.2.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ.erase i) => t.2.1 k)
  linarith

/-- The zeroth face of a cone is its base. -/
theorem coneSimplex_comp_face_zero (m q : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) q) :
    (coneSimplex m q σ).comp (TopCat.SingularSmallChains.simplexFace q 0) = σ := by
  ext x : 1
  apply Subtype.ext
  change (coneSimplex m q σ (TopCat.SingularSmallChains.simplexFace q 0 x)).val = (σ x).val
  rw [coneSimplex_apply m q σ _ x (fun j => by
    rw [face_val_self, sub_zero, one_mul]
    exact (face_val_succAbove q 0 x j).symm)]
  rw [face_val_self, sub_zero, zero_smul, one_smul, zero_add]

/-- The later faces of a cone are the cones of the faces of its base. -/
theorem coneSimplex_comp_face_succ (m q : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) (q+1)) (k : Fin (q+2)) :
    (coneSimplex m (q+1) σ).comp (TopCat.SingularSmallChains.simplexFace (q+1) k.succ) =
      coneSimplex m q (σ.comp (TopCat.SingularSmallChains.simplexFace q k)) := by
  ext x : 1
  apply Subtype.ext
  obtain ⟨s, hs⟩ := exists_cone_preimage q x
  have hT0 : (TopCat.SingularSmallChains.simplexFace (q+1) k.succ x).val 0 = x.val 0 := by
    have := face_val_succAbove (q+1) k.succ x 0
    rwa [Fin.succ_succAbove_zero] at this
  change (coneSimplex m (q+1) σ (TopCat.SingularSmallChains.simplexFace (q+1) k.succ x)).val =
    (coneSimplex m q (σ.comp (TopCat.SingularSmallChains.simplexFace q k)) x).val
  rw [coneSimplex_apply m q _ x s hs,
    coneSimplex_apply m (q+1) σ _ (TopCat.SingularSmallChains.simplexFace q k s) (fun j => by
      rw [hT0]
      rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨l, rfl⟩
      · rw [face_val_self, mul_zero, face_val_self]
      · rw [face_val_succAbove, ← Fin.succ_succAbove_succ, face_val_succAbove, hs l]), hT0]
  rfl

/-- The last face of the cone on a point is the cone vertex. -/
theorem coneSimplex_comp_face_one (m : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) 0) :
    (coneSimplex m 0 σ).comp (TopCat.SingularSmallChains.simplexFace 0 1) =
      ContinuousMap.const _ (firstVertex m) := by
  ext x : 1
  apply Subtype.ext
  have hx : x.val 0 = 1 := by
    have h := x.2.2
    simpa using h
  have hT0 : (TopCat.SingularSmallChains.simplexFace 0 1 x).val 0 = 1 := by
    have := face_val_succAbove 0 1 x 0
    exact this.trans hx
  change (coneSimplex m 0 σ (TopCat.SingularSmallChains.simplexFace 0 1 x)).val = Pi.single 0 1
  rw [coneSimplex_apply m 0 σ _ x (fun j => by
    rw [hT0, sub_self, zero_mul]
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hj
    exact (face_val_self 0 1 x).symm), hT0, sub_self, zero_smul, add_zero, one_smul]

end ConeFaces

/-! ## The contraction of the chains of a standard simplex -/

/-- The degree-zero projection: a point goes to the first vertex. -/
def projectorZero (m : ℕ) : (chains (simplexSpace m)).X 0 →ₗ[ℤ] (chains (simplexSpace m)).X 0 :=
  TopCat.SingularSmallChains.chainLift (simplexSpace m) 0 (fun _ =>
    TopCat.SingularSmallChains.simplexChain (simplexSpace m) 0
      (ContinuousMap.const _ ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩))

/-- The chain map `P` of `C(Δᵐ)`: augmentation times the first vertex in degree zero, zero in
positive degrees. -/
def simplexProjector (m : ℕ) : chains (simplexSpace m) ⟶ chains (simplexSpace m) where
  f n := match n with
    | 0 => ModuleCat.ofHom (projectorZero m)
    | _ + 1 => 0
  comm' := by
    rintro i j (rfl : j + 1 = i)
    rcases j with _ | j
    · show (0 : (chains (simplexSpace m)).X (0+1) ⟶ _) ≫ _ =
        (chains (simplexSpace m)).d (0+1) 0 ≫ ModuleCat.ofHom (projectorZero m)
      rw [Limits.zero_comp]
      apply ModuleCat.hom_ext
      refine (TopCat.SingularSmallChains.chainMap_ext (simplexSpace m) 1 fun σ => ?_).symm
      change projectorZero m ((chains (simplexSpace m)).d 1 0
        (TopCat.SingularSmallChains.simplexChain (simplexSpace m) 1 σ)) = 0
      rw [TopCat.SingularSmallChains.boundary_simplex, map_sum]
      simp [Fin.sum_univ_two, projectorZero, TopCat.SingularSmallChains.chainLift_simplex]
    · simp

theorem simplexProjector_zero (m : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) 0) :
    (simplexProjector m).f 0 (TopCat.SingularSmallChains.simplexChain (simplexSpace m) 0 σ) =
      TopCat.SingularSmallChains.simplexChain (simplexSpace m) 0
        (ContinuousMap.const _ ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩) :=
  TopCat.SingularSmallChains.chainLift_simplex _ 0 _ σ

theorem simplexProjector_succ (m q : ℕ) : (simplexProjector m).f (q+1) = 0 := rfl

/-- The cone operator `s : Cq(Δᵐ) → Cq+1(Δᵐ)`. -/
def simplexCone (m q : ℕ) :
    (chains (simplexSpace m)).X q →ₗ[ℤ] (chains (simplexSpace m)).X (q+1) :=
  TopCat.SingularSmallChains.chainLift (simplexSpace m) q (fun σ =>
    TopCat.SingularSmallChains.simplexChain (simplexSpace m) (q+1) (coneSimplex m q σ))

theorem simplexCone_simplex (m q : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) q) :
    simplexCone m q (TopCat.SingularSmallChains.simplexChain (simplexSpace m) q σ) =
      TopCat.SingularSmallChains.simplexChain (simplexSpace m) (q+1) (coneSimplex m q σ) :=
  TopCat.SingularSmallChains.chainLift_simplex _ q _ σ

theorem simplexCone_simplex' (m q : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (stdSimplex ℝ (Fin (m+1))) q) :
    simplexCone m q (TopCat.SingularSmallChains.simplexChain (stdSimplex ℝ (Fin (m+1))) q σ) =
      TopCat.SingularSmallChains.simplexChain (stdSimplex ℝ (Fin (m+1))) (q+1) (coneSimplex m q σ) :=
  simplexCone_simplex m q σ

theorem simplexCone_zsmul_simplex (m q : ℕ) (k : ℤ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) q) :
    simplexCone m q (k • TopCat.SingularSmallChains.simplexChain (simplexSpace m) q σ) =
      k • TopCat.SingularSmallChains.simplexChain (simplexSpace m) (q+1) (coneSimplex m q σ) := by
  rw [map_zsmul, simplexCone_simplex]

/-- The cone of the boundary of a simplex. -/
theorem simplexCone_boundary (m q : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) (q+1)) :
    simplexCone m q ((chains (simplexSpace m)).d (q+1) q
        (TopCat.SingularSmallChains.simplexChain (simplexSpace m) (q+1) σ)) =
      ∑ k : Fin (q+2), (-1 : ℤ)^k.val • TopCat.SingularSmallChains.simplexChain (simplexSpace m)
        (q+1) (coneSimplex m q (σ.comp (TopCat.SingularSmallChains.simplexFace q k))) := by
  rw [TopCat.SingularSmallChains.boundary_simplex (simplexSpace m) q σ, map_sum]
  exact Finset.sum_congr rfl fun k _ => simplexCone_zsmul_simplex m q _ _

/-- The boundary of the cone on a simplex. -/
theorem boundary_coneSimplex (m q : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex (simplexSpace m) (q+1)) :
    (chains (simplexSpace m)).d (q+2) (q+1)
        (TopCat.SingularSmallChains.simplexChain (simplexSpace m) (q+2) (coneSimplex m (q+1) σ)) =
      TopCat.SingularSmallChains.simplexChain (simplexSpace m) (q+1) σ +
      ∑ k : Fin (q+2), (-1 : ℤ)^(k.val+1) • TopCat.SingularSmallChains.simplexChain (simplexSpace m)
        (q+1) (coneSimplex m q (σ.comp (TopCat.SingularSmallChains.simplexFace q k))) := by
  rw [TopCat.SingularSmallChains.boundary_simplex (simplexSpace m) (q+1) (coneSimplex m (q+1) σ),
    Fin.sum_univ_succ]
  congr 1
  · rw [Fin.val_zero, pow_zero, one_smul]
    exact congrArg _ (coneSimplex_comp_face_zero m (q+1) σ)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.val_succ]
    exact congrArg _ (congrArg _ (coneSimplex_comp_face_succ m q σ k))

/-- The alternating sums of the faces of a cone and of the cones of the faces cancel up to the
base. -/
theorem cone_sum_identity {M : Type*} [AddCommGroup M] {k : ℕ} (A : M) (f : Fin k → M) :
    (∑ i : Fin k, (-1 : ℤ)^i.val • f i) + (A + ∑ i : Fin k, (-1 : ℤ)^(i.val+1) • f i) = A := by
  rw [add_left_comm, ← Finset.sum_add_distrib]
  simp [pow_succ]

/-- The cone identity `∂s + s∂ = id - P` in degree zero. -/
theorem cone_boundary_zero (m : ℕ) (c : (chains (simplexSpace m)).X 0) :
    (chains (simplexSpace m)).d 1 0 (simplexCone m 0 c) + projectorZero m c = c := by
  have key : ((chains (simplexSpace m)).d 1 0).hom.comp (simplexCone m 0) + projectorZero m =
      LinearMap.id := by
    refine TopCat.SingularSmallChains.chainMap_ext (simplexSpace m) 0 fun σ => ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, simplexCone_simplex, LinearMap.id_apply]
    erw [TopCat.SingularSmallChains.boundary_simplex]
    rw [Fin.sum_univ_two, coneSimplex_comp_face_one]
    erw [coneSimplex_comp_face_zero]
    rw [projectorZero, TopCat.SingularSmallChains.chainLift_simplex]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, firstVertex]
    abel
  exact LinearMap.congr_fun key c

/-- The cone identity `∂s + s∂ = id` in positive degree. -/
theorem cone_boundary_succ (m q : ℕ) (c : (chains (simplexSpace m)).X (q+1)) :
    simplexCone m q ((chains (simplexSpace m)).d (q+1) q c) +
      (chains (simplexSpace m)).d (q+2) (q+1) (simplexCone m (q+1) c) = c := by
  have key : (simplexCone m q).comp ((chains (simplexSpace m)).d (q+1) q).hom +
      ((chains (simplexSpace m)).d (q+2) (q+1)).hom.comp (simplexCone m (q+1)) = LinearMap.id := by
    refine TopCat.SingularSmallChains.chainMap_ext (simplexSpace m) (q+1) fun σ => ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, simplexCone_simplex,
      LinearMap.id_apply]
    change simplexCone m q ((chains (simplexSpace m)).d (q+1) q
        (TopCat.SingularSmallChains.simplexChain (simplexSpace m) (q+1) σ)) +
      (chains (simplexSpace m)).d (q+2) (q+1)
        (TopCat.SingularSmallChains.simplexChain (simplexSpace m) (q+2) (coneSimplex m (q+1) σ)) = _
    rw [simplexCone_boundary, boundary_coneSimplex]
    exact cone_sum_identity _ _
  exact LinearMap.congr_fun key c

/-- The cone homotopy `𝟙 ≃ P` of the chains of a standard simplex: `∂s + s∂ = id - P`. -/
def simplexContraction (m : ℕ) : Homotopy (𝟙 (chains (simplexSpace m))) (simplexProjector m) where
  hom i j := if h : i + 1 = j then ModuleCat.ofHom (simplexCone m i) ≫ eqToHom (by rw [h]) else 0
  zero i j hij := dif_neg (fun h => hij h)
  comm i := by
    rcases i with _ | i
    · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, zero_add]
      ext c
      change c = (chains (simplexSpace m)).d 1 0 (simplexCone m 0 c) + projectorZero m c
      exact (cone_boundary_zero m c).symm
    · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, dif_pos rfl,
        simplexProjector_succ, add_zero]
      ext c
      change c = simplexCone m i ((chains (simplexSpace m)).d (i+1) i c) +
        (chains (simplexSpace m)).d (i+2) (i+1) (simplexCone m (i+1) c)
      exact (cone_boundary_succ m i c).symm

theorem simplexContraction_hom (m q : ℕ) (c : (chains (simplexSpace m)).X q) :
    (simplexContraction m).hom q (q+1) c = simplexCone m q c := by
  change (if h : q + 1 = q + 1 then ModuleCat.ofHom (simplexCone m q) ≫ eqToHom (by rw [h])
    else 0) c = _
  rw [dif_pos rfl, eqToHom_refl, Category.comp_id]
  rfl

section TensorContraction

open MonoidalCategory

/-- The summands of the tensor contraction `s ⊗ id + P ⊗ s`. -/
def tensorContractionSummand (m n a b : ℕ) (h : a + b = n) :
    (chains (simplexSpace m)).X a ⊗ (chains (simplexSpace m)).X b ⟶
      (tensorChains (simplexSpace m)).X (n+1) :=
  (ModuleCat.ofHom (simplexCone m a) ▷ (chains (simplexSpace m)).X b) ≫
      HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) (a+1) b (n+1)
        (by omega) +
    ((simplexProjector m).f a ⊗ₘ ModuleCat.ofHom (simplexCone m b)) ≫
      HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) a (b+1) (n+1)
        (by omega)

/-- The tensor contraction `s ⊗ id + P ⊗ s` in degree `n`. -/
def tensorContractionChain (m n : ℕ) :
    (tensorChains (simplexSpace m)).X n ⟶ (tensorChains (simplexSpace m)).X (n+1) :=
  HomologicalComplex.mapBifunctorDesc (K₁ := chains (simplexSpace m)) (K₂ := chains (simplexSpace m))
    (F := curriedTensor _) (c := ComplexShape.down ℕ) (j := n)
    (fun a b h => tensorContractionSummand m n a b h)

theorem tensorContractionChain_tmul (m n a b : ℕ) (h : a + b = n)
    (u : (chains (simplexSpace m)).X a) (v : (chains (simplexSpace m)).X b) :
    tensorContractionChain m n
        (HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) a b n h
          (u ⊗ₜ[ℤ] v)) =
      HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) (a+1) b (n+1)
          (by omega) (simplexCone m a u ⊗ₜ[ℤ] v) +
        HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) a (b+1) (n+1)
          (by omega) ((simplexProjector m).f a u ⊗ₜ[ℤ] simplexCone m b v) := by
  have key := ConcreteCategory.congr_hom (HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := chains (simplexSpace m)) (K₂ := chains (simplexSpace m)) (F := curriedTensor _)
    (c := ComplexShape.down ℕ) (j := n) (fun a b h => tensorContractionSummand m n a b h) a b h)
    (u ⊗ₜ[ℤ] v)
  rw [ConcreteCategory.comp_apply] at key
  refine key.trans ?_
  rfl

theorem simplexProjector_succ_apply (m q : ℕ) (u : (chains (simplexSpace m)).X (q+1)) :
    (simplexProjector m).f (q+1) u = 0 := by
  rw [simplexProjector_succ]; rfl

theorem simplexProjector_d (m q : ℕ) (u : (chains (simplexSpace m)).X (q+1)) :
    (simplexProjector m).f q ((chains (simplexSpace m)).d (q+1) q u) = 0 := by
  have h := ConcreteCategory.congr_hom ((simplexProjector m).comm (q+1) q) u
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, simplexProjector_succ_apply,
    map_zero] at h
  exact h.symm

/-- The cone identity in degree zero, solved for `∂s`. -/
theorem d_simplexCone_zero (m : ℕ) (u : (chains (simplexSpace m)).X 0) :
    (chains (simplexSpace m)).d 1 0 (simplexCone m 0 u) = u - (simplexProjector m).f 0 u :=
  eq_sub_of_add_eq (cone_boundary_zero m u)

/-- The cone identity in positive degree, solved for `∂s`. -/
theorem d_simplexCone_succ (m q : ℕ) (u : (chains (simplexSpace m)).X (q+1)) :
    (chains (simplexSpace m)).d (q+2) (q+1) (simplexCone m (q+1) u) =
      u - simplexCone m q ((chains (simplexSpace m)).d (q+1) q u) :=
  eq_sub_of_add_eq' (cone_boundary_succ m q u)

end TensorContraction

/-- The contraction `s ⊗ id + P ⊗ s` of the tensor square of `C(Δᵐ)`: a homotopy `𝟙 ≃ P ⊗ P`. -/
def simplexTensorContraction (m : ℕ) :
    Homotopy (𝟙 (tensorChains (simplexSpace m)))
      (HomologicalComplex.tensorHom (simplexProjector m) (simplexProjector m)) where
  hom i j := if h : i + 1 = j then tensorContractionChain m i ≫ eqToHom (by rw [h]) else 0
  zero i j hij := dif_neg (fun h => hij h)
  comm n := by
    rcases n with _ | n
    · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, zero_add]
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro a b h
      change a + b = 0 at h
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro u v
      change HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) 0 0 0 h
          (u ⊗ₜ[ℤ] v) =
        (tensorChains (simplexSpace m)).d 1 0 (tensorContractionChain m 0
          (HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) 0 0 0 h
            (u ⊗ₜ[ℤ] v))) +
        (HomologicalComplex.tensorHom (simplexProjector m) (simplexProjector m)).f 0
          (HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) 0 0 0 h
            (u ⊗ₜ[ℤ] v))
      rw [tensorContractionChain_tmul, map_add, tensor_d_tmul_succ_zero, tensor_d_tmul_zero_succ,
        tensorHom_tmul, d_simplexCone_zero, d_simplexCone_zero, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub, map_sub, map_sub]
      abel
    · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, dif_pos rfl]
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro a b h
      change a + b = n + 1 at h
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro u v
      change HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) a b
          (n+1) h (u ⊗ₜ[ℤ] v) =
        tensorContractionChain m n ((tensorChains (simplexSpace m)).d (n+1) n
          (HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) a b
            (n+1) h (u ⊗ₜ[ℤ] v))) +
        (tensorChains (simplexSpace m)).d (n+1+1) (n+1) (tensorContractionChain m (n+1)
          (HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) a b
            (n+1) h (u ⊗ₜ[ℤ] v))) +
        (HomologicalComplex.tensorHom (simplexProjector m) (simplexProjector m)).f (n+1)
          (HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) a b
            (n+1) h (u ⊗ₜ[ℤ] v))
      rcases a with _ | a <;> rcases b with _ | b
      · omega
      · rw [tensor_d_tmul_zero_succ, tensorContractionChain_tmul, tensorContractionChain_tmul,
          map_add, tensor_d_tmul_succ_succ, tensor_d_tmul_zero_succ, tensorHom_tmul,
          simplexProjector_succ_apply, d_simplexCone_zero, d_simplexCone_succ]
        simp only [TensorProduct.tmul_zero, map_zero, add_zero,
          TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub, zero_add, pow_one, neg_one_zsmul]
        abel
      · rw [tensor_d_tmul_succ_zero, tensorContractionChain_tmul, tensorContractionChain_tmul,
          map_add, tensor_d_tmul_succ_zero, simplexProjector_d, tensorHom_tmul,
          simplexProjector_succ_apply, d_simplexCone_succ]
        simp only [TensorProduct.zero_tmul, map_zero, add_zero, TensorProduct.sub_tmul, map_sub]
        abel
      · rw [tensor_d_tmul_succ_succ, map_add, map_zsmul, tensorContractionChain_tmul,
          tensorContractionChain_tmul, tensorContractionChain_tmul, map_add,
          tensor_d_tmul_succ_succ, simplexProjector_d, tensorHom_tmul,
          simplexProjector_succ_apply, d_simplexCone_succ]
        simp only [TensorProduct.zero_tmul, map_zero, add_zero, TensorProduct.sub_tmul, map_sub]
        rw [pow_succ (-1 : ℤ) (a+1), mul_neg_one, neg_zsmul]
        abel

theorem simplexTensorContraction_tmul (m p q : ℕ)
    (a : (chains (simplexSpace m)).X p) (b : (chains (simplexSpace m)).X q) :
    (simplexTensorContraction m).hom (p+q) (p+q+1)
      (HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) p q (p+q) rfl
        (a ⊗ₜ[ℤ] b)) =
      HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) (p+1) q (p+q+1)
        (by omega) ((simplexCone m p a) ⊗ₜ[ℤ] b) +
      HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) p (q+1) (p+q+1)
        (by omega) (((simplexProjector m).f p a) ⊗ₜ[ℤ] (simplexCone m q b)) := by
  have hh : (simplexTensorContraction m).hom (p+q) (p+q+1) =
      tensorContractionChain m (p+q) ≫ eqToHom rfl := dif_pos rfl
  rw [hh, eqToHom_refl, Category.comp_id]
  exact tensorContractionChain_tmul m (p+q) p q rfl a b

/-- The tensor contraction is an honest contraction on cycles of positive degree: the projection
`P ⊗ P` vanishes in positive degree. -/
theorem tensorHom_simplexProjector_succ (m n : ℕ) (w : (tensorChains (simplexSpace m)).X (n+1)) :
    (HomologicalComplex.tensorHom (simplexProjector m) (simplexProjector m)).f (n+1) w = 0 := by
  have key : (HomologicalComplex.tensorHom (simplexProjector m) (simplexProjector m)).f (n+1) = 0 := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro a b h
    change a + b = n + 1 at h
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro u v
    rw [Limits.comp_zero]
    change (HomologicalComplex.tensorHom (simplexProjector m) (simplexProjector m)).f (n+1)
      (HomologicalComplex.ιTensorObj (chains (simplexSpace m)) (chains (simplexSpace m)) a b (n+1) h
        (u ⊗ₜ[ℤ] v)) = 0
    rw [tensorHom_tmul]
    rcases a with _ | a
    · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨n, by omega⟩
      rw [simplexProjector_succ_apply, TensorProduct.tmul_zero, map_zero]
    · rw [simplexProjector_succ_apply, TensorProduct.zero_tmul, map_zero]
  rw [key]; rfl

/-- A positive-degree cycle `z` of the tensor square of `C(Δᵐ)` is the boundary of its
contraction. -/
theorem d_simplexTensorContraction (m n : ℕ) (z : (tensorChains (simplexSpace m)).X (n+1))
    (hz : (tensorChains (simplexSpace m)).d (n+1) n z = 0) :
    (tensorChains (simplexSpace m)).d (n+2) (n+1) ((simplexTensorContraction m).hom (n+1) (n+2) z) = z := by
  have h := ConcreteCategory.congr_hom ((simplexTensorContraction m).comm (n+1)) z
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
  change z = (simplexTensorContraction m).hom n (n+1) ((tensorChains (simplexSpace m)).d (n+1) n z) +
    (tensorChains (simplexSpace m)).d (n+2) (n+1) ((simplexTensorContraction m).hom (n+1) (n+2) z) +
    (HomologicalComplex.tensorHom (simplexProjector m) (simplexProjector m)).f (n+1) z at h
  rw [hz, map_zero, zero_add, tensorHom_simplexProjector_succ, add_zero] at h
  exact h.symm

/-! ## The natural homotopy between the diagonal and the switched diagonal -/

section DiagonalHomotopy

/-- The singular chain map of a continuous map. -/
abbrev chainsMap {X Y : TopCat.{0}} (f : X ⟶ Y) : chains X ⟶ chains Y :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f

/-- The identity simplex of `Δⁿ` as a chain. -/
abbrev identitySimplex (n : ℕ) : (chains (simplexSpace n)).X n :=
  TopCat.SingularSmallChains.simplexChain (simplexSpace n) n (ContinuousMap.id _)

/-- The components `Kₙ : Cₙ(X) → (C(X) ⊗ C(X))ₙ₊₁` of the homotopy `D ≃ τ D`, defined on all
spaces at once by recursion on `n`: `K₀ = 0` and `Kₙ₊₁(σ) = (σ# ⊗ σ#)(h zₙ₊₁)` with
`zₙ₊₁ = (D - τD)(ιₙ₊₁) - Kₙ(∂ιₙ₊₁)` on the identity simplex of `Δⁿ⁺¹`. -/
def diagonalHomotopyChain : (n : ℕ) → (X : TopCat.{0}) → ((chains X).X n →ₗ[ℤ] (tensorChains X).X (n+1))
  | 0, _ => 0
  | n+1, X => TopCat.SingularSmallChains.chainLift X (n+1) (fun σ =>
      (HomologicalComplex.tensorHom (chainsMap (TopCat.ofHom σ)) (chainsMap (TopCat.ofHom σ))).f (n+2)
        ((simplexTensorContraction (n+1)).hom (n+1) (n+2)
          (((tensorDiagonal (simplexSpace (n+1))).f (n+1) (identitySimplex (n+1))) -
           ((tensorDiagonal (simplexSpace (n+1)) ≫ tensorSwap (simplexSpace (n+1))).f (n+1)
              (identitySimplex (n+1))) -
           diagonalHomotopyChain n (simplexSpace (n+1))
             ((chains (simplexSpace (n+1))).d (n+1) n (identitySimplex (n+1))))))

theorem diagonalHomotopyChain_simplex (n : ℕ) (X : TopCat.{0})
    (σ : TopCat.SingularSmallChains.SingularSimplex X (n+1)) :
    diagonalHomotopyChain (n+1) X (TopCat.SingularSmallChains.simplexChain X (n+1) σ) =
      (HomologicalComplex.tensorHom (chainsMap (TopCat.ofHom σ)) (chainsMap (TopCat.ofHom σ))).f (n+2)
        ((simplexTensorContraction (n+1)).hom (n+1) (n+2)
          (((tensorDiagonal (simplexSpace (n+1))).f (n+1) (identitySimplex (n+1))) -
           ((tensorDiagonal (simplexSpace (n+1)) ≫ tensorSwap (simplexSpace (n+1))).f (n+1)
              (identitySimplex (n+1))) -
           diagonalHomotopyChain n (simplexSpace (n+1))
             ((chains (simplexSpace (n+1))).d (n+1) n (identitySimplex (n+1))))) :=
  TopCat.SingularSmallChains.chainLift_simplex X (n+1) _ σ

/-- Tensor squares of chain maps compose. -/
theorem tensorHom_tensorHom_apply {X Y Z : TopCat.{0}} (f : chains X ⟶ chains Y)
    (g : chains Y ⟶ chains Z) (n : ℕ) (w : (tensorChains X).X n) :
    (HomologicalComplex.tensorHom g g).f n ((HomologicalComplex.tensorHom f f).f n w) =
      (HomologicalComplex.tensorHom (f ≫ g) (f ≫ g)).f n w := by
  have key : (HomologicalComplex.tensorHom f f).f n ≫ (HomologicalComplex.tensorHom g g).f n =
      (HomologicalComplex.tensorHom (f ≫ g) (f ≫ g)).f n := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro a b h
    change a + b = n at h
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro u v
    change (HomologicalComplex.tensorHom g g).f n ((HomologicalComplex.tensorHom f f).f n
      (HomologicalComplex.ιTensorObj (chains X) (chains X) a b n h (u ⊗ₜ[ℤ] v))) =
      (HomologicalComplex.tensorHom (f ≫ g) (f ≫ g)).f n
        (HomologicalComplex.ιTensorObj (chains X) (chains X) a b n h (u ⊗ₜ[ℤ] v))
    rw [tensorHom_tmul, tensorHom_tmul, tensorHom_tmul]
    rfl
  exact ConcreteCategory.congr_hom key w

/-- The diagonal is natural, elementwise. -/
theorem tensorDiagonal_natural_apply {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (c : (chains X).X n) :
    (HomologicalComplex.tensorHom (chainsMap f) (chainsMap f)).f n ((tensorDiagonal X).f n c) =
      (tensorDiagonal Y).f n ((chainsMap f).f n c) := by
  have h := congrArg (fun φ => φ.f n) (tensorDiagonal_natural f)
  exact (ConcreteCategory.congr_hom h c).symm

/-- The homotopy components are natural. -/
theorem diagonalHomotopyChain_natural (n : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) (c : (chains X).X n) :
    (HomologicalComplex.tensorHom (chainsMap f) (chainsMap f)).f (n+1) (diagonalHomotopyChain n X c) =
      diagonalHomotopyChain n Y ((chainsMap f).f n c) := by
  rcases n with _ | n
  · change (HomologicalComplex.tensorHom (chainsMap f) (chainsMap f)).f 1 0 = 0
    exact map_zero _
  · have key : ((HomologicalComplex.tensorHom (chainsMap f) (chainsMap f)).f (n+2)).hom.comp
        (diagonalHomotopyChain (n+1) X) =
        (diagonalHomotopyChain (n+1) Y).comp ((chainsMap f).f (n+1)).hom := by
      refine TopCat.SingularSmallChains.chainMap_ext X (n+1) fun σ => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, diagonalHomotopyChain_simplex]
      erw [chainMap_simplexChain]
      rw [diagonalHomotopyChain_simplex]
      erw [tensorHom_tensorHom_apply]
      rw [← CategoryTheory.Functor.map_comp]
      rfl
    exact LinearMap.congr_fun key c

/-- In degree zero the diagonal is symmetric: both faces of a point are the point. -/
theorem swap_diagonal_zero (X : TopCat.{0}) (c : (chains X).X 0) :
    (tensorSwap X).f 0 ((tensorDiagonal X).f 0 c) = (tensorDiagonal X).f 0 c := by
  have key : ((tensorSwap X).f 0).hom.comp (diagonalChain X 0) = diagonalChain X 0 := by
    refine TopCat.SingularSmallChains.chainMap_ext X 0 fun σ => ?_
    rw [LinearMap.comp_apply, diagonalChain_simplex, diagonalSimplex, Fin.sum_univ_one]
    have hfb : SingularCapProduct.frontFace 0 0 0 rfl = SingularCapProduct.backFace 0 0 0 rfl := by
      unfold SingularCapProduct.frontFace SingularCapProduct.backFace
      congr 1
      funext i
      apply Fin.ext
      simp only [SingularCapProduct.val_frontFun, SingularCapProduct.val_backFun]
      have := i.isLt
      omega
    change swapChain X 0 (HomologicalComplex.ιTensorObj (chains X) (chains X) 0 0 0 rfl
        (TopCat.SingularSmallChains.simplexChain X 0 (σ.comp (SingularCapProduct.frontFace 0 0 0 rfl))
          ⊗ₜ[ℤ] TopCat.SingularSmallChains.simplexChain X 0
            (σ.comp (SingularCapProduct.backFace 0 0 0 rfl)))) =
      HomologicalComplex.ιTensorObj (chains X) (chains X) 0 0 0 rfl
        (TopCat.SingularSmallChains.simplexChain X 0 (σ.comp (SingularCapProduct.frontFace 0 0 0 rfl))
          ⊗ₜ[ℤ] TopCat.SingularSmallChains.simplexChain X 0
            (σ.comp (SingularCapProduct.backFace 0 0 0 rfl)))
    rw [swapChain_tmul, hfb, mul_zero, pow_zero, one_zsmul]
  exact LinearMap.congr_fun key c

/-- The defining residual `(D - τD)(c) - Kₙ(∂c)` is a cycle, given the homotopy identity one
degree lower. -/
theorem diagonal_residual_cycle (n : ℕ) (X : TopCat.{0})
    (hprev : ∀ c : (chains X).X n, (tensorChains X).d (n+1) n (diagonalHomotopyChain n X c) =
      (tensorDiagonal X).f n c - (tensorDiagonal X ≫ tensorSwap X).f n c -
        (match n with
          | 0 => 0
          | k + 1 => diagonalHomotopyChain k X ((chains X).d (k+1) k c)))
    (c : (chains X).X (n+1)) :
    (tensorChains X).d (n+1) n ((tensorDiagonal X).f (n+1) c -
      (tensorDiagonal X ≫ tensorSwap X).f (n+1) c -
        diagonalHomotopyChain n X ((chains X).d (n+1) n c)) = 0 := by
  rw [map_sub, map_sub, hprev]
  have hD := ConcreteCategory.congr_hom ((tensorDiagonal X).comm (n+1) n) c
  have hDτ := ConcreteCategory.congr_hom ((tensorDiagonal X ≫ tensorSwap X).comm (n+1) n) c
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hD hDτ
  rw [hD, hDτ]
  rcases n with _ | n
  · simp
  · have hdd : (chains X).d (n+1) n ((chains X).d (n+1+1) (n+1) c) = 0 := by
      rw [← ConcreteCategory.comp_apply, (chains X).d_comp_d]; rfl
    change _ - _ - (_ - _ - diagonalHomotopyChain n X ((chains X).d (n+1) n
      ((chains X).d (n+1+1) (n+1) c))) = 0
    rw [hdd, map_zero, sub_zero, sub_self]

/-- The chain map of a singular simplex sends the identity simplex to that simplex. -/
theorem chainsMap_identitySimplex {X : TopCat.{0}} (n : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex X n) :
    (chainsMap (TopCat.ofHom σ)).f n (identitySimplex n) =
      TopCat.SingularSmallChains.simplexChain X n σ := by
  erw [chainMap_simplexChain]
  rfl

/-- The homotopy identity in degree `n + 1`, once the residual on the identity simplex of
`Δⁿ⁺¹` is known to be a cycle. -/
theorem diagonalHomotopy_identity_of_cycle (n : ℕ)
    (hz : (tensorChains (simplexSpace (n+1))).d (n+1) n
      ((tensorDiagonal (simplexSpace (n+1))).f (n+1) (identitySimplex (n+1)) -
        (tensorDiagonal (simplexSpace (n+1)) ≫ tensorSwap (simplexSpace (n+1))).f (n+1)
          (identitySimplex (n+1)) -
        diagonalHomotopyChain n (simplexSpace (n+1))
          ((chains (simplexSpace (n+1))).d (n+1) n (identitySimplex (n+1)))) = 0)
    (X : TopCat.{0}) (c : (chains X).X (n+1)) :
    (tensorChains X).d (n+1+1) (n+1) (diagonalHomotopyChain (n+1) X c) =
      (tensorDiagonal X).f (n+1) c - (tensorDiagonal X ≫ tensorSwap X).f (n+1) c -
        diagonalHomotopyChain n X ((chains X).d (n+1) n c) := by
  have key : ((tensorChains X).d (n+2) (n+1)).hom.comp (diagonalHomotopyChain (n+1) X) =
      ((tensorDiagonal X).f (n+1)).hom - ((tensorDiagonal X ≫ tensorSwap X).f (n+1)).hom -
        (diagonalHomotopyChain n X).comp ((chains X).d (n+1) n).hom := by
    refine TopCat.SingularSmallChains.chainMap_ext X (n+1) fun σ => ?_
    rw [LinearMap.comp_apply, diagonalHomotopyChain_simplex]
    have hT := ConcreteCategory.congr_hom ((HomologicalComplex.tensorHom (chainsMap (TopCat.ofHom σ))
      (chainsMap (TopCat.ofHom σ))).comm (n+2) (n+1))
      ((simplexTensorContraction (n+1)).hom (n+1) (n+2)
          (((tensorDiagonal (simplexSpace (n+1))).f (n+1) (identitySimplex (n+1))) -
           ((tensorDiagonal (simplexSpace (n+1)) ≫ tensorSwap (simplexSpace (n+1))).f (n+1)
              (identitySimplex (n+1))) -
           diagonalHomotopyChain n (simplexSpace (n+1))
             ((chains (simplexSpace (n+1))).d (n+1) n (identitySimplex (n+1)))))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hT
    rw [hT, d_simplexTensorContraction _ _ _ hz, map_sub, map_sub, tensorDiagonal_natural_apply,
      HomologicalComplex.comp_f, ConcreteCategory.comp_apply, tensorSwap_natural,
      tensorDiagonal_natural_apply, diagonalHomotopyChain_natural]
    have hd := ConcreteCategory.congr_hom ((chainsMap (TopCat.ofHom σ)).comm (n+1) n)
      (identitySimplex (n+1))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hd
    rw [← hd, chainsMap_identitySimplex]
    rfl
  exact LinearMap.congr_fun key c

/-- The homotopy identity `d Kₙ₊₁ + Kₙ ∂ = D - τ D` in degree `n + 1`. -/
theorem diagonalHomotopy_identity (n : ℕ) (X : TopCat.{0}) (c : (chains X).X (n+1)) :
    (tensorChains X).d (n+1+1) (n+1) (diagonalHomotopyChain (n+1) X c) =
      (tensorDiagonal X).f (n+1) c - (tensorDiagonal X ≫ tensorSwap X).f (n+1) c -
        diagonalHomotopyChain n X ((chains X).d (n+1) n c) := by
  induction n generalizing X with
  | zero =>
    refine diagonalHomotopy_identity_of_cycle 0 ?_ X c
    refine diagonal_residual_cycle 0 _ (fun c' => ?_) _
    change (tensorChains _).d 1 0 0 = _ - _ - 0
    rw [map_zero, sub_zero, HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
      swap_diagonal_zero, sub_self]
  | succ n ih =>
    exact diagonalHomotopy_identity_of_cycle (n+1)
      (diagonal_residual_cycle (n+1) _ (fun c' => ih _ c') _) X c

/-- The natural chain homotopy between the diagonal `D` and the switched diagonal `τ D`. -/
def tensorDiagonalHomotopy (X : TopCat.{0}) :
    Homotopy (tensorDiagonal X) (tensorDiagonal X ≫ tensorSwap X) where
  hom i j := if h : i + 1 = j then ModuleCat.ofHom (diagonalHomotopyChain i X) ≫ eqToHom (by rw [h])
    else 0
  zero i j hij := dif_neg (fun h => hij h)
  comm n := by
    rcases n with _ | n
    · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, zero_add]
      ext c
      change (tensorDiagonal X).f 0 c = (tensorChains X).d 1 0 0 + (tensorSwap X).f 0
        ((tensorDiagonal X).f 0 c)
      rw [map_zero, zero_add, swap_diagonal_zero]
    · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, dif_pos rfl]
      ext c
      change (tensorDiagonal X).f (n+1) c = diagonalHomotopyChain n X ((chains X).d (n+1) n c) +
        (tensorChains X).d (n+1+1) (n+1) (diagonalHomotopyChain (n+1) X c) +
        (tensorDiagonal X ≫ tensorSwap X).f (n+1) c
      rw [diagonalHomotopy_identity]
      abel

theorem tensorDiagonalHomotopy_hom (X : TopCat.{0}) (n : ℕ) (c : (chains X).X n) :
    (tensorDiagonalHomotopy X).hom n (n+1) c = diagonalHomotopyChain n X c := by
  have hh : (tensorDiagonalHomotopy X).hom n (n+1) =
      ModuleCat.ofHom (diagonalHomotopyChain n X) ≫ eqToHom rfl := dif_pos rfl
  rw [hh, eqToHom_refl, Category.comp_id]
  rfl

theorem tensorDiagonalHomotopy_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (i j : ℕ) :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f).f i) ≫
      (tensorDiagonalHomotopy Y).hom i j =
    (tensorDiagonalHomotopy X).hom i j ≫
      (HomologicalComplex.tensorHom
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f)
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f)).f j := by
  by_cases h : i + 1 = j
  · subst h
    ext c
    change (tensorDiagonalHomotopy Y).hom i (i+1) ((chainsMap f).f i c) =
      (HomologicalComplex.tensorHom (chainsMap f) (chainsMap f)).f (i+1)
        ((tensorDiagonalHomotopy X).hom i (i+1) c)
    rw [tensorDiagonalHomotopy_hom, tensorDiagonalHomotopy_hom, diagonalHomotopyChain_natural]
  · rw [(tensorDiagonalHomotopy Y).zero i j (fun h' => h h'),
      (tensorDiagonalHomotopy X).zero i j (fun h' => h h'), Limits.comp_zero, Limits.zero_comp]

theorem tensorDiagonalHomotopy_zero (X : TopCat.{0}) : (tensorDiagonalHomotopy X).hom 0 1 = 0 := by
  ext c
  rw [tensorDiagonalHomotopy_hom]
  rfl

theorem tensorDiagonalHomotopy_simplex (X : TopCat.{0}) (n : ℕ)
    (σ : TopCat.SingularSmallChains.SingularSimplex X (n+1)) :
    (tensorDiagonalHomotopy X).hom (n+1) (n+2) (TopCat.SingularSmallChains.simplexChain X (n+1) σ) =
      (HomologicalComplex.tensorHom
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom σ))
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom σ))).f (n+2)
        ((simplexTensorContraction (n+1)).hom (n+1) (n+2)
          (((tensorDiagonal (simplexSpace (n+1))).f (n+1)
            (TopCat.SingularSmallChains.simplexChain (simplexSpace (n+1)) (n+1) (ContinuousMap.id _))) -
           ((tensorDiagonal (simplexSpace (n+1)) ≫ tensorSwap (simplexSpace (n+1))).f (n+1)
            (TopCat.SingularSmallChains.simplexChain (simplexSpace (n+1)) (n+1) (ContinuousMap.id _))) -
           ((tensorDiagonalHomotopy (simplexSpace (n+1))).hom n (n+1)
            ((chains (simplexSpace (n+1))).d (n+1) n
              (TopCat.SingularSmallChains.simplexChain (simplexSpace (n+1)) (n+1) (ContinuousMap.id _)))))) := by
  rw [tensorDiagonalHomotopy_hom, tensorDiagonalHomotopy_hom]
  exact diagonalHomotopyChain_simplex n X σ

end DiagonalHomotopy

/-! ## Graded commutativity -/

section GradedCommutativity

open MonoidalCategory

variable (X : TopCat.{0})

/-- Evaluating a pair of cochains on a switched element is evaluating the switched pair, up to
the sign `(-1)^{pq}`. -/
theorem tensorEval_swap (p q n : ℕ)
    (a : SingularCapProduct.Cochain X p) (b : SingularCapProduct.Cochain X q)
    (w : (tensorChains X).X n) :
    tensorEval X p q n a b ((tensorSwap X).f n w) = (-1 : ℤ)^(p*q) * tensorEval X q p n b a w := by
  have key : (tensorEval X p q n a b).comp ((tensorSwap X).f n).hom =
      (-1 : ℤ)^(p*q) • tensorEval X q p n b a := by
    apply tensorChains_linearMap_ext
    intro i j hij u v
    rw [LinearMap.comp_apply, LinearMap.smul_apply]
    change tensorEval X p q n a b (swapChain X n
      (HomologicalComplex.ιTensorObj (chains X) (chains X) i j n hij (u ⊗ₜ[ℤ] v))) = _
    rw [swapChain_tmul, map_zsmul, tensorEval_tmul, tensorEval_tmul, smul_eq_mul, smul_eq_mul]
    by_cases hi : i = q
    · subst hi
      by_cases hj : j = p
      · subst hj
        simp only [dite_true]
        rw [mul_comm i j]
        ring
      · simp [hj]
    · simp [hi]
  exact LinearMap.congr_fun key w

/-- Evaluation against a zero first cochain vanishes. -/
theorem tensorEval_zero_left (p q n : ℕ) (b : SingularCapProduct.Cochain X q)
    (w : (tensorChains X).X n) : tensorEval X p q n 0 b w = 0 := by
  have key : tensorEval X p q n 0 b = 0 := by
    apply tensorChains_linearMap_ext
    intro i j hij u v
    rw [tensorEval_tmul]
    split_ifs <;> simp
  rw [key]; rfl

/-- Evaluation against a zero second cochain vanishes. -/
theorem tensorEval_zero_right (p q n : ℕ) (a : SingularCapProduct.Cochain X p)
    (w : (tensorChains X).X n) : tensorEval X p q n a 0 w = 0 := by
  have key : tensorEval X p q n a 0 = 0 := by
    apply tensorChains_linearMap_ext
    intro i j hij u v
    rw [tensorEval_tmul]
    split_ifs <;> simp
  rw [key]; rfl

/-- A transported cup product of cochains is the linear cup product in the target degree. -/
theorem toCochain_cast_cupCochain {p q n : ℕ} (h : p + q = n)
    (a : Cochains X (AddCommGrpCat.of ℤ) p) (b : Cochains X (AddCommGrpCat.of ℤ) q) :
    SingularCapProduct.toCochain n (h ▸ cupCochain X p q a b) =
      SingularCapProduct.cupChain p q n h (SingularCapProduct.toCochain p a)
        (SingularCapProduct.toCochain q b) := by
  subst h
  exact cupCochain_toCochain X p q a b

/-- The cochain-level graded commutativity: `a ∪ b - (-1)^{pq} b ∪ a = δ(F K)`. -/
theorem graded_comm_classes (p q n : ℕ) (h : p + q = n) (h' : q + p = n)
    (φ : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) p)
    (ψ : CochainCocycle.Cocycle (complex X (AddCommGrpCat.of ℤ)) q) :
    CochainCocycle.cocycleClass _ n (h ▸ cupCocycleOf X p q φ ψ) =
      (-1 : ℤ)^(p*q) • CochainCocycle.cocycleClass _ n (h' ▸ cupCocycleOf X q p ψ φ) := by
  have ha : SingularCapProduct.coboundary p (SingularCapProduct.toCochain p φ.1) = 0 :=
    SingularCapProduct.coboundary_toCochain p φ
  have hb : SingularCapProduct.coboundary q (SingularCapProduct.toCochain q ψ.1) = 0 :=
    SingularCapProduct.coboundary_toCochain q ψ
  have hinj : ∀ k, Function.Injective (SingularCapProduct.toCochain (X := X) k) := fun k x y hxy => by
    rw [← SingularCapProduct.ofCochain_toCochain k x, hxy, SingularCapProduct.ofCochain_toCochain]
  have hv1 : ∀ c, SingularCapProduct.toCochain n (h ▸ cupCocycleOf X p q φ ψ).1 c =
      SingularCapProduct.cupChain p q n h (SingularCapProduct.toCochain p φ.1)
        (SingularCapProduct.toCochain q ψ.1) c := fun c => by
    rw [cast_cocycle_val]
    exact LinearMap.congr_fun (toCochain_cast_cupCochain X h φ.1 ψ.1) c
  have hv2 : ∀ c, SingularCapProduct.toCochain n (h' ▸ cupCocycleOf X q p ψ φ).1 c =
      SingularCapProduct.cupChain q p n h' (SingularCapProduct.toCochain q ψ.1)
        (SingularCapProduct.toCochain p φ.1) c := fun c => by
    rw [cast_cocycle_val]
    exact LinearMap.congr_fun (toCochain_cast_cupCochain X h' ψ.1 φ.1) c
  rcases n with _ | k
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [mul_zero, pow_zero, one_zsmul]
    congr 1
    apply Subtype.ext
    apply hinj 0
    apply LinearMap.ext
    intro c
    rw [hv1, hv2]
    have hs := congrArg (tensorEval X 0 0 0 (SingularCapProduct.toCochain 0 φ.1)
      (SingularCapProduct.toCochain 0 ψ.1)) (swap_diagonal_zero X c)
    rw [tensorEval_swap, mul_zero, pow_zero, one_mul] at hs
    calc _ = tensorEval X 0 0 0 (SingularCapProduct.toCochain 0 φ.1)
          (SingularCapProduct.toCochain 0 ψ.1) ((tensorDiagonal X).f 0 c) :=
          (tensorEval_diagonalChain X 0 0 0 h _ _ c).symm
      _ = tensorEval X 0 0 0 (SingularCapProduct.toCochain 0 ψ.1)
          (SingularCapProduct.toCochain 0 φ.1) ((tensorDiagonal X).f 0 c) := hs.symm
      _ = _ := tensorEval_diagonalChain X 0 0 0 h' _ _ c
  · rw [← map_zsmul, CochainCocycle.cocycleClass_eq_iff_succ]
    refine ⟨SingularCapProduct.ofCochain k ((tensorEval X p q (k+1)
      (SingularCapProduct.toCochain p φ.1) (SingularCapProduct.toCochain q ψ.1)).comp
        (diagonalHomotopyChain k X)), ?_⟩
    apply hinj (k+1)
    rw [SingularCapProduct.toCochain_d, SingularCapProduct.toCochain_ofCochain]
    apply LinearMap.ext
    intro c
    change tensorEval X p q (k+1) (SingularCapProduct.toCochain p φ.1)
        (SingularCapProduct.toCochain q ψ.1) (diagonalHomotopyChain k X ((chains X).d (k+1) k c)) =
      SingularCapProduct.toCochain (k+1) (h ▸ cupCocycleOf X p q φ ψ).1 c -
      (-1 : ℤ)^(p*q) * SingularCapProduct.toCochain (k+1) (h' ▸ cupCocycleOf X q p ψ φ).1 c
    rw [hv1, hv2]
    have hid := congrArg (tensorEval X p q (k+1) (SingularCapProduct.toCochain p φ.1)
      (SingularCapProduct.toCochain q ψ.1)) (diagonalHomotopy_identity k X c)
    rw [tensorEval_d, ha, hb, tensorEval_zero_left, tensorEval_zero_right, mul_zero, add_zero,
      map_sub, map_sub] at hid
    have e3 : tensorEval X p q (k+1) (SingularCapProduct.toCochain p φ.1)
        (SingularCapProduct.toCochain q ψ.1) ((tensorDiagonal X ≫ tensorSwap X).f (k+1) c) =
        (-1 : ℤ)^(p*q) * tensorEval X q p (k+1) (SingularCapProduct.toCochain q ψ.1)
          (SingularCapProduct.toCochain p φ.1) ((tensorDiagonal X).f (k+1) c) :=
      tensorEval_swap X p q (k+1) _ _ _
    have e1 : tensorEval X p q (k+1) (SingularCapProduct.toCochain p φ.1)
        (SingularCapProduct.toCochain q ψ.1) ((tensorDiagonal X).f (k+1) c) =
        SingularCapProduct.cupChain p q (k+1) h (SingularCapProduct.toCochain p φ.1)
          (SingularCapProduct.toCochain q ψ.1) c :=
      tensorEval_diagonalChain X p q (k+1) h _ _ c
    have e2 : tensorEval X q p (k+1) (SingularCapProduct.toCochain q ψ.1)
        (SingularCapProduct.toCochain p φ.1) ((tensorDiagonal X).f (k+1) c) =
        SingularCapProduct.cupChain q p (k+1) h' (SingularCapProduct.toCochain q ψ.1)
          (SingularCapProduct.toCochain p φ.1) c :=
      tensorEval_diagonalChain X q p (k+1) h' _ _ c
    linear_combination hid + e1 - e3 - (-1 : ℤ)^(p*q) * e2

theorem cup_graded_comm (X : TopCat.{0}) (p q : ℕ) (a : Coh X p) (b : Coh X q) :
    DirectSum.of (fun r => Coh X r) (p+q) (cup X p q a b) =
      (-1 : ℤ)^(p*q) • DirectSum.of (fun r => Coh X r) (q+p) (cup X q p b a) := by
  obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ p a
  obtain ⟨ψ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ q b
  rw [cup_cocycleClass, cup_cocycleClass]
  have e : DirectSum.of (fun r => Coh X r) (q+p)
      (CochainCocycle.cocycleClass _ (q+p) (cupCocycleOf X q p ψ φ)) =
      DirectSum.of (fun r => Coh X r) (p+q)
        ((Nat.add_comm q p) ▸ CochainCocycle.cocycleClass _ (q+p) (cupCocycleOf X q p ψ φ)) :=
    DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (Nat.add_comm q p)
      (cast_coh_heq X (Nat.add_comm q p) _).symm)
  rw [e, cast_cocycleClass, ← map_zsmul]
  congr 1
  exact graded_comm_classes X p q (p+q) rfl (Nat.add_comm q p) φ ψ

end GradedCommutativity

end SingularIntegralCohomology
