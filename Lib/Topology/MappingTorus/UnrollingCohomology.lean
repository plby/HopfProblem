/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.Cohomology
import Lib.RepresentationTheory.CyclicIntegralAlgebra

/-!
# The product splitting and the unrolling of a periodic mapping torus

For `f^m = 1`, `m > 0`, the map `p : 𝕋 × X → M_f`, `p([t], x) = [m t, x]`, is well defined.
Cutting `𝕋 × X` at the `m` fibres `{[j/m]} × X` identifies `H^{r}(𝕋 × X, E_m)` with `m` copies
of `H^{r-1}(X)` through the positively oriented strips `(s, x) ↦ ([(j+s)/m], x)`; on the `j`-th
strip `p` is `[s, f^j x]`, so the relative pullback of `(c^*)⁻¹ S_X(v)` has coordinates
`(v, f^* v, …, (f^*)^{m-1} v)`, and forgetting the relative conditions sends `(v_j)` to
`t ∪ pr^*(∑ v_j)`. Hence `p^* J v = t ∪ pr^* (N v)` with `N = 1 + f^* + ⋯ + (f^*)^{m-1}`, and
`p^*` followed by the restriction to `{0} × X` is the restriction to the fibre.

For `f = 1` the Wang sequence splits by the projection, which gives the product decomposition
`H^{r}(𝕋 × X) = pr^* H^r(X) ⊕ t ∪ pr^* H^{r-1}(X)`.

## Main definitions and results

* `MappingTorusCohomology.timeClass`, `vertical`, `productEquiv`.
* `MappingTorusCohomology.unrolling`, `cuts`, `strip`, `stripsEquiv`, `strips_forget`.
* `MappingTorusCohomology.unrolling_strips`, `unrolling_connecting`, `unrolling_restriction`.
-/

noncomputable section
universe u v w
open CategoryTheory TopologicalSpace Opposite AlgebraicTopology Topology
open scoped BigOperators Matrix ContinuousMap
open SingularIntegralCohomology RelativeSingularCohomology

namespace MappingTorusCohomology

open SingularMayerVietoris RelativeSingularHomology CochainCocycle
open AlgebraicTopology.SingularCochains

/-- The product `𝕋 × X` of the circle with `X`. -/
abbrev circleProduct (X : Type) [TopologicalSpace X] := TopCat.of (MappingTorus.Circle × X)

/-- The time class `t = pr_𝕋^* e ∈ H^1(𝕋 × X)`. -/
def timeClass (X : Type) [TopologicalSpace X] : Coh (circleProduct X) 1 :=
    pullback (TopCat.ofHom ContinuousMap.fst) 1 circleGenerator

/-- The cup with the time class, `v ↦ t ∪ pr_X^* v`. -/
def vertical (X : Type) [TopologicalSpace X] (n : ℕ) :
    Coh (TopCat.of X) n →ₗ[ℤ] Coh (circleProduct X) (n+1) :=
  ((SingularCapProduct.cupProduct (MappingTorus.Circle × X) 1 n (n+1) (Nat.add_comm 1 n)
      (timeClass X)).toIntLinearMap).comp (pullback (TopCat.ofHom ContinuousMap.snd) n)

theorem vertical_apply (X : Type) [TopologicalSpace X] (n : ℕ) (v : Coh (TopCat.of X) n) :
    vertical X n v = (SingularCapProduct.cupProduct (MappingTorus.Circle × X) 1 n (n+1) (Nat.add_comm 1 n))
      (timeClass X) (pullback (TopCat.ofHom ContinuousMap.snd) n v) :=
  rfl

/-! ### Maps out of `𝕋 × X` -/

section CircleLift

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

/-- A function on `ℝ × X` of period one in the first variable, as a function on `𝕋 × X`. -/
def circleLift (g : ℝ → X → Z) (hg : ∀ (t : ℝ) (x : X) (k : ℤ), g (t + k) x = g t x) :
    MappingTorus.Circle × X → Z :=
  fun p => Quotient.liftOn' p.1 (fun t => g t p.2) (fun a b hab => by
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
    obtain ⟨k, hk⟩ := hab
    have hb : b = a + k := by
      rw [zsmul_eq_mul, mul_one] at hk
      linarith
    change g a p.2 = g b p.2
    rw [hb, hg])

theorem continuous_circleLift (g : ℝ → X → Z) (hg : ∀ (t : ℝ) (x : X) (k : ℤ), g (t + k) x = g t x)
    (hc : Continuous fun q : ℝ × X => g q.1 q.2) : Continuous (circleLift g hg) := by
  rw [← ((QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap
    (IsOpenQuotientMap.id (X := X))).continuous_comp_iff]
  exact hc

end CircleLift

/-! ### The unrolling map -/

section Unrolling

variable {X : Type} [TopologicalSpace X]

theorem mk_add_int (f : X ≃ₜ X) (t : ℝ) (n : ℤ) (x : X) :
    MappingTorus.mk f (t + n, x) = MappingTorus.mk f (t, (f ^ n) x) := by
  have h := MappingTorus.mk_deck f n (t, (f ^ n) x)
  rw [← h]
  congr 1
  change (t + n, x) = (t + n, (f ^ (-n)) ((f ^ n) x))
  rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
  rfl

theorem mk_nat (f : X ≃ₜ X) (j : ℕ) (x : X) :
    MappingTorus.mk f (j, x) = MappingTorus.mk f (0, (f ^ j) x) := by
  have h := mk_add_int f 0 j x
  rw [zero_add, zpow_natCast] at h
  exact_mod_cast h

theorem unrolling_wellDefined (f : X ≃ₜ X) (m : ℕ) (hf : f ^ m = 1) (t : ℝ) (x : X) (k : ℤ) :
    MappingTorus.mk f (m * (t + k), x) = MappingTorus.mk f (m * t, x) := by
  have h := mk_add_int f (m * t) (m * k) x
  rw [mul_add]
  push_cast at h
  rw [h, zpow_mul, zpow_natCast, hf, one_zpow]
  rfl

set_option linter.unusedVariables false in
/-- The unrolling `p([t], x) = [m t, x] : 𝕋 × X → M_f` for `f^m = 1`. -/
def unrolling {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m) (hf : f^m=1) :
    C(MappingTorus.Circle × X,MappingTorus.Torus f) :=
  ⟨circleLift (fun t x => MappingTorus.mk f (m * t, x)) (unrolling_wellDefined f m hf),
    continuous_circleLift _ _ ((MappingTorus.mk_continuous f).comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd))⟩

theorem unrolling_real {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m) (hf : f^m=1)
    (t : ℝ) (x : X) : unrolling f m hm hf ((t : MappingTorus.Circle),x) = MappingTorus.mk f (m*t,x) :=
  rfl

end Unrolling

/-- The norm `N = 1 + C + ⋯ + C^{m-1}`. -/
def norm {A : Type u} [AddCommGroup A] (C : A →ₗ[ℤ] A) (m : ℕ) : A →ₗ[ℤ] A :=
    CyclicIntegralAlgebra.powerNorm C m

/-- The `m` cut fibres `{[j/m]} × X` of `𝕋 × X`. -/
def cuts (X : Type) (m : ℕ) : Set (MappingTorus.Circle × X) :=
    {p | ∃ j : Fin m, p.1 = (((j.val : ℝ) / m : ℝ) : MappingTorus.Circle)}

set_option linter.unusedVariables false in
/-- The `j`-th positively oriented strip `(s, x) ↦ ([(j + s)/m], x)`. -/
def strip (X : Type) [TopologicalSpace X] (m : ℕ) (hm : 0 < m) (j : Fin m) :
    C(cylinder X,MappingTorus.Circle × X) :=
  ⟨fun p => ((((j.val + (p.1 : ℝ)) / m : ℝ) : MappingTorus.Circle), p.2),
    ((AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const _)).prodMk
      continuous_snd⟩

theorem strip_apply (X : Type) [TopologicalSpace X] (m : ℕ) (hm : 0 < m) (j : Fin m) (p : cylinder X) :
    strip X m hm j p = ((((j.val + (p.1 : ℝ)) / m : ℝ) : MappingTorus.Circle),p.2) :=
  rfl

theorem strip_endpoints (X : Type) [TopologicalSpace X] (m : ℕ) (hm : 0 < m) (j : Fin m) :
    Set.MapsTo (strip X m hm j) (endpoints X) (cuts X m) := by
  rintro ⟨t, x⟩ ht
  rcases ht with ht | ht
  · have ht' : t = 0 := ht
    subst ht'
    refine ⟨j, ?_⟩
    change ((((j.val : ℝ) + ((0 : unitInterval) : ℝ)) / m : ℝ) : MappingTorus.Circle) = _
    simp
  · have ht' : t = 1 := ht
    subst ht'
    change ∃ k : Fin m, ((((j.val : ℝ) + ((1 : unitInterval) : ℝ)) / m : ℝ) : MappingTorus.Circle) = _
    by_cases hj : j.val + 1 < m
    · refine ⟨⟨j.val + 1, hj⟩, ?_⟩
      simp
    · refine ⟨⟨0, hm⟩, ?_⟩
      have hjm : (j.val : ℝ) + 1 = m := by
        have : j.val + 1 = m := by omega
        exact_mod_cast this
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      simp only [Set.Icc.coe_one, hjm, div_self hm', Nat.cast_zero, zero_div]
      exact AddCircle.coe_period (1 : ℝ)

/-! ### The cut circle as a mapping torus of the cyclic shift -/

section Strips

variable {X : Type} [TopologicalSpace X]


/-- The cyclic shift `(j, x) ↦ (j + 1, x)` of `Fin m × X`. -/
def shiftHomeomorph (X : Type) [TopologicalSpace X] (m : ℕ) : (Fin m × X) ≃ₜ (Fin m × X) :=
  (finRotate m).toHomeomorphOfDiscrete.prodCongr (Homeomorph.refl X)

theorem shiftHomeomorph_apply (m : ℕ) (p : Fin m × X) :
    shiftHomeomorph X m p = (finRotate m p.1, p.2) := rfl

theorem finRotate_modEq (m : ℕ) (i : Fin m) :
    ((finRotate m i : ℕ) : ℤ) ≡ (i : ℤ) + 1 [ZMOD m] := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add]
  push_cast
  calc (((i : ℕ) : ℤ) + (((1 : Fin m) : ℕ) : ℤ)) % m ≡ ((i : ℕ) : ℤ) + (((1 : Fin m) : ℕ) : ℤ)
        [ZMOD m] := Int.mod_modEq _ _
    _ ≡ ((i : ℕ) : ℤ) + 1 [ZMOD m] := by
        apply Int.ModEq.add_left
        rw [Fin.val_one']
        push_cast
        exact Int.mod_modEq _ _

theorem shift_zpow_apply (m : ℕ) (n : ℤ) (p : Fin m × X) :
    ((shiftHomeomorph X m ^ n) p).2 = p.2 ∧
      ((((shiftHomeomorph X m ^ n) p).1 : ℕ) : ℤ) ≡ ((p.1 : ℕ) : ℤ) + n [ZMOD m] := by
  induction n using Int.induction_on generalizing p with
  | zero => exact ⟨rfl, by simp [Int.ModEq.refl]⟩
  | succ k ih =>
    rw [zpow_add_one, Homeomorph.mul_apply]
    obtain ⟨h1, h2⟩ := ih (shiftHomeomorph X m p)
    refine ⟨h1, ?_⟩
    refine h2.trans ?_
    rw [shiftHomeomorph_apply]
    have := finRotate_modEq m p.1
    push_cast
    calc ((finRotate m p.1 : ℕ) : ℤ) + k ≡ ((p.1 : ℕ) : ℤ) + 1 + k [ZMOD m] := this.add_right _
      _ = _ := by ring
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
    obtain ⟨h1, h2⟩ := ih ((shiftHomeomorph X m)⁻¹ p)
    have hq : shiftHomeomorph X m ((shiftHomeomorph X m)⁻¹ p) = p := by
      rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply]
    have h3 := finRotate_modEq m ((shiftHomeomorph X m)⁻¹ p).1
    have h4 : ((shiftHomeomorph X m)⁻¹ p).2 = p.2 := by
      conv_rhs => rw [← hq]
      rfl
    have h5 : ((finRotate m ((shiftHomeomorph X m)⁻¹ p).1 : ℕ) : ℤ) = ((p.1 : ℕ) : ℤ) := by
      conv_rhs => rw [← hq]
      rfl
    refine ⟨h1.trans h4, h2.trans ?_⟩
    rw [h5] at h3
    have h6 : ((((shiftHomeomorph X m)⁻¹ p).1 : ℕ) : ℤ) ≡ ((p.1 : ℕ) : ℤ) - 1 [ZMOD m] := by
      have := (h3.sub_right 1).symm
      simpa using this
    have h7 := h6.add_right (-(k : ℤ))
    have key : ((p.1 : ℕ) : ℤ) - 1 + -(k : ℤ) = ((p.1 : ℕ) : ℤ) + (-(k : ℤ) + -1) := by ring
    rw [key] at h7
    exact h7

theorem fin_eq_of_modEq {m : ℕ} {i j : Fin m} (h : ((i : ℕ) : ℤ) ≡ ((j : ℕ) : ℤ) [ZMOD m]) :
    i = j := by
  have hm : (0 : ℤ) < m := by have := i.pos; exact_mod_cast this
  apply Fin.ext
  have hi := Int.emod_eq_of_lt (Int.natCast_nonneg i.val) (by exact_mod_cast i.isLt : ((i : ℕ) : ℤ) < m)
  have hj := Int.emod_eq_of_lt (Int.natCast_nonneg j.val) (by exact_mod_cast j.isLt : ((j : ℕ) : ℤ) < m)
  have : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by
    rw [← hi, ← hj]
    exact h
  exact_mod_cast this

theorem shiftHomeomorph_pow (m : ℕ) : shiftHomeomorph X m ^ m = 1 := by
  ext p
  · obtain ⟨h1, h2⟩ := shift_zpow_apply (X := X) m m p
    rw [zpow_natCast] at h1 h2
    have h3 : ((((shiftHomeomorph X m ^ m) p).1 : ℕ) : ℤ) ≡ ((p.1 : ℕ) : ℤ) [ZMOD m] :=
      h2.trans (Int.add_modulus_modEq_iff.mpr (Int.ModEq.refl _))
    exact congrArg Fin.val (fin_eq_of_modEq h3)
  · obtain ⟨h1, h2⟩ := shift_zpow_apply (X := X) m m p
    rw [zpow_natCast] at h1
    exact h1

theorem shiftHomeomorph_zpow_zero (m : ℕ) (hm : 0 < m) (j : Fin m) (x : X) :
    (shiftHomeomorph X m ^ ((j : ℕ) : ℤ)) (⟨0, hm⟩, x) = (j, x) := by
  obtain ⟨h1, h2⟩ := shift_zpow_apply (X := X) m (j : ℕ) (⟨0, hm⟩, x)
  refine Prod.ext (fin_eq_of_modEq ?_) h1
  simpa using h2

/-- `[t, (j, x)] ↦ ([(t + j)/m], x)` on the mapping torus of the cyclic shift. -/
def shiftTorusToProduct (X : Type) [TopologicalSpace X] (m : ℕ) :
    C(MappingTorus.Torus (shiftHomeomorph X m), MappingTorus.Circle × X) where
  toFun := Quotient.lift
    (fun p : ℝ × (Fin m × X) => ((((p.1 + (p.2.1 : ℕ)) / m : ℝ) : MappingTorus.Circle), p.2.2))
    (by
      rintro p q ⟨n, rfl⟩
      obtain ⟨h1, h2⟩ := shift_zpow_apply (X := X) m (-n) p.2
      change _ = (((((p.1 + n) + ((((shiftHomeomorph X m) ^ (-n)) p.2).1 : ℕ)) / m : ℝ) :
        MappingTorus.Circle), (((shiftHomeomorph X m) ^ (-n)) p.2).2)
      refine Prod.ext ?_ h1.symm
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h2
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        exact absurd p.2.1.isLt (Nat.not_lt_zero _)
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [MappingTorus.circle_coe_eq_iff]
      refine ⟨-q, ?_⟩
      have hq' : ((((p.2.1 : ℕ) : ℤ) + -n - ((((shiftHomeomorph X m) ^ (-n)) p.2).1 : ℕ) : ℤ) : ℝ) =
          ((m * q : ℤ) : ℝ) := by rw [hq]
      push_cast at hq' ⊢
      field_simp
      linarith)
  continuous_toFun := by
    apply Continuous.quotient_lift
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_fst.add ((continuous_of_discreteTopology (f := fun j : Fin m => ((j : ℕ) : ℝ))).comp
        (continuous_fst.comp continuous_snd))).div_const _)

theorem shiftTorusToProduct_mk (m : ℕ) (t : ℝ) (j : Fin m) (x : X) :
    shiftTorusToProduct X m (MappingTorus.mk (shiftHomeomorph X m) (t, (j, x))) =
      ((((t + (j : ℕ)) / m : ℝ) : MappingTorus.Circle), x) :=
  rfl

/-- `([u], x) ↦ [m u, (0, x)]`, the inverse of `shiftTorusToProduct`. -/
def productToShiftTorus (X : Type) [TopologicalSpace X] (m : ℕ) (hm : 0 < m) :
    C(MappingTorus.Circle × X, MappingTorus.Torus (shiftHomeomorph X m)) :=
  (unrolling (shiftHomeomorph X m) m hm (shiftHomeomorph_pow m)).comp
    ((ContinuousMap.id _).prodMap ⟨fun x => ((⟨0, hm⟩ : Fin m), x), continuous_const.prodMk continuous_id⟩)

theorem productToShiftTorus_coe (m : ℕ) (hm : 0 < m) (u : ℝ) (x : X) :
    productToShiftTorus X m hm ((u : MappingTorus.Circle), x) =
      MappingTorus.mk (shiftHomeomorph X m) (m * u, (⟨0, hm⟩, x)) :=
  rfl

/-- The mapping torus of the cyclic shift of `Fin m × X` is `𝕋 × X`. -/
def shiftTorusHomeomorph (X : Type) [TopologicalSpace X] (m : ℕ) (hm : 0 < m) :
    MappingTorus.Torus (shiftHomeomorph X m) ≃ₜ MappingTorus.Circle × X where
  toFun := shiftTorusToProduct X m
  invFun := productToShiftTorus X m hm
  left_inv q := by
    obtain ⟨⟨t, j, x⟩, rfl⟩ := MappingTorus.mk_surjective _ q
    rw [shiftTorusToProduct_mk, productToShiftTorus_coe]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [mul_div_cancel₀ _ hm']
    have h := mk_add_int (shiftHomeomorph X m) t ((j : ℕ) : ℤ) (⟨0, hm⟩, x)
    push_cast at h
    rw [h, shiftHomeomorph_zpow_zero]
  right_inv c := by
    obtain ⟨u, x⟩ := c
    induction u using QuotientAddGroup.induction_on with
    | H u =>
      rw [productToShiftTorus_coe, shiftTorusToProduct_mk]
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      simp only [Nat.cast_zero, add_zero, mul_div_cancel_left₀ _ hm']
  continuous_toFun := (shiftTorusToProduct X m).continuous
  continuous_invFun := (productToShiftTorus X m hm).continuous

/-! ### Cohomology of a finite disjoint union -/

attribute [local instance] Coproduct.singularChainsFiniteBiproducts

theorem dualMap_sum {ι : Type} (s : Finset ι) {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : ι → (K ⟶ L)) : dualMap intCoeff (∑ i ∈ s, f i) = ∑ i ∈ s, dualMap intCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, dualMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dualMap_add, ih]

theorem cohomologyHom_sum {ι : Type} (s : Finset ι) {K L : CochainComplex AddCommGrpCat.{0} ℕ}
    (f : ι → (K ⟶ L)) (n : ℕ) :
    CohomologyLongExact.cohomologyHom (∑ i ∈ s, f i) n =
      ∑ i ∈ s, CohomologyLongExact.cohomologyHom (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, cohomologyHom_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cohomologyHom_add, ih]

/-- The restrictions out of the cohomology of the dual of a finite biproduct are jointly
bijective. -/
theorem dualBiproduct_bijective {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : ι → ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :
    Function.Bijective (fun x : (dualComplex intCoeff (⨁ K)).homology n => fun i =>
      CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biproduct.ι K i)) n x) := by
  have hus : ∀ (i k : ι) (b : (dualComplex intCoeff (K k)).homology n),
      CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biproduct.ι K i)) n
        (CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biproduct.π K k)) n b) =
      if h : k = i then h ▸ b else 0 := by
    intro i k b
    rw [← cohomologyHom_comp_apply, ← dualMap_comp]
    split_ifs with h
    · subst h
      rw [Limits.biproduct.ι_π_self, dualMap_id, cohomologyHom_id]
      rfl
    · rw [Limits.biproduct.ι_π_ne _ (Ne.symm h), dualMap_zero, cohomologyHom_zero]
      rfl
  have htot : ∀ x : (dualComplex intCoeff (⨁ K)).homology n,
      ∑ k, CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biproduct.π K k)) n
        (CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biproduct.ι K k)) n x) = x := by
    intro x
    simp_rw [← cohomologyHom_comp_apply, ← dualMap_comp]
    rw [← AddMonoidHom.finsetSum_apply, ← cohomologyHom_sum, ← dualMap_sum, Limits.biproduct.total,
      dualMap_id, cohomologyHom_id]
    rfl
  constructor
  · intro x y hxy
    rw [← htot x, ← htot y]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrFun hxy k
    simp only at h
    rw [h]
  · intro a
    refine ⟨∑ k, CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biproduct.π K k)) n (a k), ?_⟩
    funext i
    simp only [map_sum, hus]
    rw [Finset.sum_eq_single i (fun k _ hk => dif_neg hk) (fun h => absurd (Finset.mem_univ i) h),
      dif_pos rfl]

/-- **Cohomology of a finite disjoint union**: the restrictions to the summands are jointly
bijective. -/
theorem sigma_cohomology_bijective {ι : Type} [Fintype ι] [DecidableEq ι] (Y : ι → Type)
    [∀ i, TopologicalSpace (Y i)] (n : ℕ) :
    Function.Bijective (fun z : Coh (TopCat.of (Σ i, Y i)) n => fun i =>
      pullback (TopCat.ofHom (Coproduct.sigmaInclusion Y i)) n z) := by
  have hiso : IsIso (dualMap intCoeff (Coproduct.sigmaChainComplexMap Y)) := by
    have : IsIso (Coproduct.sigmaChainComplexMap Y) := (Coproduct.sigmaChainComplexIso Y).isIso_hom
    infer_instance
  have hφ : Function.Bijective (CohomologyLongExact.cohomologyHom
      (dualMap intCoeff (Coproduct.sigmaChainComplexMap Y)) n) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hcomp := (dualBiproduct_bijective (fun i => SingularChains.singularComplex (Y i)) n).comp hφ
  have heq : (fun z : (dualComplex intCoeff (SingularChains.singularComplex (Σ i, Y i))).homology n =>
      fun i => CohomologyLongExact.cohomologyHom (dualMap intCoeff (SingularChains.singularChainMap
        (Coproduct.sigmaInclusion Y i))) n z) =
      (fun x : (dualComplex intCoeff (⨁ fun i => SingularChains.singularComplex (Y i))).homology n =>
        fun i => CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biproduct.ι
          (fun i => SingularChains.singularComplex (Y i)) i)) n x) ∘
        CohomologyLongExact.cohomologyHom (dualMap intCoeff (Coproduct.sigmaChainComplexMap Y)) n := by
    funext z i
    simp only [Function.comp_apply]
    rw [← cohomologyHom_comp_apply, ← dualMap_comp, Coproduct.sigmaChainComplexMap_inclusion]
  show Function.Bijective (fun z : (dualComplex intCoeff
      (SingularChains.singularComplex (Σ i, Y i))).homology n =>
      fun i => CohomologyLongExact.cohomologyHom (dualMap intCoeff (SingularChains.singularChainMap
        (Coproduct.sigmaInclusion Y i))) n z)
  rw [heq]
  exact hcomp

/-- `Σ j : Fin m, X` is `Fin m × X`. -/
def sigmaFinHomeomorph (X : Type) [TopologicalSpace X] (m : ℕ) : (Σ _ : Fin m, X) ≃ₜ Fin m × X where
  toFun p := (p.1, p.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ => continuous_const.prodMk continuous_id
  continuous_invFun := continuous_prod_of_discrete_left.mpr fun j =>
    (continuous_sigmaMk (σ := fun _ : Fin m => X) (i := j))

/-- The inclusion `x ↦ (j, x)` of the `j`-th copy of `X`. -/
def finInclusion (X : Type) [TopologicalSpace X] {m : ℕ} (j : Fin m) : C(X, Fin m × X) :=
  ⟨fun x => (j, x), continuous_const.prodMk continuous_id⟩

theorem finProd_cohomology_bijective (m n : ℕ) :
    Function.Bijective (fun z : Coh (TopCat.of (Fin m × X)) n => fun j =>
      pullback (TopCat.ofHom (finInclusion X j)) n z) := by
  have h := (sigma_cohomology_bijective (fun _ : Fin m => X) n).comp
    (pullback_homeomorph_bijective (sigmaFinHomeomorph X m) n)
  have heq : (fun z : Coh (TopCat.of (Fin m × X)) n => fun j =>
      pullback (TopCat.ofHom (finInclusion X j)) n z) =
      (fun z : Coh (TopCat.of (Σ _ : Fin m, X)) n => fun j =>
        pullback (TopCat.ofHom (Coproduct.sigmaInclusion (fun _ : Fin m => X) j)) n z) ∘
        pullback (TopCat.ofHom ((sigmaFinHomeomorph X m : (Σ _ : Fin m, X) ≃ₜ Fin m × X) :
          C(Σ _ : Fin m, X, Fin m × X))) n := by
    funext z j
    simp only [Function.comp_apply]
    rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
    congr 2
  rw [heq]
  exact h

/-! ### The strips -/

theorem shiftTorus_fibre (m : ℕ) (hm : 0 < m) :
    Set.MapsTo (shiftTorusHomeomorph X m hm) (fibre (shiftHomeomorph X m)) (cuts X m) := by
  rintro _ ⟨⟨j, x⟩, rfl⟩
  refine ⟨j, ?_⟩
  change ((((0 : ℝ) + (j : ℕ)) / m : ℝ) : MappingTorus.Circle) = _
  rw [zero_add]

theorem shiftTorus_symm_cuts (m : ℕ) (hm : 0 < m) :
    Set.MapsTo (shiftTorusHomeomorph X m hm).symm (cuts X m) (fibre (shiftHomeomorph X m)) := by
  rintro ⟨c, x⟩ ⟨j, hj⟩
  change c = _ at hj
  subst hj
  refine ⟨(j, x), ?_⟩
  change MappingTorus.mk (shiftHomeomorph X m) (0, (j, x)) =
    productToShiftTorus X m hm (((((j : ℕ) : ℝ) / m : ℝ) : MappingTorus.Circle), x)
  rw [productToShiftTorus_coe]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_div_cancel₀ _ hm', mk_nat, ← zpow_natCast, shiftHomeomorph_zpow_zero]

theorem strip_eq (m : ℕ) (hm : 0 < m) (j : Fin m) :
    strip X m hm j = ((shiftTorusHomeomorph X m hm : MappingTorus.Torus (shiftHomeomorph X m) ≃ₜ _) :
      C(MappingTorus.Torus (shiftHomeomorph X m), MappingTorus.Circle × X)).comp
        ((cut (shiftHomeomorph X m)).comp (cylinderMap (finInclusion X j))) := by
  ext p
  · change ((((j : ℕ) + (p.1 : ℝ)) / m : ℝ) : MappingTorus.Circle) =
      ((((p.1 : ℝ) + (j : ℕ)) / m : ℝ) : MappingTorus.Circle)
    rw [add_comm]
  · rfl

theorem strips_bijective (m : ℕ) (hm : 0 < m) (n : ℕ) :
    Function.Bijective (fun v : RelativeCohomology (MappingTorus.Circle × X) (cuts X m) (n + 1) =>
      fun j : Fin m => (suspension X n).symm
        (relativeCohomologyMap (strip X m hm j) (strip_endpoints X m hm j) (n + 1) v)) := by
  have hΦ := relativeCohomologyMap_homeomorph_bijective (shiftTorusHomeomorph X m hm) (shiftTorus_fibre m hm)
    (shiftTorus_symm_cuts m hm) (n + 1)
  have hcomp := (finProd_cohomology_bijective (X := X) m n).comp
    ((suspension (Fin m × X) n).symm.bijective.comp ((cutEquiv (shiftHomeomorph X m) (n + 1)).bijective.comp hΦ))
  have heq : (fun v : RelativeCohomology (MappingTorus.Circle × X) (cuts X m) (n + 1) =>
      fun j : Fin m => (suspension X n).symm
        (relativeCohomologyMap (strip X m hm j) (strip_endpoints X m hm j) (n + 1) v)) =
      (fun z : Coh (TopCat.of (Fin m × X)) n => fun j =>
        pullback (TopCat.ofHom (finInclusion X j)) n z) ∘
      ((suspension (Fin m × X) n).symm ∘ ((cutEquiv (shiftHomeomorph X m) (n + 1)) ∘
        (relativeCohomologyMap ((shiftTorusHomeomorph X m hm : MappingTorus.Torus (shiftHomeomorph X m) ≃ₜ _) : C(MappingTorus.Torus (shiftHomeomorph X m), MappingTorus.Circle × X))
          (shiftTorus_fibre m hm) (n + 1)))) := by
    funext v j
    simp only [Function.comp_apply]
    apply (suspension X n).injective
    rw [LinearEquiv.apply_symm_apply, ← suspension_natural, LinearEquiv.apply_symm_apply,
      cutEquiv_apply]
    rw [relativeCohomologyMap_comp_apply (cut (shiftHomeomorph X m)) ((shiftTorusHomeomorph X m hm : MappingTorus.Torus (shiftHomeomorph X m) ≃ₜ _) : C(MappingTorus.Torus (shiftHomeomorph X m), MappingTorus.Circle × X))
        (cut_endpoints (shiftHomeomorph X m)) (shiftTorus_fibre m hm) ((shiftTorus_fibre m hm).comp (cut_endpoints (shiftHomeomorph X m))),
      relativeCohomologyMap_comp_apply (cylinderMap (finInclusion X j))
        (((shiftTorusHomeomorph X m hm : MappingTorus.Torus (shiftHomeomorph X m) ≃ₜ _) : C(MappingTorus.Torus (shiftHomeomorph X m), MappingTorus.Circle × X)).comp (cut (shiftHomeomorph X m)))
        (cylinderMap_endpoints (finInclusion X j))
        ((shiftTorus_fibre m hm).comp (cut_endpoints (shiftHomeomorph X m)))
        (((shiftTorus_fibre m hm).comp (cut_endpoints (shiftHomeomorph X m))).comp
          (cylinderMap_endpoints (finInclusion X j)))]
    exact DFunLike.congr_fun (relativeCohomologyMap_congr (strip_eq m hm j) _ _ (n + 1)) v
  rw [heq]
  exact hcomp

end Strips

/-- The strip coordinates `H^{n+1}(𝕋 × X, E_m) ≅ H^n(X)^m`, `v ↦ (S_X⁻¹ (strip_j^* v))_j`. -/
def stripsEquiv (X : Type) [TopologicalSpace X] (m : ℕ) (hm : 0 < m) (n : ℕ) :
    RelativeCohomology (MappingTorus.Circle × X) (cuts X m) (n+1) ≃ₗ[ℤ] (Fin m → Coh (TopCat.of X) n) :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun j => (suspension X n).symm.toLinearMap ∘ₗ
      (relativeCohomologyMap (strip X m hm j) (strip_endpoints X m hm j) (n + 1)).toIntLinearMap)
    (strips_bijective m hm n)

theorem stripsEquiv_apply (X : Type) [TopologicalSpace X] (m : ℕ) (hm : 0 < m) (n : ℕ)
    (v : RelativeCohomology (MappingTorus.Circle × X) (cuts X m) (n+1)) (j : Fin m) :
    stripsEquiv X m hm n v j = (suspension X n).symm
      (relativeCohomologyMap (strip X m hm j) (strip_endpoints X m hm j) (n+1) v) :=
  rfl

section StripClasses

variable {X : Type} [TopologicalSpace X]

/-! ### Evaluation on loops and on arcs -/

open CochainCocycle SingularCapProduct in
theorem evaluation_loopHomologyClass {Y : Type} [TopologicalSpace Y] {y : Y}
    (φ : Cocycle (complex (TopCat.of Y) intCoeff) 1) (p : Path y y) :
    evaluation (TopCat.of Y) 1 (cocycleClass _ 1 φ) (SingularChains.loopHomologyClass p) =
      toCochain 1 φ.1 (SingularChains.pathChain p) := by
  have h : (SingularChains.loopHomologyClass p : Hom (TopCat.of Y) 1) =
      HomologicalComplex.ChainCycleLift.cycleClass (chains Y) 1
        ⟨SingularChains.pathChain p, (SingularChains.loopCycle p).2⟩ := rfl
  rw [h, evaluation_cocycleClass]
  rfl

open SingularCapProduct in
/-- A closed cochain takes the same value on one-chains that agree modulo boundaries. -/
theorem closed_chainClass {Y : Type} [TopologicalSpace Y] (φ : Cochain Y 1)
    (hφ : coboundary 1 φ = 0) {a b : SingularChains.Chains Y 1}
    (h : SingularChains.chainClass Y a = SingularChains.chainClass Y b) :
    φ a = φ b := by
  obtain ⟨t, ht⟩ := (SingularChains.chainClass_eq_iff Y a b).mp h
  have h0 := LinearMap.congr_fun hφ t
  rw [coboundary_apply, LinearMap.zero_apply] at h0
  rw [← sub_eq_zero, ← map_sub, ← ht]
  exact h0

theorem pathChain_congr {Y : Type} [TopologicalSpace Y] {x y x' y' : Y} (p : Path x y)
    (q : Path x' y') (h : ∀ t, p t = q t) :
    SingularChains.pathChain p = SingularChains.pathChain q := by
  unfold SingularChains.pathChain
  congr 1
  ext s
  exact h _

/-- The straight path from `a` to `b` in `ℝ`. -/
def realSegment (a b : ℝ) : Path a b where
  toFun t := a + (t : ℝ) * (b - a)
  continuous_toFun := continuous_const.add (continuous_subtype_val.mul continuous_const)
  source' := by simp
  target' := by simp

theorem realSegment_apply (a b : ℝ) (t : unitInterval) : realSegment a b t = a + (t : ℝ) * (b - a) :=
  rfl

/-- The path class of the image of `[0, 1]` is the sum of the classes of the images of the `m`
subintervals `[k/m, (k+1)/m]`. -/
theorem chainClass_segment_subdivision {Y : Type} [TopologicalSpace Y] (g : C(ℝ, Y)) (m : ℕ)
    (hm : 0 < m) :
    SingularChains.chainClass Y
        (SingularChains.pathChain ((realSegment 0 1).map g.continuous)) =
      ∑ k ∈ Finset.range m, SingularChains.chainClass Y
        (SingularChains.pathChain ((realSegment ((k : ℕ) / m) (((k + 1 : ℕ) : ℝ) / m)).map g.continuous)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ∀ k : ℕ, SingularChains.chainClass Y
      (SingularChains.pathChain ((realSegment 0 ((k : ℕ) / m)).map g.continuous)) =
      ∑ i ∈ Finset.range k, SingularChains.chainClass Y
        (SingularChains.pathChain ((realSegment ((i : ℕ) / m) (((i + 1 : ℕ) : ℝ) / m)).map g.continuous)) := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_zero, pathChain_congr _ (Path.refl (g 0)) (fun t => by
        simp [realSegment_apply])]
      exact SingularChains.pathClass_refl (g 0)
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hhom : (realSegment 0 (((k + 1 : ℕ) : ℝ) / m)).Homotopic
          ((realSegment 0 ((k : ℕ) / m)).trans (realSegment ((k : ℕ) / m) (((k + 1 : ℕ) : ℝ) / m))) :=
        SimplyConnectedSpace.paths_homotopic _ _
      have h := SingularChains.pathClass_homotopic (hhom.map g)
      rw [Path.map_trans, SingularChains.pathClass_trans] at h
      exact h
  rw [pathChain_congr ((realSegment 0 1).map g.continuous) ((realSegment 0 ((m : ℕ) / m)).map g.continuous)
    (fun t => by simp [realSegment_apply, div_self hm']), key]

/-! ### Relative evaluation on paths between points of the subspace -/

open CochainCocycle SingularCapProduct in
/-- On a path whose endpoints lie in `A`, cohomologous relative one-cocycles take the same
value. -/
theorem lifted_pathChain_eq {P : Type} [TopologicalSpace P] (A : Set P) {x y : P} (hx : x ∈ A)
    (hy : y ∈ A) (p : Path x y) (κ κ' : Cocycle (relativeCochains P A) 1)
    (h : cocycleClass _ 1 κ = cocycleClass _ 1 κ') :
    liftedCochain A 1 κ.1 (SingularChains.pathChain p) =
      liftedCochain A 1 κ'.1 (SingularChains.pathChain p) := by
  obtain ⟨b, hb⟩ := (cocycleClass_eq_iff_succ _ 0 κ κ').mp h
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← liftedCochain_sub, ← hb, liftedCochain_d,
    coboundary_apply]
  change liftedCochain A 0 b (SingularChains.boundaryOne P (SingularChains.pathChain p)) = 0
  rw [SingularChains.boundaryOne_pathChain, map_sub]
  have hpt : ∀ z ∈ A, liftedCochain A 0 b (SingularChains.pointChain z) = 0 := fun z hz =>
    liftedCochain_eq_zero_of_mem A 0 b _ (SingularMayerVietoris.simplexChain_mem_supported A 0 _ (by
      rintro _ ⟨s, rfl⟩
      exact hz))
  rw [hpt y hy, hpt x hx, sub_zero]

/-- The path `t ↦ (t, x)` across the cylinder. -/
def unitPath {X : Type} [TopologicalSpace X] (x : X) :
    Path ((0 : unitInterval), x) ((1 : unitInterval), x) where
  toFun t := (t, x)
  continuous_toFun := continuous_id.prodMk continuous_const
  source' := rfl
  target' := rfl

theorem unitPath_zero_mem {X : Type} [TopologicalSpace X] (x : X) :
    ((0 : unitInterval), x) ∈ endpoints X := Or.inl rfl

theorem unitPath_one_mem {X : Type} [TopologicalSpace X] (x : X) :
    ((1 : unitInterval), x) ∈ endpoints X := Or.inr rfl

open CochainCocycle SingularCapProduct in
/-- The value of a 0-cocycle at a point is determined by its class. -/
theorem zeroCocycle_point {P : Type} [TopologicalSpace P] (z : Cocycle (complex (TopCat.of P) intCoeff) 0)
    (c : ℤ) (hz : cocycleClass _ 0 z = c • unitClass (TopCat.of P)) (x : P) :
    toCochain 0 z.1 (SingularChains.pointChain x) = c := by
  have hz' : cocycleClass _ 0 z = cocycleClass _ 0
      (c • mkCocycle _ 0 (unitCochain (TopCat.of P)) (unitCochain_closed _)) := by
    rw [hz, map_zsmul]
    rfl
  rw [cocycleClass_eq_iff_zero] at hz'
  rw [hz']
  have hsm : ∀ w : (complex (TopCat.of P) intCoeff).X 0, toCochain 0 (c • w) = c • toCochain 0 w :=
    fun w => LinearMap.ext fun _ => rfl
  rw [AddSubgroup.coe_zsmul, hsm, LinearMap.smul_apply]
  have h1 : toCochain 0 (unitCochain (TopCat.of P)) (SingularChains.pointChain x) = 1 :=
    unitCochain_simplex (TopCat.of P) _
  erw [h1]
  rw [smul_eq_mul, mul_one]

open CochainCocycle SingularCapProduct in
theorem pointChain_eq_inducedChain {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (f : C(P, Q)) (x : P) :
    SingularChains.pointChain (f x) = SingularChains.inducedChain f 0 (SingularChains.pointChain x) := by
  rw [SingularChains.pointChain, SingularChains.pointChain, SingularChains.inducedChain_simplex]
  rfl

open CochainCocycle SingularCapProduct in
/-- The orientation class `ε` takes the value `1` on the path `t ↦ (t, x)`. -/
theorem cylinderUnit_unitPath {X : Type} [TopologicalSpace X] (x : X)
    (κ : Cocycle (relativeCochains (cylinder X) (endpoints X)) 1)
    (hκ : cocycleClass _ 1 κ = cylinderUnit X) :
    liftedCochain (endpoints X) 1 κ.1 (SingularChains.pathChain (unitPath x)) = 1 := by
  obtain ⟨z, hz⟩ := cocycleClass_surjective (complex (endpoints X) intCoeff) 0
    ((endpointsEquiv X 0).symm (0, (GradedMonoid.GOne.one : Coh (TopCat.of X) 0)))
  have hδ : cylinderUnit X = cocycleClass _ 1 (extendCoboundary (endpoints X) 0 z) := by
    rw [cylinderUnit, suspension_apply, ← hz, pairCoconnecting_cocycleClass_extend]
  rw [lifted_pathChain_eq (endpoints X) (unitPath_zero_mem x) (unitPath_one_mem x) (unitPath x) κ
    (extendCoboundary (endpoints X) 0 z) (hκ.trans hδ), liftedCochain_extendCoboundary,
    coboundary_apply]
  change toCochain 0 (extendCochain (endpoints X) 0 z.1)
    (SingularChains.boundaryOne _ (SingularChains.pathChain (unitPath x))) = 1
  rw [SingularChains.boundaryOne_pathChain, map_sub]
  have hval : ∀ j : Fin 2, toCochain 0 (extendCochain (endpoints X) 0 z.1)
      (SingularChains.pointChain ((endpoint X j x : endpoints X) : cylinder X)) =
      toCochain 0 (mapCocycle 0 (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ)
        (TopCat.ofHom (endpoint X j)).hom) z).1 (SingularChains.pointChain x) := by
    intro j
    rw [show ((endpoint X j x : endpoints X) : cylinder X) = SingularMayerVietoris.subtypeInclusion (endpoints X)
      (endpoint X j x) from rfl, pointChain_eq_inducedChain, pointChain_eq_inducedChain]
    have h := LinearMap.congr_fun (pullback_extendCochain (endpoints X) 0 z.1)
      (SingularChains.inducedChain (endpoint X j) 0 (SingularChains.pointChain x))
    exact h
  have h1 := hval 1
  have h0 := hval 0
  change toCochain 0 (extendCochain (endpoints X) 0 z.1)
      (SingularChains.pointChain ((endpoint X 1 x : endpoints X) : cylinder X)) -
    toCochain 0 (extendCochain (endpoints X) 0 z.1)
      (SingularChains.pointChain ((endpoint X 0 x : endpoints X) : cylinder X)) = 1
  rw [h1, h0]
  have hc : ∀ j : Fin 2, cocycleClass _ 0 (mapCocycle 0 (AlgebraicTopology.SingularCochains.pullback
      (AddCommGrpCat.of ℤ) (TopCat.ofHom (endpoint X j)).hom) z) =
      pullback (TopCat.ofHom (endpoint X j)) 0 ((endpointsEquiv X 0).symm
        (0, (GradedMonoid.GOne.one : Coh (TopCat.of X) 0))) := by
    intro j
    rw [← hz, pullback_cocycleClass]
  have hc1 := hc 1
  have hc0 := hc 0
  have e1 : pullback (TopCat.ofHom (endpoint X 1)) 0 ((endpointsEquiv X 0).symm
      (0, (GradedMonoid.GOne.one : Coh (TopCat.of X) 0))) = (1 : ℤ) • unitClass (TopCat.of X) := by
    rw [one_smul]
    exact congrArg Prod.snd ((endpointsEquiv X 0).apply_symm_apply (0, _))
  have e0 : pullback (TopCat.ofHom (endpoint X 0)) 0 ((endpointsEquiv X 0).symm
      (0, (GradedMonoid.GOne.one : Coh (TopCat.of X) 0))) = (0 : ℤ) • unitClass (TopCat.of X) := by
    rw [zero_smul]
    exact congrArg Prod.fst ((endpointsEquiv X 0).apply_symm_apply (0, _))
  rw [zeroCocycle_point _ 1 (hc1.trans e1), zeroCocycle_point _ 0 (hc0.trans e0), sub_zero]

/-! ### The strip classes -/

/-- The class `ε_j ∈ H^1(𝕋 × X, E_m)` whose strip coordinates are `1` on strip `j` and `0` on the
others. -/
def stripClass (X : Type) [TopologicalSpace X] (m : ℕ) (hm : 0 < m) (j : Fin m) :
    RelativeCohomology (MappingTorus.Circle × X) (cuts X m) 1 :=
  (stripsEquiv X m hm 0).symm (Pi.single j (GradedMonoid.GOne.one : Coh (TopCat.of X) 0))

theorem strip_stripClass (m : ℕ) (hm : 0 < m) (j k : Fin m) :
    relativeCohomologyMap (strip X m hm k) (strip_endpoints X m hm k) 1 (stripClass X m hm j) =
      if k = j then cylinderUnit X else 0 := by
  have h := stripsEquiv_apply X m hm 0 (stripClass X m hm j) k
  rw [stripClass, LinearEquiv.apply_symm_apply] at h
  apply (suspension X 0).symm.injective
  change _ = (suspension X 0).symm (relativeCohomologyMap (strip X m hm k) (strip_endpoints X m hm k)
    (0 + 1) ((stripsEquiv X m hm 0).symm (Pi.single j GradedMonoid.GOne.one))) at h
  rw [← stripClass] at h
  change (suspension X 0).symm (relativeCohomologyMap (strip X m hm k) (strip_endpoints X m hm k)
    (0 + 1) (stripClass X m hm j)) = _
  rw [← h]
  split_ifs with hk
  · subst hk
    rw [Pi.single_eq_same, cylinderUnit, LinearEquiv.symm_apply_apply]
  · rw [Pi.single_eq_of_ne hk, map_zero]

/-- A relative class is the sum of the strip classes times the pulled-back coordinates. -/
theorem stripsEquiv_symm_eq (m : ℕ) (hm : 0 < m) (n : ℕ) (v : Fin m → Coh (TopCat.of X) n) :
    (stripsEquiv X m hm n).symm v = ∑ j, relativeCup (cuts X m) 1 n (n+1) (Nat.add_comm 1 n)
      (stripClass X m hm j) (pullback (TopCat.ofHom ContinuousMap.snd) n (v j)) := by
  apply (stripsEquiv X m hm n).injective
  rw [LinearEquiv.apply_symm_apply]
  funext k
  rw [stripsEquiv_apply, map_sum, map_sum]
  have hterm : ∀ j, relativeCohomologyMap (strip X m hm k) (strip_endpoints X m hm k) (n + 1)
      (relativeCup (cuts X m) 1 n (n+1) (Nat.add_comm 1 n) (stripClass X m hm j)
        (pullback (TopCat.ofHom ContinuousMap.snd) n (v j))) =
      if k = j then suspension X n (v j) else 0 := by
    intro j
    rw [relativeCup_natural, strip_stripClass]
    have hsnd : pullback (TopCat.ofHom (strip X m hm k)) n
        (pullback (TopCat.ofHom (ContinuousMap.snd : C(MappingTorus.Circle × X, X))) n (v j)) =
        pullback (TopCat.ofHom (ContinuousMap.snd : C(cylinder X, X))) n (v j) := by
      rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
      rfl
    rw [hsnd]
    split_ifs
    · rw [suspension_cup]
    · rw [map_zero, LinearMap.zero_apply]
  simp_rw [hterm, apply_ite (suspension X n).symm, LinearEquiv.symm_apply_apply, map_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ k)]

/-- The circle as `𝕋 × pt`. -/
def circleToProduct : C(MappingTorus.Circle, MappingTorus.Circle × PUnit) :=
  (ContinuousMap.id _).prodMk (ContinuousMap.const _ PUnit.unit)

open CochainCocycle SingularCapProduct in
/-- **The strip classes forget to the time class** (for `X` a point): the absolute image of
`ε_j` evaluates to `1` on the positive loop, which is the sum of the `m` positively parametrized
arcs, on exactly one of which `ε_j` has relative value `1`. -/
theorem stripClass_forget_point (m : ℕ) (hm : 0 < m) (j : Fin m) :
    cohomologyProjection (cuts PUnit m) 1 (stripClass PUnit m hm j) = timeClass PUnit := by
  obtain ⟨κ, hκ⟩ := cocycleClass_surjective (relativeCochains (MappingTorus.Circle × PUnit)
    (cuts PUnit m)) 1 (stripClass PUnit m hm j)
  have hproj : cohomologyProjection (cuts PUnit m) 1 (stripClass PUnit m hm j) =
      cocycleClass _ 1 (mapCocycle 1 (dualMap intCoeff (relativeProjection _ (cuts PUnit m))) κ) := by
    rw [← hκ]
    exact cohomologyHom_cocycleClass 1 _ κ
  -- the class on the circle
  have hgen : pullback (TopCat.ofHom circleToProduct) 1
      (cohomologyProjection (cuts PUnit m) 1 (stripClass PUnit m hm j)) = circleGenerator := by
    apply circleGenerator_unique
    refine (evaluation_pullback (TopCat.ofHom circleToProduct) 1 _ _).trans ?_
    have hpush : pushforward (TopCat.ofHom circleToProduct) 1
        (SingularChains.loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop) =
        SingularChains.loopHomologyClass
          (PeriodTorusHigherHomology.CirclePaths.positiveLoop.map circleToProduct.continuous) :=
      SingularChains.inducedHomology_loopHomologyClass circleToProduct _ _
    rw [hpush, hproj]
    refine (evaluation_loopHomologyClass (Y := MappingTorus.Circle × PUnit) _ _).trans ?_
    rw [mapCocycle_val, toCochain_relativeProjection]
    set c := liftedCochain (cuts PUnit m) 1 κ.1 with hc
    have hclosed : coboundary 1 c = 0 := coboundary_liftedCochain (cuts PUnit m) 1 κ
    set g : C(ℝ, MappingTorus.Circle × PUnit) :=
      circleToProduct.comp ⟨fun t : ℝ => (t : MappingTorus.Circle), AddCircle.continuous_mk' 1⟩
    have hloop : SingularChains.pathChain
        (PeriodTorusHigherHomology.CirclePaths.positiveLoop.map circleToProduct.continuous) =
        SingularChains.pathChain ((realSegment 0 1).map g.continuous) :=
      pathChain_congr _ _ fun t => by
        change ((((t : ℝ)) : MappingTorus.Circle), PUnit.unit) =
          ((((0 : ℝ) + (t : ℝ) * (1 - 0) : ℝ) : MappingTorus.Circle), PUnit.unit)
        congr 2
        ring
    have hsub := chainClass_segment_subdivision g m hm
    rw [← map_sum] at hsub
    rw [hloop, closed_chainClass c hclosed hsub, map_sum, Finset.sum_range]
    have hterm : ∀ k : Fin m, c (SingularChains.pathChain ((realSegment (((k : ℕ) : ℝ) / m)
        ((((k : ℕ) + 1 : ℕ) : ℝ) / m)).map g.continuous)) = if k = j then 1 else 0 := by
      intro k
      have hk : SingularChains.pathChain ((realSegment (((k : ℕ) : ℝ) / m)
          ((((k : ℕ) + 1 : ℕ) : ℝ) / m)).map g.continuous) =
          SingularChains.inducedChain (strip PUnit m hm k) 1
            (SingularChains.pathChain (unitPath PUnit.unit)) := by
        rw [SingularChains.inducedChain_pathChain]
        apply pathChain_congr
        intro t
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        change ((((((k : ℕ) : ℝ) / m + (t : ℝ) * ((((k : ℕ) + 1 : ℕ) : ℝ) / m - ((k : ℕ) : ℝ) / m)) : ℝ) :
          MappingTorus.Circle), PUnit.unit) = (((((k : ℕ) + (t : ℝ)) / m : ℝ) : MappingTorus.Circle), PUnit.unit)
        congr 2
        push_cast
        field_simp
        ring
      rw [hk]
      change liftedCochain _ 1 ((relativeCochainMap (strip PUnit m hm k) (strip_endpoints PUnit m hm k)).f 1
        κ.1) (SingularChains.pathChain (unitPath PUnit.unit)) = _
      have hcls : cocycleClass _ 1 (mapCocycle 1 (relativeCochainMap (strip PUnit m hm k)
          (strip_endpoints PUnit m hm k)) κ) = if k = j then cylinderUnit PUnit else 0 := by
        rw [← cohomologyHom_cocycleClass, hκ]
        exact strip_stripClass m hm j k
      split_ifs at hcls ⊢ with hkj
      · exact cylinderUnit_unitPath PUnit.unit _ hcls
      · have h0 := lifted_pathChain_eq (endpoints PUnit) (unitPath_zero_mem PUnit.unit)
          (unitPath_one_mem PUnit.unit) (unitPath PUnit.unit) _ 0 (hcls.trans (map_zero _).symm)
        rw [mapCocycle_val] at h0
        rw [h0]
        rfl
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
  rw [timeClass, ← hgen, ← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
  have hid : TopCat.ofHom (ContinuousMap.fst : C(MappingTorus.Circle × PUnit, MappingTorus.Circle)) ≫
      TopCat.ofHom circleToProduct = 𝟙 _ := by
    ext p
    rfl
  rw [hid, SingularIntegralCohomology.pullback_id]
  rfl

/-- The collapse `𝕋 × X → 𝕋 × pt`. -/
def collapsePoint (X : Type) [TopologicalSpace X] : C(MappingTorus.Circle × X, MappingTorus.Circle × PUnit) :=
  (ContinuousMap.id _).prodMap (ContinuousMap.const X PUnit.unit)

theorem collapsePoint_cuts (m : ℕ) :
    Set.MapsTo (collapsePoint X) (cuts X m) (cuts PUnit m) := by
  rintro ⟨c, x⟩ ⟨j, hj⟩
  exact ⟨j, hj⟩

theorem collapsePoint_stripClass (m : ℕ) (hm : 0 < m) (j : Fin m) :
    relativeCohomologyMap (collapsePoint X) (collapsePoint_cuts m) 1 (stripClass PUnit m hm j) =
      stripClass X m hm j := by
  apply (stripsEquiv X m hm 0).injective
  conv_rhs => rw [stripClass, LinearEquiv.apply_symm_apply]
  funext k
  rw [stripsEquiv_apply]
  change (suspension X 0).symm (relativeCohomologyMap (strip X m hm k) (strip_endpoints X m hm k) 1
    (relativeCohomologyMap (collapsePoint X) (collapsePoint_cuts m) 1 (stripClass PUnit m hm j))) = _
  have hmap : (collapsePoint X).comp (strip X m hm k) =
      (strip PUnit m hm k).comp (cylinderMap (ContinuousMap.const X PUnit.unit)) := by
    ext p
    rfl
  rw [relativeCohomologyMap_comp_apply (strip X m hm k) (collapsePoint X) (strip_endpoints X m hm k)
      (collapsePoint_cuts m) ((collapsePoint_cuts m).comp (strip_endpoints X m hm k)),
    relativeCohomologyMap_congr hmap _
      ((strip_endpoints PUnit m hm k).comp (cylinderMap_endpoints (ContinuousMap.const X PUnit.unit))),
    ← relativeCohomologyMap_comp_apply (cylinderMap (ContinuousMap.const X PUnit.unit)) (strip PUnit m hm k)
      (cylinderMap_endpoints _) (strip_endpoints PUnit m hm k), strip_stripClass]
  split_ifs with hkj
  · subst hkj
    rw [cylinderUnit, suspension_natural, Pi.single_eq_same, LinearEquiv.symm_apply_apply]
    exact pullback_unitClass (TopCat.ofHom (ContinuousMap.const X PUnit.unit))
  · rw [map_zero, map_zero, Pi.single_eq_of_ne hkj]

/-- **The strip classes forget to the time class**: `forget ε_j = t`. -/
theorem stripClass_forget (m : ℕ) (hm : 0 < m) (j : Fin m) :
    cohomologyProjection (cuts X m) 1 (stripClass X m hm j) = timeClass X := by
  rw [← collapsePoint_stripClass m hm j, ← cohomologyProjection_natural, stripClass_forget_point,
    timeClass, timeClass, ← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
  rfl

end StripClasses

theorem strips_forget (X : Type) [TopologicalSpace X] (m : ℕ) (hm : 0 < m) (n : ℕ)
    (v : Fin m → Coh (TopCat.of X) n) :
    cohomologyProjection (cuts X m) (n+1) ((stripsEquiv X m hm n).symm v) = vertical X n (∑ j, v j) := by
  rw [stripsEquiv_symm_eq, map_sum]
  simp_rw [relativeCup_forget, stripClass_forget]
  rw [vertical_apply, map_sum, map_sum]

theorem unrolling_cuts {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m) (hf : f^m=1) :
    Set.MapsTo (unrolling f m hm hf) (cuts X m) (fibre f) := by
  rintro ⟨c, x⟩ ⟨j, hj⟩
  change c = _ at hj
  subst hj
  refine ⟨(f ^ j.val) x, ?_⟩
  change MappingTorus.mk f (0, (f ^ j.val) x) = unrolling f m hm hf (_, x)
  rw [unrolling_real]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_div_cancel₀ _ hm', mk_nat]

/-- `[t + j, x] = [t, f^j x]` in the mapping torus. -/
theorem unrolling_comp_strip {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m)
    (hf : f^m=1) (j : Fin m) :
    (unrolling f m hm hf).comp (strip X m hm j) =
      (cut f).comp (cylinderMap ((f ^ (j : ℕ) : X ≃ₜ X) : C(X, X))) := by
  ext p
  change MappingTorus.mk f (m * (((j : ℕ) + (p.1 : ℝ)) / m), p.2) =
    MappingTorus.mk f ((p.1 : ℝ), (f ^ (j : ℕ)) p.2)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_div_cancel₀ _ hm', add_comm]
  have h := mk_add_int f (p.1 : ℝ) ((j : ℕ) : ℤ) p.2
  push_cast at h
  rw [h, zpow_natCast]

theorem pullback_pow {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n j : ℕ) :
    pullback (TopCat.ofHom ((f ^ j : X ≃ₜ X) : C(X, X))) n =
      (pullback (TopCat.ofHom (f : C(X, X))) n) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    have : TopCat.ofHom (((1 : X ≃ₜ X)) : C(X, X)) = 𝟙 (TopCat.of X) := by
      ext x
      rfl
    rw [this, SingularIntegralCohomology.pullback_id]
    rfl
  | succ j ih =>
    have : TopCat.ofHom (((f ^ (j + 1) : X ≃ₜ X)) : C(X, X)) =
        TopCat.ofHom (f : C(X, X)) ≫ TopCat.ofHom (((f ^ j : X ≃ₜ X)) : C(X, X)) := by
      ext x
      change (f ^ (j + 1)) x = (f ^ j) (f x)
      rw [pow_succ, Homeomorph.mul_apply]
    rw [this, SingularIntegralCohomology.pullback_comp, ih, pow_succ']
    rfl

theorem unrolling_strips {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m) (hf : f^m=1)
    (n : ℕ) (v : Coh (TopCat.of X) n) (j : Fin m) :
    stripsEquiv X m hm n
      (relativeCohomologyMap (unrolling f m hm hf) (unrolling_cuts f m hm hf) (n+1)
        ((cutEquiv f (n+1)).symm (suspension X n v))) j =
      ((pullback (TopCat.ofHom (f : C(X,X))) n)^j.val) v := by
  rw [stripsEquiv_apply, relativeCohomologyMap_comp_apply (strip X m hm j) (unrolling f m hm hf)
      (strip_endpoints X m hm j) (unrolling_cuts f m hm hf)
      ((unrolling_cuts f m hm hf).comp (strip_endpoints X m hm j)),
    relativeCohomologyMap_congr (unrolling_comp_strip f m hm hf j) _
      ((cut_endpoints f).comp (cylinderMap_endpoints _)),
    ← relativeCohomologyMap_comp_apply (cylinderMap ((f ^ (j : ℕ) : X ≃ₜ X) : C(X, X))) (cut f)
      (cylinderMap_endpoints _) (cut_endpoints f), ← cutEquiv_apply, LinearEquiv.apply_symm_apply,
    suspension_natural, LinearEquiv.symm_apply_apply, pullback_pow]

theorem unrolling_connecting {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m)
    (hf : f^m=1) (n : ℕ) (v : Coh (TopCat.of X) n) :
    pullback (TopCat.ofHom (unrolling f m hm hf)) (n+1) (connecting f n v) =
      vertical X n (norm (pullback (TopCat.ofHom (f : C(X,X))) n) m v) := by
  rw [connecting_apply, cohomologyProjection_natural (unrolling f m hm hf) (unrolling_cuts f m hm hf)]
  have h : relativeCohomologyMap (unrolling f m hm hf) (unrolling_cuts f m hm hf) (n + 1)
      ((cutEquiv f (n + 1)).symm (suspension X n v)) =
      (stripsEquiv X m hm n).symm (fun j => ((pullback (TopCat.ofHom (f : C(X,X))) n)^j.val) v) := by
    apply (stripsEquiv X m hm n).injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    exact unrolling_strips f m hm hf n v j
  rw [h, strips_forget, norm, CyclicIntegralAlgebra.powerNorm, LinearMap.sum_apply,
    ← Finset.sum_range (fun j => ((pullback (TopCat.ofHom (f : C(X,X))) n)^j) v)]

/-- The zero section `x ↦ ([0], x)`. -/
def zeroSection (X : Type) [TopologicalSpace X] : C(X,MappingTorus.Circle × X) :=
    (ContinuousMap.const X 0).prodMk (ContinuousMap.id X)

theorem unrolling_restriction {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m)
    (hf : f^m=1) (n : ℕ) :
    (pullback (TopCat.ofHom (zeroSection X)) n).comp (pullback (TopCat.ofHom (unrolling f m hm hf)) n) =
      restriction f n := by
  rw [← SingularIntegralCohomology.pullback_comp]
  unfold restriction
  congr 1
  ext x
  change MappingTorus.mk f (m * 0, x) = MappingTorus.mk f (0, x)
  rw [mul_zero]

/-! ### The product splitting -/

section Product

variable {X : Type} [TopologicalSpace X]

theorem refl_pow_one : (Homeomorph.refl X) ^ 1 = 1 := by
  rw [pow_one]
  rfl

/-- `[t, x] ↦ ([t], x)` on the mapping torus of the identity. -/
def reflTorusToProduct (X : Type) [TopologicalSpace X] :
    C(MappingTorus.Torus (Homeomorph.refl X), MappingTorus.Circle × X) where
  toFun := Quotient.lift (fun p : ℝ × X => ((p.1 : MappingTorus.Circle), p.2)) (by
    rintro p q ⟨n, rfl⟩
    change ((p.1 : MappingTorus.Circle), p.2) =
      (((p.1 + n : ℝ) : MappingTorus.Circle), ((Homeomorph.refl X) ^ (-n)) p.2)
    have h1 : ((Homeomorph.refl X) ^ (-n)) p.2 = p.2 := by
      have : (Homeomorph.refl X) = 1 := rfl
      rw [this, one_zpow]
      rfl
    rw [h1, AddCircle.coe_add, MappingTorus.circle_intCast, add_zero])
  continuous_toFun := Continuous.quotient_lift
    (((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk continuous_snd) _

/-- For `f = 1` the unrolling is a homeomorphism `𝕋 × X ≅ M_1`. -/
def reflUnrollingHomeomorph (X : Type) [TopologicalSpace X] :
    MappingTorus.Circle × X ≃ₜ MappingTorus.Torus (Homeomorph.refl X) where
  toFun := unrolling (Homeomorph.refl X) 1 one_pos refl_pow_one
  invFun := reflTorusToProduct X
  left_inv := by
    rintro ⟨c, x⟩
    induction c using QuotientAddGroup.induction_on with
    | H u =>
      change (((((1 : ℕ) : ℝ) * u : ℝ) : MappingTorus.Circle), x) = ((u : MappingTorus.Circle), x)
      rw [Nat.cast_one, one_mul]
  right_inv q := by
    obtain ⟨⟨t, x⟩, rfl⟩ := MappingTorus.mk_surjective _ q
    change MappingTorus.mk (Homeomorph.refl X) (((1 : ℕ) : ℝ) * t, x) = MappingTorus.mk _ (t, x)
    rw [Nat.cast_one, one_mul]
  continuous_toFun := (unrolling (Homeomorph.refl X) 1 one_pos refl_pow_one).continuous
  continuous_invFun := (reflTorusToProduct X).continuous

theorem difference_refl (n : ℕ) : difference (Homeomorph.refl X) n = 0 := by
  rw [difference]
  have : TopCat.ofHom ((Homeomorph.refl X : X ≃ₜ X) : C(X, X)) = 𝟙 (TopCat.of X) := by
    ext x
    rfl
  rw [this, SingularIntegralCohomology.pullback_id, sub_self]

theorem vertical_eq_unrolling (n : ℕ) (b : Coh (TopCat.of X) n) :
    vertical X n b = pullback (TopCat.ofHom (unrolling (Homeomorph.refl X) 1 one_pos refl_pow_one)) (n + 1)
      (connecting (Homeomorph.refl X) n b) := by
  rw [unrolling_connecting, norm, CyclicIntegralAlgebra.powerNorm, Finset.sum_range_one, pow_zero]
  rfl

theorem zeroSection_snd (n : ℕ) (a : Coh (TopCat.of X) n) :
    pullback (TopCat.ofHom (zeroSection X)) n (pullback (TopCat.ofHom ContinuousMap.snd) n a) = a := by
  rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
  have : TopCat.ofHom (zeroSection X) ≫
      TopCat.ofHom (ContinuousMap.snd : C(MappingTorus.Circle × X, X)) = 𝟙 (TopCat.of X) := by
    ext x
    rfl
  rw [this, SingularIntegralCohomology.pullback_id]
  rfl

theorem zeroSection_vertical (n : ℕ) (b : Coh (TopCat.of X) n) :
    pullback (TopCat.ofHom (zeroSection X)) (n + 1) (vertical X n b) = 0 := by
  rw [vertical_eq_unrolling, ← LinearMap.comp_apply, unrolling_restriction]
  have h : connecting (Homeomorph.refl X) n b ∈ LinearMap.ker (restriction (Homeomorph.refl X) (n + 1)) := by
    rw [← (wang_exact (Homeomorph.refl X) n).2.1]
    exact LinearMap.mem_range_self _ b
  exact h

theorem product_bijective (n : ℕ) :
    Function.Bijective ((pullback (TopCat.ofHom (ContinuousMap.snd : C(MappingTorus.Circle × X, X)))
      (n + 1)).coprod (vertical X n)) := by
  have hP := pullback_homeomorph_bijective (reflUnrollingHomeomorph X) (n + 1)
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ h
    rw [LinearMap.coprod_apply] at h
    have ha : a = 0 := by
      have h' := congrArg (pullback (TopCat.ofHom (zeroSection X)) (n + 1)) h
      rw [map_add, zeroSection_snd, zeroSection_vertical, add_zero, map_zero] at h'
      exact h'
    subst ha
    rw [map_zero, zero_add, vertical_eq_unrolling] at h
    have hJ : connecting (Homeomorph.refl X) n b = 0 :=
      hP.1 (h.trans (map_zero _).symm)
    have hb : b ∈ LinearMap.range (difference (Homeomorph.refl X) n) := by
      rw [(wang_exact (Homeomorph.refl X) n).1]
      exact hJ
    rw [difference_refl, LinearMap.range_zero] at hb
    rw [Submodule.mem_bot] at hb
    rw [hb]
    rfl
  · intro u
    set a := pullback (TopCat.ofHom (zeroSection X)) (n + 1) u
    obtain ⟨w, hw⟩ := hP.2 (u - pullback (TopCat.ofHom ContinuousMap.snd) (n + 1) a)
    have hcoe : ((reflUnrollingHomeomorph X : MappingTorus.Circle × X ≃ₜ _) :
        C(MappingTorus.Circle × X, MappingTorus.Torus (Homeomorph.refl X))) =
        unrolling (Homeomorph.refl X) 1 one_pos refl_pow_one := rfl
    rw [hcoe] at hw
    have hR : restriction (Homeomorph.refl X) (n + 1) w = 0 := by
      rw [← unrolling_restriction (Homeomorph.refl X) 1 one_pos refl_pow_one, LinearMap.comp_apply,
        hw, map_sub, zeroSection_snd, sub_self]
    have hw' : w ∈ LinearMap.range (connecting (Homeomorph.refl X) n) := by
      rw [(wang_exact (Homeomorph.refl X) n).2.1]
      exact hR
    obtain ⟨b, rfl⟩ := hw'
    refine ⟨(a, b), ?_⟩
    rw [LinearMap.coprod_apply, vertical_eq_unrolling, hw, add_sub_cancel]

end Product

/-- **The product splitting** `H^{n+1}(𝕋 × X) ≅ H^{n+1}(X) × H^n(X)`, inverse to
`(a, b) ↦ pr^* a + t ∪ pr^* b`. -/
def productEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    Coh (circleProduct X) (n+1) ≃ₗ[ℤ] (Coh (TopCat.of X) (n+1) × Coh (TopCat.of X) n) :=
  (LinearEquiv.ofBijective _ (product_bijective (X := X) n)).symm

theorem productEquiv_symm (X : Type) [TopologicalSpace X] (n : ℕ)
    (a : Coh (TopCat.of X) (n+1)) (b : Coh (TopCat.of X) n) :
    (productEquiv X n).symm (a,b) = pullback (TopCat.ofHom ContinuousMap.snd) (n+1) a + vertical X n b := by
  rw [productEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply, LinearMap.coprod_apply]

open CochainCocycle SingularCapProduct in
/-- The unit class is a right unit for the cup product. -/
theorem cupProduct_one_right {P : Type} [TopologicalSpace P] (q : ℕ) (h : q + 0 = q)
    (v : Coh (TopCat.of P) q) :
    cupProduct P q 0 q h v (GradedMonoid.GOne.one : Coh (TopCat.of P) 0) = v := by
  obtain ⟨v, rfl⟩ := cocycleClass_surjective _ q v
  change cupProduct P q 0 q h _ (unitClass (TopCat.of P)) = _
  rw [unitClass_representative]
  erw [cupProduct_cocycleClass]
  congr 1
  apply Subtype.ext
  apply toCochain_injective
  rw [cupCocycle_val, toCochain_ofCochain]
  apply SingularChains.chainMap_ext
  intro σ
  rw [cupChain_simplexChain, SingularCapProduct.frontFace_top, ContinuousMap.comp_id]
  have h1 : toCochain 0 (mkCocycle _ 0 (unitCochain (TopCat.of P)) (unitCochain_closed _)).1
      (SingularChains.simplexChain P 0 (σ.comp (SingularCapProduct.backFace q 0 q h))) = 1 :=
    unitCochain_simplex (TopCat.of P) _
  rw [h1, mul_one]

end MappingTorusCohomology
