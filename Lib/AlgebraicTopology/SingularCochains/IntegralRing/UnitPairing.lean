/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing
import Lib.LinearAlgebra.FreeModule.SplitSurjection

/-!
# Integral test pairings give homology sections

Let `f : X → Y`, let `Hₙ(Y)` be free of finite rank `r`, and let `α₁, …, α_r ∈ Hⁿ(Y)`,
`q₁, …, q_r ∈ Hₙ(X)` satisfy `⟨f^*αᵢ, q_j⟩ = δᵢⱼ`. Evaluation on the `αᵢ` and the map
`e_j ↦ f_* q_j` are inverse to each other (one composite is the identity by naturality of
evaluation, the other by the equal-rank splitting), so `σ(x) = Σ ⟨αᵢ, x⟩ qᵢ` is a section of `f_*`
and the `f_* qᵢ` form a basis of `Hₙ(Y)`. If evaluation identifies `Hⁿ(Y)` with the dual of
`Hₙ(Y)`, the `αᵢ` form a basis of `Hⁿ(Y)`.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology

section UnitPairing

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (n r : ℕ)

/-- Evaluation on the test classes. -/
private def testEvaluation (α : Fin r → Coh Y n) : Hom Y n →ₗ[ℤ] (Fin r → ℤ) :=
  LinearMap.pi fun i => evaluation Y n (α i)

/-- The linear combinations of the test cycles. -/
private def testCombination {Z : TopCat.{0}} (q : Fin r → Hom Z n) : (Fin r → ℤ) →ₗ[ℤ] Hom Z n :=
  Fintype.linearCombination ℤ q

private theorem testEvaluation_pushforward (α : Fin r → Coh Y n) (q : Fin r → Hom X n)
    (hp : ∀ i j, evaluation X n (pullback f n (α i)) (q j)=if i=j then 1 else 0) :
    (testEvaluation n r α).comp ((pushforward f n).comp (testCombination n r q)) = LinearMap.id := by
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  funext i
  simp only [LinearMap.comp_apply, LinearMap.coe_single, testCombination, testEvaluation,
    Fintype.linearCombination_apply_single, LinearMap.pi_apply, LinearMap.id_apply]
  rw [← evaluation_natural]
  erw [one_smul]
  rw [hp]
  simp [Pi.single_apply, eq_comm]

private theorem testCombination_testEvaluation (α : Fin r → Coh Y n) (q : Fin r → Hom X n)
    [Module.Free ℤ (Hom Y n)] [Module.Finite ℤ (Hom Y n)]
    (hrank : Module.finrank ℤ (Hom Y n)=r)
    (hp : ∀ i j, evaluation X n (pullback f n (α i)) (q j)=if i=j then 1 else 0) :
    ((pushforward f n).comp (testCombination n r q)).comp (testEvaluation n r α) = LinearMap.id :=
  LinearMap.leftInverse_of_rightInverse_of_equal_free_rank _ _
    (by rw [hrank, Module.finrank_fin_fun]) (testEvaluation_pushforward f n r α q hp)

/-- Integral test pairings give a section of the pushforward and a basis of images of the test
cycles. -/
theorem unit_pairing_section {X Y : TopCat.{0}} (f : X ⟶ Y) (n r : ℕ)
    [Module.Free ℤ (Hom Y n)] [Module.Finite ℤ (Hom Y n)]
    (hrank : Module.finrank ℤ (Hom Y n)=r)
    (α : Fin r → Coh Y n) (q : Fin r → Hom X n)
    (hp : ∀ i j, evaluation X n (pullback f n (α i)) (q j)=if i=j then 1 else 0) :
    ∃ (σ : Hom Y n →ₗ[ℤ] Hom X n) (b : Module.Basis (Fin r) ℤ (Hom Y n)),
      (∀ x, σ x=∑ i, evaluation Y n (α i) x • q i) ∧
      (pushforward f n).comp σ=LinearMap.id ∧
      (∀ i, b i=pushforward f n (q i)) := by
  have h1 := testEvaluation_pushforward f n r α q hp
  have h2 := testCombination_testEvaluation f n r α q hrank hp
  let e : Hom Y n ≃ₗ[ℤ] (Fin r → ℤ) := LinearEquiv.ofLinearMap (testEvaluation n r α)
    ((pushforward f n).comp (testCombination n r q)) h1 h2
  refine ⟨(testCombination n r q).comp (testEvaluation n r α), (Pi.basisFun ℤ (Fin r)).map e.symm,
    fun x => ?_, ?_, fun i => ?_⟩
  · simp only [testCombination, testEvaluation, LinearMap.comp_apply,
      Fintype.linearCombination_apply, LinearMap.pi_apply]
    exact Finset.sum_congr rfl fun i _ => int_smul_eq_zsmul _ _ _
  · rw [← LinearMap.comp_assoc]
    exact h2
  · simp [e, testCombination, Fintype.linearCombination_apply_single]
    exact (int_smul_eq_zsmul _ 1 _).trans (one_zsmul _)

/-- If evaluation identifies `Hⁿ(Y)` with the dual of `Hₙ(Y)`, test classes with unit pairings
form a basis of `Hⁿ(Y)`. -/
theorem unit_pairing_dual_basis {X Y : TopCat.{0}} (f : X ⟶ Y) (n r : ℕ)
    [Module.Free ℤ (Hom Y n)] [Module.Finite ℤ (Hom Y n)]
    (hrank : Module.finrank ℤ (Hom Y n)=r)
    (α : Fin r → Coh Y n) (q : Fin r → Hom X n)
    (hp : ∀ i j, evaluation X n (pullback f n (α i)) (q j)=if i=j then 1 else 0)
    (E : Coh Y n ≃ₗ[ℤ] Module.Dual ℤ (Hom Y n))
    (hE : ∀ a z, E a z=evaluation Y n a z) :
    Function.Bijective (fun c : Fin r → ℤ => ∑ i, c i • α i) := by
  have h2 := testCombination_testEvaluation f n r α q hrank hp
  -- the images `b j = f_* q_j` span, and `⟨αᵢ, b j⟩ = δᵢⱼ`
  have hev : ∀ i j, evaluation Y n (α i) (pushforward f n (q j)) = if i=j then 1 else 0 :=
    fun i j => by rw [← evaluation_natural, hp]
  have hspan : ∀ x : Hom Y n, x = ∑ j, evaluation Y n (α j) x • pushforward f n (q j) := by
    intro x
    have := LinearMap.congr_fun h2 x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, testCombination, testEvaluation,
      Fintype.linearCombination_apply, LinearMap.pi_apply, map_sum] at this
    conv_lhs => rw [← this]
    exact Finset.sum_congr rfl fun j _ =>
      ((pushforward f n).map_smul _ _).trans (int_smul_eq_zsmul _ _ _)
  have hfun : ∀ a b : Coh Y n, (∀ j, evaluation Y n a (pushforward f n (q j)) =
      evaluation Y n b (pushforward f n (q j))) → a = b := by
    intro a b h
    apply E.injective
    ext x
    rw [hE, hE, hspan x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, map_zsmul, h j]
  have hcoef : ∀ (c : Fin r → ℤ) j,
      evaluation Y n (∑ i, c i • α i) (pushforward f n (q j)) = c j := by
    intro c j
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, hev, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  constructor
  · intro c d h
    funext j
    rw [← hcoef c j, ← hcoef d j]
    exact congrArg (fun a => evaluation Y n a (pushforward f n (q j))) h
  · intro a
    refine ⟨fun j => evaluation Y n a (pushforward f n (q j)), hfun _ _ fun j => ?_⟩
    rw [hcoef]

end UnitPairing

end SingularIntegralCohomology
