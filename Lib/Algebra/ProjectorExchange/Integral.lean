/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.ProjectorExchange.UniversalAlgebra
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Projector–exchange pairs on lattices

On a free integral module of finite rank, the range of `P` and its image under `F` are primitive
free summands of the same rank, so the rank of the lattice is even.  In rank two a generator of the
range of `P` and its image under `F` form a basis, the exchange basis, in which `P` and `F` are the
standard matrices.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- Over a principal ideal domain, a submodule of a free module of finite rank with a complement is
free of finite rank, and the quotient by it is torsion free. -/
theorem summand_free_finite_torsionFree {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {E : Type v} [AddCommGroup E] [Module R E]
    [Module.Free R E] [Module.Finite R E] (p q : Submodule R E) (h : IsCompl p q) :
    Module.Free R p ∧ Module.Finite R p ∧ NoZeroSMulDivisors R (E ⧸ p) := by
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Module.Free.chooseBasis R E) p
  refine ⟨Module.Free.of_basis b, Module.Finite.of_basis b, ?_⟩
  let φ : (E ⧸ p) →ₗ[R] _ := (Module.Free.chooseBasis R E).repr.toLinearMap ∘ₗ q.subtype ∘ₗ
    (Submodule.quotientEquivOfIsCompl p q h).toLinearMap
  have hφ : Function.Injective φ :=
    (Module.Free.chooseBasis R E).repr.injective.comp
      (q.injective_subtype.comp (Submodule.quotientEquivOfIsCompl p q h).injective)
  refine noZeroSMulDivisors_iff_right_eq_zero_of_smul.mpr fun r hr x hx => hφ ?_
  ext i
  have := congrArg (fun y => y i) (map_smul φ r x)
  simp only [hx, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul] at this
  simpa [hr] using this.symm

/-- On a quotient of an integral module, the additive integer multiplication is the module scalar
multiplication. -/
theorem zsmul_eq_quotient_smul {E : Type v} [AddCommGroup E] [Module ℤ E] (p : Submodule ℤ E) :
    (ZSMul.toSMul : SMul ℤ (E ⧸ p)) = Submodule.Quotient.instSMul p :=
  congrArg (fun m : Module ℤ (E ⧸ p) => m.toDistribMulAction.toMulAction.toSMul)
    (Subsingleton.elim (AddCommGroup.toIntModule _) (Submodule.Quotient.module p))

/-- A submodule of a free integral module of finite rank with a complement is free, finite and
primitive. -/
theorem summand_free_finite_primitive {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (p q : Submodule ℤ E) (h : IsCompl p q) :
    Module.Free ℤ p ∧ Module.Finite ℤ p ∧ Primitive p := by
  convert summand_free_finite_torsionFree p q h using 3 <;>
    first | rfl | exact zsmul_eq_quotient_smul p | exact Subsingleton.elim _ _

/-- If the range of `P` is free of finite rank, the module has twice its rank. -/
theorem finrank_eq_two_mul_finrank_range {R : Type u} [CommRing R] [StrongRankCondition R]
    {E : Type v} [AddCommGroup E] [Module R E] (s : Pair (Module.End R E))
    [Module.Free R (LinearMap.range s.P)] [Module.Finite R (LinearMap.range s.P)] :
    Module.finrank R E = 2 * Module.finrank R (LinearMap.range s.P) := by
  rw [← LinearEquiv.finrank_eq (exchangeEquiv s), Module.finrank_prod, two_mul]

/-- On a lattice, the range of `P` and its image under `F` are primitive free summands, and the
rank of the lattice is twice the rank of the range of `P`. -/
theorem integral_summands {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (s : Pair (Module.End ℤ E)) :
    Module.Free ℤ (LinearMap.range s.P) ∧ Module.Finite ℤ (LinearMap.range s.P) ∧
    Module.Free ℤ ((LinearMap.range s.P).map s.F) ∧ Module.Finite ℤ ((LinearMap.range s.P).map s.F) ∧
    Primitive (LinearMap.range s.P) ∧ Primitive ((LinearMap.range s.P).map s.F) ∧
    Module.finrank ℤ E = 2 * Module.finrank ℤ (LinearMap.range s.P) := by
  obtain ⟨_, _, hc, _⟩ := exchange_coordinates s 0 0
  obtain ⟨h1, h2, h3⟩ := summand_free_finite_primitive _ _ hc
  obtain ⟨h4, h5, h6⟩ := summand_free_finite_primitive _ _ hc.symm
  refine ⟨h1, h2, h4, h5, h3, h6, ?_⟩
  convert finrank_eq_two_mul_finrank_range s using 3 <;> first | rfl | exact Subsingleton.elim _ _

/-- A basis of an integral submodule for the integral structure of its additive group, as a basis
for its submodule structure. -/
def submoduleBasis {ι : Type w} {E : Type v} [AddCommGroup E] [Module ℤ E] (p : Submodule ℤ E)
    (b : Basis ι ℤ p) : @Basis ι ℤ p _ _ (Submodule.module p) :=
  @Basis.map ι ℤ p p _ _ (AddCommGroup.toIntModule p) _ (Submodule.module p) b
    ((AddEquiv.refl p).toIntLinearEquiv (modM := AddCommGroup.toIntModule p)
      (modM₂ := Submodule.module p))

/-- The submodule basis has the same vectors. -/
theorem submoduleBasis_apply {ι : Type w} {E : Type v} [AddCommGroup E] [Module ℤ E]
    (p : Submodule ℤ E) (b : Basis ι ℤ p) (i : ι) : submoduleBasis p b i = b i := rfl

/-- The image under the exchange isomorphism of the product of a basis of the range of `P` with
itself. -/
def exchangeBasisOf {R : Type u} [CommRing R] {ι : Type w} {E : Type v} [AddCommGroup E]
    [Module R E] (s : Pair (Module.End R E)) (b : Basis ι R (LinearMap.range s.P)) :
    Basis (ι ⊕ ι) R E :=
  (b.prod b).map (exchangeEquiv s)

/-- The basis vectors of the image are the basis vectors of the range of `P` and their images
under `F`. -/
theorem exchangeBasisOf_apply {R : Type u} [CommRing R] {ι : Type w} {E : Type v} [AddCommGroup E]
    [Module R E] (s : Pair (Module.End R E)) (b : Basis ι R (LinearMap.range s.P)) (i : ι) :
    exchangeBasisOf s b (Sum.inl i) = (b i : E) ∧ exchangeBasisOf s b (Sum.inr i) = s.F (b i) := by
  simp [exchangeBasisOf, Basis.map_apply, exchangeEquiv]

/-- In rank two, a generator of the range of `P` and its image under `F` form a basis. -/
def exchangeBasis {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    Basis (Fin 2) ℤ E :=
  (exchangeBasisOf s (submoduleBasis _ b)).reindex finSumFinEquiv

/-- The exchange basis consists of the generator of the range of `P` and its image under `F`. -/
theorem exchangeBasis_apply {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    exchangeBasis s b 0 = (b 0 : E) ∧ exchangeBasis s b 1 = s.F (b 0) := by
  have h := exchangeBasisOf_apply s (submoduleBasis _ b) 0
  refine ⟨?_, ?_⟩
  · rw [exchangeBasis, Basis.reindex_apply]
    exact h.1
  · rw [exchangeBasis, Basis.reindex_apply]
    exact h.2

/-- The pair acts on the exchange basis by fixing and killing, and by swapping. -/
theorem exchangeBasis_action {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    s.P (exchangeBasis s b 0) = exchangeBasis s b 0 ∧ s.P (exchangeBasis s b 1) = 0 ∧
    s.F (exchangeBasis s b 0) = exchangeBasis s b 1 ∧
    s.F (exchangeBasis s b 1) = exchangeBasis s b 0 := by
  obtain ⟨h0, h1⟩ := exchangeBasis_apply s b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, P_apply_of_mem s (b 0).2]
  · rw [h1, P_F_apply_of_mem s (b 0).2]
  · rw [h0, h1]
  · rw [h0, h1, ← Module.End.mul_apply, ← pow_two, s.F_sq, Module.End.one_apply]

/-- The range of `P` is spanned by any generator. -/
theorem span_basis_eq_range {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    Submodule.span ℤ {(b 0 : E)} = LinearMap.range s.P := by
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr (b 0).2) ?_
  intro x hx
  have hx' := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
  rw [Fin.sum_univ_one] at hx'
  change _ = x at hx'
  rw [← hx']
  exact zsmul_mem (Submodule.mem_span_singleton_self _) _

/-- In the exchange basis `P` and `F` are the standard projector and exchange matrices, and the
generator spans a primitive submodule. -/
theorem exchangeBasis_matrices {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b) s.P = projectorMatrix ℤ ∧
    LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b) s.F = exchangeMatrix ℤ ∧
    Primitive (Submodule.span ℤ {(b 0 : E)}) := by
  obtain ⟨a0, a1, a2, a3⟩ := exchangeBasis_action s b
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, a0, a1, Basis.repr_self, projectorMatrix]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, a2, a3, Basis.repr_self, exchangeMatrix]
  · have := Module.Free.of_basis (exchangeBasis s b)
    have := Module.Finite.of_basis (exchangeBasis s b)
    rw [span_basis_eq_range]
    exact (integral_summands s).2.2.2.2.1

/-- In rank two the range of `P` has a basis of one vector. -/
theorem exists_range_basis {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (s : Pair (Module.End ℤ E))
    (h : Module.finrank ℤ E = 2) : Nonempty (Basis (Fin 1) ℤ (LinearMap.range s.P)) := by
  obtain ⟨h1, h2, -, -, -, -, h3⟩ := integral_summands s
  exact ⟨Module.finBasisOfFinrankEq ℤ _ (by omega)⟩

/-- Two generators of a free integral module of rank one agree up to sign. -/
theorem basis_fin_one_eq_or_neg {M : Type v} [AddCommGroup M] [Module ℤ M]
    (b c : Basis (Fin 1) ℤ M) : c 0 = b 0 ∨ c 0 = -b 0 := by
  have hb := (b.sum_repr (c 0)).symm
  have hc := (c.sum_repr (b 0)).symm
  rw [Fin.sum_univ_one] at hb hc
  have key : c.repr (b 0) 0 * b.repr (c 0) 0 = 1 := by
    have h := congrArg (fun y => b.repr y 0) hc
    rw [b.repr.map_smul, hb, b.repr.map_smul, Basis.repr_self] at h
    simpa using h.symm
  have hrepr : ∀ y : M, b.repr y 0 = b.repr (c 0) 0 → y = c 0 := fun y hy => by
    apply b.repr.injective
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    exact hy
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp key with ⟨-, h⟩ | ⟨-, h⟩
  · left
    exact (hrepr _ (by rw [h, Basis.repr_self]; simp)).symm
  · right
    exact (hrepr _ (by rw [h, map_neg, Basis.repr_self]; simp)).symm

/-- Exchange bases from two generators of the range of `P` agree up to sign. -/
theorem exchangeBasis_eq_or_neg {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b c : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    (∀ i, exchangeBasis s c i = exchangeBasis s b i) ∨
    (∀ i, exchangeBasis s c i = -exchangeBasis s b i) := by
  obtain ⟨b0, b1⟩ := exchangeBasis_apply s b
  obtain ⟨c0, c1⟩ := exchangeBasis_apply s c
  rcases basis_fin_one_eq_or_neg b c with h | h
  · left
    intro i
    fin_cases i
    · simp [b0, c0, h]
    · simp [b1, c1, h]
  · right
    intro i
    fin_cases i
    · simp [b0, c0, h]
    · simp [b1, c1, h]

end ProjectorExchange
