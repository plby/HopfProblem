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

end ProjectorExchange
