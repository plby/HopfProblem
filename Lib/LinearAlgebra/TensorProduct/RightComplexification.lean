/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.Data.Complex.Basic

/-!
# Right complexification of a free abelian group

For an abelian group `U` the right tensor product `U ⊗_ℤ ℂ` is a complex vector space through the
right factor. A finite integral basis `e` of `U` gives the coordinates `x ⊗ z ↦ (e_i^*(x) z)_i`,
with inverse `z ↦ ∑ e_i ⊗ z_i` and basis `e_i ⊗ 1`. For finite free `U` the dual extends:
`λ ⊗ z ↦ (x ⊗ w ↦ z w λ(x))` identifies `U^* ⊗_ℤ ℂ` with the complex dual of `U ⊗_ℤ ℂ`, sending
the extended dual basis to the dual basis. On a finite-dimensional complex vector space `S`,
`s ⊗ λ ↦ (v ↦ λ(v) s)` identifies `S ⊗ S^*` with the endomorphisms; in a basis it sends
`e_i ⊗ e_j^*` to the matrix unit `E_{ij}`.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
universe u v w t

namespace RightComplexification

/-- The right complexification `U ⊗_ℤ ℂ`. -/
abbrev Carrier (U : Type u) [AddCommGroup U] [Module ℤ U] := U ⊗[ℤ] ℂ

/-- The complex structure through the right factor. -/
abbrev complexModule (U : Type u) [AddCommGroup U] [Module ℤ U] : Module ℂ (Carrier U) :=
  letI : Module ℤ (U ⊗[ℤ] ℂ) := TensorProduct.instModule
  letI : Module ℤ (ℂ ⊗[ℤ] U) := TensorProduct.instModule
  (TensorProduct.comm ℤ U ℂ).toAddEquiv.module ℂ

attribute [instance] complexModule

/-- The right complexification is the left one. -/
def toLeft (U : Type u) [AddCommGroup U] [Module ℤ U] : Carrier U ≃ₗ[ℂ] (ℂ ⊗[ℤ] U) :=
  letI : Module ℤ (U ⊗[ℤ] ℂ) := TensorProduct.instModule
  letI : Module ℤ (ℂ ⊗[ℤ] U) := TensorProduct.instModule
  { toAddEquiv := (TensorProduct.comm ℤ U ℂ).toAddEquiv
    map_smul' := fun _ _ => (TensorProduct.comm ℤ U ℂ).toAddEquiv.apply_symm_apply _ }

theorem toLeft_tmul {U : Type u} [AddCommGroup U] [Module ℤ U] (x : U) (z : ℂ) :
    toLeft U (x ⊗ₜ[ℤ] z) = z ⊗ₜ[ℤ] x := rfl

theorem scalar_tmul {U : Type u} [AddCommGroup U] [Module ℤ U] (a z : ℂ) (x : U) :
    a • (x ⊗ₜ[ℤ] z : Carrier U) = x ⊗ₜ[ℤ] (a*z) := by
  apply (toLeft U).injective
  rw [map_smul, toLeft_tmul, toLeft_tmul, TensorProduct.smul_tmul', smul_eq_mul]

/-- The coordinates of an integral basis. -/
def coordinates {U : Type u} [AddCommGroup U] [Module ℤ U] {ι : Type v} [Fintype ι]
    (e : Module.Basis ι ℤ U) : Carrier U ≃ₗ[ℂ] (ι → ℂ) :=
  (toLeft U).trans (e.baseChange ℂ).equivFun

/-- The extended basis. -/
def basis {U : Type u} [AddCommGroup U] [Module ℤ U] {ι : Type v} [Fintype ι]
    (e : Module.Basis ι ℤ U) : Module.Basis ι ℂ (Carrier U) := Module.Basis.ofEquivFun (coordinates e)

theorem coordinates_tmul {U : Type u} [AddCommGroup U] [Module ℤ U] {ι : Type v} [Fintype ι]
    (e : Module.Basis ι ℤ U) (x : U) (z : ℂ) (i : ι) : coordinates e (x ⊗ₜ[ℤ] z) i = (e.repr x i : ℂ)*z := by
  show (e.baseChange ℂ).repr (z ⊗ₜ[ℤ] x) i = _
  rw [Module.Basis.baseChange_repr_tmul, zsmul_eq_mul]

theorem coordinates_inverse {U : Type u} [AddCommGroup U] [Module ℤ U] {ι : Type v} [Fintype ι]
    (e : Module.Basis ι ℤ U) (z : ι → ℂ) : (coordinates e).symm z = ∑ i, e i ⊗ₜ[ℤ] z i := by
  classical
  rw [LinearEquiv.symm_apply_eq]
  funext j
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [coordinates_tmul, Module.Basis.repr_self, Finsupp.single_eq_same]; simp
  · intro i _ hij
    rw [coordinates_tmul, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij.symm]; simp
  · intro h; exact absurd (Finset.mem_univ j) h

theorem coordinates_inverse_finTwo {U : Type u} [AddCommGroup U] [Module ℤ U]
    (e : Module.Basis (Fin 2) ℤ U) (z : Fin 2 → ℂ) :
    (coordinates e).symm z = e 0 ⊗ₜ[ℤ] z 0 + e 1 ⊗ₜ[ℤ] z 1 := by
  rw [coordinates_inverse, Fin.sum_univ_two]

theorem basis_tmul {U : Type u} [AddCommGroup U] [Module ℤ U] {ι : Type v} [Fintype ι]
    (e : Module.Basis ι ℤ U) (i : ι) : basis e i = e i ⊗ₜ[ℤ] (1:ℂ) := by
  classical
  rw [basis, Module.Basis.coe_ofEquivFun]
  show (coordinates e).symm (Pi.single i 1) = _
  rw [coordinates_inverse, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The extension of integral duals to complex duals. -/
def dualExtension {U : Type u} [AddCommGroup U] [Module ℤ U] [Module.Free ℤ U] [Module.Finite ℤ U] :
    Carrier (Module.Dual ℤ U) ≃ₗ[ℂ] Module.Dual ℂ (Carrier U) :=
  letI : Module ℤ (ℂ ⊗[ℤ] U) := TensorProduct.instModule
  (toLeft (Module.Dual ℤ U)).trans (((TensorProduct.isBaseChange ℤ U ℂ).toDualBaseChange).trans
    (Module.Dual.congr (toLeft U).symm))

theorem dualExtension_tmul {U : Type u} [AddCommGroup U] [Module ℤ U] [Module.Free ℤ U] [Module.Finite ℤ U]
    (lam : Module.Dual ℤ U) (x : U) (z w : ℂ) : dualExtension (lam ⊗ₜ[ℤ] z) (x ⊗ₜ[ℤ] w) = z*w*(lam x : ℂ) := by
  let : Module ℤ (ℂ ⊗[ℤ] U) := TensorProduct.instModule
  have e : (w ⊗ₜ[ℤ] x : ℂ ⊗[ℤ] U) = w • (TensorProduct.mk ℤ ℂ U 1) x := by
    rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  show ((TensorProduct.isBaseChange ℤ U ℂ).toDualBaseChange (z ⊗ₜ[ℤ] lam)) (toLeft U (x ⊗ₜ[ℤ] w)) = _
  rw [toLeft_tmul, e, map_smul, IsBaseChange.toDualBaseChange_tmul, smul_eq_mul, algebraMap_int_eq, eq_intCast]
  ring

theorem dualExtension_basis {U : Type u} [AddCommGroup U] [Module ℤ U] [Module.Free ℤ U] [Module.Finite ℤ U]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℤ U) (i : ι) :
    dualExtension (e.dualBasis i ⊗ₜ[ℤ] (1:ℂ)) = (basis e).dualBasis i := by
  refine (basis e).ext fun j => ?_
  rw [Module.Basis.dualBasis_apply_self, basis_tmul, dualExtension_tmul, Module.Basis.dualBasis_apply_self]
  split_ifs <;> simp

/-- The evaluation identification of `S ⊗ S^*` with the endomorphisms. -/
def tensorEvaluation {S : Type u} [AddCommGroup S] [Module ℂ S] [Module.Free ℂ S] [Module.Finite ℂ S] :
    (S ⊗[ℂ] Module.Dual ℂ S) ≃ₗ[ℂ] Module.End ℂ S :=
  (TensorProduct.comm ℂ S (Module.Dual ℂ S)).trans (dualTensorHomEquiv ℂ S S)

theorem tensorEvaluation_value {S : Type u} [AddCommGroup S] [Module ℂ S] [Module.Free ℂ S] [Module.Finite ℂ S]
    (s v : S) (lam : Module.Dual ℂ S) : tensorEvaluation (s ⊗ₜ[ℂ] lam) v = lam v • s := by
  simp [tensorEvaluation, dualTensorHomEquiv, dualTensorHom_apply]

theorem tensorEvaluation_matrixUnit {S : Type u} [AddCommGroup S] [Module ℂ S] [Module.Free ℂ S] [Module.Finite ℂ S]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℂ S) (i j : ι) :
    LinearMap.toMatrix e e (tensorEvaluation (e i ⊗ₜ[ℂ] e.dualBasis j)) = Matrix.single i j 1 := by
  ext k l
  rw [LinearMap.toMatrix_apply, tensorEvaluation_value, Module.Basis.dualBasis_apply_self, map_smul,
    Module.Basis.repr_self, Matrix.single_apply]
  by_cases hk : i = k
  · subst hk
    by_cases hl : j = l
    · subst hl; simp
    · simp [hl, Ne.symm hl]
  · by_cases hl : j = l
    · subst hl; simp [hk, Ne.symm hk]
    · simp [hk, hl, Ne.symm hl]

theorem matrix_coordinates {S : Type u} [AddCommGroup S] [Module ℂ S]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℂ S) (A : Module.End ℂ S) :
    Matrix.toLin' (LinearMap.toMatrix e e A) = e.equivFun.toLinearMap ∘ₗ A ∘ₗ e.equivFun.symm.toLinearMap := by
  refine LinearMap.ext fun v => ?_
  rw [Matrix.toLin'_apply]
  have h := LinearMap.toMatrix_mulVec_repr e e A (e.equivFun.symm v)
  have hv : ⇑(e.repr (e.equivFun.symm v)) = v := by
    funext i; rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [hv] at h
  rw [h]; rfl

end RightComplexification
