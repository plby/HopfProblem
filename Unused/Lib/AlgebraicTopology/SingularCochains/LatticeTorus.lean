/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.SingularCochains.LatticeTorus

/-!
# Unused statements on primitive kernel tori

For a finite free lattice `L` and a surjective character `χ : L → ℤ`, the torus of `ker χ` is the
kernel of the circle character of `χ` (split `L = ker χ ⊕ ℤ v` with `χ v = 1`,
`primitiveKernelHomeomorph`), and an automorphism `B` with `χ B = χ` restricts to `ker χ`
(`kernelAutomorphism`) with the same determinant (`kernelAutomorphism_det`) and preserves the
kernel of the circle character (`primitiveKernel_invariant`).  Moved verbatim from
`Lib.AlgebraicTopology.SingularCochains.LatticeTorus`.
-/

noncomputable section
universe u v w
open CategoryTheory AlgebraicTopology
open scoped BigOperators Matrix DirectSum TensorProduct
open Topology
open scoped ContinuousMap

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-! ## Primitive kernel tori -/

section PrimitiveKernel

variable {L : Type} [AddCommGroup L]

/-- The torus of `ker χ` is the kernel of the circle character of a surjective `χ`. -/
def primitiveKernelHomeomorph {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (χ : L →ₗ[ℤ] ℤ) (hχ : Function.Surjective χ) :
    latticeTorus (LinearMap.ker χ) ≃ₜ {x : latticeTorus L | latticeCharacter χ x = 0} where
  toFun x := ⟨latticeTorusMap (LinearMap.ker χ).subtype x, by
    change latticeCharacter χ (latticeTorusMap (LinearMap.ker χ).subtype x) = 0
    rw [latticeCharacter_latticeTorusMap]
    have h0 : χ ∘ₗ (LinearMap.ker χ).subtype = 0 := by
      ext ⟨y, hy⟩
      exact hy
    rw [h0]
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (((latticeFunctional 0 y : ℝ)) : AddCircle (1 : ℝ)) = 0
    simp [latticeFunctional]⟩
  invFun z := latticeTorusMap (kernelProjection χ (Classical.choose (hχ 1))
    (Classical.choose_spec (hχ 1))) z.1
  left_inv x := by
    simp only
    rw [latticeTorusMap_comp_apply, kernelProjection_subtype, latticeTorusMap_id_apply]
  right_inv := by
    rintro ⟨z, hz⟩
    apply Subtype.ext
    simp only
    rw [latticeTorusMap_comp_apply]
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    change latticeCharacter χ (QuotientAddGroup.mk y) = 0 at hz
    change (((latticeFunctional χ y : ℝ)) : AddCircle (1 : ℝ)) = 0 at hz
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    change QuotientAddGroup.mk (((LinearMap.ker χ).subtype ∘ₗ kernelProjection χ _ _).baseChange ℝ y) =
      QuotientAddGroup.mk y
    rw [baseChange_kernelProjection, ← hn, QuotientAddGroup.eq_iff_sub_mem, sub_sub_cancel_left]
    refine ⟨-(n • Classical.choose (hχ 1)), ?_⟩
    change (1 : ℝ) ⊗ₜ[ℤ] (-(n • Classical.choose (hχ 1))) =
      -((n • (1 : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] Classical.choose (hχ 1)))
    rw [TensorProduct.tmul_neg, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  continuous_toFun := (latticeTorusMap (LinearMap.ker χ).subtype).hom.continuous.subtype_mk _
  continuous_invFun := (latticeTorusMap _).hom.continuous.comp continuous_subtype_val

theorem primitiveKernelHomeomorph_val {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (χ : L →ₗ[ℤ] ℤ) (hχ : Function.Surjective χ) (x : latticeTorus (LinearMap.ker χ)) :
    (primitiveKernelHomeomorph χ hχ x).val = latticeTorusMap (LinearMap.ker χ).subtype x :=
  rfl

/-- The restriction to `ker χ` of an automorphism `B` with `χ B = χ`. -/
def kernelAutomorphism {L : Type} [AddCommGroup L] (χ : L →ₗ[ℤ] ℤ)
    (B : L ≃ₗ[ℤ] L) (hB : χ.comp B.toLinearMap = χ) : LinearMap.ker χ ≃ₗ[ℤ] LinearMap.ker χ :=
  have hB' : χ.comp B.symm.toLinearMap = χ := by
    ext x
    have := LinearMap.congr_fun hB (B.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact this.symm
  LinearEquiv.ofLinearMap (B.toLinearMap.restrict (mem_ker_of_comp_eq χ _ hB))
    (B.symm.toLinearMap.restrict (mem_ker_of_comp_eq χ _ hB'))
    (by ext x; simp) (by ext x; simp)

theorem kernelAutomorphism_val {L : Type} [AddCommGroup L] (χ : L →ₗ[ℤ] ℤ)
    (B : L ≃ₗ[ℤ] L) (hB : χ.comp B.toLinearMap = χ) (x : LinearMap.ker χ) :
    (kernelAutomorphism χ B hB x).val = B x.val :=
  rfl

theorem kernelAutomorphism_det {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (χ : L →ₗ[ℤ] ℤ) (hχ : Function.Surjective χ) (B : L ≃ₗ[ℤ] L) (hB : χ.comp B.toLinearMap = χ) :
    LinearMap.det (kernelAutomorphism χ B hB).toLinearMap = LinearMap.det B.toLinearMap := by
  have : Module.Free ℤ (L ⧸ LinearMap.ker χ) :=
    Module.Free.of_equiv (χ.quotKerEquivOfSurjective hχ).symm
  have hle : LinearMap.ker χ ≤ (LinearMap.ker χ).comap B.toLinearMap :=
    fun x hx => mem_ker_of_comp_eq χ _ hB x hx
  rw [LinearMap.det_eq_det_mul_det (LinearMap.ker χ) B.toLinearMap hle]
  have hQ : (LinearMap.ker χ).mapQ (LinearMap.ker χ) B.toLinearMap hle = LinearMap.id := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      LinearMap.id_comp]
    apply (Submodule.Quotient.eq _).mpr
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hB, sub_self]
  rw [hQ, LinearMap.det_id, mul_one]
  rfl

theorem primitiveKernel_invariant {L : Type} [AddCommGroup L] (χ : L →ₗ[ℤ] ℤ)
    (B : L ≃ₗ[ℤ] L) (hB : χ.comp B.toLinearMap = χ) (x : latticeTorus L)
    (hx : latticeCharacter χ x = 0) : latticeCharacter χ (latticeTorusMap B.toLinearMap x) = 0 := by
  rw [latticeCharacter_latticeTorusMap, hB, hx]

end PrimitiveKernel

end SingularIntegralCohomology

end

#print axioms SingularIntegralCohomology.primitiveKernelHomeomorph
#print axioms SingularIntegralCohomology.primitiveKernelHomeomorph_val
#print axioms SingularIntegralCohomology.kernelAutomorphism
#print axioms SingularIntegralCohomology.kernelAutomorphism_val
#print axioms SingularIntegralCohomology.kernelAutomorphism_det
#print axioms SingularIntegralCohomology.primitiveKernel_invariant
