/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Invariant rank-one transvections

For a linear form `γ` and a vector `d` with `γ d = 0`, the shears
`S_z = I - z (d ⊗ γ)`, `S_z x = x - z γ(x) d`, are the transvections `transvection γ (-z • d)`.
They form a one-parameter group (`S_z S_t = S_{z+t}`), preserve `γ`, fix `ker γ` pointwise and move
every vector along `d`.  They commute with every linear map preserving `γ` and fixing `d`, have
determinant one, and preserve every alternating form `Q` with `Q(x, d) = a γ(x)`.
-/

universe u v w

@[expose] public noncomputable section

set_option autoImplicit false

open Set Function Filter
open scoped BigOperators Matrix

namespace InvariantTransvection

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- The shear `x ↦ x - z γ(x) d`. -/
def shear (gamma : E →ₗ[R] R) (d : E) (z : R) : E →ₗ[R] E :=
  LinearMap.transvection gamma (-z • d)

private theorem shear_apply (gamma : E →ₗ[R] R) (d : E) (z : R) (x : E) :
    shear gamma d z x = x - (z * gamma x) • d := by
  simp [shear, LinearMap.transvection.apply, smul_smul, sub_eq_add_neg, neg_smul, mul_comm]

/-- The shears form a one-parameter group preserving `γ`, fixing `ker γ` and moving along `d`. -/
theorem laws (gamma : E →ₗ[R] R) (d : E) (hd : gamma d = 0) (z t : R) :
  (shear gamma d z).comp (shear gamma d t) = shear gamma d (z+t) ∧
  (shear gamma d z).comp (shear gamma d (-z)) = LinearMap.id ∧
  (∀ x, gamma (shear gamma d z x) = gamma x) ∧
  (∀ x, gamma x = 0 → shear gamma d z x = x) ∧
  (∀ x, shear gamma d z x - x ∈ Submodule.span R {d}) := by
  have hγ : ∀ s x, gamma (shear gamma d s x) = gamma x := by
    intro s x; simp [shear_apply, hd]
  refine ⟨?_, ?_, hγ z, ?_, ?_⟩
  · ext x
    simp only [LinearMap.comp_apply, shear_apply, map_sub, map_smul, hd, mul_zero]
    module
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, shear_apply, map_sub, map_smul, hd,
      mul_zero]
    module
  · intro x hx; simp [shear_apply, hx]
  · intro x
    rw [shear_apply, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d))

/-- A shear commutes with every linear map preserving `γ` and fixing `d`. -/
theorem centralizes (gamma : E →ₗ[R] R) (d : E) (z : R) (A : E →ₗ[R] E)
    (hgamma : gamma.comp A = gamma) (hd : A d = d) :
  (shear gamma d z).comp A = A.comp (shear gamma d z) := by
  ext x
  have hx : gamma (A x) = gamma x := LinearMap.congr_fun hgamma x
  simp only [LinearMap.comp_apply, shear_apply, map_sub, map_smul, hx, hd]

/-- A shear along a vector of `ker γ` has determinant one. -/
theorem determinant [Module.Free R E] [Module.Finite R E]
    (gamma : E →ₗ[R] R) (d : E) (hd : gamma d = 0) (z : R) :
  LinearMap.det (shear gamma d z) = 1 := by
  rw [shear, LinearMap.transvection.det]
  simp [hd]

/-- A shear preserves every alternating form `Q` with `Q(x, d) = a γ(x)`. -/
theorem preserves_form (gamma : E →ₗ[R] R) (d : E) (z a : R)
    (Q : E →ₗ[R] E →ₗ[R] R) (hQ : ∀ x, Q x x = 0)
    (hcompat : ∀ x, Q x d = a * gamma x) (x y : E) :
  Q (shear gamma d z x) (shear gamma d z y) = Q x y := by
  have hskew : ∀ u w, Q u w = - Q w u := by
    intro u w
    have h := hQ (u + w)
    simp only [map_add, LinearMap.add_apply, hQ, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  have hdd : a * gamma d = 0 := by rw [← hcompat]; exact hQ d
  have hdy : Q d y = - (a * gamma y) := by rw [hskew, hcompat]
  simp only [shear_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hcompat, hdy]
  linear_combination (z ^ 2 * gamma x * gamma y) * hdd

end InvariantTransvection
