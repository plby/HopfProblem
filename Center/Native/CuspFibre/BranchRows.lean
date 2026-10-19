/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.LatticeTableHigher
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The integral branch matrices of the hexagonal toric surface

These are the two nonzero row maps in the branch table of the marked cusp. Their kernels
and cokernels are computed over the integers, with explicit coordinates. Identifying this
table with the cohomology of the concrete central fibre requires the branch resolution.
-/

noncomputable section

open scoped Matrix

namespace Center.Native.CuspFibre

/-- The branch map on degree-zero cohomology: the same oriented branch sum at both vertices. -/
def branchZero : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x 0 - x 1 + x 2, x 0 - x 1 + x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

/-- The degree-two branch map in the divisor coordinates `(a,b₁,b₂,b₃)`. -/
def branchTwo : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) where
  toFun x := let s := -x 0 + x 1 + x 2 + x 3; ![s, -s, s]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

/-- The two free coordinates in the kernel of the degree-zero branch map. -/
def branchZeroKernelEquiv : LinearMap.ker branchZero ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.1 1, x.1 2]
  invFun z := ⟨![z 0 - z 1, z 0, z 1], by
    ext i; fin_cases i <;> simp [branchZero]⟩
  left_inv x := by
    have h := congrFun x.2 0
    change x.1 0 - x.1 1 + x.1 2 = 0 at h
    apply Subtype.ext
    ext i; fin_cases i <;> simp <;> omega
  right_inv z := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' a x := by ext i; fin_cases i <;> rfl

/-- The three free coordinates in the kernel of the degree-two branch map. -/
def branchTwoKernelEquiv : LinearMap.ker branchTwo ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun x := ![x.1 1, x.1 2, x.1 3]
  invFun z := ⟨![z 0 + z 1 + z 2, z 0, z 1, z 2], by
    ext i; fin_cases i <;> simp [branchTwo] <;> ring⟩
  left_inv x := by
    have h := congrFun x.2 0
    change -x.1 0 + x.1 1 + x.1 2 + x.1 3 = 0 at h
    apply Subtype.ext
    ext i; fin_cases i <;> simp <;> omega
  right_inv z := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' a x := by ext i; fin_cases i <;> rfl

/-- The difference of the two vertex coordinates. -/
def branchZeroProjection : (Fin 2 → ℤ) →ₗ[ℤ] ℤ where
  toFun x := x 1 - x 0
  map_add' x y := by simp; ring
  map_smul' a x := by simp; ring

/-- The two coordinates modulo the alternating branch vector. -/
def branchTwoProjection : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x 1 + x 0, x 2 - x 0]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

theorem range_branchZero : LinearMap.range branchZero = LinearMap.ker branchZeroProjection := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change branchZeroProjection (branchZero y) = 0
    simp [branchZeroProjection, branchZero]
  · intro hx
    change x 1 - x 0 = 0 at hx
    refine ⟨![x 0, 0, 0], ?_⟩
    ext i; fin_cases i <;> simp [branchZero] <;> omega

theorem range_branchTwo : LinearMap.range branchTwo = LinearMap.ker branchTwoProjection := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change branchTwoProjection (branchTwo y) = 0
    ext i; fin_cases i <;> simp [branchTwoProjection, branchTwo] <;> ring
  · intro hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    change x 1 + x 0 = 0 at h0
    change x 2 - x 0 = 0 at h1
    refine ⟨![-x 0, 0, 0, 0], ?_⟩
    ext i; fin_cases i <;> simp [branchTwo] <;> omega

theorem branchZeroProjection_surjective : Function.Surjective branchZeroProjection :=
  fun z => ⟨![0, z], by simp [branchZeroProjection]⟩

theorem branchTwoProjection_surjective : Function.Surjective branchTwoProjection :=
  fun z => ⟨![0, z 0, z 1], by ext i; fin_cases i <;> simp [branchTwoProjection]⟩

/-- The cokernel of the degree-zero branch map is infinite cyclic, with no torsion. -/
def branchZeroCokernelEquiv : ((Fin 2 → ℤ) ⧸ LinearMap.range branchZero) ≃ₗ[ℤ] ℤ :=
  (Submodule.quotEquivOfEq _ _ range_branchZero).trans
    (branchZeroProjection.quotKerEquivOfSurjective branchZeroProjection_surjective)

/-- The cokernel of the degree-two branch map is free of rank two. -/
def branchTwoCokernelEquiv : ((Fin 3 → ℤ) ⧸ LinearMap.range branchTwo) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (Submodule.quotEquivOfEq _ _ range_branchTwo).trans
    (branchTwoProjection.quotKerEquivOfSurjective branchTwoProjection_surjective)

/-- The three selected mixed-collapse columns in the boundary-curve basis. -/
def mixedCertificate : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 1, 1; 1, 0, 0]

theorem det_mixedCertificate : mixedCertificate.det = 1 := by decide

/-- The selected mixed-collapse matrix has an integral inverse. -/
def mixedCertificateEquiv : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun x := ![x 1, x 0 + x 1 + x 2, x 0]
  invFun y := ![y 2, y 0, y 1 - y 2 - y 0]
  left_inv x := by ext i; fin_cases i <;> simp <;> ring
  right_inv y := by ext i; fin_cases i <;> simp <;> ring
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

theorem mixedCertificateEquiv_apply (x : Fin 3 → ℤ) :
    mixedCertificateEquiv x = mixedCertificate *ᵥ x := by
  ext i; fin_cases i <;> simp [mixedCertificateEquiv, mixedCertificate,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc]

end Center.Native.CuspFibre
