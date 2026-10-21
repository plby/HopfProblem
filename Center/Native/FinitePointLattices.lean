/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.FinitePointQuotients
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Lib.RepresentationTheory.CyclicIntegralAlgebra

/-!
# The lattice coordinates at the two finite cone points

The integral splitting `Λ = ℤ vᵢ ⊕ K`, `K = ker γ = ⟨eu, ew, eδ⟩`, of P004 for the specified data:
the coordinates `(σᵢ γ, αᵢ, βᵢ, zᵢ)` with `α₁ = u - 2γ`, `β₁ = w + 4γ`, `α₂ = u - 3γ`, `β₂ = w + 3γ`,
`zᵢ = δ`, given by unimodular matrices (`coordinateMatrix`, `coordinateEquiv`), and the
restrictions `Bᵢ = Aᵢ|_K` (`kernelMatrix`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Center.Native.FinitePoint

namespace Center.Native.FinitePoint.Lattice

/-- The unimodular coordinate change `(σᵢ γ, αᵢ, βᵢ, zᵢ)` of P004. -/
def coordinateMatrix (i : Fin 2) : Center.Native.M4 :=
  if i = 0 then !![1,0,0,0; -2,1,0,0; 4,0,1,0; 0,0,0,1]
  else !![-1,0,0,0; -3,1,0,0; 3,0,1,0; 0,0,0,1]

/-- The kernel `K = ker γ` in the coordinates `(u, w, δ)`. -/
def kernelCoordinates : LinearMap.ker Center.Native.γ ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun k := ![(k : Center.Native.Λ) 1, (k : Center.Native.Λ) 2, (k : Center.Native.Λ) 3]
  invFun y := ⟨![0, y 0, y 1, y 2], by simp [LinearMap.mem_ker, Center.Native.γ]⟩
  map_add' k l := by
    ext j; fin_cases j <;> simp
  map_smul' c k := by
    ext j; fin_cases j <;> simp
  left_inv k := by
    have h0 : (k : Center.Native.Λ) 0 = 0 := by
      have := k.property
      simpa [LinearMap.mem_ker, Center.Native.γ] using this
    apply Subtype.ext
    ext j; fin_cases j <;> simp [h0]
  right_inv y := by
    ext j; fin_cases j <;> simp

@[simp] theorem kernelCoordinates_apply (k : LinearMap.ker Center.Native.γ) :
    kernelCoordinates k = ![(k : Center.Native.Λ) 1, (k : Center.Native.Λ) 2, (k : Center.Native.Λ) 3] :=
  rfl

/-- The coordinates `Λ ≃ ℤ × ℤ³`, `x ↦ (σᵢ γ(x), x - σᵢ γ(x) vᵢ)`, of the primitive splitting. -/
def coordinateEquiv (i : Fin 2) : Center.Native.Λ ≃ₗ[ℤ] (ℤ × (Fin 3 → ℤ)) :=
  (CyclicIntegralAlgebra.primitiveCharacterEquiv Center.Native.γ (translation i) (sign i)
    (sign_eq i) (translation_character i)).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℤ ℤ) kernelCoordinates)

/-- The coordinates are given by the unimodular matrix `coordinateMatrix i`. -/
theorem coordinateEquiv_apply (i : Fin 2) (x : Center.Native.Λ) :
    coordinateEquiv i x = ((coordinateMatrix i).mulVec x 0,
      ![(coordinateMatrix i).mulVec x 1, (coordinateMatrix i).mulVec x 2, (coordinateMatrix i).mulVec x 3]) := by
  refine Prod.ext ?_ ?_
  · show sign i * Center.Native.γ x = _
    fin_cases i <;>
      simp [coordinateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sign, Center.Native.γ]
  · show kernelCoordinates ⟨x - (sign i * Center.Native.γ x) • translation i, _⟩ = _
    rw [kernelCoordinates_apply]
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [coordinateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        sign, translation, Center.Native.γ, Center.Native.v₁, Center.Native.v₂, Center.Native.ε,
        Center.Native.ε'] <;> ring

/-- The restrictions `Bᵢ = Aᵢ|_K` in the coordinates `(u, w, δ)`. -/
def kernelMatrix (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℤ :=
  if i = 0 then !![0,1,0; -1,-1,0; 1,0,1] else !![0,-1,0; 1,0,0; 0,1,1]

/-- `Aᵢ` restricted to `K` is `Bᵢ`. -/
theorem kernelMatrix_restriction (i : Fin 2) (x : Fin 3 → ℤ) :
    (matrix i).mulVec ![0, x 0, x 1, x 2] =
      ![0, (kernelMatrix i).mulVec x 0, (kernelMatrix i).mulVec x 1, (kernelMatrix i).mulVec x 2] := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, kernelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Center.Native.A₁,
      Center.Native.A₂]

/-- Every integral solution of `2x + y + 3z = 0` is in the image of `B₁ - I`. -/
theorem kernel_witness_three (x y z : ℤ) (h : 2*x + y + 3*z = 0) :
    (kernelMatrix 0 - 1).mulVec ![z,x+z,0] = ![x,y,z] := by
  ext j
  fin_cases j <;> simp [kernelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Matrix.one_apply]
  linarith

/-- Every integral solution of `x + y + 2z = 0` is in the image of `B₂ - I`. -/
theorem kernel_witness_four (x y z : ℤ) (h : x + y + 2*z = 0) :
    (kernelMatrix 1 - 1).mulVec ![-x-z,z,0] = ![x,y,z] := by
  ext j
  fin_cases j <;> simp [kernelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Matrix.one_apply]
  linarith

/-- The cube basis `(e_u - e_w + e_δ, ...)`: the columns are a basis in which `B₁` is the cyclic
permutation of the coordinates. -/
def cubeBasisMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0,-1,1; 1,0,-1; 0,1,0]

theorem cubeBasisMatrix_det : cubeBasisMatrix.det = 1 := by
  simp [cubeBasisMatrix, Matrix.det_fin_three]

/-- `B₁` acts on the cube basis as the cyclic permutation `(0 1 2)`. -/
theorem cubeBasisMatrix_conjugacy : kernelMatrix 0 * cubeBasisMatrix = cubeBasisMatrix * !![0,1,0; 0,0,1; 1,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kernelMatrix, cubeBasisMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

/-! ## The exterior action of the restricted monodromies -/

/-- The matrices `(Bᵢ)ᵀ` of the pullback action on `H¹(T³)` in the coordinate basis. -/
def exteriorOne (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℤ :=
  if i = 0 then !![0,-1,1; 1,-1,0; 0,0,1] else !![0,1,0; -1,0,1; 0,0,1]

/-- The matrices `∧²(Bᵢ)ᵀ` of the pullback action on `H²(T³)` in the basis of coordinate planes. -/
def exteriorTwo (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℤ :=
  if i = 0 then !![1,-1,1; 0,0,-1; 0,1,-1] else !![1,0,1; 0,0,1; 0,-1,0]

/-- The norm `1 + B₁ᵀ + (B₁ᵀ)²` in degree one. -/
theorem norm_1_1 : (∑ j ∈ Finset.range (order 0), exteriorOne 0 ^ j) = !![0,0,2; 0,0,1; 0,0,3] := by
  decide

/-- The norm `1 + ∧²B₁ᵀ + (∧²B₁ᵀ)²` in degree two. -/
theorem norm_1_2 : (∑ j ∈ Finset.range (order 0), exteriorTwo 0 ^ j) = !![3,-1,2; 0,0,0; 0,0,0] := by
  decide

/-- The norm `1 + B₂ᵀ + (B₂ᵀ)² + (B₂ᵀ)³` in degree one. -/
theorem norm_2_1 : (∑ j ∈ Finset.range (order 1), exteriorOne 1 ^ j) = !![0,0,2; 0,0,2; 0,0,4] := by
  decide

/-- The norm `1 + ∧²B₂ᵀ + (∧²B₂ᵀ)² + (∧²B₂ᵀ)³` in degree two. -/
theorem norm_2_2 : (∑ j ∈ Finset.range (order 1), exteriorTwo 1 ^ j) = !![4,-2,2; 0,0,0; 0,0,0] := by
  decide

/-- The primitive invariant vectors `(2, 1, 3)` and `(1, 1, 2)` of `Bᵢᵀ` in degree one. -/
def etaKernel (i : Fin 2) : Fin 3 → ℤ :=
  if i = 0 then ![2,1,3] else ![1,1,2]

/-- The invariants of `Bᵢᵀ` in degree one are generated by `etaKernel i`. -/
theorem kernel_exteriorOne (i : Fin 2) : LinearMap.ker (Matrix.toLin' (exteriorOne i - 1)) =
    Submodule.span ℤ ({etaKernel i} : Set (Fin 3 → ℤ)) := by
  ext x
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
  fin_cases i
  · constructor
    · intro hx
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      simp [exteriorOne, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.sub_apply,
        Matrix.one_apply] at h0 h1
      refine ⟨x 1, ?_⟩
      ext j
      fin_cases j <;> simp [etaKernel]
      all_goals omega
    · rintro ⟨c, rfl⟩
      ext j
      fin_cases j <;> simp [exteriorOne, etaKernel, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        Matrix.sub_apply, Matrix.one_apply] <;> ring
  · constructor
    · intro hx
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      simp [exteriorOne, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.sub_apply,
        Matrix.one_apply] at h0 h1
      refine ⟨x 0, ?_⟩
      ext j
      fin_cases j <;> simp [etaKernel]
      all_goals omega
    · rintro ⟨c, rfl⟩
      ext j
      fin_cases j <;> simp [exteriorOne, etaKernel, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        Matrix.sub_apply, Matrix.one_apply]
      all_goals ring

/-- The invariants of `∧²Bᵢᵀ` in degree two are generated by the first coordinate plane. -/
theorem kernel_exteriorTwo (i : Fin 2) : LinearMap.ker (Matrix.toLin' (exteriorTwo i - 1)) =
    Submodule.span ℤ ({![1,0,0]} : Set (Fin 3 → ℤ)) := by
  ext x
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
  fin_cases i <;> constructor
  · intro hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp [exteriorTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.sub_apply,
      Matrix.one_apply] at h0 h1
    refine ⟨x 0, ?_⟩
    ext j; fin_cases j <;> simp <;> omega
  · rintro ⟨c, rfl⟩
    ext j
    fin_cases j <;> simp [exteriorTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.sub_apply, Matrix.one_apply]
  · intro hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp [exteriorTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.sub_apply,
      Matrix.one_apply] at h0 h1
    refine ⟨x 0, ?_⟩
    ext j; fin_cases j <;> simp <;> omega
  · rintro ⟨c, rfl⟩
    ext j
    fin_cases j <;> simp [exteriorTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.sub_apply, Matrix.one_apply]

/-- The image of `B₁ᵀ - 1` in degree one is the kernel of the third coordinate. -/
theorem range_exteriorOne_1 : LinearMap.range (Matrix.toLin' (exteriorOne 0 - 1)) =
    LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℤ) →ₗ[ℤ] ℤ) := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.proj_apply]
  constructor
  · rintro ⟨x, rfl⟩
    simp [exteriorOne, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_succ]
  · intro hy
    refine ⟨![y 1, 0, y 0 + y 1], ?_⟩
    ext j
    fin_cases j <;> simp [exteriorOne, Matrix.toLin'_apply]
    all_goals omega

/-- The functionals `λ₁ = 3x - y + 2z`, `λ₂ = 2x - y + z` cutting out the images in degree two. -/
def lambda (i : Fin 2) : (Fin 3 → ℤ) →ₗ[ℤ] ℤ :=
  if i = 0 then 3 • LinearMap.proj 0 - LinearMap.proj 1 + 2 • LinearMap.proj 2
  else 2 • LinearMap.proj 0 - LinearMap.proj 1 + LinearMap.proj 2

theorem lambda_apply (i : Fin 2) (x : Fin 3 → ℤ) :
    lambda i x = if i = 0 then 3 * x 0 - x 1 + 2 * x 2 else 2 * x 0 - x 1 + x 2 := by
  fin_cases i <;> simp [lambda]

/-- The image of `∧²B₁ᵀ - 1` in degree two is the kernel of `λ₁`. -/
theorem range_exteriorTwo_1 : LinearMap.range (Matrix.toLin' (exteriorTwo 0 - 1)) =
    LinearMap.ker (lambda 0) := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker, lambda_apply, if_pos rfl]
  constructor
  · rintro ⟨x, rfl⟩
    simp [exteriorTwo, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_succ]
    ring
  · intro hy
    refine ⟨![0, -2 * y 0 - y 2, -y 0 - y 2], ?_⟩
    ext j
    fin_cases j <;> simp [exteriorTwo, Matrix.toLin'_apply]
    all_goals omega

/-- The image of `B₂ᵀ - 1` in degree one is the kernel of the third coordinate. -/
theorem range_exteriorOne_2 : LinearMap.range (Matrix.toLin' (exteriorOne 1 - 1)) =
    LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℤ) →ₗ[ℤ] ℤ) := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.proj_apply]
  constructor
  · rintro ⟨x, rfl⟩
    simp [exteriorOne, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_succ]
  · intro hy
    refine ⟨![0, y 0, y 0 + y 1], ?_⟩
    ext j
    fin_cases j <;> simp [exteriorOne, Matrix.toLin'_apply]
    all_goals omega

/-- The image of `∧²B₂ᵀ - 1` in degree two is the kernel of `λ₂`. -/
theorem range_exteriorTwo_2 : LinearMap.range (Matrix.toLin' (exteriorTwo 1 - 1)) =
    LinearMap.ker (lambda 1) := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker, lambda_apply, if_neg (by decide)]
  constructor
  · rintro ⟨x, rfl⟩
    simp [exteriorTwo, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_succ]
    ring
  · intro hy
    refine ⟨![0, y 0 - y 1, y 0], ?_⟩
    ext j
    fin_cases j <;> simp [exteriorTwo, Matrix.toLin'_apply]
    all_goals omega

theorem range_exteriorOne (i : Fin 2) : LinearMap.range (Matrix.toLin' (exteriorOne i - 1)) =
    LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℤ) →ₗ[ℤ] ℤ) := by
  fin_cases i
  · exact range_exteriorOne_1
  · exact range_exteriorOne_2

theorem range_exteriorTwo (i : Fin 2) : LinearMap.range (Matrix.toLin' (exteriorTwo i - 1)) =
    LinearMap.ker (lambda i) := by
  fin_cases i
  · exact range_exteriorTwo_1
  · exact range_exteriorTwo_2

theorem lambda_surjective (i : Fin 2) : Function.Surjective (lambda i) := fun z =>
  ⟨![0, -z, 0], by rw [lambda_apply]; fin_cases i <;> simp⟩

/-- The cokernel of `Bᵢᵀ - 1` in degree one, identified with `ℤ` by the third coordinate. -/
def cokernelOne (i : Fin 2) :
    ((Fin 3 → ℤ) ⧸ LinearMap.range (Matrix.toLin' (exteriorOne i - 1))) ≃ₗ[ℤ] ℤ :=
  (Submodule.quotEquivOfEq _ _ (range_exteriorOne i)).trans
    ((LinearMap.proj 2 : (Fin 3 → ℤ) →ₗ[ℤ] ℤ).quotKerEquivOfSurjective
      (fun z => ⟨Pi.single 2 z, by simp⟩))

theorem cokernelOne_mk (i : Fin 2) (x : Fin 3 → ℤ) :
    cokernelOne i (Submodule.Quotient.mk x) = x 2 :=
  rfl

/-- The cokernel of `∧²Bᵢᵀ - 1` in degree two, identified with `ℤ` by `λᵢ`. -/
def cokernelTwo (i : Fin 2) :
    ((Fin 3 → ℤ) ⧸ LinearMap.range (Matrix.toLin' (exteriorTwo i - 1))) ≃ₗ[ℤ] ℤ :=
  (Submodule.quotEquivOfEq _ _ (range_exteriorTwo i)).trans
    ((lambda i).quotKerEquivOfSurjective (lambda_surjective i))

theorem cokernelTwo_mk (i : Fin 2) (x : Fin 3 → ℤ) :
    cokernelTwo i (Submodule.Quotient.mk x) = lambda i x :=
  rfl

/-! ## The cokernel of `Aᵢ - I` on the lattice -/

/-- The functional `ηᵢ` on the homology lattice: `η₁ = 2u + w + 3δ`, `η₂ = u + w + 2δ`. -/
def etaLattice (i : Fin 2) : Center.Native.Λ →ₗ[ℤ] ℤ :=
  if i = 0 then 2 • LinearMap.proj 1 + LinearMap.proj 2 + 3 • LinearMap.proj 3
  else (LinearMap.proj 1 : Center.Native.Λ →ₗ[ℤ] ℤ) + LinearMap.proj 2 + 2 • LinearMap.proj 3

theorem etaLattice_apply (i : Fin 2) (x : Center.Native.Λ) :
    etaLattice i x = if i = 0 then 2 * x 1 + x 2 + 3 * x 3 else x 1 + x 2 + 2 * x 3 := by
  fin_cases i <;> simp [etaLattice]

/-- The kernel of `(γ, ηᵢ) : Λ → ℤ²` is the image of `Aᵢ - I`. -/
theorem kernel_character_pair (i : Fin 2) :
    LinearMap.ker (Center.Native.γ.prod (etaLattice i)) =
      LinearMap.range (Matrix.toLin' (matrix i - 1)) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  change (Center.Native.γ x, etaLattice i x) = 0 ↔ _
  rw [Prod.mk_eq_zero, etaLattice_apply]
  constructor
  · rintro ⟨h0, h1⟩
    simp only [Center.Native.γ, LinearMap.proj_apply] at h0
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, if_true] at h1
      refine ⟨![0, x 3, x 1 + x 3, 0], ?_⟩
      ext j
      fin_cases j <;> simp [matrix, Center.Native.A₁, Matrix.toLin'_apply] <;> omega
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false] at h1
      refine ⟨![0, -x 1 - x 3, x 3, 0], ?_⟩
      ext j
      fin_cases j <;> simp [matrix, Center.Native.A₂, Matrix.toLin'_apply] <;> omega
  · rintro ⟨y, rfl⟩
    fin_cases i <;> simp [matrix, Center.Native.A₁, Center.Native.A₂, Center.Native.γ,
      Matrix.toLin'_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- `(γ, ηᵢ) : Λ → ℤ²` is onto. -/
theorem characterPair_surjective (i : Fin 2) :
    Function.Surjective (Center.Native.γ.prod (etaLattice i)) := fun p =>
  ⟨![p.1, 0, p.2, 0], by
    change (Center.Native.γ _, etaLattice i _) = p
    rw [etaLattice_apply]
    fin_cases i <;> simp [Center.Native.γ]⟩

/-- `Λ/(Aᵢ - I)Λ ≃ ℤ²` by `[λ] ↦ (γ(λ), ηᵢ(λ))`. -/
def latticeCokernel (i : Fin 2) :
    (Center.Native.Λ ⧸ LinearMap.range (Matrix.toLin' (matrix i - 1))) ≃ₗ[ℤ] (ℤ × ℤ) :=
  (Submodule.quotEquivOfEq _ _ (kernel_character_pair i).symm).trans
    ((Center.Native.γ.prod (etaLattice i)).quotKerEquivOfSurjective
      (characterPair_surjective i))

theorem latticeCokernel_mk (i : Fin 2) (x : Center.Native.Λ) :
    latticeCokernel i (Submodule.Quotient.mk x) = (Center.Native.γ x, etaLattice i x) :=
  rfl

end Center.Native.FinitePoint.Lattice

end
