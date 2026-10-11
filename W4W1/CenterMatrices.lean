/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.LinearAlgebra.SquareZero
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Integral matrix data for the three-step center

This module records the proof-specific integral matrices and finite certificates used by the
three-step argument.  It contains no topology and makes no claim that the residual algebraic data
has already been identified with invariants of the completed threefold.

The cohomology and homology aliases deliberately share the same coordinate implementation while
retaining different semantic names.  Matrices act on column vectors in the ordered bases
`(gamma, u, w, delta)` and `(eGamma, eU, eW, eDelta)` respectively.
-/

@[expose] public section

namespace W4W1.CenterMatrices

/-- Integral degree-one cohomology coordinates in the ordered paper basis. -/
abbrev CohomologyOne := Fin 4 → ℤ

/-- Integral degree-one homology coordinates in the dual ordered paper basis. -/
abbrev HomologyOne := Fin 4 → ℤ

/-- Four-by-four integral matrices in the paper bases. -/
abbrev MatrixFour := Matrix (Fin 4) (Fin 4) ℤ

/-- Order-three cohomology monodromy. -/
def T1 : MatrixFour :=
  !![1,  0, -6,  2;
     0, -1,  1,  1;
     0, -1,  0,  1;
     0,  0,  0,  1]

/-- Order-four cohomology monodromy. -/
def T2 : MatrixFour :=
  !![1, 6,  0, -3;
     0, 0, -1,  1;
     0, 1,  0,  0;
     0, 0,  0,  1]

/-- Cusp cohomology monodromy, the inverse of `T1 * T2`. -/
def T0 : MatrixFour :=
  !![1, 0,  0, 1;
     0, 1, -1, 0;
     0, 0,  1, 0;
     0, 0,  0, 1]

/-- Homology monodromy dual to `T1`. -/
def A1 : MatrixFour :=
  !![ 1,  0,  0, 0;
      6,  0,  1, 0;
     -6, -1, -1, 0;
     -2,  1,  0, 1]

/-- Homology monodromy dual to `T2`. -/
def A2 : MatrixFour :=
  !![ 1, 0,  0, 0;
      0, 0, -1, 0;
     -6, 1,  0, 0;
      3, 0,  1, 1]

/-- Cusp homology monodromy, the inverse of `A1 * A2`. -/
def M0 : MatrixFour :=
  !![ 1, 0, 0, 0;
      0, 1, 0, 0;
      0, 1, 1, 0;
     -1, 0, 0, 1]

/-- The fixed order-three twist. -/
def epsilon : HomologyOne :=
  ![1, 2, -4, 0]

/-- The unsigned fixed order-four twist; the second cap uses `-epsilonPrime`. -/
def epsilonPrime : HomologyOne :=
  ![1, 3, -3, 0]

/-- The common orbit-sum seed `eGamma`. -/
def eGamma : HomologyOne :=
  ![1, 0, 0, 0]

/-- The primitive first-coordinate character on the homology lattice. -/
def gammaChar : HomologyOne →ₗ[ℤ] ℤ :=
  LinearMap.proj 0

/-- The unimodular exchange from cusp quotient coordinates to cusp-torus coordinates. -/
def B0 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1;
    -1, 0]

/-- Projection from homology coordinates to the `(eGamma, eU)` cusp quotient. -/
def cuspProjection : HomologyOne →ₗ[ℤ] (Fin 2 → ℤ) :=
  Matrix.toLin' !![1, 0, 0, 0;
                   0, 1, 0, 0]

/-- Inclusion of the `(eW, eDelta)` cusp-torus coordinates into homology. -/
def cuspInclusion : (Fin 2 → ℤ) →ₗ[ℤ] HomologyOne :=
  Matrix.toLin' !![0, 0;
                   0, 0;
                   1, 0;
                   0, 1]

/-! ## Finite-order and inverse certificates -/

/-- The cube of the first cohomology monodromy is the identity. -/
theorem T1_order_three : T1 ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T1, Matrix.mul_apply, Matrix.one_apply, pow_succ, Fin.sum_univ_succ]

/-- The fourth power of the second cohomology monodromy is the identity. -/
theorem T2_order_four : T2 ^ 4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T2, Matrix.mul_apply, Matrix.one_apply, pow_succ, Fin.sum_univ_succ]

/-- The order-three monodromy is nontrivial. -/
theorem T1_ne_one : T1 ≠ 1 := by
  intro h
  have hij := congrFun (congrFun h (0 : Fin 4)) (2 : Fin 4)
  change (-6 : ℤ) = 0 at hij
  norm_num at hij

/-- The square of the order-four monodromy is nontrivial. -/
theorem T2_sq_ne_one : T2 ^ 2 ≠ 1 := by
  intro h
  have hij := congrFun (congrFun h (0 : Fin 4)) (1 : Fin 4)
  norm_num [T2, Matrix.mul_apply, Matrix.one_apply, pow_succ, Fin.sum_univ_succ] at hij

/-- Finite certificate that `T1` has exact order three. -/
theorem T1_exact_order : T1 ^ 3 = 1 ∧ T1 ≠ 1 :=
  ⟨T1_order_three, T1_ne_one⟩

/-- Finite certificate that `T2` has exact order four. -/
theorem T2_exact_order : T2 ^ 4 = 1 ∧ T2 ^ 2 ≠ 1 :=
  ⟨T2_order_four, T2_sq_ne_one⟩

/-- The order-three cohomology monodromy is orientation preserving. -/
@[simp] theorem det_T1 : T1.det = 1 := by
  decide

/-- The order-four cohomology monodromy is orientation preserving. -/
@[simp] theorem det_T2 : T2.det = 1 := by
  decide

/-- `T0` is a left inverse for the finite-monodromy product. -/
theorem T0_mul_T1_mul_T2 : T0 * (T1 * T2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T0, T1, T2, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

/-- `T0` is a right inverse for the finite-monodromy product. -/
theorem T1_mul_T2_mul_T0 : (T1 * T2) * T0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T0, T1, T2, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

/-- The first homology monodromy has exponent three. -/
theorem A1_order_three : A1 ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A1, Matrix.mul_apply, Matrix.one_apply, pow_succ, Fin.sum_univ_succ]

/-- The second homology monodromy has exponent four. -/
theorem A2_order_four : A2 ^ 4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A2, Matrix.mul_apply, Matrix.one_apply, pow_succ, Fin.sum_univ_succ]

/-- The order-three homology monodromy is nontrivial. -/
theorem A1_ne_one : A1 ≠ 1 := by
  intro h
  have hij := congrFun (congrFun h (1 : Fin 4)) (0 : Fin 4)
  change (6 : ℤ) = 0 at hij
  norm_num at hij

/-- The square of the order-four homology monodromy is nontrivial. -/
theorem A2_sq_ne_one : A2 ^ 2 ≠ 1 := by
  intro h
  have hij := congrFun (congrFun h (1 : Fin 4)) (0 : Fin 4)
  change (6 : ℤ) = 0 at hij
  norm_num at hij

/-- Finite certificate that `A1` has exact order three. -/
theorem A1_exact_order : A1 ^ 3 = 1 ∧ A1 ≠ 1 :=
  ⟨A1_order_three, A1_ne_one⟩

/-- Finite certificate that `A2` has exact order four. -/
theorem A2_exact_order : A2 ^ 4 = 1 ∧ A2 ^ 2 ≠ 1 :=
  ⟨A2_order_four, A2_sq_ne_one⟩

/-- `M0` is a left inverse for the dual finite-monodromy product. -/
theorem M0_mul_A1_mul_A2 : M0 * (A1 * A2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [M0, A1, A2, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

/-- `M0` is a right inverse for the dual finite-monodromy product. -/
theorem A1_mul_A2_mul_M0 : (A1 * A2) * M0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [M0, A1, A2, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

/-! ## Duality and the square-zero cusp -/

/-- The first homology matrix is the transpose of the inverse power of `T1`. -/
theorem A1_eq_transpose_T1_sq : A1 = (T1 ^ 2).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A1, T1, Matrix.mul_apply, pow_succ, Fin.sum_univ_succ]

/-- The second homology matrix is the transpose of the inverse power of `T2`. -/
theorem A2_eq_transpose_T2_cube : A2 = (T2 ^ 3).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A2, T2, Matrix.mul_apply, pow_succ, Fin.sum_univ_succ]

/-- The cusp homology matrix is the transpose of `T1 * T2`. -/
theorem M0_eq_transpose_T1_mul_T2 : M0 = (T1 * T2).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [M0, T1, T2, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The nilpotent part of `T0` is square-zero. -/
theorem T0_sub_one_square_zero : (T0 - 1) * (T0 - 1) = 0 := by
  have hpart : T0 - 1 =
      !![0, 0,  0, 1;
         0, 0, -1, 0;
         0, 0,  0, 0;
         0, 0,  0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [T0, Matrix.one_apply]
  rw [hpart]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

/-- The square-zero cusp matrix transported to an endomorphism of integral cohomology. -/
def cuspCohomologyNilpotent : Module.End ℤ CohomologyOne :=
  Matrix.toLinAlgEquiv' (T0 - 1)

/-- The transported cusp endomorphism is square-zero. -/
theorem cuspCohomologyNilpotent_square_zero :
    cuspCohomologyNilpotent * cuspCohomologyNilpotent = 0 := by
  simpa [cuspCohomologyNilpotent] using
    congrArg Matrix.toLinAlgEquiv' T0_sub_one_square_zero

/--
The actual `T0` action is the reusable one-plus-square-zero flow at parameter one.  This is the
bridge from the source matrix to `Lib.LinearAlgebra.SquareZero`.
-/
theorem T0_toEnd_eq_oneAddSMul :
    Matrix.toLinAlgEquiv' T0 =
      Module.End.oneAddSMul cuspCohomologyNilpotent 1 := by
  simp [cuspCohomologyNilpotent, Module.End.oneAddSMul]

/-- `T0` as the linear equivalence supplied by the reusable square-zero construction. -/
def T0LinearEquiv : CohomologyOne ≃ₗ[ℤ] CohomologyOne :=
  Module.End.oneAddSMulEquiv cuspCohomologyNilpotent
    cuspCohomologyNilpotent_square_zero 1

/-- The reusable square-zero equivalence has exactly the source matrix as its linear map. -/
theorem T0LinearEquiv_toLinearMap :
    T0LinearEquiv.toLinearMap = Matrix.toLinAlgEquiv' T0 := by
  rw [T0LinearEquiv, Module.End.oneAddSMulEquiv_toLinearMap]
  exact T0_toEnd_eq_oneAddSMul.symm

/-! ## Twist and charge certificates -/

/-- The first twist is fixed by its order-three monodromy. -/
theorem A1_mulVec_epsilon : A1.mulVec epsilon = epsilon := by
  funext i
  fin_cases i <;>
    norm_num [A1, epsilon, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The unsigned second twist is fixed by its order-four monodromy. -/
theorem A2_mulVec_epsilonPrime : A2.mulVec epsilonPrime = epsilonPrime := by
  funext i
  fin_cases i <;>
    norm_num [A2, epsilonPrime, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The signed second-cap twist remains fixed by `A2`. -/
theorem A2_mulVec_neg_epsilonPrime : A2.mulVec (-epsilonPrime) = -epsilonPrime := by
  rw [Matrix.mulVec_neg, A2_mulVec_epsilonPrime]

/-- The three-term orbit sum of `eGamma` is three times `epsilon`. -/
theorem A1_orbitSum_eGamma :
    (1 + A1 + A1 ^ 2).mulVec eGamma = (3 : ℤ) • epsilon := by
  funext i
  fin_cases i <;>
    norm_num [A1, eGamma, epsilon, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Matrix.one_apply, pow_succ, Fin.sum_univ_succ]

/-- The four-term orbit sum of `eGamma` is four times `epsilonPrime`. -/
theorem A2_orbitSum_eGamma :
    (1 + A2 + A2 ^ 2 + A2 ^ 3).mulVec eGamma = (4 : ℤ) • epsilonPrime := by
  funext i
  fin_cases i <;>
    norm_num [A2, eGamma, epsilonPrime, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Matrix.one_apply, pow_succ, Fin.sum_univ_succ]

/-- The primitive character is invariant under `A1`. -/
theorem gammaChar_A1 (x : HomologyOne) : gammaChar (A1.mulVec x) = gammaChar x := by
  simp [gammaChar, A1, dotProduct, Fin.sum_univ_succ]

/-- The primitive character is invariant under `A2`. -/
theorem gammaChar_A2 (x : HomologyOne) : gammaChar (A2.mulVec x) = gammaChar x := by
  simp [gammaChar, A2, dotProduct, Fin.sum_univ_succ]

/-- The primitive character is invariant under the cusp monodromy. -/
theorem gammaChar_M0 (x : HomologyOne) : gammaChar (M0.mulVec x) = gammaChar x := by
  simp [gammaChar, M0, dotProduct, Fin.sum_univ_succ]

/-- The common seed has unit charge. -/
@[simp] theorem gammaChar_eGamma : gammaChar eGamma = 1 := by
  norm_num [gammaChar, eGamma]

/-- The first twist has charge `1`. -/
@[simp] theorem gammaChar_epsilon : gammaChar epsilon = 1 := by
  norm_num [gammaChar, epsilon]

/-- The unsigned second twist has charge `1`. -/
@[simp] theorem gammaChar_epsilonPrime : gammaChar epsilonPrime = 1 := by
  norm_num [gammaChar, epsilonPrime]

/-- The signed second-cap twist has charge `-1`. -/
@[simp] theorem gammaChar_neg_epsilonPrime : gammaChar (-epsilonPrime) = -1 := by
  norm_num [gammaChar, epsilonPrime]

/-! ## Cusp exchange and the image of `M0 - I` -/

/-- The cusp exchange is unimodular. -/
@[simp] theorem B0_det : B0.det = 1 := by
  norm_num [B0, Matrix.det_fin_two]

/-- The square of the cusp exchange is negative identity. -/
theorem B0_mul_B0 : B0 * B0 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B0, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

/-- The projection selects the first two homology coordinates. -/
@[simp] theorem cuspProjection_apply (x : HomologyOne) :
    cuspProjection x = ![x 0, x 1] := by
  funext i
  fin_cases i <;>
    simp [cuspProjection, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

/-- The inclusion places cusp-torus coordinates in the last two slots. -/
@[simp] theorem cuspInclusion_apply (x : Fin 2 → ℤ) :
    cuspInclusion x = ![0, 0, x 0, x 1] := by
  funext i
  fin_cases i <;>
    simp [cuspInclusion, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

/-- `M0 - I` factors through the unimodular cusp exchange. -/
theorem M0_sub_one_factorization :
    Matrix.toLin' (M0 - 1) =
      cuspInclusion.comp ((Matrix.toLin' B0).comp cuspProjection) := by
  ext x i
  fin_cases x <;> fin_cases i <;>
    simp [M0, B0, cuspProjection, cuspInclusion, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, LinearMap.comp_apply]

/-- Coordinate formula for the nilpotent part of the cusp homology monodromy. -/
theorem M0_sub_one_mulVec (x : HomologyOne) :
    (M0 - 1).mulVec x = ![0, 0, x 1, -x 0] := by
  funext i
  fin_cases i <;>
    simp [M0, Matrix.mulVec, dotProduct, Matrix.one_apply, Fin.sum_univ_succ]

/-- The nilpotent part of the cusp homology monodromy is square-zero. -/
theorem M0_sub_one_square_zero : (M0 - 1) * (M0 - 1) = 0 := by
  have hpart : M0 - 1 =
      !![0, 0, 0, 0;
         0, 0, 0, 0;
         0, 1, 0, 0;
        -1, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M0, Matrix.one_apply]
  rw [hpart]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

/-- Coordinate description of the kernel of `M0 - I`. -/
theorem mem_ker_M0_sub_one_iff (x : HomologyOne) :
    x ∈ LinearMap.ker (Matrix.toLin' (M0 - 1)) ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, M0_sub_one_mulVec]
  constructor
  · intro hx
    constructor
    · have h := congrFun hx (3 : Fin 4)
      simpa using neg_eq_zero.mp h
    · have h := congrFun hx (2 : Fin 4)
      simpa using h
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i <;> simp [h0, h1]

/-- Coordinate description of the range of `M0 - I`. -/
theorem mem_range_M0_sub_one_iff (x : HomologyOne) :
    x ∈ LinearMap.range (Matrix.toLin' (M0 - 1)) ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [Matrix.toLin'_apply, M0_sub_one_mulVec]
    simp
  · rintro ⟨h0, h1⟩
    refine ⟨![-x 3, x 2, 0, 0], ?_⟩
    rw [Matrix.toLin'_apply, M0_sub_one_mulVec]
    funext i
    fin_cases i <;> simp [h0, h1]

/-- The cusp nilpotent has equal kernel and range, both the cusp-torus coordinate lattice. -/
theorem ker_M0_sub_one_eq_range :
    LinearMap.ker (Matrix.toLin' (M0 - 1)) =
      LinearMap.range (Matrix.toLin' (M0 - 1)) := by
  ext x
  rw [mem_ker_M0_sub_one_iff, mem_range_M0_sub_one_iff]

/-! ## Hidden-kernel lattice certificate -/

/-- A multiple of `eW` maps to the primitive `eU - 2 eW` direction under `A1 - I`. -/
theorem A1_sub_one_mulVec_eW (a : ℤ) :
    (A1 - 1).mulVec ![0, 0, a, 0] = ![0, a, -2 * a, 0] := by
  funext i
  fin_cases i <;>
    simp [A1, Matrix.mulVec, dotProduct, Matrix.one_apply, Fin.sum_univ_succ]

/--
The cusp-torus lattice together with the two finite-monodromy difference lattices generates
exactly `ker gammaChar`.  This is an equality of integral submodules only.  Interpreting it as a
normal-closure statement in a geometric fundamental group requires the later van Kampen bridge.
-/
theorem cuspTorus_sup_monodromyRanges_eq_ker_gammaChar :
    (LinearMap.range cuspInclusion ⊔ LinearMap.range (Matrix.toLin' (A1 - 1))) ⊔
        LinearMap.range (Matrix.toLin' (A2 - 1)) =
      LinearMap.ker gammaChar := by
  apply le_antisymm
  · apply sup_le
    · apply sup_le
      · rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        simp [cuspInclusion_apply, gammaChar]
      · rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        change gammaChar ((A1 - 1).mulVec x) = 0
        rw [Matrix.sub_mulVec, map_sub, gammaChar_A1]
        simp
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change gammaChar ((A2 - 1).mulVec x) = 0
      rw [Matrix.sub_mulVec, map_sub, gammaChar_A2]
      simp
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx0 : x 0 = 0 := by
      simpa [gammaChar] using hx
    let y : HomologyOne := ![0, 0, x 1, 0]
    let z : Fin 2 → ℤ := ![x 2 + 2 * x 1, x 3]
    have hy : Matrix.toLin' (A1 - 1) y ∈
        LinearMap.range (Matrix.toLin' (A1 - 1)) := ⟨y, rfl⟩
    have hz : cuspInclusion z ∈ LinearMap.range cuspInclusion := ⟨z, rfl⟩
    have hsum : cuspInclusion z + Matrix.toLin' (A1 - 1) y = x := by
      rw [Matrix.toLin'_apply]
      change cuspInclusion z + (A1 - 1).mulVec ![0, 0, x 1, 0] = x
      rw [A1_sub_one_mulVec_eW, cuspInclusion_apply]
      funext i
      fin_cases i <;> simp [z, hx0]
    rw [← hsum]
    apply Submodule.mem_sup_left
    exact Submodule.add_mem _ (Submodule.mem_sup_left hz) (Submodule.mem_sup_right hy)

end W4W1.CenterMatrices
