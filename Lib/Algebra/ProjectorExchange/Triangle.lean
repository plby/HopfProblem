/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.ProjectorExchange.Integral
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The triangle operators of a projector–exchange pair

A projector–exchange pair `(P, F)` gives the nilpotent `N = P F`, an element `F (2 P - 1)` of
square `-1`, an element `-P + P F - F P` of order three, and the unipotent `1 - N`.  In exchange
coordinates they act by explicit two-by-two integer matrices.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- The nilpotent `P F` of a projector–exchange pair. -/
def coreNilpotent {B : Type u} [Ring B] (s : Pair B) : B := s.P * s.F

/-- The element `F (2 P - 1)` of a projector–exchange pair. -/
def triangleFour {B : Type u} [Ring B] (s : Pair B) : B := s.F * (2 * s.P - 1)

/-- The element `-P + P F - F P` of a projector–exchange pair. -/
def triangleThree {B : Type u} [Ring B] (s : Pair B) : B := -s.P + s.P * s.F - s.F * s.P

/-- The unipotent `1 - P F` of a projector–exchange pair. -/
def peripheralEnd {B : Type u} [Ring B] (s : Pair B) : B := 1 - coreNilpotent s

/-- The nilpotent `P F` is also `P F (1 - P)`. -/
theorem coreNilpotent_eq {B : Type u} [Ring B] (s : Pair B) :
    s.P * s.F * (complement s) = coreNilpotent s := by
  rw [complement, mul_sub, mul_one, mul_assoc, Pair.P_mul_F_mul_P, sub_zero, coreNilpotent]

/-- The exchange involution of a pair is an involution on vectors. -/
theorem F_F_apply {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]
    (s : Pair (Module.End R E)) (x : E) : s.F (s.F x) = x := by
  rw [← Module.End.mul_apply, ← pow_two, s.F_sq, Module.End.one_apply]

/-- In exchange coordinates the nilpotent acts as `(a, b) ↦ (b, 0)`, the element of square `-1` as
`(a, b) ↦ (-b, a)`, and the element of order three as `(a, b) ↦ (-a + b, -a)`. -/
theorem triangle_coordinates {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E))
    (a b : LinearMap.range s.P) :
    coreNilpotent s (exchangeEquiv s (a,b)) = exchangeEquiv s (b,0) ∧
    triangleFour s (exchangeEquiv s (a,b)) = exchangeEquiv s (-b,a) ∧
    triangleThree s (exchangeEquiv s (a,b)) = exchangeEquiv s (-a+b,-a) := by
  have hPa : s.P (a : E) = a := P_apply_of_mem s a.2
  have hPb : s.P (b : E) = b := P_apply_of_mem s b.2
  have hPFa : s.P (s.F a) = 0 := P_F_apply_of_mem s a.2
  have hPFb : s.P (s.F b) = 0 := P_F_apply_of_mem s b.2
  simp only [exchangeEquiv_apply, coreNilpotent, triangleFour, triangleThree, Module.End.mul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, Module.End.one_apply, two_mul,
    map_add, map_neg, map_sub, map_zero, hPa, hPb, hPFa, hPFb, F_F_apply, Submodule.coe_add,
    Submodule.coe_neg, Submodule.coe_zero, add_zero, zero_add]
  refine ⟨trivial, ?_, ?_⟩ <;> abel

set_option linter.unusedSimpArgs false in
/-- The triangle identities of the standard matrix pair. -/
theorem matrixPair_triangle_identities :
    coreNilpotent (matrixPair ℤ) ^ 2 = 0 ∧ triangleFour (matrixPair ℤ) ^ 2 = -1 ∧
    triangleThree (matrixPair ℤ) ^ 2 + triangleThree (matrixPair ℤ) + 1 = 0 ∧
    triangleThree (matrixPair ℤ) ^ 3 = 1 ∧
    triangleThree (matrixPair ℤ) * triangleFour (matrixPair ℤ) = 1 + coreNilpotent (matrixPair ℤ) ∧
    coreNilpotent (matrixPair ℤ) * triangleFour (matrixPair ℤ) = (matrixPair ℤ).P ∧
    (1 + coreNilpotent (matrixPair ℤ)) * peripheralEnd (matrixPair ℤ) = 1 ∧
    peripheralEnd (matrixPair ℤ) * (1 + coreNilpotent (matrixPair ℤ)) = 1 ∧
    triangleThree (matrixPair ℤ) * triangleFour (matrixPair ℤ) * peripheralEnd (matrixPair ℤ) = 1 := by
  have hN : coreNilpotent (matrixPair ℤ) = !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coreNilpotent, matrixPair, projectorMatrix, exchangeMatrix, Matrix.mul_apply,
        Fin.sum_univ_two]
  have h4 : triangleFour (matrixPair ℤ) = !![0, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [triangleFour, two_mul, matrixPair, projectorMatrix, exchangeMatrix, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
  have h3 : triangleThree (matrixPair ℤ) = !![-1, 1; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [triangleThree, matrixPair, projectorMatrix, exchangeMatrix, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hU : peripheralEnd (matrixPair ℤ) = !![1, -1; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [peripheralEnd, coreNilpotent, matrixPair, projectorMatrix, exchangeMatrix,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hP : (matrixPair ℤ).P = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hN, h4, h3, hU, hP]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply])

/-- A ring map carrying one pair to another carries the triangle operators along. -/
theorem map_triangle {B : Type u} [Ring B] {C : Type v} [Ring C] (f : B →+* C) (s : Pair B)
    (t : Pair C) (hP : f s.P = t.P) (hF : f s.F = t.F) :
    f (coreNilpotent s) = coreNilpotent t ∧ f (triangleFour s) = triangleFour t ∧
    f (triangleThree s) = triangleThree t ∧ f (peripheralEnd s) = peripheralEnd t := by
  simp [coreNilpotent, triangleFour, triangleThree, peripheralEnd, map_mul, map_sub, map_neg,
    map_add, map_one, map_ofNat, hP, hF]

/-- The polynomial identities of the triangle operators: the nilpotent squares to zero, the
elements have square `-1` and order three, their product is `1 + P F`, and `1 - P F` is inverse to
`1 + P F`. -/
theorem triangle_identities {B : Type u} [Ring B] (s : Pair B) :
    coreNilpotent s ^ 2 = 0 ∧ triangleFour s ^ 2 = -1 ∧
    triangleThree s ^ 2 + triangleThree s + 1 = 0 ∧ triangleThree s ^ 3 = 1 ∧
    triangleThree s * triangleFour s = 1 + coreNilpotent s ∧
    coreNilpotent s * triangleFour s = s.P ∧
    (1 + coreNilpotent s) * peripheralEnd s = 1 ∧
    peripheralEnd s * (1 + coreNilpotent s) = 1 ∧
    triangleThree s * triangleFour s * peripheralEnd s = 1 := by
  let f : Matrix (Fin 2) (Fin 2) ℤ →+* B := (evaluation (R := ℤ) s).toRingHom
  have hP : f (matrixPair ℤ).P = s.P := (evaluation_generators (R := ℤ) s).1
  have hF : f (matrixPair ℤ).F = s.F := (evaluation_generators (R := ℤ) s).2
  obtain ⟨hN, h4, h3, hU⟩ := map_triangle f (matrixPair ℤ) s hP hF
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := matrixPair_triangle_identities
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hN] using congrArg f i1
  · simpa [h4] using congrArg f i2
  · simpa [h3] using congrArg f i3
  · simpa [h3] using congrArg f i4
  · simpa [h3, h4, hN] using congrArg f i5
  · simpa [h4, hN, hP] using congrArg f i6
  · simpa [hN, hU] using congrArg f i7
  · simpa [hN, hU] using congrArg f i8
  · simpa [h3, h4, hU] using congrArg f i9

/-- The element of order three as a unit, with inverse its square. -/
def threeUnit {B : Type u} [Ring B] (s : Pair B) : Bˣ where
  val := triangleThree s
  inv := triangleThree s ^ 2
  val_inv := by rw [← pow_succ', (triangle_identities s).2.2.2.1]
  inv_val := by rw [← pow_succ, (triangle_identities s).2.2.2.1]

/-- The element of square `-1` as a unit, with inverse its negative. -/
def fourUnit {B : Type u} [Ring B] (s : Pair B) : Bˣ where
  val := triangleFour s
  inv := -triangleFour s
  val_inv := by rw [mul_neg, ← pow_two, (triangle_identities s).2.1, neg_neg]
  inv_val := by rw [neg_mul, ← pow_two, (triangle_identities s).2.1, neg_neg]

/-- The unipotent `1 - P F` as a unit, with inverse `1 + P F`. -/
def peripheralUnit {B : Type u} [Ring B] (s : Pair B) : Bˣ where
  val := peripheralEnd s
  inv := 1 + coreNilpotent s
  val_inv := (triangle_identities s).2.2.2.2.2.2.2.1
  inv_val := (triangle_identities s).2.2.2.2.2.2.1

/-- The values of the three units. -/
theorem triangle_unit_values {B : Type u} [Ring B] (s : Pair B) :
    (threeUnit s : B) = triangleThree s ∧ (fourUnit s : B) = triangleFour s ∧
    (peripheralUnit s : B) = peripheralEnd s := by exact ⟨rfl, rfl, rfl⟩

/-- In exchange coordinates the square of the element of order three acts as `(a, b) ↦ (-b, a - b)`
and the square of the element of square `-1` as `-1`. -/
theorem triangle_square_coordinates {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E))
    (a b : LinearMap.range s.P) :
    (triangleThree s ^ 2) (exchangeEquiv s (a,b)) = exchangeEquiv s (-b,a-b) ∧
    (triangleFour s ^ 2) (exchangeEquiv s (a,b)) = exchangeEquiv s (-a,-b) := by
  constructor
  · rw [pow_two, Module.End.mul_apply, (triangle_coordinates s a b).2.2,
      (triangle_coordinates s _ _).2.2]
    exact congrArg _ (Prod.ext (by dsimp only; abel) (by dsimp only; abel))
  · rw [pow_two, Module.End.mul_apply, (triangle_coordinates s a b).2.1,
      (triangle_coordinates s _ _).2.1]

/-- In exchange coordinates the square of the nilpotent is zero, the product of the elements of
orders three and four acts as `(a, b) ↦ (a + b, b)`, and the nilpotent times the element of
square `-1` as `(a, b) ↦ (a, 0)`. -/
theorem triangle_products_coordinates {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E))
    (a b : LinearMap.range s.P) :
    (coreNilpotent s ^ 2) (exchangeEquiv s (a,b)) = exchangeEquiv s (0,0) ∧
    (triangleThree s * triangleFour s) (exchangeEquiv s (a,b)) = exchangeEquiv s (a+b,b) ∧
    (coreNilpotent s * triangleFour s) (exchangeEquiv s (a,b)) = exchangeEquiv s (a,0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_two, Module.End.mul_apply, (triangle_coordinates s a b).1,
      (triangle_coordinates s _ _).1]
  · rw [Module.End.mul_apply, (triangle_coordinates s a b).2.1,
      (triangle_coordinates s _ _).2.2]
    exact congrArg _ (Prod.ext (by dsimp only; abel) (by dsimp only; abel))
  · rw [Module.End.mul_apply, (triangle_coordinates s a b).2.1, (triangle_coordinates s _ _).1]

/-- The integer powers of the unipotent `1 - P F` are `1 - k P F`. -/
theorem peripheral_zpow {B : Type u} [Ring B] (s : Pair B) (k : ℤ) :
    ((peripheralUnit s ^ k : Bˣ) : B) = 1 - k • coreNilpotent s := by
  have hNN : coreNilpotent s * coreNilpotent s = 0 := by
    rw [← pow_two, (triangle_identities s).1]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih,
      show ((peripheralUnit s : Bˣ) : B) = 1 - coreNilpotent s from rfl]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, hNN, smul_zero, sub_zero,
      add_smul, one_smul]
    abel
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih,
      show (((peripheralUnit s)⁻¹ : Bˣ) : B) = 1 + coreNilpotent s from rfl]
    simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, hNN, smul_zero,
      sub_smul, one_smul]
    abel

set_option linter.unusedSimpArgs false in
/-- The triangle operators of the standard matrix pair. -/
theorem matrixPair_triangle_matrices :
    coreNilpotent (matrixPair ℤ) = !![0, 1; 0, 0] ∧
    triangleThree (matrixPair ℤ) = !![-1, 1; -1, 0] ∧
    triangleFour (matrixPair ℤ) = !![0, -1; 1, 0] ∧
    peripheralEnd (matrixPair ℤ) = !![1, -1; 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [coreNilpotent, triangleThree, triangleFour, peripheralEnd, two_mul, matrixPair,
        projectorMatrix, exchangeMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply])

/-- The matrix of an endomorphism in a basis, as a ring map. -/
def toMatrixRingHom {R : Type u} [CommRing R] {ι : Type w} [Fintype ι] [DecidableEq ι]
    {E : Type v} [AddCommGroup E] [Module R E] (b : Basis ι R E) :
    Module.End R E →+* Matrix ι ι R where
  toFun := LinearMap.toMatrix b b
  map_one' := LinearMap.toMatrix_one _
  map_mul' := LinearMap.toMatrix_mul _
  map_zero' := map_zero _
  map_add' := map_add _

/-- The matrix ring map is the matrix of an endomorphism. -/
theorem toMatrixRingHom_apply {R : Type u} [CommRing R] {ι : Type w} [Fintype ι] [DecidableEq ι]
    {E : Type v} [AddCommGroup E] [Module R E] (b : Basis ι R E) (f : Module.End R E) :
    toMatrixRingHom b f = LinearMap.toMatrix b b f := rfl

/-- The matrix ring map is injective. -/
theorem toMatrixRingHom_injective {R : Type u} [CommRing R] {ι : Type w} [Fintype ι]
    [DecidableEq ι] {E : Type v} [AddCommGroup E] [Module R E] (b : Basis ι R E) :
    Function.Injective (toMatrixRingHom b) := (LinearMap.toMatrix b b).injective

/-- The matrices of the triangle operators in an exchange basis. -/
theorem triangle_matrices {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b) (coreNilpotent s) = !![0,1;0,0] ∧
    LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b) (triangleThree s) = !![-1,1;-1,0] ∧
    LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b) (triangleFour s) = !![0,-1;1,0] ∧
    LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b) (peripheralEnd s) = !![1,-1;0,1] := by
  let f := toMatrixRingHom (exchangeBasis s b)
  have hf : ∀ g : Module.End ℤ E,
      LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b) g = f g := fun g => rfl
  obtain ⟨hP, hF, -⟩ := exchangeBasis_matrices s b
  rw [hf] at hP hF
  obtain ⟨hN, h4, h3, hU⟩ := map_triangle f s (matrixPair ℤ) hP hF
  obtain ⟨m1, m2, m3, m4⟩ := matrixPair_triangle_matrices
  rw [hf, hf, hf, hf, hN, h4, h3, hU]
  exact ⟨m1, m2, m3, m4⟩

/-- In rank two the element of order three has order three, the element of square `-1` has order
four, and the triangle operators have determinant one. -/
theorem exact_finite_orders {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (s : Pair (Module.End ℤ E))
    (h : Module.finrank ℤ E = 2) :
    orderOf (threeUnit s) = 3 ∧ orderOf (fourUnit s) = 4 ∧
    LinearMap.det (triangleThree s) = 1 ∧ LinearMap.det (triangleFour s) = 1 ∧
    LinearMap.det (peripheralEnd s) = 1 := by
  obtain ⟨b⟩ := exists_range_basis s h
  set e := exchangeBasis s b
  obtain ⟨-, m3, m4, mU⟩ := triangle_matrices s b
  have h3 : triangleThree s ≠ 1 := fun h1 => by
    have := congrArg (LinearMap.toMatrix e e) h1
    rw [m3, LinearMap.toMatrix_one] at this
    have := congrFun (congrFun this 0) 0
    simp at this
  have h4 : triangleFour s ^ 2 ≠ 1 := fun h1 => by
    rw [(triangle_identities s).2.1] at h1
    have := congrArg (LinearMap.toMatrix e e) h1
    rw [map_neg, LinearMap.toMatrix_one] at this
    have := congrFun (congrFun this 0) 0
    simp at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ?_ ?_
    · exact Units.ext (by simpa [(triangle_unit_values s).1] using (triangle_identities s).2.2.2.1)
    · intro p hp hpd
      have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpd
      subst this
      intro h1
      exact h3 (by simpa [(triangle_unit_values s).1] using congrArg Units.val h1)
  · refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ?_ ?_
    · refine Units.ext ?_
      have h2 := (triangle_identities s).2.1
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      change (triangleFour s ^ 2) ^ 2 = 1
      rw [h2]; simp
    · intro p hp hpd
      have : p = 2 := by
        have := (Nat.Prime.dvd_of_dvd_pow hp (show p ∣ 2 ^ 2 from hpd))
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
      subst this
      intro h1
      exact h4 (by simpa [(triangle_unit_values s).2.1] using congrArg Units.val h1)
  · rw [← LinearMap.det_toMatrix e, m3, Matrix.det_fin_two_of]; norm_num
  · rw [← LinearMap.det_toMatrix e, m4, Matrix.det_fin_two_of]; norm_num
  · rw [← LinearMap.det_toMatrix e, mU, Matrix.det_fin_two_of]; norm_num

/-- On the range of `P` the element `F (2 P - 1)` acts as `F`. -/
theorem triangleFour_apply_of_mem {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E]
    [Module R E] (s : Pair (Module.End R E)) {x : E} (hx : x ∈ LinearMap.range s.P) :
    triangleFour s x = s.F x := by
  simp only [triangleFour, Module.End.mul_apply, LinearMap.sub_apply, two_mul,
    LinearMap.add_apply, Module.End.one_apply, P_apply_of_mem s hx, add_sub_cancel_right]

/-- The range and the kernel of the nilpotent `P F` are the range of `P`. -/
theorem coreNilpotent_range_ker {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E]
    [Module R E] (s : Pair (Module.End R E)) :
    LinearMap.range (coreNilpotent s) = LinearMap.range s.P ∧
    LinearMap.ker (coreNilpotent s) = LinearMap.range s.P := by
  constructor
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨s.F x, rfl⟩
    · intro y hy
      refine ⟨s.F y, ?_⟩
      change s.P (s.F (s.F y)) = y
      rw [F_F_apply, P_apply_of_mem s hy]
  · refine le_antisymm ?_ ?_
    · intro x hx
      have hx' : coreNilpotent s x = 0 := hx
      have hdec := (exchangeEquiv s).apply_symm_apply x
      set ab := (exchangeEquiv s).symm x
      rw [← hdec, (triangle_coordinates s ab.1 ab.2).1] at hx'
      have hb : (ab.2 : E) = 0 := by simpa [exchangeEquiv_apply] using hx'
      rw [← hdec, exchangeEquiv_apply, hb, map_zero, add_zero]
      exact ab.1.2
    · intro x hx
      exact P_F_apply_of_mem s hx

/-- The powers of `1 - P F` move `F b` by multiples of the generator `b` of the range of `P`,
nontrivially for positive exponents. -/
theorem peripheral_basis_powers {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P))
    (k : ℕ) (hk : 0 < k) :
    ((peripheralUnit s ^ k : (Module.End ℤ E)ˣ) : Module.End ℤ E) (s.F (b 0)) =
      s.F (b 0) - k • (b 0 : E) ∧
    s.F (b 0) - k • (b 0 : E) ≠ s.F (b 0) := by
  constructor
  · have h := peripheral_zpow s k
    rw [zpow_natCast] at h
    rw [h, LinearMap.sub_apply, Module.End.one_apply, natCast_zsmul]
    have hN : coreNilpotent s (s.F (b 0)) = b 0 := by
      change s.P (s.F (s.F (b 0))) = _
      rw [F_F_apply, P_apply_of_mem s (b 0).2]
    simp [hN]
  · intro h
    have h0 : k • (b 0 : E) = 0 := by
      have := sub_eq_self.mp h
      exact this
    have := congrArg (fun y => (exchangeBasis s b).repr y 0) h0
    simp only [map_nsmul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← (exchangeBasis_apply s b).1, Basis.repr_self] at this
    simp at this
    omega

/-- In rank two the unipotent `1 - P F` has infinite order. -/
theorem peripheral_infinite_order {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (s : Pair (Module.End ℤ E))
    (h : Module.finrank ℤ E = 2) : orderOf (peripheralUnit s) = 0 := by
  obtain ⟨b⟩ := exists_range_basis s h
  refine orderOf_eq_zero_iff'.mpr fun n hn h1 => ?_
  obtain ⟨h2, h3⟩ := peripheral_basis_powers s b n hn
  rw [h1, Units.val_one, Module.End.one_apply] at h2
  exact h3 h2.symm

/-- The range and the kernel of `P F` are spanned by the generator of the range of `P`; the range
and its image under `F (2 P - 1)` are complementary, and `P F` returns `F (2 P - 1) b` to `b`. -/
theorem framed_nilpotent {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    LinearMap.range (coreNilpotent s) = Submodule.span ℤ {(b 0 : E)} ∧
    LinearMap.ker (coreNilpotent s) = Submodule.span ℤ {(b 0 : E)} ∧
    IsCompl (LinearMap.range (coreNilpotent s))
      ((LinearMap.range (coreNilpotent s)).map (triangleFour s)) ∧
    coreNilpotent s (triangleFour s (b 0)) = (b 0 : E) := by
  obtain ⟨hr, hk⟩ := coreNilpotent_range_ker s
  have hspan := span_basis_eq_range s b
  have hmap : (LinearMap.range s.P).map (triangleFour s) = (LinearMap.range s.P).map s.F := by
    ext y
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (triangleFour_apply_of_mem s hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, triangleFour_apply_of_mem s hx⟩
  refine ⟨hr.trans hspan.symm, hk.trans hspan.symm, ?_, ?_⟩
  · rw [hr, hmap]
    exact (exchange_coordinates s 0 0).2.2.1
  · rw [triangleFour_apply_of_mem s (b 0).2]
    change s.P (s.F (s.F (b 0))) = _
    rw [F_F_apply, P_apply_of_mem s (b 0).2]

end ProjectorExchange
