/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.ProjectorExchange.Triangle
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Recovering a projector–exchange pair from a triangle

A triangle in a ring is an element `G` of order dividing three and an element `J` of square `-1`
whose product `G J` is unipotent of square-zero defect.  On a lattice, a framed triangle — one for
which the range of `G J - 1` is a primitive line complementary to its image under `J` — comes
from a unique projector–exchange pair.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- A triangle in a ring: `G` with `G ^ 3 = 1`, `J` with `J ^ 2 = -1`, and `(G J - 1) ^ 2 = 0`. -/
structure Triangle (B : Type u) [Ring B] : Type u where
  /-- The element of order dividing three. -/
  G : B
  /-- The element of square `-1`. -/
  J : B
  G_cube : G ^ 3 = 1
  J_sq : J ^ 2 = -1
  nilpotent_sq : (G * J - 1) ^ 2 = 0

/-- The square-zero element `G J - 1` of a triangle. -/
def triangleNilpotent {B : Type u} [Ring B] (t : Triangle B) : B := t.G * t.J - 1

/-- A triangle of lattice endomorphisms is framed when the range of `G J - 1` is a primitive line
complementary to its image under `J`. -/
def Framed {E : Type v} [AddCommGroup E] [Module ℤ E]
    (t : Triangle (Module.End ℤ E)) : Prop :=
  Module.finrank ℤ (LinearMap.range (triangleNilpotent t)) = 1 ∧
  Primitive (LinearMap.range (triangleNilpotent t)) ∧
  IsCompl (LinearMap.range (triangleNilpotent t)) ((LinearMap.range (triangleNilpotent t)).map t.J)

/-- The element `G` of a triangle as a unit, with inverse `G ^ 2`. -/
def triangleGUnit {B : Type u} [Ring B] (t : Triangle B) : Bˣ where
  val := t.G
  inv := t.G ^ 2
  val_inv := by rw [← pow_succ', t.G_cube]
  inv_val := by rw [← pow_succ, t.G_cube]

/-- The element `J` of a triangle as a unit, with inverse `-J`. -/
def triangleJUnit {B : Type u} [Ring B] (t : Triangle B) : Bˣ where
  val := t.J
  inv := -t.J
  val_inv := by rw [mul_neg, ← pow_two, t.J_sq, neg_neg]
  inv_val := by rw [neg_mul, ← pow_two, t.J_sq, neg_neg]

/-- A basis of a submodule `L` and its image under an injective endomorphism `J`, when `L` and
`J L` are complementary, together form a basis. -/
def complementBasisOf {R : Type u} [CommRing R] {ι : Type w} {E : Type v} [AddCommGroup E]
    [Module R E] (L : Submodule R E) (J : Module.End R E) (hJ : Function.Injective J)
    (h : IsCompl L (L.map J)) (b : Basis ι R L) : Basis (ι ⊕ ι) R E :=
  (b.prod (b.map (L.equivMapOfInjective J hJ))).map (Submodule.prodEquivOfIsCompl L (L.map J) h)

/-- The vectors of the combined basis are those of `L` and their images under `J`. -/
theorem complementBasisOf_apply {R : Type u} [CommRing R] {ι : Type w} {E : Type v}
    [AddCommGroup E] [Module R E] (L : Submodule R E) (J : Module.End R E)
    (hJ : Function.Injective J) (h : IsCompl L (L.map J)) (b : Basis ι R L) (i : ι) :
    complementBasisOf L J hJ h b (Sum.inl i) = (b i : E) ∧
    complementBasisOf L J hJ h b (Sum.inr i) = J (b i) := by
  simp [complementBasisOf, Basis.map_apply]

/-- The element `J` of a triangle is injective. -/
theorem Triangle.J_injective {E : Type v} [AddCommGroup E] [Module ℤ E]
    (t : Triangle (Module.End ℤ E)) : Function.Injective t.J := by
  intro x y hxy
  have h := congrArg t.J hxy
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_two, t.J_sq] at h
  simpa using h

/-- For a framed triangle, a generator `b` of the range of `G J - 1` and `J b` form a basis. -/
def framedBasis {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E))
    (ht : Framed t) (b : Basis (Fin 1) ℤ (LinearMap.range (triangleNilpotent t))) :
    Basis (Fin 2) ℤ E :=
  (complementBasisOf _ t.J t.J_injective ht.2.2 (submoduleBasis _ b)).reindex finSumFinEquiv

/-- The framed basis consists of the generator and its image under `J`. -/
theorem framedBasis_apply {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E))
    (ht : Framed t) (b : Basis (Fin 1) ℤ (LinearMap.range (triangleNilpotent t))) :
    framedBasis t ht b 0 = (b 0 : E) ∧ framedBasis t ht b 1 = t.J (b 0) := by
  have h := complementBasisOf_apply _ t.J t.J_injective ht.2.2 (submoduleBasis _ b) 0
  refine ⟨?_, ?_⟩
  · rw [framedBasis, Basis.reindex_apply]
    exact h.1
  · rw [framedBasis, Basis.reindex_apply]
    exact h.2

/-- The cube of `!![-c, 1; -1, 0]` is `1` for `c = 1` and `-1` for `c = -1`. -/
theorem inverse_sign_calculation (c : ℤ) :
    (c = 1 → (!![-c,1;-1,0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = 1) ∧
    (c = -1 → (!![-c,1;-1,0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = -1) ∧
    ((c = 1 ∨ c = -1) → (!![-c,1;-1,0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = 1 → c = 1) := by
  have h1 : (!![-1,1;-1,0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (!![1,1;-1,0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨fun hc => by subst hc; exact h1, fun hc => by subst hc; simpa using h2, ?_⟩
  rintro (hc | hc) h
  · exact hc
  · subst hc
    rw [neg_neg, h2] at h
    have := congrFun (congrFun h 0) 0
    simp at this

/-- The square-zero element of a triangle squares to zero on vectors. -/
theorem triangleNilpotent_apply_apply {E : Type v} [AddCommGroup E] [Module ℤ E]
    (t : Triangle (Module.End ℤ E)) (x : E) :
    triangleNilpotent t (triangleNilpotent t x) = 0 := by
  rw [← Module.End.mul_apply, ← pow_two, triangleNilpotent, t.nilpotent_sq, LinearMap.zero_apply]

/-- The element `G` of a triangle is `(1 + N) (-J)` for its square-zero element `N`. -/
theorem Triangle.G_eq {B : Type u} [Ring B] (t : Triangle B) :
    t.G = (triangleNilpotent t + 1) * -t.J := by
  rw [triangleNilpotent, sub_add_cancel, mul_assoc, mul_neg, ← pow_two, t.J_sq, neg_neg, mul_one]

/-- In the framed basis `J` has matrix `!![0, -1; 1, 0]`, and `N` has matrix `!![0, c; 0, 0]`
where `N (J b) = c b`. -/
theorem framedBasis_matrices {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E))
    (ht : Framed t) (b : Basis (Fin 1) ℤ (LinearMap.range (triangleNilpotent t)))
    (c : ℤ) (hc : triangleNilpotent t (t.J (b 0)) = c • (b 0 : E)) :
    LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b) t.J = !![0,-1;1,0] ∧
    LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b) (triangleNilpotent t) =
      !![0,c;0,0] ∧
    LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b) t.G = !![-c,1;-1,0] := by
  obtain ⟨e0, e1⟩ := framedBasis_apply t ht b
  have hJJ : t.J (t.J (b 0)) = -(b 0 : E) := by
    rw [← Module.End.mul_apply, ← pow_two, t.J_sq]; rfl
  have hN0 : triangleNilpotent t (b 0) = 0 := by
    obtain ⟨y, hy⟩ := (b 0).2
    rw [← hy, triangleNilpotent_apply_apply]
  have j0 : t.J (framedBasis t ht b 0) = framedBasis t ht b 1 := by rw [e0, e1]
  have j1 : t.J (framedBasis t ht b 1) = -framedBasis t ht b 0 := by rw [e0, e1, hJJ]
  have n0 : triangleNilpotent t (framedBasis t ht b 0) = 0 := by rw [e0, hN0]
  have n1 : triangleNilpotent t (framedBasis t ht b 1) = c • framedBasis t ht b 0 := by
    rw [e0, e1, hc]
  have mJ : LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b) t.J = !![0,-1;1,0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, j0, j1, Basis.repr_self]
  have mN : LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b) (triangleNilpotent t) =
      !![0,c;0,0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, n0, n1, Basis.repr_self, map_zsmul]
  refine ⟨mJ, mN, ?_⟩
  rw [Triangle.G_eq, LinearMap.toMatrix_mul, map_add, map_neg, LinearMap.toMatrix_one, mJ, mN]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- If `N (J b) = c b` for the square-zero element `N` of a framed triangle, then `c` is a unit,
`G` has matrix `!![-c, 1; -1, 0]` in the framed basis, and `G ^ 3 = 1` forces `c = 1`. -/
theorem framed_coefficient_unit {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E))
    (ht : Framed t) (b : Basis (Fin 1) ℤ (LinearMap.range (triangleNilpotent t)))
    (c : ℤ) (hc : triangleNilpotent t (t.J (b 0)) = c • (b 0 : E)) :
    (c = 1 ∨ c = -1) ∧
    LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b) t.G = !![-c,1;-1,0] ∧
    c = 1 := by
  obtain ⟨mJ, mN, mG⟩ := framedBasis_matrices t ht b c hc
  have hunit : c = 1 ∨ c = -1 := by
    obtain ⟨x, hx⟩ := (b 0).2
    have h := congrArg (fun y => (framedBasis t ht b).repr y 0) hx
    rw [← LinearMap.toMatrix_mulVec_repr (framedBasis t ht b) (framedBasis t ht b), mN,
      ← (framedBasis_apply t ht b).1, Basis.repr_self] at h
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    exact Int.eq_one_or_neg_one_of_mul_eq_one h
  refine ⟨hunit, mG, (inverse_sign_calculation c).2.2 hunit ?_⟩
  rw [← mG, pow_succ, pow_two, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
    ← pow_two, ← pow_succ, t.G_cube, LinearMap.toMatrix_one]

/-- For a framed triangle `N (J b) = b`, and `G`, `J`, `N` have the matrices of the standard
triangle in the framed basis. -/
theorem recovery_sign {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E))
    (ht : Framed t) (b : Basis (Fin 1) ℤ (LinearMap.range (triangleNilpotent t))) :
    triangleNilpotent t (t.J (b 0)) = (b 0 : E) ∧
    triangleNilpotent t (t.J (-(b 0 : E))) = -(b 0 : E) ∧
    LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b) t.G = !![-1,1;-1,0] ∧
    LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b) t.J = !![0,-1;1,0] ∧
    LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b) (triangleNilpotent t) = !![0,1;0,0] := by
  let y : LinearMap.range (triangleNilpotent t) := ⟨_, LinearMap.mem_range_self _ (t.J (b 0))⟩
  have hy := b.sum_repr y
  rw [Fin.sum_univ_one] at hy
  have hc : triangleNilpotent t (t.J (b 0)) = b.repr y 0 • (b 0 : E) := by
    have := congrArg Subtype.val hy
    exact this.symm
  obtain ⟨-, mG, h1⟩ := framed_coefficient_unit t ht b _ hc
  rw [h1] at hc mG
  obtain ⟨mJ, mN, -⟩ := framedBasis_matrices t ht b 1 hc
  rw [one_smul] at hc
  exact ⟨hc, by rw [map_neg, map_neg, hc], mG, mJ, mN⟩

/-- The range of the square-zero element of a framed triangle has a basis of one vector. -/
theorem framed_range_basis {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E)) (ht : Framed t) :
    Nonempty (Basis (Fin 1) ℤ (LinearMap.range (triangleNilpotent t))) := by
  obtain ⟨h1, h2, -⟩ := summand_free_finite_primitive _ _ ht.2.2
  exact ⟨Module.finBasisOfFinrankEq ℤ _ ht.1⟩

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

/-- Elements carried by an injective ring map to a pair form a pair. -/
theorem pair_relations_of_injective {B : Type u} [Ring B] {C : Type v} [Ring C] (f : B →+* C)
    (hf : Function.Injective f) (t : Pair C) (a c : B) (ha : f a = t.P) (hc : f c = t.F) :
    a ^ 2 = a ∧ c ^ 2 = 1 ∧ c * a * c = 1 - a := by
  refine ⟨hf ?_, hf ?_, hf ?_⟩
  · rw [map_pow, ha, t.P_sq]
  · rw [map_pow, hc, t.F_sq, map_one]
  · rw [map_mul, map_mul, ha, hc, t.exchange, map_sub, map_one, ha]

/-- In the framed basis, `N J` and `J (2 N J - 1)` are the standard projector and exchange
matrices. -/
theorem framed_recovery_matrices {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E))
    (ht : Framed t) (b : Basis (Fin 1) ℤ (LinearMap.range (triangleNilpotent t))) :
    toMatrixRingHom (framedBasis t ht b) (triangleNilpotent t * t.J) = (matrixPair ℤ).P ∧
    toMatrixRingHom (framedBasis t ht b) (t.J * (2 * (triangleNilpotent t * t.J) - 1)) =
      (matrixPair ℤ).F := by
  obtain ⟨-, -, -, mJ, mN⟩ := recovery_sign t ht b
  have hP : toMatrixRingHom (framedBasis t ht b) (triangleNilpotent t * t.J) =
      (matrixPair ℤ).P := by
    rw [map_mul, toMatrixRingHom_apply, toMatrixRingHom_apply, mN, mJ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, matrixPair, projectorMatrix]
  refine ⟨hP, ?_⟩
  rw [map_mul, map_sub, map_mul, map_ofNat, hP, map_one, toMatrixRingHom_apply, mJ]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, matrixPair, projectorMatrix, exchangeMatrix,
      Matrix.sub_apply, Matrix.one_apply, two_mul]

/-- The projector–exchange pair recovered from a framed triangle: `P = N J` and
`F = J (2 N J - 1)` for the square-zero element `N = G J - 1`. -/
def framedRecovery {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E))
    (ht : Framed t) : Pair (Module.End ℤ E) where
  P := triangleNilpotent t * t.J
  F := t.J * (2 * (triangleNilpotent t * t.J) - 1)
  P_sq := (pair_relations_of_injective _ (toMatrixRingHom_injective _) _ _ _
    (framed_recovery_matrices t ht (framed_range_basis t ht).some).1
    (framed_recovery_matrices t ht (framed_range_basis t ht).some).2).1
  F_sq := (pair_relations_of_injective _ (toMatrixRingHom_injective _) _ _ _
    (framed_recovery_matrices t ht (framed_range_basis t ht).some).1
    (framed_recovery_matrices t ht (framed_range_basis t ht).some).2).2.1
  exchange := (pair_relations_of_injective _ (toMatrixRingHom_injective _) _ _ _
    (framed_recovery_matrices t ht (framed_range_basis t ht).some).1
    (framed_recovery_matrices t ht (framed_range_basis t ht).some).2).2.2

/-- A pair is recovered from its triangle operators: `P = (T₃ T₄ - 1) T₄` and
`F = T₄ (2 P - 1)`. -/
theorem recover_forward {B : Type u} [Ring B] (s : Pair B) :
    (triangleThree s * triangleFour s - 1) * triangleFour s = s.P ∧
    triangleFour s * (2 * ((triangleThree s * triangleFour s - 1) * triangleFour s) - 1) = s.F := by
  obtain ⟨-, -, -, -, h5, h6, -⟩ := triangle_identities s
  have hP : (triangleThree s * triangleFour s - 1) * triangleFour s = s.P := by
    rw [h5, add_sub_cancel_left, h6]
  refine ⟨hP, ?_⟩
  rw [hP, triangleFour, mul_assoc]
  have : (2 * s.P - 1) * (2 * s.P - 1) = 1 := by
    simp only [sub_mul, mul_sub, two_mul, add_mul, mul_add, Pair.P_mul_P, mul_one, one_mul]
    abel
  rw [this, mul_one]

/-- Two pairs with the same idempotent and involution are equal. -/
theorem Pair.eq_of_P_F {B : Type u} [Ring B] {s s' : Pair B} (hP : s.P = s'.P) (hF : s.F = s'.F) :
    s = s' := by
  cases s; cases s'; cases hP; cases hF; rfl

/-- The pair recovered from a framed triangle has that triangle as its triangle operators, its
idempotent is the projection onto the range of `N` along its image under `J`, and it is the only
pair with these triangle operators. -/
theorem framedRecovery_spec {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E))
    (ht : Framed t) :
    triangleThree (framedRecovery t ht) = t.G ∧ triangleFour (framedRecovery t ht) = t.J ∧
    coreNilpotent (framedRecovery t ht) = triangleNilpotent t ∧
    (framedRecovery t ht).P =
      (LinearMap.range (triangleNilpotent t)).projection
        ((LinearMap.range (triangleNilpotent t)).map t.J) ht.2.2 ∧
    (peripheralUnit (framedRecovery t ht) : Module.End ℤ E) = 1 - triangleNilpotent t ∧
    (∀ s : Pair (Module.End ℤ E), triangleThree s = t.G → triangleFour s = t.J →
      s = framedRecovery t ht) := by
  obtain ⟨b⟩ := framed_range_basis t ht
  obtain ⟨hNJ, -, mG, mJ, mN⟩ := recovery_sign t ht b
  obtain ⟨hP, hF⟩ := framed_recovery_matrices t ht b
  obtain ⟨m1, m2, m3, m4⟩ := matrixPair_triangle_matrices
  obtain ⟨hN, h4, h3, hU⟩ := map_triangle (toMatrixRingHom (framedBasis t ht b)) (framedRecovery t ht)
    (matrixPair ℤ) hP hF
  have inj := toMatrixRingHom_injective (framedBasis t ht b)
  have e3 : triangleThree (framedRecovery t ht) = t.G :=
    inj (by rw [h3, m2, toMatrixRingHom_apply, mG])
  have e4 : triangleFour (framedRecovery t ht) = t.J :=
    inj (by rw [h4, m3, toMatrixRingHom_apply, mJ])
  have eN : coreNilpotent (framedRecovery t ht) = triangleNilpotent t :=
    inj (by rw [hN, m1, toMatrixRingHom_apply, mN])
  refine ⟨e3, e4, eN, ?_, ?_, ?_⟩
  · obtain ⟨b0, b1⟩ := framedBasis_apply t ht b
    refine (framedBasis t ht b).ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · change triangleNilpotent t (t.J (framedBasis t ht b 0)) = _
      rw [b0, hNJ, Submodule.projection_apply_of_mem_left _ (b 0).2]
    · change triangleNilpotent t (t.J (framedBasis t ht b 1)) = _
      have hmem : t.J (b 0 : E) ∈ (LinearMap.range (triangleNilpotent t)).map t.J :=
        Submodule.mem_map_of_mem (b 0).2
      rw [b1, Submodule.projection_apply_of_mem_right _ hmem, ← Module.End.mul_apply t.J,
        ← pow_two, t.J_sq, LinearMap.neg_apply, Module.End.one_apply, map_neg]
      obtain ⟨y, hy⟩ := (b 0).2
      rw [← hy, triangleNilpotent_apply_apply, neg_zero]
  · change peripheralEnd (framedRecovery t ht) = _
    rw [peripheralEnd, eN]
  · intro s hs3 hs4
    obtain ⟨r1, r2⟩ := recover_forward s
    refine Pair.eq_of_P_F ?_ ?_
    · rw [← r1, hs3, hs4]; rfl
    · rw [← r2, hs3, hs4]; rfl

/-- A linear map intertwining two framed triangles intertwines the recovered pairs. -/
theorem recovery_intertwines {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [Module.Free ℤ E] [Module.Finite ℤ E]
    [AddCommGroup E'] [Module ℤ E'] [Module.Free ℤ E'] [Module.Finite ℤ E']
    (t : Triangle (Module.End ℤ E)) (t' : Triangle (Module.End ℤ E'))
    (ht : Framed t) (ht' : Framed t') (h : E →ₗ[ℤ] E')
    (hG : h.comp t.G = t'.G.comp h) (hJ : h.comp t.J = t'.J.comp h) :
    Intertwines (framedRecovery t ht) (framedRecovery t' ht') h := by
  have hG' : ∀ x, h (t.G x) = t'.G (h x) := fun x => LinearMap.congr_fun hG x
  have hJ' : ∀ x, h (t.J x) = t'.J (h x) := fun x => LinearMap.congr_fun hJ x
  have hN' : ∀ x, h (triangleNilpotent t x) = triangleNilpotent t' (h x) := fun x => by
    simp [triangleNilpotent, Module.End.mul_apply, hG', hJ']
  have hP' : ∀ x, h ((framedRecovery t ht).P x) = (framedRecovery t' ht').P (h x) := fun x => by
    change h (triangleNilpotent t (t.J x)) = triangleNilpotent t' (t'.J (h x))
    rw [hN', hJ']
  constructor
  · exact LinearMap.ext hP'
  · refine LinearMap.ext fun x => ?_
    change h (t.J ((2 * (framedRecovery t ht).P - 1) x)) =
      t'.J ((2 * (framedRecovery t' ht').P - 1) (h x))
    simp [two_mul, hJ', hP']

end ProjectorExchange
