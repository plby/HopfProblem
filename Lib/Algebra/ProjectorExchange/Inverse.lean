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

section RationalInvariants

open Polynomial

/-- The matrix of a lattice endomorphism in a basis, read over `ℚ`. -/
def rationalMatrix {E : Type v} [AddCommGroup E] [Module ℤ E]
    (b : Basis (Fin 2) ℤ E) (f : Module.End ℤ E) : Matrix (Fin 2) (Fin 2) ℚ :=
  (LinearMap.toMatrix b b f).map (Int.castRingHom ℚ)

/-- The rational matrix of an endomorphism, as a ring map. -/
def rationalMatrixRingHom {E : Type v} [AddCommGroup E] [Module ℤ E]
    (b : Basis (Fin 2) ℤ E) : Module.End ℤ E →+* Matrix (Fin 2) (Fin 2) ℚ :=
  (Int.castRingHom ℚ).mapMatrix.comp (toMatrixRingHom b)

/-- The rational matrix ring map is the rational matrix. -/
theorem rationalMatrixRingHom_apply {E : Type v} [AddCommGroup E] [Module ℤ E]
    (b : Basis (Fin 2) ℤ E) (f : Module.End ℤ E) :
    rationalMatrixRingHom b f = rationalMatrix b f := rfl

/-- The rational matrix is the matrix of the base change to `ℚ` in the base-changed basis. -/
theorem rationalMatrix_baseChange {E : Type v} [AddCommGroup E] [Module ℤ E]
    (b : Basis (Fin 2) ℤ E) (f : Module.End ℤ E) :
    rationalMatrix b f = LinearMap.toMatrix (b.baseChange ℚ) (b.baseChange ℚ) (f.baseChange ℚ) := by
  ext i j
  simp [rationalMatrix, LinearMap.toMatrix_apply, Basis.baseChange_apply,
    LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul]

/-- A polynomial of degree two over a field without roots is irreducible. -/
theorem irreducible_of_natDegree_eq_two {K : Type u} [Field K] {p : K[X]}
    (hd : p.natDegree = 2) (hr : ∀ x, ¬ p.IsRoot x) : Irreducible p := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hd
  refine ⟨fun hu => ?_, fun a c hac => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := by rintro rfl; simp at hac; exact hp0 hac
    have hc0 : c ≠ 0 := by rintro rfl; simp at hac; exact hp0 hac
    have hsum : a.natDegree + c.natDegree = 2 := by
      rw [← natDegree_mul ha0 hc0, ← hac, hd]
    have unit_of : ∀ q : K[X], q ≠ 0 → q.natDegree = 0 → IsUnit q := fun q hq h0 => by
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hq, h0]; rfl
    have root_of : ∀ q : K[X], q ∣ p → q.natDegree = 1 → False := fun q hq h1 => by
      have hq0 : q ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hq; exact hp0 hq
      obtain ⟨z, hz⟩ := exists_root_of_degree_eq_one
        (by rw [degree_eq_natDegree hq0, h1]; rfl)
      exact hr z (by obtain ⟨r, hr'⟩ := hq; rw [hr', IsRoot, eval_mul, hz, zero_mul])
    rcases Nat.lt_or_ge a.natDegree 1 with h | h
    · exact Or.inl (unit_of a ha0 (by omega))
    · rcases Nat.lt_or_ge a.natDegree 2 with h' | h'
      · exact (root_of a ⟨c, hac⟩ (by omega)).elim
      · exact Or.inr (unit_of c hc0 (by omega))

/-- `X ^ 2 + 1` and `X ^ 2 + X + 1` are irreducible over `ℚ`. -/
theorem rational_quadratics_irreducible :
    Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) ∧
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) := by
  constructor
  · refine irreducible_of_natDegree_eq_two (by compute_degree!) fun x hx => ?_
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    nlinarith [sq_nonneg x]
  · refine irreducible_of_natDegree_eq_two (by compute_degree!) fun x hx => ?_
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    nlinarith [sq_nonneg (x + 1 / 2)]

/-- The Cayley–Hamilton relation of a rational two-by-two matrix. -/
theorem fin_two_cayley_hamilton (M : Matrix (Fin 2) (Fin 2) ℚ) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  have h := Matrix.aeval_self_charpoly M
  rw [Matrix.charpoly_fin_two] at h
  simp only [map_add, map_sub, map_pow, aeval_X, map_mul, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- A rational matrix which is a scalar times the identity. -/
theorem fin_two_scalar_entry (μ : ℚ) (c : ℚ) (h : c • (1 : Matrix (Fin 2) (Fin 2) ℚ) = μ • 1) :
    c = μ := by
  simpa using congrFun (congrFun h 0) 0

/-- A rational two-by-two matrix of square `-1` has trace `0` and determinant `1`. -/
theorem fin_two_sq_neg_one (A : Matrix (Fin 2) (Fin 2) ℚ) (hA : A ^ 2 = -1) :
    A.trace = 0 ∧ A.det = 1 := by
  have hdet : A.det ^ 2 = 1 := by
    rw [← Matrix.det_pow, hA, Matrix.det_neg, Matrix.det_one]; norm_num
  have ch := fin_two_cayley_hamilton A
  rw [hA] at ch
  have key : A.trace • A = (A.det - 1) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [sub_eq_iff_eq_add.mp ch.symm, sub_smul, one_smul]; abel
  have ht : A.trace = 0 := by
    by_contra ht
    have hA' : A = (A.trace⁻¹ * (A.det - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      rw [mul_smul, ← key, smul_smul, inv_mul_cancel₀ ht, one_smul]
    set μ := A.trace⁻¹ * (A.det - 1)
    have hμ : (μ • (1 : Matrix (Fin 2) (Fin 2) ℚ)) ^ 2 = μ ^ 2 • 1 := by
      rw [smul_pow, one_pow]
    rw [← hA', hA] at hμ
    have := fin_two_scalar_entry _ _ ((neg_one_smul ℚ _).trans hμ).symm
    nlinarith [sq_nonneg μ]
  refine ⟨ht, ?_⟩
  rw [ht, zero_smul] at key
  have := fin_two_scalar_entry 0 _ (key.symm.trans (zero_smul ℚ _).symm)
  linarith

/-- A rational two-by-two matrix of cube `1` other than `1` has trace `-1` and determinant `1`. -/
theorem fin_two_cube_one (B : Matrix (Fin 2) (Fin 2) ℚ) (hB : B ^ 3 = 1) (hB1 : B ≠ 1) :
    B.trace = -1 ∧ B.det = 1 := by
  have hdet : B.det = 1 := by
    have h3 : B.det ^ 3 = 1 := by rw [← Matrix.det_pow, hB, Matrix.det_one]
    nlinarith [sq_nonneg (B.det + 1 / 2), sq_nonneg (B.det - 1)]
  refine ⟨?_, hdet⟩
  have ch := fin_two_cayley_hamilton B
  rw [hdet, one_smul] at ch
  set t := B.trace
  have h3 : B ^ 3 = (t ^ 2 - 1) • B - t • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    have e : B ^ 3 = B * B ^ 2 := by rw [pow_succ']
    rw [e, ch, mul_sub, mul_one, mul_smul_comm, ← pow_two, ch, smul_sub, smul_smul,
      sub_smul, one_smul, pow_two]
    abel
  rw [hB] at h3
  have key : (t ^ 2 - 1) • B = (1 + t) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [add_smul, one_smul]; exact sub_eq_iff_eq_add.mp h3.symm
  by_cases ht : t ^ 2 - 1 = 0
  · rw [ht, zero_smul] at key
    have := fin_two_scalar_entry 0 _ (key.symm.trans (zero_smul ℚ _).symm)
    linarith
  · exfalso
    have hB' : B = ((t ^ 2 - 1)⁻¹ * (1 + t)) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      rw [mul_smul, ← key, smul_smul, inv_mul_cancel₀ ht, one_smul]
    set μ := (t ^ 2 - 1)⁻¹ * (1 + t)
    have hμ : (μ • (1 : Matrix (Fin 2) (Fin 2) ℚ)) ^ 3 = μ ^ 3 • 1 := by
      rw [smul_pow, one_pow]
    rw [← hB', hB] at hμ
    have hμ' := fin_two_scalar_entry _ _ ((one_smul ℚ _).trans hμ).symm
    have : μ = 1 := by nlinarith [sq_nonneg (μ + 1 / 2), sq_nonneg (μ - 1)]
    exact hB1 (by rw [hB', this, one_smul])

/-- Rational two-by-two matrices `A`, `B` with `A ^ 2 = -1`, `B ^ 3 = 1` and `(B A - 1) ^ 2 = 0`:
`B ≠ 1`, `B A ≠ 1`, `A` has trace `0` and determinant `1`, `B` has trace `-1` and determinant `1`. -/
theorem fin_two_triangle (A B : Matrix (Fin 2) (Fin 2) ℚ) (hA : A ^ 2 = -1) (hB : B ^ 3 = 1)
    (hN : (B * A - 1) ^ 2 = 0) :
    B ≠ 1 ∧ B * A ≠ 1 ∧ A.trace = 0 ∧ A.det = 1 ∧ B.trace = -1 ∧ B.det = 1 := by
  obtain ⟨trA, detA⟩ := fin_two_sq_neg_one A hA
  have hB1 : B ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hN
    have e : (A - 1) ^ 2 = -((2 : ℚ) • A) := by
      rw [pow_two, sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul, ← pow_two, hA, two_smul]
      abel
    rw [e, neg_eq_zero, smul_eq_zero] at hN
    rcases hN with h2 | h0
    · norm_num at h2
    · rw [h0] at hA
      have := congrFun (congrFun hA 0) 0
      simp at this
  obtain ⟨trB, detB⟩ := fin_two_cube_one B hB hB1
  refine ⟨hB1, fun h1 => ?_, trA, detA, trB, detB⟩
  have hAA : A * -A = 1 := by rw [mul_neg, ← pow_two, hA, neg_neg]
  have hBA : B = -A := by
    calc B = B * (A * -A) := by rw [hAA, mul_one]
      _ = -A := by rw [← mul_assoc, h1, one_mul]
  rw [hBA, Matrix.trace_neg, trA] at trB
  norm_num at trB

/-- The rational invariants of a triangle on a lattice of rank two: `N ≠ 0`, `G ≠ 1`, and `J`, `G`
have the characteristic and minimal polynomials `X ^ 2 + 1` and `X ^ 2 + X + 1`. -/
theorem triangle_rational_invariants {E : Type v} [AddCommGroup E] [Module ℤ E]
    (t : Triangle (Module.End ℤ E)) (b : Basis (Fin 2) ℤ E) :
    triangleNilpotent t ≠ 0 ∧ t.G ≠ 1 ∧
    (rationalMatrix b t.J).charpoly = Polynomial.X ^ 2 + 1 ∧
    (rationalMatrix b t.G).charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 ∧
    minpoly ℚ (rationalMatrix b t.J) = Polynomial.X ^ 2 + 1 ∧
    minpoly ℚ (rationalMatrix b t.G) = Polynomial.X ^ 2 + Polynomial.X + 1 ∧
    (rationalMatrix b t.J).trace = 0 ∧ (rationalMatrix b t.J).det = 1 ∧
    (rationalMatrix b t.G).trace = -1 ∧ (rationalMatrix b t.G).det = 1 := by
  have hA : rationalMatrix b t.J ^ 2 = -1 := by
    rw [← rationalMatrixRingHom_apply, ← map_pow, t.J_sq, map_neg, map_one]
  have hB : rationalMatrix b t.G ^ 3 = 1 := by
    rw [← rationalMatrixRingHom_apply, ← map_pow, t.G_cube, map_one]
  have hN : (rationalMatrix b t.G * rationalMatrix b t.J - 1) ^ 2 = 0 := by
    rw [← rationalMatrixRingHom_apply, ← rationalMatrixRingHom_apply, ← map_mul,
      ← map_one (rationalMatrixRingHom b), ← map_sub, ← map_pow, t.nilpotent_sq, map_zero]
  obtain ⟨hB1, hBA, trA, detA, trB, detB⟩ := fin_two_triangle _ _ hA hB hN
  have chA : (rationalMatrix b t.J).charpoly = Polynomial.X ^ 2 + 1 := by
    rw [Matrix.charpoly_fin_two, trA, detA]; simp
  have chB : (rationalMatrix b t.G).charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [Matrix.charpoly_fin_two, trB, detB]; simp
  obtain ⟨irrA, irrB⟩ := rational_quadratics_irreducible
  refine ⟨fun h0 => hBA ?_, fun h1 => hB1 ?_, chA, chB, ?_, ?_, trA, detA, trB, detB⟩
  · have : t.G * t.J = 1 := by
      rw [triangleNilpotent, sub_eq_zero] at h0; exact h0
    rw [← rationalMatrixRingHom_apply, ← rationalMatrixRingHom_apply, ← map_mul, this, map_one]
  · rw [← rationalMatrixRingHom_apply, h1, map_one]
  · refine (minpoly.eq_of_irreducible_of_monic irrA ?_ (by monicity!)).symm
    rw [← chA]; exact Matrix.aeval_self_charpoly _
  · refine (minpoly.eq_of_irreducible_of_monic irrB ?_ (by monicity!)).symm
    rw [← chB]; exact Matrix.aeval_self_charpoly _

end RationalInvariants

/-- A nonzero square-zero endomorphism of a free module of rank two over a principal ideal domain
has range and kernel of rank one, the range inside the kernel. -/
theorem square_zero_rank_two {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {E : Type v} [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E]
    (h : Module.finrank R E = 2) (N : Module.End R E) (hN : N * N = 0) (hN0 : N ≠ 0) :
    Module.finrank R (LinearMap.range N) = 1 ∧ Module.finrank R (LinearMap.ker N) = 1 ∧
    LinearMap.range N ≤ LinearMap.ker N := by
  have hle : LinearMap.range N ≤ LinearMap.ker N := by
    rintro _ ⟨x, rfl⟩
    change N (N x) = 0
    rw [← Module.End.mul_apply, hN, LinearMap.zero_apply]
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker N)
  rw [(LinearMap.quotKerEquivRange N).finrank_eq, h] at hsum
  have hpos : Module.finrank R (LinearMap.range N) ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    exact hN0
  have hmono := Submodule.finrank_mono hle
  refine ⟨by omega, by omega, hle⟩

/-- A module with an injective linear map into a free module over a domain is torsion free. -/
theorem noZeroSMulDivisors_of_injective {R : Type u} [CommRing R] [IsDomain R]
    {M : Type w} [AddCommGroup M] [Module R M] {E : Type v} [AddCommGroup E] [Module R E]
    [Module.Free R E] (φ : M →ₗ[R] E) (hφ : Function.Injective φ) : NoZeroSMulDivisors R M := by
  let ψ := (Module.Free.chooseBasis R E).repr.toLinearMap ∘ₗ φ
  have hψ : Function.Injective ψ := (Module.Free.chooseBasis R E).repr.injective.comp hφ
  refine noZeroSMulDivisors_iff_right_eq_zero_of_smul.mpr fun r hr x hx => hψ ?_
  ext i
  have := congrArg (fun y => y i) (map_smul ψ r x)
  simp only [hx, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul] at this
  simpa [hr] using this.symm

/-- The quotient of a free module over a domain by the kernel of an endomorphism is torsion
free. -/
theorem noZeroSMulDivisors_quotient_ker {R : Type u} [CommRing R] [IsDomain R]
    {E : Type v} [AddCommGroup E] [Module R E] [Module.Free R E] (N : Module.End R E) :
    NoZeroSMulDivisors R (E ⧸ LinearMap.ker N) :=
  noZeroSMulDivisors_of_injective ((LinearMap.range N).subtype ∘ₗ
    (LinearMap.quotKerEquivRange N).toLinearMap)
    ((LinearMap.range N).injective_subtype.comp (LinearMap.quotKerEquivRange N).injective)

/-- The kernel of an endomorphism of a free integral module is primitive. -/
theorem primitive_ker {E : Type v} [AddCommGroup E] [Module ℤ E] [Module.Free ℤ E]
    (N : Module.End ℤ E) : Primitive (LinearMap.ker N) := by
  convert noZeroSMulDivisors_quotient_ker N using 2
  exact zsmul_eq_quotient_smul _

/-- The square-zero element of a triangle squares to zero. -/
theorem triangleNilpotent_mul_self {B : Type u} [Ring B] (t : Triangle B) :
    triangleNilpotent t * triangleNilpotent t = 0 := by
  rw [← pow_two, triangleNilpotent, t.nilpotent_sq]

/-- The rational matrix determines the endomorphism. -/
theorem rationalMatrix_injective {E : Type v} [AddCommGroup E] [Module ℤ E]
    (b : Basis (Fin 2) ℤ E) : Function.Injective (rationalMatrix b) := fun _ _ hfg =>
  (LinearMap.toMatrix b b).injective (Matrix.map_injective Int.cast_injective hfg)

/-- A generator of the kernel of a nonzero square-zero endomorphism of a lattice of rank two is
the first vector of a basis in which the endomorphism has matrix `!![0, c; 0, 0]` with `c ≠ 0`. -/
theorem kernel_basis_completion {E : Type v} [AddCommGroup E] [Module ℤ E]
    (b : Basis (Fin 2) ℤ E) (N : Module.End ℤ E) (hNN : N * N = 0) (hN0 : N ≠ 0) (e : E)
    (he : Submodule.span ℤ {e} = LinearMap.ker N) :
    ∃ (b' : Basis (Fin 2) ℤ E) (c : ℤ),
      b' 0 = e ∧ c ≠ 0 ∧ LinearMap.toMatrix b' b' N = !![0,c;0,0] := by
  have := Module.Free.of_basis b
  have hNx : ∀ x, N (N x) = 0 := fun x => by
    rw [← Module.End.mul_apply, hNN, LinearMap.zero_apply]
  have heK : e ∈ LinearMap.ker N := he ▸ Submodule.mem_span_singleton_self e
  have hNe : N e = 0 := heK
  -- `e ≠ 0`
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [Submodule.span_singleton_eq_bot.mpr rfl] at he
    refine hN0 (LinearMap.ext fun x => ?_)
    have : N x ∈ LinearMap.ker N := hNx x
    rw [← he, Submodule.mem_bot] at this
    exact this
  set p := b.equivFun e 0
  set q := b.equivFun e 1
  have hext : ∀ x y : E, b.equivFun x 0 = b.equivFun y 0 → b.equivFun x 1 = b.equivFun y 1 →
      x = y := fun x y h0 h1 => b.equivFun.injective (funext fun i => by fin_cases i <;> assumption)
  -- the coordinates are coprime
  have hgcd : Int.gcd p q = 1 := by
    set d := Int.gcd p q
    obtain ⟨p', hp'⟩ := Int.gcd_dvd_left (a := p) (b := q)
    obtain ⟨q', hq'⟩ := Int.gcd_dvd_right (a := p) (b := q)
    set e' : E := b.equivFun.symm ![p', q']
    have hde : (d : ℤ) • e' = e := by
      refine hext _ _ ?_ ?_
      · simp only [e', map_zsmul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero]
        exact hp'.symm
      · simp only [e', map_zsmul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_one]
        exact hq'.symm
    have hprim := primitive_ker N
    have hq0 : (d : ℤ) • (LinearMap.ker N).mkQ e' = 0 := by
      rw [← map_zsmul, hde, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact heK
    rcases eq_zero_or_eq_zero_of_smul_eq_zero hq0 with hd | hm
    · exfalso
      have hd' : d = 0 := by exact_mod_cast hd
      obtain ⟨hp0, hq0'⟩ := Int.gcd_eq_zero_iff.mp hd'
      exact he0 (hext _ _ (by rw [map_zero]; exact hp0) (by rw [map_zero]; exact hq0'))
    · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← he,
        Submodule.mem_span_singleton] at hm
      obtain ⟨m, hm⟩ := hm
      have h0 := congrArg (fun y => b.equivFun y 0) hm
      have h1 := congrArg (fun y => b.equivFun y 1) hm
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, e', LinearEquiv.apply_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hpq : p ≠ 0 ∨ q ≠ 0 := by
        by_contra hc
        simp only [not_or, not_not] at hc
        exact he0 (hext _ _ (by rw [map_zero]; exact hc.1) (by rw [map_zero]; exact hc.2))
      have hdm : (d : ℤ) * m = 1 := by
        rcases hpq with hp | hq
        · apply mul_right_cancel₀ hp
          rw [one_mul]
          calc (d : ℤ) * m * p = (d : ℤ) * (m * p) := by ring
            _ = p := by rw [h0, ← hp']
        · apply mul_right_cancel₀ hq
          rw [one_mul]
          calc (d : ℤ) * m * q = (d : ℤ) * (m * q) := by ring
            _ = q := by rw [h1, ← hq']
      have := Int.eq_one_or_neg_one_of_mul_eq_one hdm
      omega
  have hbez : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by
    have := Int.gcd_eq_gcd_ab p q
    rw [hgcd] at this
    exact_mod_cast this.symm
  set x := Int.gcdA p q
  set y := Int.gcdB p q
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![p, -y; q, x]
  have hU : IsUnit U.det := by
    rw [Matrix.det_fin_two_of, show p * x - -y * q = 1 by linarith]
    exact isUnit_one
  let b' := b.map (Matrix.toLinearEquiv b U hU)
  have hb' : ∀ j i, b.equivFun (b' j) i = U i j := fun j i => by
    simp [b', Matrix.toLinearEquiv_apply, Matrix.toLin_self, Fin.sum_univ_two, Finsupp.single_apply]
    fin_cases i <;> simp
  have hb0 : b' 0 = e := by
    refine hext _ _ ?_ ?_
    · rw [hb']; rfl
    · rw [hb']; rfl
  have hmem : N (b' 1) ∈ Submodule.span ℤ {e} := by
    rw [he]; exact hNx (b' 1)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have n0 : N (b' 0) = 0 := by rw [hb0, hNe]
  have n1 := hc.symm
  rw [← hb0] at n1
  refine ⟨b', c, hb0, fun hc0 => hN0 ?_, ?_⟩
  · refine b'.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [n0, LinearMap.zero_apply]
    · rw [n1, hc0, LinearMap.zero_apply]; simp
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, n0, n1, Basis.repr_self]

/-- On a lattice of rank two the kernel of the square-zero element `N` of a triangle is a primitive
line, equal over `ℚ` to the image, and every generator of it starts a basis in which `N` has matrix
`!![0, c; 0, 0]` with `c ≠ 0`. -/
theorem primitive_kernel_completion {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E))
    (h : Module.finrank ℤ E = 2) :
    LinearMap.ker ((triangleNilpotent t).baseChange ℚ) =
      LinearMap.range ((triangleNilpotent t).baseChange ℚ) ∧
    Module.finrank ℚ (LinearMap.ker ((triangleNilpotent t).baseChange ℚ)) = 1 ∧
    Primitive (LinearMap.ker (triangleNilpotent t)) ∧
    Module.finrank ℤ (LinearMap.ker (triangleNilpotent t)) = 1 ∧
    (∀ e : E, Submodule.span ℤ {e} = LinearMap.ker (triangleNilpotent t) →
      ∃ (b : Basis (Fin 2) ℤ E) (c : ℤ),
        b 0 = e ∧ c ≠ 0 ∧ LinearMap.toMatrix b b (triangleNilpotent t) = !![0,c;0,0]) := by
  let b := Module.finBasisOfFinrankEq ℤ E h
  have hN0 := (triangle_rational_invariants t b).1
  have hNN := triangleNilpotent_mul_self t
  have := Module.Free.of_basis (b.baseChange ℚ)
  have := Module.Finite.of_basis (b.baseChange ℚ)
  have hQ2 : Module.finrank ℚ (TensorProduct ℤ ℚ E) = 2 := by
    rw [Module.finrank_baseChange, h]
  have hNQ : (triangleNilpotent t).baseChange ℚ * (triangleNilpotent t).baseChange ℚ = 0 := by
    rw [← LinearMap.baseChange_mul, hNN, LinearMap.baseChange_zero]
  have hNQ0 : (triangleNilpotent t).baseChange ℚ ≠ 0 := fun h0 => hN0 (rationalMatrix_injective b (by
    rw [rationalMatrix_baseChange, rationalMatrix_baseChange, h0]
    simp [LinearMap.baseChange_zero]))
  obtain ⟨rQ, kQ, leQ⟩ := square_zero_rank_two hQ2 _ hNQ hNQ0
  obtain ⟨-, kZ, -⟩ := square_zero_rank_two h _ hNN hN0
  refine ⟨(Submodule.eq_of_le_of_finrank_eq leQ (rQ.trans kQ.symm)).symm, kQ,
    primitive_ker _, ?_, ?_⟩
  · convert kZ using 2 <;> first | rfl | exact Subsingleton.elim _ _
  · intro e he
    exact kernel_basis_completion b _ hNN hN0 e he

/-- If the square-zero element of a triangle has matrix `!![0, c; 0, 0]` and `J` has trace-zero
matrix `!![a, b'; d, -a]`, then the trace `-1` of `G` forces `c d = 1`, and `N (J b₀) = b₀`. -/
theorem triangle_integral_coefficients {E : Type v} [AddCommGroup E] [Module ℤ E]
    (t : Triangle (Module.End ℤ E)) (b : Basis (Fin 2) ℤ E) (a b' c d : ℤ)
    (hn : LinearMap.toMatrix b b (triangleNilpotent t) = !![0,c;0,0])
    (hJ : LinearMap.toMatrix b b t.J = !![a,b';d,-a]) :
    c * d = 1 ∧ ((c = 1 ∧ d = 1) ∨ (c = -1 ∧ d = -1)) ∧
    triangleNilpotent t (t.J (b 0)) = b 0 := by
  have hG : LinearMap.toMatrix b b t.G = !![-a - c * d, -b' + c * a; -d, a] := by
    rw [← toMatrixRingHom_apply, Triangle.G_eq, map_mul, map_neg, map_add, map_one,
      toMatrixRingHom_apply, toMatrixRingHom_apply, hn, hJ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have htr := (triangle_rational_invariants t b).2.2.2.2.2.2.2.2.1
  simp only [rationalMatrix, hG, Matrix.trace_fin_two] at htr
  simp at htr
  have hcd : c * d = 1 := by
    have h2 : -a - c * d + a = -1 := by exact_mod_cast htr
    linarith
  refine ⟨hcd, Int.mul_eq_one_iff_eq_one_or_neg_one.mp hcd, ?_⟩
  have hNJ : LinearMap.toMatrix b b (triangleNilpotent t * t.J) = !![c * d, -c * a; 0, 0] := by
    rw [LinearMap.toMatrix_mul, hn, hJ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Module.End.mul_apply]
  refine b.ext_elem fun i => ?_
  have := LinearMap.toMatrix_apply b b (triangleNilpotent t * t.J) i 0
  rw [hNJ] at this
  rw [← this, Basis.repr_self]
  fin_cases i <;> simp [hcd]

/-- Over a principal ideal domain a submodule of rank one of a free module of finite rank is
spanned by one vector. -/
theorem exists_span_singleton_eq {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {E : Type v} [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E]
    (p : Submodule R E) (h : Module.finrank R p = 1) : ∃ e : E, Submodule.span R {e} = p := by
  obtain ⟨n, ⟨kb⟩⟩ := Submodule.nonempty_basis_of_pid (Module.Free.chooseBasis R E) p
  have hn : n = 1 := by rw [← h, Module.finrank_eq_card_basis kb, Fintype.card_fin]
  subst hn
  refine ⟨kb 0, le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr (kb 0).2) ?_⟩
  intro x hx
  have := congrArg Subtype.val (kb.sum_repr ⟨x, hx⟩)
  rw [Fin.sum_univ_one, Submodule.coe_smul] at this
  exact Submodule.mem_span_singleton.mpr ⟨_, this⟩

/-- Two vectors forming a basis span complementary lines. -/
theorem isCompl_span_basis_fin_two {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E]
    [Module R E] (B : Basis (Fin 2) R E) :
    IsCompl (Submodule.span R {B 0}) (Submodule.span R {B 1}) := by
  have hst : IsCompl ({0} : Set (Fin 2)) {1} := by
    rw [show ({1} : Set (Fin 2)) = {0}ᶜ by ext i; fin_cases i <;> simp]
    exact isCompl_compl
  have := B.linearIndependent.isCompl_span_image B.span_eq hst
  simpa [Set.image_singleton] using this

/-- Every triangle on a lattice of rank two is framed: the range of its square-zero element is its
kernel, a primitive line on which `N J` is the identity. -/
theorem automaticPrimitiveSplitting {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E))
    (h : Module.finrank ℤ E = 2) :
    Framed t ∧ LinearMap.range (triangleNilpotent t) = LinearMap.ker (triangleNilpotent t) ∧
    (∀ e ∈ LinearMap.range (triangleNilpotent t), triangleNilpotent t (t.J e) = e) := by
  let b := Module.finBasisOfFinrankEq ℤ E h
  have hN0 := (triangle_rational_invariants t b).1
  have hNN := triangleNilpotent_mul_self t
  obtain ⟨-, kZ, hle⟩ := square_zero_rank_two h _ hNN hN0
  obtain ⟨e, he⟩ := exists_span_singleton_eq _ kZ
  obtain ⟨b', c, hb0, -, hM⟩ := kernel_basis_completion b _ hNN hN0 e he
  set M := LinearMap.toMatrix b' b' t.J
  have htr := (triangle_rational_invariants t b').2.2.2.2.2.2.1
  simp only [rationalMatrix, Matrix.trace_fin_two, Matrix.map_apply, eq_intCast] at htr
  have htr' : M 0 0 + M 1 1 = 0 := by exact_mod_cast htr
  have hJ : M = !![M 0 0, M 0 1; M 1 0, -M 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
    linarith
  obtain ⟨hcd, hpm, hNJ⟩ := triangle_integral_coefficients t b' _ _ c _ hM hJ
  rw [hb0] at hNJ
  have hrk : LinearMap.range (triangleNilpotent t) = LinearMap.ker (triangleNilpotent t) := by
    refine le_antisymm hle ?_
    rw [← he, Submodule.span_singleton_le_iff_mem]
    exact ⟨_, hNJ⟩
  have hfix : ∀ e' ∈ LinearMap.range (triangleNilpotent t), triangleNilpotent t (t.J e') = e' := by
    intro e' he'
    rw [hrk, ← he, Submodule.mem_span_singleton] at he'
    obtain ⟨m, rfl⟩ := he'
    rw [LinearMap.map_smul, LinearMap.map_smul, hNJ]
  refine ⟨⟨?_, ?_, ?_⟩, hrk, hfix⟩
  · rw [hrk]; exact (primitive_kernel_completion t h).2.2.2.1
  · rw [hrk]; exact primitive_ker _
  · -- the basis `e, J e`
    have hd : IsUnit (M 1 0) := by
      rcases hpm with ⟨-, hd⟩ | ⟨-, hd⟩ <;> rw [hd]
      · exact isUnit_one
      · exact isUnit_one.neg
    let V : Matrix (Fin 2) (Fin 2) ℤ := !![1, M 0 0; 0, M 1 0]
    have hV : IsUnit V.det := by
      rw [Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero]; exact hd
    let B := b'.map (Matrix.toLinearEquiv b' V hV)
    have hB : ∀ j i, b'.repr (B j) i = V i j := fun j i => by
      simp [B, Matrix.toLinearEquiv_apply, Matrix.toLin_self, Fin.sum_univ_two,
        Finsupp.single_apply]
      fin_cases i <;> simp
    have hB0 : B 0 = e := by
      rw [← hb0]
      refine b'.ext_elem fun i => ?_
      rw [hB, Basis.repr_self]
      fin_cases i <;> simp [V]
    have hB1 : B 1 = t.J e := by
      rw [← hb0]
      refine b'.ext_elem fun i => ?_
      rw [hB, ← LinearMap.toMatrix_apply]
      fin_cases i <;> simp [V, M]
    rw [hrk, ← he, Submodule.map_span, Set.image_singleton, ← hB1, ← hB0]
    exact isCompl_span_basis_fin_two B

/-- The triangle operators of a pair form a triangle. -/
def pairTriangle {B : Type u} [Ring B] (s : Pair B) : Triangle B where
  G := triangleThree s
  J := triangleFour s
  G_cube := (triangle_identities s).2.2.2.1
  J_sq := (triangle_identities s).2.1
  nilpotent_sq := by
    rw [(triangle_identities s).2.2.2.2.1, add_sub_cancel_left, (triangle_identities s).1]

/-- Two triangles with the same elements are equal. -/
theorem Triangle.eq_of_G_J {B : Type u} [Ring B] {t t' : Triangle B} (hG : t.G = t'.G)
    (hJ : t.J = t'.J) : t = t' := by
  cases t; cases t'; cases hG; cases hJ; rfl

/-- On a lattice of rank two, projector–exchange pairs correspond to triangles. -/
def triangleEquiv {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (h : Module.finrank ℤ E = 2) :
    Pair (Module.End ℤ E) ≃ Triangle (Module.End ℤ E) where
  toFun := pairTriangle
  invFun t := framedRecovery t (automaticPrimitiveSplitting t h).1
  left_inv s := ((framedRecovery_spec (pairTriangle s) _).2.2.2.2.2 s rfl rfl).symm
  right_inv t := Triangle.eq_of_G_J (framedRecovery_spec t _).1 (framedRecovery_spec t _).2.1

/-- The correspondence sends a pair to its triangle operators and a triangle to the recovered
pair. -/
theorem triangleEquiv_formulas {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (h : Module.finrank ℤ E = 2)
    (s : Pair (Module.End ℤ E)) (t : Triangle (Module.End ℤ E)) :
    (triangleEquiv h s).G = triangleThree s ∧ (triangleEquiv h s).J = triangleFour s ∧
    ((triangleEquiv h).symm t).P = triangleNilpotent t * t.J ∧
    ((triangleEquiv h).symm t).F = t.J * (2 * (triangleNilpotent t * t.J) - 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A linear map intertwining two pairs intertwines their triangle operators. -/
theorem Intertwines.triangle {E : Type v} {E' : Type w} [AddCommGroup E] [Module ℤ E]
    [AddCommGroup E'] [Module ℤ E'] {s : Pair (Module.End ℤ E)} {s' : Pair (Module.End ℤ E')}
    {h : E →ₗ[ℤ] E'} (hi : Intertwines s s' h) :
    h.comp (triangleThree s) = (triangleThree s').comp h ∧
    h.comp (triangleFour s) = (triangleFour s').comp h := by
  have hP : ∀ x, h (s.P x) = s'.P (h x) := fun x => LinearMap.congr_fun hi.1 x
  have hF : ∀ x, h (s.F x) = s'.F (h x) := fun x => LinearMap.congr_fun hi.2 x
  constructor <;> refine LinearMap.ext fun x => ?_ <;>
    simp [triangleThree, triangleFour, Module.End.mul_apply, two_mul, hP, hF]

/-- A linear map intertwines two pairs exactly when it intertwines their triangles. -/
theorem triangleEquiv_intertwines {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [Module.Free ℤ E] [Module.Finite ℤ E]
    [AddCommGroup E'] [Module ℤ E'] [Module.Free ℤ E'] [Module.Finite ℤ E']
    (hE : Module.finrank ℤ E = 2) (hE' : Module.finrank ℤ E' = 2)
    (s : Pair (Module.End ℤ E)) (s' : Pair (Module.End ℤ E')) (h : E →ₗ[ℤ] E') :
    Intertwines s s' h ↔
      h.comp (triangleEquiv hE s).G = (triangleEquiv hE' s').G.comp h ∧
      h.comp (triangleEquiv hE s).J = (triangleEquiv hE' s').J.comp h := by
  refine ⟨fun hi => hi.triangle, fun ⟨hG, hJ⟩ => ?_⟩
  have := recovery_intertwines (triangleEquiv hE s) (triangleEquiv hE' s')
    (automaticPrimitiveSplitting _ hE).1 (automaticPrimitiveSplitting _ hE').1 h hG hJ
  rwa [show framedRecovery (triangleEquiv hE s) _ = s from (triangleEquiv hE).symm_apply_apply s,
    show framedRecovery (triangleEquiv hE' s') _ = s' from
      (triangleEquiv hE').symm_apply_apply s'] at this

/-- On a lattice of rank two the elements of a triangle have orders three and four, and their
product has infinite order. -/
theorem triangle_exact_orders {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (t : Triangle (Module.End ℤ E))
    (h : Module.finrank ℤ E = 2) :
    orderOf (triangleGUnit t) = 3 ∧ orderOf (triangleJUnit t) = 4 ∧
    orderOf ((triangleGUnit t * triangleJUnit t)⁻¹) = 0 := by
  set s := (triangleEquiv h).symm t
  have hs : triangleEquiv h s = t := (triangleEquiv h).apply_symm_apply t
  have hG : triangleThree s = t.G := by rw [← hs]; rfl
  have hJ : triangleFour s = t.J := by rw [← hs]; rfl
  have e3 : triangleGUnit t = threeUnit s := Units.ext hG.symm
  have e4 : triangleJUnit t = fourUnit s := Units.ext hJ.symm
  have eU : (triangleGUnit t * triangleJUnit t)⁻¹ = peripheralUnit s := by
    rw [inv_eq_iff_eq_inv]
    refine Units.ext ?_
    change t.G * t.J = 1 + coreNilpotent s
    rw [← hG, ← hJ, (triangle_identities s).2.2.2.2.1]
  obtain ⟨o3, o4, -⟩ := exact_finite_orders s h
  rw [eU, e3, e4]
  exact ⟨o3, o4, peripheral_infinite_order s h⟩

end ProjectorExchange
