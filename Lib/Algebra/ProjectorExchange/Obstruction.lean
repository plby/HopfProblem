/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.ProjectorExchange.Triangle
public import Lib.Algebra.ProjectorExchange.Conjugacy
public import Lib.Algebra.ProjectorExchange.GroupImage
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Complex.Basic

/-!
# Obstructions for projector–exchange pairs

Rank restrictions for the nilpotent `P F` of a pair, and the square obstruction: the element
`F (2 P - 1)` of a pair squares to `-1`, so an operator fixing or negating a vector on which `2`
acts injectively is not conjugate to it.  In characteristic two the orders collapse, and the local
orders three and four alone do not force the triangle relations.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- The range and the kernel of `P F` are the range of `P`; `P F` inverts `F` on the range of `P`
and `F` inverts `P F` on its image. -/
theorem nilpotent_range_ker {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    LinearMap.range (coreNilpotent s) = LinearMap.range s.P ∧
    LinearMap.ker (coreNilpotent s) = LinearMap.range s.P ∧
    (∀ w : LinearMap.range s.P, coreNilpotent s (s.F w) = (w : E)) ∧
    (∀ z ∈ (LinearMap.range s.P).map s.F, s.F (coreNilpotent s z) = z) := by
  obtain ⟨hr, hk⟩ := coreNilpotent_range_ker s
  have h3 : ∀ w : LinearMap.range s.P, coreNilpotent s (s.F w) = (w : E) := fun w => by
    change s.P (s.F (s.F w)) = w
    rw [F_F_apply, P_apply_of_mem s w.2]
  refine ⟨hr, hk, h3, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [h3 ⟨y, hy⟩]

/-- The nilpotent `P F` restricts to an isomorphism from `F (range P)` onto the range of `P`, with
inverse `F`. -/
def nilpotentRestrictionEquiv {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    ((LinearMap.range s.P).map s.F) ≃ₗ[R] LinearMap.range s.P where
  toFun z := ⟨coreNilpotent s z, s.F z, rfl⟩
  invFun w := ⟨s.F w, Submodule.mem_map_of_mem w.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv z := Subtype.ext ((nilpotent_range_ker s).2.2.2 z z.2)
  right_inv w := Subtype.ext ((nilpotent_range_ker s).2.2.1 w)

/-- The restricted nilpotent and its inverse. -/
theorem nilpotentRestrictionEquiv_apply {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E))
    (z : (LinearMap.range s.P).map s.F) (w : LinearMap.range s.P) :
    (nilpotentRestrictionEquiv s z : E) = coreNilpotent s z ∧
    ((nilpotentRestrictionEquiv s).symm w : E) = s.F w := ⟨rfl, rfl⟩

/-- On a lattice the rank is even, the nilpotent has primitive range of the rank of `P`, and the
rank of `P` is half the rank of the lattice. -/
theorem rank_obstruction {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (s : Pair (Module.End ℤ E)) :
    Even (Module.finrank ℤ E) ∧
    Module.finrank ℤ (LinearMap.range (coreNilpotent s)) = Module.finrank ℤ (LinearMap.range s.P) ∧
    Primitive (LinearMap.range (coreNilpotent s)) ∧
    (Module.finrank ℤ (LinearMap.range s.P) = 1 → Module.finrank ℤ E = 2) ∧
    (∀ r : ℕ, Module.finrank ℤ E = 2 * r → Module.finrank ℤ (LinearMap.range s.P) = r) := by
  obtain ⟨-, -, -, -, hprim, -, hrk⟩ := integral_summands s
  have hr := (nilpotent_range_ker s).1
  refine ⟨⟨_, hrk.trans (two_mul _)⟩, by rw [hr], by rw [hr]; exact hprim,
    fun h1 => by rw [hrk, h1], fun r hr' => by omega⟩

/-- Conjugate submodules under a linear automorphism have the same rank. -/
theorem finrank_map_equiv {E : Type v} [AddCommGroup E] [Module ℤ E] (h : E ≃ₗ[ℤ] E)
    (p : Submodule ℤ E) :
    Module.finrank ℤ (p.map h.toLinearMap) = Module.finrank ℤ p := by
  let e : p ≃+ p.map h.toLinearMap :=
    { toFun := fun x => ⟨h x, Submodule.mem_map_of_mem x.2⟩
      invFun := fun y => ⟨h.symm y, by
        obtain ⟨x, hx, hxy⟩ := y.2
        rw [← hxy]; simpa using hx⟩
      left_inv := fun x => Subtype.ext (h.symm_apply_apply (x : E))
      right_inv := fun y => Subtype.ext (h.apply_symm_apply (y : E))
      map_add' := fun x y => Subtype.ext (map_add h (x : E) y) }
  exact e.toIntLinearEquiv.finrank_eq.symm

/-- An endomorphism with range of rank two is not conjugate, up to sign, to the nilpotent of a
pair whose idempotent has rank one. -/
theorem rank_two_nilpotent_not_rank_one {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (A : Module.End ℤ E)
    (hA : Module.finrank ℤ (LinearMap.range A) = 2)
    (s : Pair (Module.End ℤ E)) (hs : Module.finrank ℤ (LinearMap.range s.P) = 1)
    (h : E ≃ₗ[ℤ] E) :
    A ≠ h.toLinearMap * coreNilpotent s * h.symm.toLinearMap ∧
    A ≠ -(h.toLinearMap * coreNilpotent s * h.symm.toLinearMap) := by
  have hrange : LinearMap.range (h.toLinearMap * coreNilpotent s * h.symm.toLinearMap) =
      (LinearMap.range s.P).map h.toLinearMap := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearEquiv.range h.symm), LinearMap.range_comp, (nilpotent_range_ker s).1]
  have hrk : Module.finrank ℤ
      (LinearMap.range (h.toLinearMap * coreNilpotent s * h.symm.toLinearMap)) = 1 := by
    rw [hrange, finrank_map_equiv, hs]
  constructor
  · rintro rfl; omega
  · rintro rfl; rw [LinearMap.range_neg] at hA; omega

/-- The image of a pair under a ring map. -/
def mapPair {B : Type u} {C : Type v} [Ring B] [Ring C] (φ : B →+* C) (s : Pair B) : Pair C where
  P := φ s.P
  F := φ s.F
  P_sq := by rw [← map_pow, s.P_sq]
  F_sq := by rw [← map_pow, s.F_sq, map_one]
  exchange := by rw [← map_mul, ← map_mul, s.exchange, map_sub, map_one]

/-- The involution `2 P - 1` squares to one and anticommutes with `F`, so `F (2 P - 1)` squares to
`-1`. -/
theorem exchange_square {B : Type u} [Ring B] (s : Pair B) :
    (2 * s.P - 1) ^ 2 = 1 ∧ s.F * (2 * s.P - 1) * s.F = -(2 * s.P - 1) ∧
    (s.F * (2 * s.P - 1)) ^ 2 = -1 := by
  refine ⟨?_, ?_, (triangle_identities s).2.1⟩
  · rw [pow_two]
    simp only [sub_mul, mul_sub, two_mul, add_mul, mul_add, Pair.P_mul_P, mul_one, one_mul]
    abel
  · rw [mul_sub, sub_mul, mul_one, Pair.F_mul_F, two_mul, mul_add, add_mul, s.exchange]
    abel

/-- Ring maps carry the element of square `-1` along. -/
theorem mapPair_four {B : Type u} {C : Type v} [Ring B] [Ring C]
    (φ : B →+* C) (s : Pair B) : triangleFour (mapPair φ s) = φ (triangleFour s) := by
  simp [triangleFour, mapPair, map_mul, map_sub, map_ofNat, map_one]

/-- Conjugation by a linear isomorphism, as a ring map of endomorphism rings. -/
def conjRingHom {R : Type u} [CommRing R] {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
    (h : E ≃ₗ[R] E') : Module.End R E →+* Module.End R E' where
  toFun f := h.toLinearMap.comp (f.comp h.symm.toLinearMap)
  map_one' := LinearMap.ext fun x => by simp
  map_mul' f g := LinearMap.ext fun x => by simp
  map_zero' := LinearMap.ext fun x => by simp
  map_add' f g := LinearMap.ext fun x => by simp

/-- The pair conjugated by a linear isomorphism. -/
def conjugatePair {R : Type u} [CommRing R] {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
    (h : E ≃ₗ[R] E') (s : Pair (Module.End R E)) : Pair (Module.End R E') where
  P := h.toLinearMap.comp (s.P.comp h.symm.toLinearMap)
  F := h.toLinearMap.comp (s.F.comp h.symm.toLinearMap)
  P_sq := (mapPair (conjRingHom h) s).P_sq
  F_sq := (mapPair (conjRingHom h) s).F_sq
  exchange := (mapPair (conjRingHom h) s).exchange

/-- The base change of a pair of endomorphisms. -/
def baseChangePair {R : Type u} [CommRing R] (A : Type w) [CommRing A] [Algebra R A]
    {E : Type v} [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    Pair (Module.End A (A ⊗[R] E)) where
  P := s.P.baseChange A
  F := s.F.baseChange A
  P_sq := by rw [pow_two, ← LinearMap.baseChange_mul, ← pow_two, s.P_sq]
  F_sq := by rw [pow_two, ← LinearMap.baseChange_mul, ← pow_two, s.F_sq, LinearMap.baseChange_one]
  exchange := by
    rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, s.exchange,
      LinearMap.baseChange_sub, LinearMap.baseChange_one]

/-- Conjugation carries the element of square `-1` along. -/
theorem conjugatePair_four {R : Type u} [CommRing R] {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
    (h : E ≃ₗ[R] E') (s : Pair (Module.End R E)) :
    triangleFour (conjugatePair h s) = h.toLinearMap.comp ((triangleFour s).comp h.symm.toLinearMap) :=
  mapPair_four (conjRingHom h) s

/-- Base change carries the element of square `-1` along. -/
theorem baseChangePair_four {R : Type u} [CommRing R] (A : Type w) [CommRing A] [Algebra R A]
    {E : Type v} [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    triangleFour (baseChangePair A s) = (triangleFour s).baseChange A :=
  by simp only [triangleFour, baseChangePair, two_mul, LinearMap.baseChange_mul,
    LinearMap.baseChange_sub, LinearMap.baseChange_add, LinearMap.baseChange_one]

/-- An operator fixed by its square on a vector `v` with `2 v ≠ 0` is not conjugate to the element
of square `-1` of a pair. -/
theorem not_conjugate_of_two_smul_ne_zero {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (A : Module.End R E) (v : E)
    (hv : (A ^ 2) v = v) (h2 : (2 : ℤ) • v ≠ 0) :
    ¬ ∃ (s : Pair (Module.End R E)) (h : E ≃ₗ[R] E),
      A = h.toLinearMap * triangleFour s * h.symm.toLinearMap := by
  rintro ⟨s, h, rfl⟩
  have h44 : ∀ y, triangleFour s (triangleFour s y) = -y := fun y => by
    rw [← Module.End.mul_apply, ← pow_two, (triangle_identities s).2.1]; rfl
  have hA : ((h.toLinearMap * triangleFour s * h.symm.toLinearMap) ^ 2) v = -v := by
    simp [pow_two, Module.End.mul_apply, h44]
  rw [hA] at hv
  apply h2
  rw [two_zsmul]
  nth_rewrite 1 [← hv]
  exact neg_add_cancel v

/-- An operator with an eigenvector of eigenvalue `±1` on which `2` acts injectively is not
conjugate to the element of square `-1` of a pair. -/
theorem eigenvector_obstruction {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (A : Module.End R E) (v : E)
    (hv : A v = v ∨ A v = -v) (h2 : (2 : ℤ) • v ≠ 0) :
    ¬ ∃ (s : Pair (Module.End R E)) (h : E ≃ₗ[R] E),
      A = h.toLinearMap * triangleFour s * h.symm.toLinearMap := by
  refine not_conjugate_of_two_smul_ne_zero A v ?_ h2
  rw [pow_two, Module.End.mul_apply]
  rcases hv with hv | hv <;> simp [hv]

/-- If doubling is injective, nonzero vectors have nonzero doubles. -/
theorem two_smul_ne_zero_of_injective {E : Type v} [AddCommGroup E]
    (h2 : Function.Injective (fun x : E => (2 : ℤ) • x)) (v : E) (hv : v ≠ 0) :
    (2 : ℤ) • v ≠ 0 := fun h0 => hv (h2 (h0.trans (smul_zero 2).symm))

/-- In a torsion-free group nonzero vectors have nonzero doubles. -/
theorem two_smul_ne_zero_of_torsionFree {E : Type v} [AddCommGroup E]
    [NoZeroSMulDivisors ℤ E] (v : E) (hv : v ≠ 0) : (2 : ℤ) • v ≠ 0 :=
  smul_ne_zero two_ne_zero hv

/-- Over a field of characteristic other than two nonzero vectors have nonzero doubles. -/
theorem two_smul_ne_zero_of_field {k : Type u} [Field k] {E : Type v}
    [AddCommGroup E] [Module k E] (h2 : (2 : k) ≠ 0) (v : E) (hv : v ≠ 0) :
    (2 : ℤ) • v ≠ 0 := by
  rw [← Int.cast_smul_eq_zsmul k]
  exact smul_ne_zero (by exact_mod_cast h2) hv

/-- A lattice embeds in its extension of scalars to a field of characteristic zero. -/
theorem lattice_baseChange_injective {k : Type u} [Field k] [CharZero k]
    {E : Type v} [AddCommGroup E] [Module ℤ E] [Module.Free ℤ E] [Module.Finite ℤ E] :
    Function.Injective (fun x : E => (1 : k) ⊗ₜ[ℤ] x) := by
  intro x y hxy
  let b := Module.Free.chooseBasis ℤ E
  refine b.repr.injective (Finsupp.ext fun i => ?_)
  have := congrArg (fun z => (b.baseChange k).repr z i) hxy
  simp only [Basis.baseChange_repr_tmul] at this
  simpa using this

/-- An integral operator with a nonzero eigenvector of eigenvalue `±1` does not become conjugate to
the element of square `-1` of a pair after extension of scalars to a field of characteristic
zero. -/
theorem scalarExtension_obstruction {k : Type u} [Field k] [CharZero k]
    {E : Type v} [AddCommGroup E] [Module ℤ E] [Module.Free ℤ E] [Module.Finite ℤ E]
    (A : Module.End ℤ E) (v : E) (hv : v ≠ 0) (hA : A v = v ∨ A v = -v) :
    ¬ ∃ (s : Pair (Module.End k (k ⊗[ℤ] E))) (h : (k ⊗[ℤ] E) ≃ₗ[k] (k ⊗[ℤ] E)),
      A.baseChange k = h.toLinearMap * triangleFour s * h.symm.toLinearMap := by
  have hv' : (1 : k) ⊗ₜ[ℤ] v ≠ 0 := fun h0 => hv (lattice_baseChange_injective (k := k)
    (h0.trans (TensorProduct.tmul_zero E (1 : k)).symm))
  refine eigenvector_obstruction (A.baseChange k) ((1 : k) ⊗ₜ[ℤ] v) ?_
    (two_smul_ne_zero_of_field (k := k) two_ne_zero _ hv')
  rcases hA with h | h
  · left; rw [LinearMap.baseChange_tmul, h]
  · right; rw [LinearMap.baseChange_tmul, h, TensorProduct.tmul_neg]

/-- The standard pair on `ℤ² × ℤ²` lives on a lattice of rank four with idempotent of rank two. -/
theorem rank_four_example :
    Module.finrank ℤ ((ℤ × ℤ) × (ℤ × ℤ)) = 4 ∧
    Module.finrank ℤ (LinearMap.range (standardPair ℤ (ℤ × ℤ)).P) = 2 ∧
    triangleFour (standardPair ℤ (ℤ × ℤ)) ^ 2 = -1 := by
  have h4 : Module.finrank ℤ ((ℤ × ℤ) × (ℤ × ℤ)) = 4 := by
    simp [Module.finrank_prod]
  exact ⟨h4, (rank_obstruction (standardPair ℤ (ℤ × ℤ))).2.2.2.2 2 h4,
    (triangle_identities _).2.1⟩

/-- The element of square `-1` of the standard pair on `ℤ²`, extended by the identity on `W`. -/
def enlargedFour (W : Type v) [AddCommGroup W] [Module ℤ W] :
    Module.End ℤ ((ℤ × ℤ) × W) :=
  (triangleFour (standardPair ℤ ℤ)).prodMap (LinearMap.id : W →ₗ[ℤ] W)

/-- The square of the enlarged element negates the first factor and fixes the second. -/
theorem enlargedFour_sq_apply (W : Type v) [AddCommGroup W] [Module ℤ W] (a : ℤ × ℤ) (w : W) :
    (enlargedFour W ^ 2) (a, w) = (-a, w) := by
  have h44 : ∀ y, triangleFour (standardPair ℤ ℤ) (triangleFour (standardPair ℤ ℤ) y) = -y :=
    fun y => by
      rw [← Module.End.mul_apply, ← pow_two, (triangle_identities _).2.1]; rfl
  rw [pow_two, Module.End.mul_apply]
  simp [enlargedFour, h44]

/-- Extending by a nontrivial free summand keeps the order four but excludes conjugacy to the
element of square `-1` of any pair. -/
theorem trivial_summand_obstruction {W : Type v} [AddCommGroup W] [Module ℤ W]
    [Module.Free ℤ W] [Module.Finite ℤ W] [Nontrivial W] :
    orderOf (enlargedFour W) = 4 ∧
    ¬ ∃ (s : Pair (Module.End ℤ ((ℤ × ℤ) × W))) (h : ((ℤ × ℤ) × W) ≃ₗ[ℤ] ((ℤ × ℤ) × W)),
      enlargedFour W = h.toLinearMap * triangleFour s * h.symm.toLinearMap := by
  have hsq := enlargedFour_sq_apply W
  constructor
  · refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ?_ ?_
    · refine LinearMap.ext fun ⟨a, w⟩ => ?_
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Module.End.mul_apply, hsq, hsq, neg_neg]
      rfl
    · intro p hp hpd
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow hp (show p ∣ 2 ^ 2 from hpd))
      subst this
      intro h1
      have := congrArg (fun f : Module.End ℤ ((ℤ × ℤ) × W) => f ((1, 0), 0)) h1
      simp only [show 4 / 2 = 2 from rfl, hsq, Module.End.one_apply] at this
      simp at this
  · obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hv : ((0, 0), w) ≠ (0 : (ℤ × ℤ) × W) := fun h => hw (congrArg Prod.snd h)
    refine eigenvector_obstruction _ ((0, 0), w) (Or.inl ?_) fun h0 => hv ?_
    · exact Prod.ext (map_zero (triangleFour (standardPair ℤ ℤ))) rfl
    · have h2 : (2 : ℤ) • w = (0 : ℤ) • w := by
        have := congrArg Prod.snd h0
        rw [zero_smul]
        exact this
      exact absurd (zsmul_left_injective_of_free hw h2) (by norm_num)

/-- Over `ZMod 2` every endomorphism equals its negative. -/
theorem zmod_two_neg_eq {M : Type v} [AddCommGroup M] [Module (ZMod 2) M] (f : Module.End (ZMod 2) M) :
    -f = f := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.neg_apply, neg_eq_iff_add_eq_zero, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl,
    zero_smul]

/-- In characteristic two the element of square `-1` and the unipotent `1 - P F` both square to
one, so the orders four and infinity drop to two. -/
theorem characteristic_two_squares :
    triangleFour (standardPair (ZMod 2) (ZMod 2)) ^ 2 = 1 ∧
    peripheralUnit (standardPair (ZMod 2) (ZMod 2)) ^ 2 = 1 := by
  refine ⟨by rw [(triangle_identities _).2.1, zmod_two_neg_eq], Units.ext ?_⟩
  have h := peripheral_zpow (standardPair (ZMod 2) (ZMod 2)) 2
  rw [zpow_ofNat] at h
  rw [h, two_zsmul, ← sub_sub, Units.val_one]
  nth_rewrite 2 [← zmod_two_neg_eq (coreNilpotent _)]
  rw [sub_neg_eq_add, sub_add_cancel]

/-- The matrix `!![1, -3; 1, -2]` has cube one. -/
theorem orderOnlyG_cube : (!![1,-3;1,-2] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- An integral matrix of order three. -/
def orderOnlyG : (Matrix (Fin 2) (Fin 2) ℤ)ˣ where
  val := !![1,-3;1,-2]
  inv := (!![1,-3;1,-2] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2
  val_inv := by rw [← pow_succ', orderOnlyG_cube]
  inv_val := by rw [← pow_succ, orderOnlyG_cube]

/-- The rotation matrix `!![0, -1; 1, 0]` has square `-1`. -/
theorem orderOnlyJ_sq : (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The integral rotation of order four. -/
def orderOnlyJ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ where
  val := !![0,-1;1,0]
  inv := -!![0,-1;1,0]
  val_inv := by rw [mul_neg, ← pow_two, orderOnlyJ_sq, neg_neg]
  inv_val := by rw [neg_mul, ← pow_two, orderOnlyJ_sq, neg_neg]

/-- The powers of a matrix with nonnegative entries and positive off-diagonal corner keep these
properties. -/
theorem pos_matrix_pow (n : ℕ) :
    let N : Matrix (Fin 2) (Fin 2) ℤ := !![3,1;2,1]
    0 ≤ (N ^ (n + 1)) 0 0 ∧ 1 ≤ (N ^ (n + 1)) 0 1 ∧ 0 ≤ (N ^ (n + 1)) 1 0 ∧
      0 ≤ (N ^ (n + 1)) 1 1 := by
  intro N
  induction n with
  | zero => simp [N]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [pow_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, N]
    simp only [N] at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega

/-- Elements of orders three and four with product of infinite order need not form a triangle:
here `G J - 1` does not square to zero. -/
theorem local_orders_counterexample :
    orderOf orderOnlyG = 3 ∧ orderOf orderOnlyJ = 4 ∧ orderOf ((orderOnlyG * orderOnlyJ)⁻¹) = 0 ∧
    ((orderOnlyG * orderOnlyJ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) = !![-3,-1;-2,-1] ∧
    (((orderOnlyG * orderOnlyJ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) - 1) ^ 2 = !![18,6;12,6] ∧
    (!![18,6;12,6] : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 := by
  have hGJ : ((orderOnlyG * orderOnlyJ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-3,-1;-2,-1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [orderOnlyG, orderOnlyJ, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, hGJ, ?_, ?_⟩
  · refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (Units.ext ?_) ?_
    · rw [Units.val_pow_eq_pow_val, Units.val_one]; exact orderOnlyG_cube
    · intro p hp hpd
      have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpd
      subst this
      intro h1
      rw [show 3 / 3 = 1 from rfl, pow_one] at h1
      have := congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ => (u : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h1
      simp [orderOnlyG] at this
  · refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (Units.ext ?_) ?_
    · rw [Units.val_pow_eq_pow_val, show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      simp [orderOnlyJ, orderOnlyJ_sq]
    · intro p hp hpd
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow hp (show p ∣ 2 ^ 2 from hpd))
      subst this
      intro h1
      have h2 := congrArg Units.val h1
      rw [Units.val_pow_eq_pow_val, show 4 / 2 = 2 from rfl] at h2
      change (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = 1 at h2
      rw [orderOnlyJ_sq] at h2
      have := congrFun (congrFun h2 0) 0
      simp at this
  · rw [orderOf_inv, orderOf_eq_zero_iff']
    intro n hn h1
    have h2 := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val, hGJ, Units.val_one] at h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hneg : (!![-3,-1;-2,-1] : Matrix (Fin 2) (Fin 2) ℤ) = -!![3,1;2,1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hneg, neg_pow] at h2
    obtain ⟨-, h01, -, -⟩ := pos_matrix_pow m
    have := congrFun (congrFun h2 0) 1
    rcases neg_one_pow_eq_or (Matrix (Fin 2) (Fin 2) ℤ) (m + 1) with h | h <;>
      rw [h] at this <;> simp at this <;> omega
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hGJ, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this

/-- A real eigenvector of `!![-3, -1; -2, -1]` for a root of `λ ^ 2 + 4 λ + 1`. -/
theorem counterexample_eigenvector (l : ℝ) (hl : l ^ 2 + 4 * l + 1 = 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (!![-3,-1;-2,-1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec v = l • v := by
  refine ⟨![1, -3 - l], fun h => by simpa using congrFun h 0, ?_⟩
  funext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; nlinarith

/-- The product `G J` of the counterexample is hyperbolic, with real eigenvalues `-2 ± √3`. -/
theorem counterexample_eigenvalues :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-3,-1;-2,-1]
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ A.mulVec v = (-2 + Real.sqrt 3) • v) ∧
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ A.mulVec v = (-2 - Real.sqrt 3) • v) ∧
    1 < |(-2 - Real.sqrt 3 : ℝ)| := by
  intro A
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  refine ⟨counterexample_eigenvector _ (by nlinarith), counterexample_eigenvector _ (by nlinarith),
    ?_⟩
  rw [abs_of_neg (by linarith)]
  linarith

end ProjectorExchange
