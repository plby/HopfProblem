/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

/-!
# Projector–exchange pairs

A projector–exchange pair in a ring `B` is a pair `(P, F)` with `P ^ 2 = P`, `F ^ 2 = 1` and
`F * P * F = 1 - P`.  In an endomorphism ring such a pair splits the module as two copies of the
range of `P`, exchanged by `F`.  This file records the pair, its complementary idempotent, the
exchange isomorphism `range P × range P ≃ E`, the intertwiners of two pairs and the commutant.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- A projector–exchange pair in a ring: an idempotent `P` and an involution `F` which conjugates
`P` to the complementary idempotent `1 - P`. -/
structure Pair (B : Type u) [Ring B] : Type u where
  /-- The idempotent of the pair. -/
  P : B
  /-- The exchange involution of the pair. -/
  F : B
  P_sq : P ^ 2 = P
  F_sq : F ^ 2 = 1
  exchange : F * P * F = 1 - P

/-- The complementary idempotent `1 - P` of a projector–exchange pair. -/
def complement {B : Type u} [Ring B] (s : Pair B) : B := 1 - s.P

/-- An integral submodule is primitive when the quotient by it is torsion free. -/
abbrev Primitive {E : Type v} [AddCommGroup E] [Module ℤ E]
    (L : Submodule ℤ E) : Prop := NoZeroSMulDivisors ℤ (E ⧸ L)

/-- An integral orientation of a rank-two lattice: a generator of its second exterior power. -/
abbrev IntegralOrientation (E : Type v) [AddCommGroup E] [Module ℤ E] : Type v :=
  Basis (Fin 1) ℤ (⋀[ℤ]^2 E)

/-- The complementary idempotent of a projector–exchange pair is an idempotent orthogonal to `P`,
and the exchange involution conjugates either idempotent into the other. -/
theorem complement_identities {B : Type u} [Ring B] (s : Pair B) :
    (complement s) ^ 2 = (complement s) ∧ s.P * (complement s) = 0 ∧
    (complement s) * s.P = 0 ∧ s.P + (complement s) = 1 ∧
    s.F * s.P = (complement s) * s.F ∧ s.P * s.F = s.F * (complement s) ∧
    s.F * (complement s) * s.F = s.P := by
  have hP : s.P * s.P = s.P := by rw [← pow_two]; exact s.P_sq
  have hF : s.F * s.F = 1 := by rw [← pow_two]; exact s.F_sq
  have hx := s.exchange
  unfold complement
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_two, sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]
  · rw [mul_sub, mul_one, hP, sub_self]
  · rw [sub_mul, one_mul, hP, sub_self]
  · rw [add_sub_cancel]
  · rw [← hx, mul_assoc, hF, mul_one]
  · rw [← hx, ← mul_assoc, ← mul_assoc, hF, one_mul]
  · rw [← hx, ← mul_assoc, ← mul_assoc, hF, one_mul, mul_assoc, hF, mul_one]

/-- The range of each idempotent of a pair of endomorphisms is the kernel of the other. -/
theorem complement_range_ker {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    LinearMap.range (complement s) = LinearMap.ker s.P ∧
    LinearMap.range s.P = LinearMap.ker (complement s) := by
  have hP : IsIdempotentElem s.P := by
    unfold IsIdempotentElem; rw [← pow_two]; exact s.P_sq
  exact ⟨(LinearMap.IsIdempotentElem.ker_eq_range_one_sub hP).symm,
    LinearMap.IsIdempotentElem.range_eq_ker_one_sub hP⟩

section Exchange

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- The idempotent of a pair fixes its range. -/
theorem P_apply_of_mem (s : Pair (Module.End R E)) {x : E} (hx : x ∈ LinearMap.range s.P) :
    s.P x = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [← Module.End.mul_apply, ← pow_two, s.P_sq]

/-- The idempotent of a pair kills the image of its range under the exchange involution. -/
theorem P_F_apply_of_mem (s : Pair (Module.End R E)) {x : E} (hx : x ∈ LinearMap.range s.P) :
    s.P (s.F x) = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [← Module.End.mul_apply, ← Module.End.mul_apply,
    (complement_identities s).2.2.2.2.2.1, mul_assoc, (complement_identities s).2.2.1,
    mul_zero, LinearMap.zero_apply]

end Exchange

/-- The exchange isomorphism `range P × range P ≃ E`, `(a, b) ↦ a + F b`. -/
def exchangeEquiv {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    (LinearMap.range s.P × LinearMap.range s.P) ≃ₗ[R] E where
  toFun ab := (ab.1 : E) + s.F ab.2
  invFun x := (⟨s.P x, LinearMap.mem_range_self _ _⟩, ⟨s.P (s.F x), LinearMap.mem_range_self _ _⟩)
  map_add' ab cd := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
  map_smul' r ab := by simp
  left_inv ab := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ab
    have hFF : ∀ y, s.F (s.F y) = y := fun y => by
      rw [← Module.End.mul_apply, ← pow_two, s.F_sq, Module.End.one_apply]
    ext
    · simp only [map_add, P_apply_of_mem s ha, P_F_apply_of_mem s hb, add_zero]
    · simp only [map_add, hFF, P_F_apply_of_mem s ha, P_apply_of_mem s hb, zero_add]
  right_inv x := by
    have h : s.F (s.P (s.F x)) = x - s.P x := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, s.exchange]
      rfl
    simp only [h]
    abel

theorem exchangeEquiv_apply {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E))
    (a b : LinearMap.range s.P) : exchangeEquiv s (a,b) = (a : E) + s.F b := rfl

theorem exchangeEquiv_symm_apply {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) (x : E) :
    ((exchangeEquiv s).symm x).1.val = s.P x ∧
    ((exchangeEquiv s).symm x).2.val = s.P (s.F x) := ⟨rfl, rfl⟩

/-- In exchange coordinates `P` and `F` act as `(a, b) ↦ (a, 0)` and `(a, b) ↦ (b, a)`; the range of
`P` and its image under `F` are complementary, and that image is the range of `1 - P`. -/
theorem exchange_coordinates {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E))
    (a b : LinearMap.range s.P) :
    s.P (exchangeEquiv s (a,b)) = exchangeEquiv s (a,0) ∧
    s.F (exchangeEquiv s (a,b)) = exchangeEquiv s (b,a) ∧
    IsCompl (LinearMap.range s.P) ((LinearMap.range s.P).map s.F) ∧
    (LinearMap.range s.P).map s.F = LinearMap.range (complement s) := by
  have hFF : ∀ y, s.F (s.F y) = y := fun y => by
    rw [← Module.End.mul_apply, ← pow_two, s.F_sq, Module.End.one_apply]
  have hsurj : LinearMap.range s.F = ⊤ :=
    LinearMap.range_eq_top.2 fun y => ⟨s.F y, hFF y⟩
  have hmap : (LinearMap.range s.P).map s.F = LinearMap.range (complement s) := by
    rw [← LinearMap.range_comp, ← Module.End.mul_eq_comp, (complement_identities s).2.2.2.2.1,
      Module.End.mul_eq_comp, LinearMap.range_comp, hsurj, Submodule.map_top]
  have hP : IsIdempotentElem s.P := by
    unfold IsIdempotentElem; rw [← pow_two]; exact s.P_sq
  refine ⟨?_, ?_, ?_, hmap⟩
  · simp only [exchangeEquiv_apply, map_add, P_apply_of_mem s a.2, P_F_apply_of_mem s b.2,
      ZeroMemClass.coe_zero, map_zero, add_zero]
  · simp only [exchangeEquiv_apply, map_add, hFF]
    exact add_comm _ _
  · rw [hmap, (complement_range_ker s).1]
    exact LinearMap.IsIdempotentElem.isCompl hP

/-- The standard pair on `W × W`: `P (a, b) = (a, 0)` and `F (a, b) = (b, a)`. -/
def standardPair (R : Type u) [CommRing R] (W : Type v)
    [AddCommGroup W] [Module R W] : Pair (Module.End R (W × W)) where
  P := (LinearMap.id : W →ₗ[R] W).prod (0 : W →ₗ[R] W) |>.comp (LinearMap.fst R W W)
  F := (LinearEquiv.prodComm R W W).toLinearMap
  P_sq := LinearMap.ext fun ⟨a, b⟩ => by simp [pow_two]
  F_sq := LinearMap.ext fun ⟨a, b⟩ => by simp [pow_two]
  exchange := LinearMap.ext fun ⟨a, b⟩ => by simp

theorem standardPair_apply (R : Type u) [CommRing R] (W : Type v)
    [AddCommGroup W] [Module R W] (a b : W) :
    (standardPair R W).P (a,b) = (a,0) ∧ (standardPair R W).F (a,b) = (b,a) := by exact ⟨rfl, rfl⟩

/-- A linear map intertwines two pairs when it carries `P` to `P'` and `F` to `F'`. -/
def Intertwines {R : Type u} [CommRing R] {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
    (s : Pair (Module.End R E)) (t : Pair (Module.End R E')) (h : E →ₗ[R] E') : Prop :=
  h.comp s.P = t.P.comp h ∧ h.comp s.F = t.F.comp h

/-- The diagonal map `a ⊕ a` between two pairs, read in exchange coordinates. -/
def diagonalIntertwiner {R : Type u} [CommRing R] {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
    (s : Pair (Module.End R E)) (t : Pair (Module.End R E'))
    (a : LinearMap.range s.P →ₗ[R] LinearMap.range t.P) : E →ₗ[R] E' :=
  (exchangeEquiv t).toLinearMap.comp ((a.prodMap a).comp (exchangeEquiv s).symm.toLinearMap)

section Intertwiners

variable {R : Type u} [CommRing R] {E : Type v} {E' : Type w}
  [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']

/-- The diagonal map acts as `a` on both exchange coordinates. -/
theorem diagonalIntertwiner_exchange (s : Pair (Module.End R E)) (t : Pair (Module.End R E'))
    (a : LinearMap.range s.P →ₗ[R] LinearMap.range t.P) (u v : LinearMap.range s.P) :
    diagonalIntertwiner s t a (exchangeEquiv s (u, v)) = exchangeEquiv t (a u, a v) := by
  simp [diagonalIntertwiner]

/-- The diagonal map intertwines the two pairs. -/
theorem diagonalIntertwiner_intertwines (s : Pair (Module.End R E)) (t : Pair (Module.End R E'))
    (a : LinearMap.range s.P →ₗ[R] LinearMap.range t.P) :
    Intertwines s t (diagonalIntertwiner s t a) := by
  constructor <;>
  · refine LinearMap.ext fun x => ?_
    obtain ⟨⟨u, v⟩, rfl⟩ := (exchangeEquiv s).surjective x
    simp only [LinearMap.comp_apply, (exchange_coordinates s u v).1,
      (exchange_coordinates s u v).2.1, diagonalIntertwiner_exchange,
      (exchange_coordinates t (a u) (a v)).1, (exchange_coordinates t (a u) (a v)).2.1, map_zero]

/-- An intertwiner carries the range of `P` into the range of `P'`. -/
theorem Intertwines.mapsTo {s : Pair (Module.End R E)} {t : Pair (Module.End R E')}
    {h : E →ₗ[R] E'} (hh : Intertwines s t h) :
    ∀ x ∈ LinearMap.range s.P, h x ∈ LinearMap.range t.P := by
  rintro _ ⟨y, rfl⟩
  exact ⟨h y, (LinearMap.congr_fun hh.1 y).symm⟩

/-- An intertwiner is the diagonal map of its restriction to the range of `P`. -/
theorem Intertwines.eq_diagonal {s : Pair (Module.End R E)} {t : Pair (Module.End R E')}
    {h : E →ₗ[R] E'} (hh : Intertwines s t h) :
    diagonalIntertwiner s t (h.restrict hh.mapsTo) = h := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨⟨u, v⟩, rfl⟩ := (exchangeEquiv s).surjective x
  rw [diagonalIntertwiner_exchange, exchangeEquiv_apply, exchangeEquiv_apply, map_add,
    LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply,
    ← LinearMap.comp_apply h s.F, hh.2, LinearMap.comp_apply]

/-- The restriction of the diagonal map to the range of `P` is the given map. -/
theorem diagonalIntertwiner_restrict (s : Pair (Module.End R E)) (t : Pair (Module.End R E'))
    (a : LinearMap.range s.P →ₗ[R] LinearMap.range t.P) :
    (diagonalIntertwiner s t a).restrict (diagonalIntertwiner_intertwines s t a).mapsTo = a := by
  refine LinearMap.ext fun u => Subtype.ext ?_
  have hu : exchangeEquiv s (u, 0) = (u : E) := by simp [exchangeEquiv_apply]
  rw [LinearMap.coe_restrict_apply, ← hu, diagonalIntertwiner_exchange, map_zero,
    exchangeEquiv_apply]
  simp

end Intertwiners

/-- Intertwiners of two pairs correspond to linear maps between the ranges of the idempotents. -/
def intertwinerEquiv {R : Type u} [CommRing R] {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
    (s : Pair (Module.End R E)) (t : Pair (Module.End R E')) :
    {h : E →ₗ[R] E' // Intertwines s t h} ≃
      (LinearMap.range s.P →ₗ[R] LinearMap.range t.P) where
  toFun h := h.1.restrict h.2.mapsTo
  invFun a := ⟨diagonalIntertwiner s t a, diagonalIntertwiner_intertwines s t a⟩
  left_inv h := Subtype.ext h.2.eq_diagonal
  right_inv a := diagonalIntertwiner_restrict s t a

theorem intertwinerEquiv_symm_apply {R : Type u} [CommRing R] {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
    (s : Pair (Module.End R E)) (t : Pair (Module.End R E'))
    (a : LinearMap.range s.P →ₗ[R] LinearMap.range t.P) :
    ((intertwinerEquiv s t).symm a).val = diagonalIntertwiner s t a := rfl

theorem diagonalIntertwiner_id {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    diagonalIntertwiner s s LinearMap.id = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨⟨u, v⟩, rfl⟩ := (exchangeEquiv s).surjective x
  rw [diagonalIntertwiner_exchange]
  rfl

theorem diagonalIntertwiner_comp {R : Type u} [CommRing R]
    {E : Type v} {E' : Type w} {E'' : Type x}
    [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
    [AddCommGroup E''] [Module R E'']
    (s : Pair (Module.End R E)) (t : Pair (Module.End R E')) (q : Pair (Module.End R E''))
    (a : LinearMap.range s.P →ₗ[R] LinearMap.range t.P)
    (b : LinearMap.range t.P →ₗ[R] LinearMap.range q.P) :
    diagonalIntertwiner s q (b.comp a) = (diagonalIntertwiner t q b).comp (diagonalIntertwiner s t a) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨⟨u, v⟩, rfl⟩ := (exchangeEquiv s).surjective x
  rw [LinearMap.comp_apply, diagonalIntertwiner_exchange, diagonalIntertwiner_exchange,
    diagonalIntertwiner_exchange]
  rfl

/-- The commutant of a pair: the endomorphisms commuting with `P` and `F`. -/
def commutant {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) : Subalgebra R (Module.End R E) :=
  Subalgebra.centralizer R ({s.P, s.F} : Set (Module.End R E))

/-- An endomorphism lies in the commutant exactly when it intertwines the pair with itself. -/
theorem mem_commutant_iff {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) (h : Module.End R E) :
    h ∈ commutant s ↔ Intertwines s s h := by
  rw [commutant, Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Intertwines,
    ← Module.End.mul_eq_comp]
  exact ⟨fun h' => ⟨h'.1.symm, h'.2.symm⟩, fun h' => ⟨h'.1.symm, h'.2.symm⟩⟩

/-- The commutant of a pair is the endomorphism algebra of the range of `P`. -/
def commutantEquiv {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    commutant s ≃ₐ[R] Module.End R (LinearMap.range s.P) where
  toFun h := intertwinerEquiv s s ⟨h.1, (mem_commutant_iff s h.1).1 h.2⟩
  invFun a := ⟨diagonalIntertwiner s s a,
    (mem_commutant_iff s _).2 (diagonalIntertwiner_intertwines s s a)⟩
  left_inv h := Subtype.ext ((mem_commutant_iff s h.1).1 h.2).eq_diagonal
  right_inv a := diagonalIntertwiner_restrict s s a
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem commutantEquiv_symm_apply {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E))
    (a : Module.End R (LinearMap.range s.P)) :
    ((commutantEquiv s).symm a).val = diagonalIntertwiner s s a := rfl

/-- The units of the commutant are the linear automorphisms of the range of `P`. -/
def commutantUnitsEquiv {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    (commutant s)ˣ ≃* (LinearMap.range s.P ≃ₗ[R] LinearMap.range s.P) :=
  (Units.mapEquiv (commutantEquiv s).toRingEquiv.toMulEquiv).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R (LinearMap.range s.P))

theorem commutantUnitsEquiv_apply {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) (a : (commutant s)ˣ) :
    (commutantUnitsEquiv s a).toLinearMap = commutantEquiv s (a : commutant s) := rfl

end ProjectorExchange
