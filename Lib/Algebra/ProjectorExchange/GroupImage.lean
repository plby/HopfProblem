/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.ProjectorExchange.Triangle
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# The triangle representation of `ℤ/3 ∗ ℤ/4`

The triangle units of a projector–exchange pair, of orders three and four, define a
representation of the free product of the cyclic groups of orders three and four.  On a lattice
of rank two its image in an exchange basis is the special linear group `SL₂(ℤ)`, and it has a
nontrivial kernel.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- The cyclic factors of orders three and four. -/
abbrev CyclicFactors (i : Bool) : Type := Multiplicative (ZMod (if i then 3 else 4))

/-- The free product of the cyclic groups of orders three and four. -/
abbrev CoreGroup : Type := Monoid.CoprodI CyclicFactors

/-- The generator of the factor of order three. -/
def generatorThree : CoreGroup := Monoid.CoprodI.of (i := true) (Multiplicative.ofAdd 1)

/-- The generator of the factor of order four. -/
def generatorFour : CoreGroup := Monoid.CoprodI.of (i := false) (Multiplicative.ofAdd 1)

/-- The inverse of the product of the two generators. -/
def peripheralWord : CoreGroup := (generatorThree * generatorFour)⁻¹

/-- A power of an element of order dividing `n` is determined by the exponent modulo `n`. -/
theorem pow_mod_of_pow_eq_one {G : Type u} [Monoid G] {n : ℕ} {g : G} (hg : g ^ n = 1) (m : ℕ) :
    g ^ (m % n) = g ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hg, one_pow, one_mul]

/-- The homomorphism from the cyclic group of order `n` sending the generator to an element `g`
with `g ^ n = 1`. -/
def cyclicHom {G : Type u} [Monoid G] (n : ℕ) [NeZero n] (g : G) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun x := g ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, ZMod.val_add, pow_mod_of_pow_eq_one hg, pow_add]

/-- The cyclic homomorphism sends the generator to `g`. -/
theorem cyclicHom_generator {G : Type u} [Monoid G] (n : ℕ) [NeZero n] (g : G) (hg : g ^ n = 1)
    (hn : 1 < n) : cyclicHom n g hg (Multiplicative.ofAdd 1) = g := by
  have : Fact (1 < n) := ⟨hn⟩
  simp [cyclicHom, ZMod.val_one]

/-- Homomorphisms out of a cyclic group agreeing on the generator are equal. -/
theorem cyclic_hom_ext {G : Type u} [Monoid G] (n : ℕ) [NeZero n]
    (f g : Multiplicative (ZMod n) →* G) (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) :
    f = g := by
  refine MonoidHom.ext fun x => ?_
  have hx : x = Multiplicative.ofAdd 1 ^ ZMod.val (Multiplicative.toAdd x) := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  rw [hx, map_pow, map_pow, h]

/-- The unit of order three has cube one. -/
theorem threeUnit_pow {B : Type u} [Ring B] (s : Pair B) : threeUnit s ^ 3 = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val]; exact (triangle_identities s).2.2.2.1)

/-- The unit of square `-1` has fourth power one. -/
theorem fourUnit_pow {B : Type u} [Ring B] (s : Pair B) : fourUnit s ^ 4 = 1 :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one, show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    change (triangleFour s ^ 2) ^ 2 = 1
    rw [(triangle_identities s).2.1]; simp)

/-- The generating homomorphisms of the triangle representation. -/
def triangleFactorHom {B : Type u} [Ring B] (s : Pair B) : (i : Bool) → CyclicFactors i →* Bˣ
  | true => cyclicHom 3 (threeUnit s) (threeUnit_pow s)
  | false => cyclicHom 4 (fourUnit s) (fourUnit_pow s)

/-- The representation of the core group by the triangle units of a pair. -/
def triangleRepresentation {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    CoreGroup →* (Module.End R E)ˣ :=
  Monoid.CoprodI.lift (triangleFactorHom s)

/-- The triangle representation sends the generators to the triangle units and the peripheral
word to the unipotent `1 - P F`. -/
theorem triangleRepresentation_generators {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    triangleRepresentation s generatorThree = threeUnit s ∧
    triangleRepresentation s generatorFour = fourUnit s ∧
    triangleRepresentation s peripheralWord = peripheralUnit s := by
  have h3 : triangleRepresentation s generatorThree = threeUnit s := by
    rw [triangleRepresentation, generatorThree, Monoid.CoprodI.lift_of]
    exact cyclicHom_generator 3 _ (threeUnit_pow s) (by norm_num)
  have h4 : triangleRepresentation s generatorFour = fourUnit s := by
    rw [triangleRepresentation, generatorFour, Monoid.CoprodI.lift_of]
    exact cyclicHom_generator 4 _ (fourUnit_pow s) (by norm_num)
  refine ⟨h3, h4, ?_⟩
  rw [peripheralWord, map_inv, map_mul, h3, h4, inv_eq_iff_eq_inv]
  exact Units.ext (triangle_identities s).2.2.2.2.1

/-- Homomorphisms out of the core group agreeing on the two generators are equal. -/
theorem coreGroup_hom_ext {G : Type u} [Monoid G] (f g : CoreGroup →* G)
    (h3 : f generatorThree = g generatorThree) (h4 : f generatorFour = g generatorFour) : f = g := by
  refine Monoid.CoprodI.ext_hom _ _ fun i => ?_
  cases i
  · exact cyclic_hom_ext 4 _ _ h4
  · exact cyclic_hom_ext 3 _ _ h3

/-- The triangle representation is the only one with these values on the generators. -/
theorem triangleRepresentation_unique {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E))
    (ρ : CoreGroup →* (Module.End R E)ˣ)
    (h3 : ρ generatorThree = threeUnit s) (h4 : ρ generatorFour = fourUnit s) :
    ρ = triangleRepresentation s :=
  coreGroup_hom_ext _ _ (h3.trans (triangleRepresentation_generators s).1.symm)
    (h4.trans (triangleRepresentation_generators s).2.1.symm)

/-- On a lattice of rank two the generators act with orders three and four, the peripheral word
with infinite order, and the whole group with determinant one. -/
theorem triangleRepresentation_orders_det {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (s : Pair (Module.End ℤ E))
    (h : Module.finrank ℤ E = 2) :
    orderOf (triangleRepresentation s generatorThree) = 3 ∧
    orderOf (triangleRepresentation s generatorFour) = 4 ∧
    orderOf (triangleRepresentation s peripheralWord) = 0 ∧
    (∀ g : CoreGroup, LinearMap.det (triangleRepresentation s g : Module.End ℤ E) = 1) := by
  obtain ⟨g3, g4, gP⟩ := triangleRepresentation_generators s
  obtain ⟨o3, o4, d3, d4, -⟩ := exact_finite_orders s h
  refine ⟨by rw [g3, o3], by rw [g4, o4], by rw [gP, peripheral_infinite_order s h], fun g => ?_⟩
  let D : CoreGroup →* ℤ :=
    (LinearMap.det : Module.End ℤ E →* ℤ).comp ((Units.coeHom _).comp (triangleRepresentation s))
  have hD : D = 1 := coreGroup_hom_ext _ _ (by simp [D, g3, (triangle_unit_values s).1, d3])
    (by simp [D, g4, (triangle_unit_values s).2.1, d4])
  exact DFunLike.congr_fun hD g

/-- The core group as the binary free product `ℤ/3 ∗ ℤ/4`. -/
def coreGroupEquivCoprod : CoreGroup ≃*
    Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 4)) :=
  MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift fun i => match i with
      | true => Monoid.Coprod.inl
      | false => Monoid.Coprod.inr)
    (Monoid.Coprod.lift (Monoid.CoprodI.of (M := CyclicFactors) (i := true))
      (Monoid.CoprodI.of (M := CyclicFactors) (i := false)))
    (Monoid.CoprodI.ext_hom _ _ fun i => by
      cases i <;> ext x <;> simp [Monoid.CoprodI.lift_of])
    (Monoid.Coprod.hom_ext (by ext x; simp [Monoid.CoprodI.lift_of])
      (by ext x; simp [Monoid.CoprodI.lift_of]))

/-- The generators correspond to the generators of the two factors. -/
theorem coreGroupEquivCoprod_generators :
    coreGroupEquivCoprod generatorThree = Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 3)) ∧
    coreGroupEquivCoprod generatorFour = Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 4)) ∧
    coreGroupEquivCoprod peripheralWord =
      (Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 3)) *
        Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 4)))⁻¹ := by
  have h3 : coreGroupEquivCoprod generatorThree =
      Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 3)) := by
    simp [coreGroupEquivCoprod, generatorThree, Monoid.CoprodI.lift_of]
  have h4 : coreGroupEquivCoprod generatorFour =
      Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 4)) := by
    simp [coreGroupEquivCoprod, generatorFour, Monoid.CoprodI.lift_of]
  refine ⟨h3, h4, ?_⟩
  rw [peripheralWord, map_inv, map_mul, h3, h4]

/-- In an exchange basis every element of the core group acts with determinant one. -/
theorem triangleRepresentation_det {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) (g : CoreGroup) :
    (LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b)
      (triangleRepresentation s g : Module.End ℤ E)).det = 1 := by
  have := Module.Free.of_basis (exchangeBasis s b)
  have := Module.Finite.of_basis (exchangeBasis s b)
  have hE : Module.finrank ℤ E = 2 := by
    rw [Module.finrank_eq_card_basis (exchangeBasis s b), Fintype.card_fin]
  rw [LinearMap.det_toMatrix]
  exact (triangleRepresentation_orders_det s hE).2.2.2 g

/-- The triangle representation read in an exchange basis, with values in `SL₂(ℤ)`. -/
def coordinateRepresentation {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    CoreGroup →* Matrix.SpecialLinearGroup (Fin 2) ℤ where
  toFun g := ⟨LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b)
    (triangleRepresentation s g : Module.End ℤ E), triangleRepresentation_det s b g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g g' := Subtype.ext (by simp [LinearMap.toMatrix_mul]; rfl)

/-- The coordinate representation is the matrix of the triangle representation. -/
theorem coordinateRepresentation_apply {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) (g : CoreGroup) :
    (coordinateRepresentation s b g : Matrix (Fin 2) (Fin 2) ℤ) =
      LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b)
        (triangleRepresentation s g : Module.End ℤ E) := rfl

/-- The generator of order four goes to `S` and the product of the generators to `T`. -/
theorem coordinateRepresentation_generators {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    coordinateRepresentation s b generatorFour = ModularGroup.S ∧
    coordinateRepresentation s b (generatorThree * generatorFour) = ModularGroup.T := by
  obtain ⟨g3, g4, -⟩ := triangleRepresentation_generators s
  obtain ⟨-, m3, m4, -⟩ := triangle_matrices s b
  constructor
  · refine Subtype.ext ?_
    rw [coordinateRepresentation_apply, g4, ModularGroup.coe_S]
    exact m4
  · refine Subtype.ext ?_
    rw [coordinateRepresentation_apply, map_mul, g3, g4, ModularGroup.coe_T, Units.val_mul,
      LinearMap.toMatrix_mul]
    change LinearMap.toMatrix _ _ (triangleThree s) * LinearMap.toMatrix _ _ (triangleFour s) = _
    rw [m3, m4]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The coordinate representation is onto `SL₂(ℤ)`. -/
theorem range_eq_specialLinear {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    Function.Surjective (coordinateRepresentation s b) ∧ (coordinateRepresentation s b).range = ⊤ := by
  obtain ⟨hS, hT⟩ := coordinateRepresentation_generators s b
  have hr : (coordinateRepresentation s b).range = ⊤ := by
    rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨_, hS⟩
    · exact ⟨_, hT⟩
  exact ⟨MonoidHom.range_eq_top.mp hr, hr⟩

/-- The commutator of the generator of order three with the square of the generator of order
four. -/
def killedWord : CoreGroup := generatorThree * generatorFour ^ 2 * generatorThree⁻¹ * (generatorFour ^ 2)⁻¹

/-- A three-cycle of `Fin 4`. -/
def permThree : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- A four-cycle of `Fin 4`. -/
def permFour : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

/-- The three-cycle has cube one. -/
theorem permThree_pow : permThree ^ 3 = 1 := by decide

/-- The four-cycle has fourth power one. -/
theorem permFour_pow : permFour ^ 4 = 1 := by decide

/-- A permutation representation of the core group by a three-cycle and a four-cycle. -/
def permRepresentation : CoreGroup →* Equiv.Perm (Fin 4) :=
  Monoid.CoprodI.lift fun i => match i with
    | true => cyclicHom 3 permThree permThree_pow
    | false => cyclicHom 4 permFour permFour_pow

/-- The commutator word is nontrivial: it acts nontrivially on four points. -/
theorem killedWord_ne_one : killedWord ≠ 1 := by
  intro h
  have h1 := congrArg permRepresentation h
  have g3 : permRepresentation generatorThree = permThree := by
    rw [permRepresentation, generatorThree, Monoid.CoprodI.lift_of]
    exact cyclicHom_generator 3 _ permThree_pow (by norm_num)
  have g4 : permRepresentation generatorFour = permFour := by
    rw [permRepresentation, generatorFour, Monoid.CoprodI.lift_of]
    exact cyclicHom_generator 4 _ permFour_pow (by norm_num)
  rw [killedWord, map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, g3, g4, map_one] at h1
  revert h1
  decide

/-- The commutator word acts trivially in every triangle representation, since the square of the
element of order four is the central `-1`; so the representation is not faithful. -/
theorem killedWord_mem_kernel {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module R E] (s : Pair (Module.End R E)) :
    triangleRepresentation s killedWord = 1 ∧ ¬ Function.Injective (triangleRepresentation s) := by
  obtain ⟨g3, g4, -⟩ := triangleRepresentation_generators s
  have hsq : fourUnit s ^ 2 = -1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val]; exact (triangle_identities s).2.1)
  have hk : triangleRepresentation s killedWord = 1 := by
    rw [killedWord, map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, g3, g4, hsq]
    simp
  refine ⟨hk, fun hinj => killedWord_ne_one (hinj (hk.trans (map_one _).symm))⟩

end ProjectorExchange
