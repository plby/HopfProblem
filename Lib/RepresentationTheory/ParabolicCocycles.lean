/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ext

/-!
# Parabolic crossed cocycles of the free group of rank two

Let `Π = F(a₁, a₂)` be the free group on two generators and `a₀ = (a₁ a₂)⁻¹`, so that
`a₀ a₁ a₂ = 1`: the fundamental group of a three-punctured sphere with its three peripheral
loops.  For an action `ρ` of `Π` on an abelian group `M` by additive automorphisms, a crossed
cocycle `z : Π → M`, `z (g h) = z g + g · z h`, is *parabolic* if each peripheral value
`z (aᵢ)` lies in the image of `Sᵢ - 1`, `Sᵢ = ρ (aᵢ)`: the restriction of `z` to each peripheral
cyclic subgroup is a coboundary (Shimura, *Introduction to the Arithmetic Theory of Automorphic
Functions*, §8.1; Eichler).  The principal cocycles `g ↦ g · m - m` are parabolic, and the
parabolic quotient `Z¹_par(Π, M) / B¹(Π, M)` is the parabolic cohomology group.

## Main definitions

* `AddEquiv.Parabolic.difference S : M →+ M`, the map `S - 1`.
* `AddEquiv.Parabolic.punctureLoop i`: the peripheral loops `a₀ = (a₁ a₂)⁻¹`, `a₁`, `a₂`.
* `AddEquiv.Parabolic.parabolicCocycles ρ`, `principalCocycle ρ`, `parabolicQuotient ρ`.
* `AddEquiv.Parabolic.numerator S₀ S₁ = (S₁ - 1) M ∩ (S₀ - 1) M` and
  `AddEquiv.Parabolic.residual S₁ S₂ = (S₁ - 1) M^{S₂}`, with `residual ≤ numerator` when
  `S₀ S₁ S₂ = 1` (`residual_le_numerator`).
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

universe u v w

namespace AddEquiv.Parabolic

/-- The difference `S - 1 : M →+ M` of an additive automorphism and the identity. -/
def difference {M : Type u} [AddCommGroup M] (S : M ≃+ M) : M →+ M :=
  { toFun := fun x => S x - x
    map_zero' := by simp
    map_add' := by intros; simp only [map_add]; abel }

/-- The three peripheral loops `a₀ = (a₁ a₂)⁻¹`, `a₁`, `a₂` of the free group on `a₁, a₂`. -/
def punctureLoop (i : Fin 3) : FreeGroup (Fin 2) :=
  ![ (FreeGroup.of 0 * FreeGroup.of 1)⁻¹, FreeGroup.of 0, FreeGroup.of 1 ] i

/-- The parabolic crossed cocycles: crossed homomorphisms `z (g h) = z g + g · z h` whose value at
each peripheral loop `aᵢ` lies in the image of `Sᵢ - 1`. -/
def parabolicCocycles {M : Type u} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) : AddSubgroup (FreeGroup (Fin 2) → M) :=
  { carrier := {z | (∀ g h, z (g * h) = z g + (ρ g).toAdd (z h)) ∧
      ∀ i : Fin 3, z (punctureLoop i) ∈ (difference ((ρ (punctureLoop i)).toAdd)).range}
    zero_mem' := ⟨fun g h => by simp, fun i => ⟨0, by simp⟩⟩
    add_mem' := by
      rintro z w ⟨hz, hz'⟩ ⟨hw, hw'⟩
      refine ⟨fun g h => ?_, fun i => ?_⟩
      · simp only [Pi.add_apply, hz g h, hw g h, map_add]
        abel
      · exact AddSubgroup.add_mem _ (hz' i) (hw' i)
    neg_mem' := by
      rintro z ⟨hz, hz'⟩
      refine ⟨fun g h => ?_, fun i => ?_⟩
      · simp only [Pi.neg_apply, hz g h, map_neg, neg_add]
      · exact AddSubgroup.neg_mem _ (hz' i) }

/-- The principal cocycle `g ↦ g · m - m` of an element `m`; it is parabolic, with primitive `m`
at every peripheral loop. -/
def principalCocycle {M : Type u} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) : M →+ parabolicCocycles ρ :=
  { toFun := fun m => ⟨fun g => (ρ g).toAdd m - m,
      ⟨fun g h => by
        change (ρ (g * h)).toAdd m - m = ((ρ g).toAdd m - m) + (ρ g).toAdd ((ρ h).toAdd m - m)
        rw [map_mul, map_sub]
        change (ρ g).toAdd ((ρ h).toAdd m) - m = _
        abel,
       fun i => ⟨m, rfl⟩⟩⟩
    map_zero' := by apply Subtype.ext; funext g; simp
    map_add' := by
      intro x y
      apply Subtype.ext
      funext g
      change (ρ g).toAdd (x + y) - (x + y) = ((ρ g).toAdd x - x) + ((ρ g).toAdd y - y)
      rw [map_add]
      abel }

/-- The parabolic quotient `Z¹_par(Π, M) / B¹(Π, M)`. -/
abbrev parabolicQuotient {M : Type u} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) : Type u :=
  parabolicCocycles ρ ⧸ (principalCocycle ρ).range

/-! ## Numerator and denominator of the parabolic quotient -/

/-- The fixed subgroup `M^S`, the kernel of `S - 1`. -/
def fixed {M : Type u} [AddCommGroup M] (S : M ≃+ M) : AddSubgroup M :=
  (difference S).ker

/-- The residual subgroup `D = (S₁ - 1) M^{S₂}`. -/
def residual {M : Type u} [AddCommGroup M] (S₁ S₂ : M ≃+ M) : AddSubgroup M :=
  (fixed S₂).map (difference S₁)

/-- The numerator `A = (S₁ - 1) M ∩ (S₀ - 1) M`. -/
def numerator {M : Type u} [AddCommGroup M] (S₀ S₁ : M ≃+ M) : AddSubgroup M :=
  (difference S₁).range ⊓ (difference S₀).range

/-- If `S₀ S₁ S₂ = 1` and `S₂ m = m`, then `(S₁ - 1) m = (S₀⁻¹ - 1) m`. -/
theorem difference_eq_inverse_difference {M : Type u} [AddCommGroup M]
    (S₀ S₁ S₂ : M ≃+ M) (hprod : ∀ x, S₀ (S₁ (S₂ x)) = x)
    (x : M) (hx : S₂ x = x) : difference S₁ x = difference S₀.symm x := by
  have h := hprod x
  rw [hx] at h
  change S₁ x - x = S₀.symm x - x
  rw [show S₀.symm x = S₁ x by rw [AddEquiv.symm_apply_eq, h]]

/-- `D ⊆ A`: for `m ∈ M^{S₂}`, `(S₁ - 1) m = (S₀⁻¹ - 1) m = (S₀ - 1)(-S₀⁻¹ m)`. -/
theorem residual_le_numerator {M : Type u} [AddCommGroup M]
    (S₀ S₁ S₂ : M ≃+ M) (hprod : ∀ x, S₀ (S₁ (S₂ x)) = x) :
    residual S₁ S₂ ≤ numerator S₀ S₁ := by
  rintro _ ⟨m, hm, rfl⟩
  have hfix : S₂ m = m := sub_eq_zero.mp hm
  refine ⟨⟨m, rfl⟩, ⟨-S₀.symm m, ?_⟩⟩
  rw [difference_eq_inverse_difference S₀ S₁ S₂ hprod m hfix]
  change S₀ (-S₀.symm m) - -S₀.symm m = S₀.symm m - m
  rw [map_neg, AddEquiv.apply_symm_apply]
  abel

/-! ## The normalization `Z¹_par / B¹ ≅ A / D` -/

section Normalization

variable {M : Type u} [AddCommGroup M] (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))

/-- The value of a principal cocycle. -/
theorem principalCocycle_apply (m : M) (g : FreeGroup (Fin 2)) :
    (principalCocycle ρ m).val g = (ρ g).toAdd m - m :=
  rfl

/-- The action of a product is the composite of the actions. -/
theorem action_mul (g h : FreeGroup (Fin 2)) (x : M) :
    (ρ (g * h)).toAdd x = (ρ g).toAdd ((ρ h).toAdd x) := by
  rw [map_mul]
  rfl

/-- The identity acts trivially. -/
theorem action_one (x : M) : (ρ 1).toAdd x = x := by
  rw [map_one]
  rfl

/-- The peripheral monodromies satisfy `S₀ S₁ S₂ = 1`. -/
theorem peripheral_product (x : M) :
    (ρ (punctureLoop 0)).toAdd ((ρ (punctureLoop 1)).toAdd ((ρ (punctureLoop 2)).toAdd x)) = x := by
  rw [← action_mul, ← action_mul]
  have h : punctureLoop 0 * punctureLoop 1 * punctureLoop 2 = 1 := by
    simp [punctureLoop, mul_assoc]
  rw [h, action_one]

/-- A crossed cocycle vanishes at the identity. -/
theorem cocycle_one (z : FreeGroup (Fin 2) → M)
    (hz : ∀ g h, z (g * h) = z g + (ρ g).toAdd (z h)) : z 1 = 0 := by
  have h := hz 1 1
  rw [mul_one, action_one] at h
  simpa using h

/-- A crossed cocycle on the free group is determined by its values on the generators. -/
theorem cocycle_ext (z w : FreeGroup (Fin 2) → M)
    (hz : ∀ g h, z (g * h) = z g + (ρ g).toAdd (z h))
    (hw : ∀ g h, w (g * h) = w g + (ρ g).toAdd (w h))
    (h0 : z (FreeGroup.of 0) = w (FreeGroup.of 0)) (h1 : z (FreeGroup.of 1) = w (FreeGroup.of 1)) :
    z = w := by
  have hof : ∀ i : Fin 2, z (FreeGroup.of i) = w (FreeGroup.of i) := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
  funext g
  induction g using FreeGroup.induction_on with
  | C1 => rw [cocycle_one ρ z hz, cocycle_one ρ w hw]
  | of i => exact hof i
  | inv_of i _ =>
      have hz' := hz (FreeGroup.of i) (FreeGroup.of i)⁻¹
      have hw' := hw (FreeGroup.of i) (FreeGroup.of i)⁻¹
      rw [mul_inv_cancel, cocycle_one ρ z hz] at hz'
      rw [mul_inv_cancel, cocycle_one ρ w hw] at hw'
      apply (ρ (FreeGroup.of i)).toAdd.injective
      rw [← hof i] at hw'
      have : (ρ (FreeGroup.of i)).toAdd (z (FreeGroup.of i)⁻¹) = -z (FreeGroup.of i) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact hz'.symm
      rw [this]
      have : (ρ (FreeGroup.of i)).toAdd (w (FreeGroup.of i)⁻¹) = -z (FreeGroup.of i) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact hw'.symm
      rw [this]
  | mul x y hx hy => rw [hz, hw, hx, hy]

/-- The action of `Π` on `Multiplicative M`. -/
def multiplicativeAction : FreeGroup (Fin 2) →* MulAut (Multiplicative M) where
  toFun g := AddEquiv.toMultiplicative (ρ g).toAdd
  map_one' := by
    ext x
    exact action_one ρ x.toAdd
  map_mul' g h := by
    ext x
    exact action_mul ρ g h x.toAdd

/-- The section `Π → M ⋊ Π` sending the generator `aᵢ` to `(vᵢ, aᵢ)`. -/
def generatorLift (v : Fin 2 → M) :
    FreeGroup (Fin 2) →* Multiplicative M ⋊[multiplicativeAction ρ] FreeGroup (Fin 2) :=
  FreeGroup.lift fun i => ⟨Multiplicative.ofAdd (v i), FreeGroup.of i⟩

/-- The section `generatorLift` is a section of the projection to `Π`. -/
theorem generatorLift_right (v : Fin 2 → M) (g : FreeGroup (Fin 2)) :
    (generatorLift ρ v g).right = g := by
  have h : SemidirectProduct.rightHom.comp (generatorLift ρ v) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun i => by
      simp [generatorLift, SemidirectProduct.rightHom]
  exact congrArg (fun φ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) => φ g) h

/-- The crossed cocycle with prescribed values `vᵢ` at the generators `a₁, a₂`. -/
def generatorCocycle (v : Fin 2 → M) (g : FreeGroup (Fin 2)) : M :=
  Multiplicative.toAdd (generatorLift ρ v g).left

/-- `generatorCocycle` is a crossed cocycle. -/
theorem generatorCocycle_mul (v : Fin 2 → M) (g h : FreeGroup (Fin 2)) :
    generatorCocycle ρ v (g * h) = generatorCocycle ρ v g + (ρ g).toAdd (generatorCocycle ρ v h) := by
  unfold generatorCocycle
  rw [map_mul, SemidirectProduct.mul_left, generatorLift_right]
  rfl

/-- `generatorCocycle` takes the prescribed values at the generators. -/
theorem generatorCocycle_of (v : Fin 2 → M) (i : Fin 2) :
    generatorCocycle ρ v (FreeGroup.of i) = v i := by
  simp [generatorCocycle, generatorLift]

/-- Membership in the numerator `A`: `x ∈ (S₁ - 1) M ∩ (S₀ - 1) M`. -/
theorem mem_numerator_iff (x : M) :
    x ∈ numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd) ↔
      x ∈ (difference ((ρ (punctureLoop 1)).toAdd)).range ∧
        x ∈ (difference ((ρ (punctureLoop 0)).toAdd)).range :=
  Iff.rfl

/-- Normalizing a parabolic cocycle by a primitive `m` of its value at `a₂` gives a value at `a₁`
in the numerator `A` (textbook P019: `z(a₁) ∈ (S₁ - I)M`, and `z(a₀) = -S₀ z(a₁)` after the
normalization, so `z(a₁) ∈ (S₀ - I)M`). -/
theorem normalized_mem (z : parabolicCocycles ρ) (m : M)
    (hm : z.val (punctureLoop 2) = difference ((ρ (punctureLoop 2)).toAdd) m) :
    z.val (punctureLoop 1) - difference ((ρ (punctureLoop 1)).toAdd) m ∈
      numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd) := by
  obtain ⟨hz, hpar⟩ := z.property
  set w : parabolicCocycles ρ := z - principalCocycle ρ m with hwdef
  obtain ⟨hw, hwpar⟩ := w.property
  have hw1 : w.val (punctureLoop 1) = z.val (punctureLoop 1) - difference ((ρ (punctureLoop 1)).toAdd) m :=
    rfl
  have hw2 : w.val (punctureLoop 2) = 0 := by
    change z.val (punctureLoop 2) - ((ρ (punctureLoop 2)).toAdd m - m) = 0
    rw [hm]
    exact sub_self _
  -- `0 = w(a₀ a₁ a₂) = w(a₀) + S₀ w(a₁) + S₀ S₁ w(a₂)`
  have hprod : w.val (punctureLoop 0 * (punctureLoop 1 * punctureLoop 2)) = 0 := by
    rw [show punctureLoop 0 * (punctureLoop 1 * punctureLoop 2) = 1 by
      simp [punctureLoop, mul_assoc]]
    exact cocycle_one ρ w.val hw
  rw [hw _ _, hw _ _, hw2, map_zero, add_zero] at hprod
  refine (mem_numerator_iff ρ _).mpr ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ := hpar 1
    exact ⟨y - m, by rw [map_sub, hy]⟩
  · obtain ⟨y, hy⟩ := hwpar 0
    -- `S₀ x = -w(a₀) = -(S₀ - 1) y`, hence `x = (S₀ - 1)(-S₀⁻¹ x)` ... directly:
    -- `x = S₀ x - (S₀ - 1) x = -(S₀ - 1) y - (S₀ - 1) x`
    refine ⟨-y - w.val (punctureLoop 1), ?_⟩
    rw [← hw1, map_sub, map_neg, hy]
    have h0 : (ρ (punctureLoop 0)).toAdd (w.val (punctureLoop 1)) = -w.val (punctureLoop 0) :=
      eq_neg_of_add_eq_zero_right hprod
    change -w.val (punctureLoop 0) - ((ρ (punctureLoop 0)).toAdd (w.val (punctureLoop 1)) -
      w.val (punctureLoop 1)) = w.val (punctureLoop 1)
    rw [h0]
    abel

/-- The quotient `A / D` of the numerator by the residual. -/
abbrev NormalizedQuotient : Type u :=
  (numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd)) ⧸
    (residual ((ρ (punctureLoop 1)).toAdd) ((ρ (punctureLoop 2)).toAdd)).addSubgroupOf
      (numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd))

/-- The normalized class `[z(a₁) - (S₁ - 1) m]` does not depend on the primitive `m`. -/
theorem normalized_class_eq (z : parabolicCocycles ρ) (m m' : M)
    (hm : z.val (punctureLoop 2) = difference ((ρ (punctureLoop 2)).toAdd) m)
    (hm' : z.val (punctureLoop 2) = difference ((ρ (punctureLoop 2)).toAdd) m') :
    (QuotientAddGroup.mk ⟨_, normalized_mem ρ z m hm⟩ : NormalizedQuotient ρ) =
      QuotientAddGroup.mk ⟨_, normalized_mem ρ z m' hm'⟩ := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  refine ⟨m - m', ?_, ?_⟩
  · change difference _ (m - m') = 0
    rw [map_sub, ← hm, ← hm', sub_self]
  · simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, map_sub]
    abel

/-- A choice of primitive of the value at `a₂`. -/
def peripheralPrimitive (z : parabolicCocycles ρ) : M :=
  Classical.choose (z.property.2 2)

/-- The chosen primitive is a primitive of the value at `a₂`. -/
theorem peripheralPrimitive_spec (z : parabolicCocycles ρ) :
    z.val (punctureLoop 2) = difference ((ρ (punctureLoop 2)).toAdd) (peripheralPrimitive ρ z) :=
  (Classical.choose_spec (z.property.2 2)).symm

/-- The normalization on cocycles, `z ↦ [z(a₁) - (S₁ - 1) m]`, `z(a₂) = (S₂ - 1) m`. -/
def normalizationHom : parabolicCocycles ρ →+ NormalizedQuotient ρ where
  toFun z := QuotientAddGroup.mk ⟨_, normalized_mem ρ z (peripheralPrimitive ρ z) (peripheralPrimitive_spec ρ z)⟩
  map_zero' := by
    rw [normalized_class_eq ρ 0 _ 0 (peripheralPrimitive_spec ρ 0) (by simp)]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    simp only [AddSubgroup.mem_addSubgroupOf]
    change (0 : M) - difference _ 0 ∈ _
    simp
  map_add' z w := by
    rw [normalized_class_eq ρ (z + w) _ (peripheralPrimitive ρ z + peripheralPrimitive ρ w) (peripheralPrimitive_spec ρ _)
      (by
        change z.val (punctureLoop 2) + w.val (punctureLoop 2) = _
        rw [map_add, ← peripheralPrimitive_spec, ← peripheralPrimitive_spec])]
    rw [← QuotientAddGroup.mk_add]
    congr 1
    apply Subtype.ext
    change (z.val (punctureLoop 1) + w.val (punctureLoop 1)) - difference _ (peripheralPrimitive ρ z + peripheralPrimitive ρ w) =
      (z.val (punctureLoop 1) - difference _ (peripheralPrimitive ρ z)) +
        (w.val (punctureLoop 1) - difference _ (peripheralPrimitive ρ w))
    rw [map_add]
    abel

/-- The normalization may be computed with any primitive of the value at `a₂`. -/
theorem normalizationHom_apply (z : parabolicCocycles ρ) (m : M)
    (hm : z.val (punctureLoop 2) = difference ((ρ (punctureLoop 2)).toAdd) m) :
    normalizationHom ρ z = QuotientAddGroup.mk ⟨_, normalized_mem ρ z m hm⟩ :=
  normalized_class_eq ρ z _ m (peripheralPrimitive_spec ρ z) hm

/-- The normalization kills the principal cocycles. -/
theorem normalizationHom_principal (a : M) : normalizationHom ρ (principalCocycle ρ a) = 0 := by
  rw [normalizationHom_apply ρ _ a rfl]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  rw [AddSubgroup.mem_addSubgroupOf]
  change ((ρ (punctureLoop 1)).toAdd a - a) - difference _ a ∈ _
  rw [show ((ρ (punctureLoop 1)).toAdd a - a) - difference ((ρ (punctureLoop 1)).toAdd) a = 0 from
    sub_self _]
  exact AddSubgroup.zero_mem _

/-- The unique parabolic cocycle with `z(a₁) = x` and `z(a₂) = 0`, for `x` in the numerator. -/
def inverseRepresentative
    (x : numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd)) : parabolicCocycles ρ :=
  ⟨generatorCocycle ρ ![x.val, 0], fun g h => generatorCocycle_mul ρ _ g h, by
    have h1 : generatorCocycle ρ ![x.val, 0] (punctureLoop 1) = x.val :=
      generatorCocycle_of ρ _ 0
    have h2 : generatorCocycle ρ ![x.val, 0] (punctureLoop 2) = 0 :=
      generatorCocycle_of ρ _ 1
    obtain ⟨⟨y₁, hy₁⟩, ⟨y₀, hy₀⟩⟩ := (mem_numerator_iff ρ x.val).mp x.property
    intro i
    match i with
    | 0 =>
      -- `z(a₀) = -S₀ x = (S₀ - 1)(-S₀ y₀)`
      have hprod := generatorCocycle_mul ρ ![x.val, 0] (punctureLoop 0) (punctureLoop 1 * punctureLoop 2)
      rw [generatorCocycle_mul ρ _ (punctureLoop 1), h1, h2, map_zero, add_zero,
        show punctureLoop 0 * (punctureLoop 1 * punctureLoop 2) = 1 by simp [punctureLoop, mul_assoc],
        cocycle_one ρ _ (generatorCocycle_mul ρ _)] at hprod
      refine ⟨-(ρ (punctureLoop 0)).toAdd y₀, ?_⟩
      change (ρ (punctureLoop 0)).toAdd (-(ρ (punctureLoop 0)).toAdd y₀) -
        -(ρ (punctureLoop 0)).toAdd y₀ = _
      have hz0 : generatorCocycle ρ ![x.val, 0] (punctureLoop 0) =
          -(ρ (punctureLoop 0)).toAdd x.val := eq_neg_of_add_eq_zero_left hprod.symm
      rw [hz0, ← hy₀]
      change _ = -(ρ (punctureLoop 0)).toAdd ((ρ (punctureLoop 0)).toAdd y₀ - y₀)
      rw [map_neg, map_sub]
      abel
    | 1 => exact ⟨y₁, by rw [hy₁]; exact h1.symm⟩
    | 2 => exact ⟨0, by rw [map_zero]; exact h2.symm⟩⟩

/-- The values of the inverse representative at `a₁` and `a₂`. -/
theorem inverseRepresentative_values
    (x : numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd)) :
    (inverseRepresentative ρ x).val (punctureLoop 1) = x.val ∧
      (inverseRepresentative ρ x).val (punctureLoop 2) = 0 :=
  ⟨generatorCocycle_of ρ _ 0, generatorCocycle_of ρ _ 1⟩

/-- A parabolic cocycle is determined by its values at `a₁` and `a₂`. -/
theorem parabolicCocycle_ext (z w : parabolicCocycles ρ)
    (h1 : z.val (punctureLoop 1) = w.val (punctureLoop 1))
    (h2 : z.val (punctureLoop 2) = w.val (punctureLoop 2)) : z = w :=
  Subtype.ext (cocycle_ext ρ z.val w.val z.property.1 w.property.1 h1 h2)

/-- The inverse representative as an additive map. -/
def inverseRepresentativeHom :
    numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd) →+ parabolicCocycles ρ where
  toFun := inverseRepresentative ρ
  map_zero' := parabolicCocycle_ext ρ _ _
    ((inverseRepresentative_values ρ 0).1.trans rfl) ((inverseRepresentative_values ρ 0).2.trans rfl)
  map_add' x y := parabolicCocycle_ext ρ _ _
    (by
      change _ = (inverseRepresentative ρ x).val (punctureLoop 1) + (inverseRepresentative ρ y).val (punctureLoop 1)
      rw [(inverseRepresentative_values ρ _).1, (inverseRepresentative_values ρ _).1,
        (inverseRepresentative_values ρ _).1]
      rfl)
    (by
      change _ = (inverseRepresentative ρ x).val (punctureLoop 2) + (inverseRepresentative ρ y).val (punctureLoop 2)
      rw [(inverseRepresentative_values ρ _).2, (inverseRepresentative_values ρ _).2,
        (inverseRepresentative_values ρ _).2, add_zero])

/-- The inverse representative of an element of the residual is principal. -/
theorem inverseRepresentative_residual
    (x : numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd))
    (hx : x ∈ (residual ((ρ (punctureLoop 1)).toAdd) ((ρ (punctureLoop 2)).toAdd)).addSubgroupOf
      (numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd))) :
    inverseRepresentative ρ x ∈ (principalCocycle ρ).range := by
  rw [AddSubgroup.mem_addSubgroupOf] at hx
  obtain ⟨m, hm, hmx⟩ := hx
  refine ⟨m, parabolicCocycle_ext ρ _ _ ?_ ?_⟩
  · rw [(inverseRepresentative_values ρ x).1, ← hmx]
    rfl
  · rw [(inverseRepresentative_values ρ x).2]
    exact hm

/-- **The normalization of the parabolic quotient** (textbook P019a): `[z] ↦ [z(a₁) - (S₁ - 1) m]`
with `z(a₂) = (S₂ - 1) m` is an isomorphism `Z¹_par / B¹ ≅ A / D`, with inverse represented by the
cocycle with `z(a₁) = x`, `z(a₂) = 0`. -/
def normalizationEquiv :
    parabolicQuotient ρ ≃+
      (numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd)) ⧸
        (residual ((ρ (punctureLoop 1)).toAdd) ((ρ (punctureLoop 2)).toAdd)).addSubgroupOf
          (numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd)) :=
  let Φ : parabolicQuotient ρ →+ NormalizedQuotient ρ :=
    QuotientAddGroup.lift _ (normalizationHom ρ) (by
      rintro _ ⟨a, rfl⟩
      exact normalizationHom_principal ρ a)
  let Ψ : NormalizedQuotient ρ →+ parabolicQuotient ρ :=
    QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (inverseRepresentativeHom ρ)) (by
      intro x hx
      exact (QuotientAddGroup.eq_zero_iff _).mpr (inverseRepresentative_residual ρ x hx))
  { toFun := Φ
    invFun := Ψ
    left_inv := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H z =>
        change Ψ (normalizationHom ρ z) = QuotientAddGroup.mk z
        rw [normalizationHom_apply ρ z (peripheralPrimitive ρ z) (peripheralPrimitive_spec ρ z)]
        change QuotientAddGroup.mk (inverseRepresentative ρ _) = QuotientAddGroup.mk z
        rw [QuotientAddGroup.eq]
        refine ⟨peripheralPrimitive ρ z, parabolicCocycle_ext ρ _ _ ?_ ?_⟩
        · change _ = -(inverseRepresentative ρ _).val (punctureLoop 1) + z.val (punctureLoop 1)
          rw [(inverseRepresentative_values ρ _).1]
          change difference _ (peripheralPrimitive ρ z) = _
          rw [neg_sub, sub_add_cancel]
        · change _ = -(inverseRepresentative ρ _).val (punctureLoop 2) + z.val (punctureLoop 2)
          rw [(inverseRepresentative_values ρ _).2, neg_zero, zero_add, peripheralPrimitive_spec ρ z]
          rfl
    right_inv := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        change normalizationHom ρ (inverseRepresentative ρ x) = QuotientAddGroup.mk x
        rw [normalizationHom_apply ρ _ 0 (by rw [(inverseRepresentative_values ρ x).2, map_zero])]
        congr 1
        apply Subtype.ext
        change (inverseRepresentative ρ x).val (punctureLoop 1) - difference _ 0 = x.val
        rw [(inverseRepresentative_values ρ x).1, map_zero, sub_zero]
    map_add' := Φ.map_add }

/-- The normalization of the class of a cocycle, through any primitive of its value at `a₂`. -/
theorem normalizationEquiv_mk (z : parabolicCocycles ρ) (m : M)
    (hm : z.val (punctureLoop 2) = difference ((ρ (punctureLoop 2)).toAdd) m) :
    normalizationEquiv ρ (QuotientAddGroup.mk z) = QuotientAddGroup.mk
      (⟨z.val (punctureLoop 1) - difference ((ρ (punctureLoop 1)).toAdd) m,
        normalized_mem ρ z m hm⟩ : numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd)) :=
  normalizationHom_apply ρ z m hm

/-- The inverse normalization is represented by the inverse representative. -/
theorem normalizationEquiv_symm_mk
    (x : numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd)) :
    (normalizationEquiv ρ).symm (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (inverseRepresentative ρ x) :=
  rfl

end Normalization

end AddEquiv.Parabolic
