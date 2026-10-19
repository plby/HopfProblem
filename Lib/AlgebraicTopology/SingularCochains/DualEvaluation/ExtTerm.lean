/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.Free

/-!
# The `Ext` half of the universal coefficient theorem, at the chain level

For an integral chain complex `J` and an abelian coefficient group `A`, the Kronecker evaluation
`H^{n+1}(J; A) → Hom(H_{n+1}(J), A)` of
`Lib/AlgebraicTopology/SingularCochains/DualEvaluation.lean` has a kernel.  Hatcher computes it
from the free resolution `0 → B_n → Z_n → H_n(J) → 0` of the homology by the cycles `Z_n` and
boundaries `B_n` of `J`: it is the cokernel of the restriction `Hom(Z_n, A) → Hom(B_n, A)`, the
group `Ext¹(H_n(J), A)` computed by that resolution.  This file defines that cokernel as
`ExtTerm A J n`, maps it to cohomology by `ψ₀ ↦ [ψ₀ ∘ ∂]`, and proves the exactness of

  `0 → ExtTerm A J n → H^{n+1}(J; A) → Hom(H_{n+1}(J), A) → 0`

for a chain complex of free integral modules (the splitting is not needed and not stated).  The
`Ext` term is the one of the resolution; its identification with Mathlib's derived-functor `Ext`
is not asserted.

The consequence used downstream is the torsion criterion: if `H_n(J)` has an element of finite
order `m ≥ 2`, then `ExtTerm ℤ J n ≠ 0`, so `H^{n+1}(J; ℤ) ≠ 0`.  The functional on boundaries
that does not extend to cycles is a coordinate functional of a basis of `B_n` at which `m z`
(`z` a cycle of order `m`) has a coefficient not divisible by `m`; such a coordinate exists
because `m z ∉ m B_n` (else `z` would be a boundary, `J` being torsion free).

## Main results

* `AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.ExtTerm` : the cokernel of
  `Hom(Z_n, A) → Hom(B_n, A)`.
* `…LocalUCT.extToCohomology` : the map `ExtTerm A J n → H^{n+1}(J; A)`, defined when the
  outgoing image in degree `n` is projective.
* `…LocalUCT.extToCohomology_injective`, `…LocalUCT.range_extToCohomology` : injectivity and
  image equal to the kernel of evaluation; with
  `cohomologyEvaluation_surjective_of_outgoing_projective` this is the exact sequence.
* `…LocalUCT.extTermClass_ne_zero_of_torsion`, `…LocalUCT.nontrivial_cohomology_of_torsion` :
  the torsion criterion for integral coefficients.
* `…LocalUCT.singular_nontrivial_cohomology_of_torsion` : the singular form, for the
  coefficient group `ULift ℤ` of `Lib/AlgebraicTopology/SingularCochains/Vanishing.lean`.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02], §3.1, Theorem 3.2 and the preceding
  discussion (the resolution `0 → B_n → Z_n → H_n → 0`, the kernel of the evaluation map, and
  `Ext(H, ℤ) ≠ 0` for `H` with torsion).
-/

@[expose] public section

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

universe v w

open HomologicalComplex.ChainCycleLift

variable (A : AddCommGrpCat.{w}) (J : ChainComplex (ModuleCat.{v} ℤ) ℕ) (n : ℕ)

attribute [local instance] incomingImageModule outgoingImageModule

/-! ## The resolution `0 → B_n → Z_n → H_n → 0` and its `Ext` term -/

/-- Boundaries are cycles. -/
theorem incomingImage_le_cycle : IncomingImage J n ≤ Cycle J n := by
  rintro _ ⟨b, rfl⟩
  exact (boundaryCycle J n b).2

/-- The inclusion of the boundaries into the cycles. -/
def boundaryInclusion : IncomingImage J n →ₗ[ℤ] Cycle J n :=
  Submodule.inclusion (incomingImage_le_cycle J n)

@[simp]
theorem boundaryInclusion_val (b : IncomingImage J n) : (boundaryInclusion J n b).1 = b.1 := rfl

/-- Restriction of functionals on cycles to boundaries, the map whose cokernel is
`Ext¹(H_n(J), A)` of the resolution `0 → B_n → Z_n → H_n(J) → 0`. -/
def boundaryRestriction : (Cycle J n →ₗ[ℤ] A) →+ (IncomingImage J n →ₗ[ℤ] A) where
  toFun ψ := ψ.comp (boundaryInclusion J n)
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

@[simp]
theorem boundaryRestriction_apply (ψ : Cycle J n →ₗ[ℤ] A) (b : IncomingImage J n) :
    boundaryRestriction A J n ψ b = ψ (boundaryInclusion J n b) := rfl

/-- **The `Ext` term**: `Ext¹(H_n(J), A)` computed by the resolution `0 → B_n → Z_n → H_n → 0`,
the cokernel of the restriction `Hom(Z_n, A) → Hom(B_n, A)`. -/
abbrev ExtTerm := (IncomingImage J n →ₗ[ℤ] A) ⧸ (boundaryRestriction A J n).range

/-- The class of a functional on boundaries in the `Ext` term. -/
def extTermClass : (IncomingImage J n →ₗ[ℤ] A) →+ ExtTerm A J n :=
  QuotientAddGroup.mk' (boundaryRestriction A J n).range

theorem extTermClass_surjective : Function.Surjective (extTermClass A J n) :=
  QuotientAddGroup.mk'_surjective _

/-- A functional on boundaries is zero in the `Ext` term exactly when it extends to cycles. -/
theorem extTermClass_eq_zero_iff (ψ₀ : IncomingImage J n →ₗ[ℤ] A) :
    extTermClass A J n ψ₀ = 0 ↔
      ∃ ψ : Cycle J n →ₗ[ℤ] A, ∀ b : IncomingImage J n, ψ (boundaryInclusion J n b) = ψ₀ b := by
  rw [extTermClass, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ, fun b => rfl⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ, LinearMap.ext hψ⟩

/-! ## From the `Ext` term to cohomology -/

/-- The functional `ψ₀ ∘ ∂` on `(n+1)`-chains attached to a functional `ψ₀` on `n`-boundaries. -/
def boundaryFunctional (ψ₀ : IncomingImage J n →ₗ[ℤ] A) : J.X (n + 1) →ₗ[ℤ] A :=
  ψ₀.comp (J.d (n + 1) n).hom.rangeRestrict

@[simp]
theorem boundaryFunctional_apply (ψ₀ : IncomingImage J n →ₗ[ℤ] A) (x : J.X (n + 1)) :
    boundaryFunctional A J n ψ₀ x = ψ₀ ⟨(J.d (n + 1) n).hom x, ⟨x, rfl⟩⟩ := rfl

/-- `ψ₀ ∘ ∂` is a cocycle. -/
theorem boundaryFunctional_isClosed (ψ₀ : IncomingImage J n →ₗ[ℤ] A) :
    IsClosedFunctional A J (n + 1) (boundaryFunctional A J n ψ₀) := by
  intro b
  rw [boundaryFunctional_apply]
  have hdd : (J.d (n + 1) n).hom ((J.d (n + 1 + 1) (n + 1)).hom b) = 0 :=
    ConcreteCategory.congr_hom (J.d_comp_d (n + 1 + 1) (n + 1) n) b
  have : (⟨(J.d (n + 1) n).hom ((J.d (n + 1 + 1) (n + 1)).hom b), ⟨_, rfl⟩⟩ :
      IncomingImage J n) = 0 := Subtype.ext hdd
  rw [this, map_zero]

/-- `ψ₀ ∘ ∂` vanishes on cycles. -/
theorem boundaryFunctional_cycle (ψ₀ : IncomingImage J n →ₗ[ℤ] A) (z : Cycle J (n + 1)) :
    boundaryFunctional A J n ψ₀ z.1 = 0 := by
  rw [boundaryFunctional_apply]
  have hz : (J.d (n + 1) n).hom z.1 = 0 := by
    have hz' := z.2
    change (J.d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom z.1 = 0 at hz'
    rw [ChainComplex.next_nat_succ] at hz'
    exact hz'
  have : (⟨(J.d (n + 1) n).hom z.1, ⟨_, rfl⟩⟩ : IncomingImage J n) = 0 := Subtype.ext hz
  rw [this, map_zero]

/-- The concrete cocycle `ψ₀ ∘ ∂`. -/
def extCocycle (ψ₀ : IncomingImage J n →ₗ[ℤ] A) : PositiveCocycle (dualComplex A J) n :=
  mkPositiveCocycleOfClosed A J n (boundaryFunctional A J n ψ₀) (boundaryFunctional_isClosed A J n ψ₀)

@[simp]
theorem cochainAddHom_positiveCocycleValue_extCocycle (ψ₀ : IncomingImage J n →ₗ[ℤ] A)
    (x : J.X (n + 1)) :
    cochainAddHom A J (n + 1) (positiveCocycleValue (C := dualComplex A J) n (extCocycle A J n ψ₀)) x =
      ψ₀ ⟨(J.d (n + 1) n).hom x, ⟨x, rfl⟩⟩ := by
  rw [extCocycle, positiveCocycleValue_mkPositiveCocycleOfClosed, normalizedLinearCochain_apply,
    boundaryFunctional_apply]

/-- Two concrete positive-degree cocycles with the same values are equal. -/
theorem positiveCocycle_ext {c d : PositiveCocycle (dualComplex A J) n}
    (h : ∀ x : J.X (n + 1),
      cochainAddHom A J (n + 1) (positiveCocycleValue (C := dualComplex A J) n c) x =
        cochainAddHom A J (n + 1) (positiveCocycleValue (C := dualComplex A J) n d) x) : c = d := by
  apply Subtype.ext
  rw [← positiveCocycleValue_eq_literal_val (C := dualComplex A J) n c,
    ← positiveCocycleValue_eq_literal_val (C := dualComplex A J) n d]
  apply AddMonoidHom.ext
  intro x
  exact h x

/-- A concrete positive-degree cocycle of the dual complex has class zero exactly when it is a
literal coboundary. -/
theorem positiveCocycleClass_eq_zero_iff (c : PositiveCocycle (dualComplex A J) n) :
    positiveCocycleClass (dualComplex A J) n c = 0 ↔
      c ∈ AddMonoidHom.range ((dualComplex A J).sc (n + 1)).abToCycles := by
  constructor
  · intro h0
    have hcat :
        ((dualComplex A J).sc (n + 1)).abCyclesIso.inv ≫
            ((dualComplex A J).sc (n + 1)).homologyπ ≫
            ((dualComplex A J).sc (n + 1)).abHomologyIso.hom =
          AddCommGrpCat.ofHom (QuotientAddGroup.mk'
            (AddMonoidHom.range ((dualComplex A J).sc (n + 1)).abToCycles)) := by
      change
        ((dualComplex A J).sc (n + 1)).abLeftHomologyData.cyclesIso.inv ≫
            ((dualComplex A J).sc (n + 1)).homologyπ ≫
            ((dualComplex A J).sc (n + 1)).abLeftHomologyData.homologyIso.hom =
          ((dualComplex A J).sc (n + 1)).abLeftHomologyData.π
      rw [((dualComplex A J).sc (n + 1)).abLeftHomologyData.homologyπ_comp_homologyIso_hom,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hc := ConcreteCategory.congr_hom hcat c
    simp only [ConcreteCategory.comp_apply] at hc
    change ((dualComplex A J).sc (n + 1)).abHomologyIso.hom
      (positiveCocycleClass (dualComplex A J) n c) = QuotientAddGroup.mk' _ c at hc
    have hc0 : QuotientAddGroup.mk'
        (AddMonoidHom.range ((dualComplex A J).sc (n + 1)).abToCycles) c = 0 := by
      rw [← hc, h0]
      exact map_zero _
    exact (QuotientAddGroup.eq_zero_iff c).mp hc0
  · rintro ⟨b, rfl⟩
    exact positiveCocycleClass_abToCycles A J n b

/-- Every element of the preceding term of the normalized short complex of the dual complex is
a literal linear functional on `n`-chains. -/
theorem exists_previousLinearCochain (b : ((dualComplex A J).sc (n + 1)).X₁) :
    ∃ ψ : J.X n →ₗ[ℤ] A, previousLinearCochain J n A ψ = b := by
  let E := normalizedPositiveScIso (dualComplex A J) n
  refine ⟨cochainLinear A J n (E.hom.τ₁ b), ?_⟩
  have hτ := congrArg ShortComplex.Hom.τ₁ E.hom_inv_id
  have h := ConcreteCategory.congr_hom hτ b
  simp only [ShortComplex.comp_τ₁, ShortComplex.id_τ₁, AddCommGrpCat.comp_apply,
    AddCommGrpCat.id_apply] at h
  change E.inv.τ₁ (normalizedPreviousLinearCochain J n A (cochainLinear A J n (E.hom.τ₁ b))) = b
  have hlin : normalizedPreviousLinearCochain J n A (cochainLinear A J n (E.hom.τ₁ b)) =
      E.hom.τ₁ b := by
    change linearCochain A J n (cochainLinear A J n (E.hom.τ₁ b)) = E.hom.τ₁ b
    apply AddMonoidHom.ext
    intro x
    rfl
  rw [hlin]
  exact h

/-- The cohomology class of `ψ₀ ∘ ∂`, additive in `ψ₀`. -/
def extClassHom : (IncomingImage J n →ₗ[ℤ] A) →+ (dualComplex A J).homology (n + 1) where
  toFun ψ₀ := positiveCocycleClass (dualComplex A J) n (extCocycle A J n ψ₀)
  map_zero' := by
    have : extCocycle A J n 0 = 0 := by
      apply positiveCocycle_ext
      intro x
      rw [cochainAddHom_positiveCocycleValue_extCocycle, positiveCocycleValue_zero]
      rfl
    rw [this, map_zero]
  map_add' ψ₁ ψ₂ := by
    have : extCocycle A J n (ψ₁ + ψ₂) = extCocycle A J n ψ₁ + extCocycle A J n ψ₂ := by
      apply positiveCocycle_ext
      intro x
      rw [cochainAddHom_positiveCocycleValue_extCocycle, positiveCocycleValue_add]
      change _ = cochainAddHom A J (n + 1) (positiveCocycleValue (C := dualComplex A J) n
        (extCocycle A J n ψ₁)) x + cochainAddHom A J (n + 1)
        (positiveCocycleValue (C := dualComplex A J) n (extCocycle A J n ψ₂)) x
      rw [cochainAddHom_positiveCocycleValue_extCocycle,
        cochainAddHom_positiveCocycleValue_extCocycle]
      rfl
    rw [this, map_add]

theorem extClassHom_apply (ψ₀ : IncomingImage J n →ₗ[ℤ] A) :
    extClassHom A J n ψ₀ = positiveCocycleClass (dualComplex A J) n (extCocycle A J n ψ₀) := rfl

/-- The class of `ψ₀ ∘ ∂` evaluates to zero on homology: `ψ₀ ∘ ∂` kills cycles. -/
theorem cohomologyEvaluation_extClassHom (ψ₀ : IncomingImage J n →ₗ[ℤ] A) :
    cohomologyEvaluation A J n (extClassHom A J n ψ₀) = 0 := by
  rw [extClassHom_apply, cohomologyEvaluation_positiveCocycleClass]
  apply AddMonoidHom.ext
  intro a
  obtain ⟨z, rfl⟩ := cycleClass_surjective J (n + 1) a
  rw [positiveCocycleEvaluation_cycleClass, cochainAddHom_positiveCocycleValue_extCocycle]
  have := boundaryFunctional_cycle A J n ψ₀ z
  rw [boundaryFunctional_apply] at this
  exact this

/-- The class of `ψ₀ ∘ ∂` vanishes exactly when `ψ₀` extends to a functional on all
`n`-chains. -/
theorem extClassHom_eq_zero_iff (ψ₀ : IncomingImage J n →ₗ[ℤ] A) :
    extClassHom A J n ψ₀ = 0 ↔
      ∃ ψ : J.X n →ₗ[ℤ] A, ∀ b : IncomingImage J n, ψ b.1 = ψ₀ b := by
  rw [extClassHom_apply, positiveCocycleClass_eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨ψ, rfl⟩ := exists_previousLinearCochain A J n b
    refine ⟨ψ, ?_⟩
    rintro ⟨_, ⟨x, rfl⟩⟩
    have h : cochainAddHom A J (n + 1) (positiveCocycleValue (C := dualComplex A J) n
        (((dualComplex A J).sc (n + 1)).abToCycles (previousLinearCochain J n A ψ))) x =
        cochainAddHom A J (n + 1) (positiveCocycleValue (C := dualComplex A J) n
          (extCocycle A J n ψ₀)) x :=
      congrArg (fun c : PositiveCocycle (dualComplex A J) n =>
        cochainAddHom A J (n + 1) (positiveCocycleValue (C := dualComplex A J) n c) x) hb
    rw [positiveCocycleValue_abToCycles_previousLinearCochain_apply,
      cochainAddHom_positiveCocycleValue_extCocycle] at h
    exact h
  · rintro ⟨ψ, hψ⟩
    refine ⟨previousLinearCochain J n A ψ, ?_⟩
    apply positiveCocycle_ext
    intro x
    rw [positiveCocycleValue_abToCycles_previousLinearCochain_apply,
      cochainAddHom_positiveCocycleValue_extCocycle]
    exact hψ ⟨_, ⟨x, rfl⟩⟩

section OutgoingProjective

variable [Module.Projective ℤ (OutgoingImage J n)]

/-- When the outgoing image in degree `n` is projective (so that functionals on cycles extend
to chains), a functional on boundaries that extends to cycles has vanishing class. -/
theorem range_boundaryRestriction_le_ker_extClassHom :
    (boundaryRestriction A J n).range ≤ (extClassHom A J n).ker := by
  rintro _ ⟨ψ, rfl⟩
  rw [AddMonoidHom.mem_ker, extClassHom_eq_zero_iff]
  obtain ⟨ψ', hψ'⟩ := exists_extension_from_cycles J n A ψ
  refine ⟨ψ', fun b => ?_⟩
  rw [boundaryRestriction_apply, ← hψ' (boundaryInclusion J n b)]
  rfl

/-- **The map from the `Ext` term to cohomology**, `[ψ₀] ↦ [ψ₀ ∘ ∂]`. -/
def extToCohomology : ExtTerm A J n →+ (dualComplex A J).homology (n + 1) :=
  QuotientAddGroup.lift (boundaryRestriction A J n).range (extClassHom A J n)
    (range_boundaryRestriction_le_ker_extClassHom A J n)

@[simp]
theorem extToCohomology_extTermClass (ψ₀ : IncomingImage J n →ₗ[ℤ] A) :
    extToCohomology A J n (extTermClass A J n ψ₀) = extClassHom A J n ψ₀ :=
  QuotientAddGroup.lift_mk' _ _ ψ₀

/-- **Injectivity of `Ext → H^{n+1}`**: a functional on boundaries whose cocycle `ψ₀ ∘ ∂` is a
coboundary `ψ ∘ ∂` is the restriction of `ψ`, hence of `ψ` restricted to cycles. -/
theorem extToCohomology_injective : Function.Injective (extToCohomology A J n) := by
  rw [injective_iff_map_eq_zero]
  intro e he
  obtain ⟨ψ₀, rfl⟩ := extTermClass_surjective A J n e
  rw [extToCohomology_extTermClass, extClassHom_eq_zero_iff] at he
  obtain ⟨ψ, hψ⟩ := he
  rw [extTermClass_eq_zero_iff]
  exact ⟨ψ.comp (Cycle J n).subtype, fun b => hψ b⟩

/-- **Exactness in the middle**: the image of the `Ext` term is the kernel of Kronecker
evaluation. -/
theorem range_extToCohomology :
    (extToCohomology A J n).range = (cohomologyEvaluation A J n).hom.ker := by
  apply le_antisymm
  · rintro _ ⟨e, rfl⟩
    obtain ⟨ψ₀, rfl⟩ := extTermClass_surjective A J n e
    rw [AddMonoidHom.mem_ker, extToCohomology_extTermClass]
    exact cohomologyEvaluation_extClassHom A J n ψ₀
  · intro a ha
    rw [AddMonoidHom.mem_ker] at ha
    obtain ⟨c, rfl⟩ := positiveCocycleClass_surjective (dualComplex A J) n a
    -- the cocycle vanishes on cycles
    have hvanish (z : Cycle J (n + 1)) :
        cochainAddHom A J (n + 1) (positiveCocycleValue (C := dualComplex A J) n c) z.1 = 0 := by
      have h := congrArg (fun q : J.homology (n + 1) →+ A ↦ q (cycleClass J (n + 1) z)) ha
      rw [cohomologyEvaluation_cocycle_cycle] at h
      exact h
    -- hence factors through the boundaries
    have hker : LinearMap.ker (J.d (n + 1) n).hom ≤
        LinearMap.ker (cochainLinear A J (n + 1)
          (positiveCocycleValue (C := dualComplex A J) n c)) := by
      intro x hx
      exact hvanish ⟨x, by
        change (J.d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom x = 0
        rw [ChainComplex.next_nat_succ]
        exact hx⟩
    obtain ⟨ψ₀, hψ₀⟩ := exists_factor_through_range (J.d (n + 1) n).hom _ hker
    refine ⟨extTermClass A J n ψ₀, ?_⟩
    rw [extToCohomology_extTermClass, extClassHom_apply]
    congr 1
    apply positiveCocycle_ext
    intro x
    rw [cochainAddHom_positiveCocycleValue_extCocycle]
    exact LinearMap.congr_fun hψ₀ x

end OutgoingProjective

/-- **The `Ext` half of the universal coefficient theorem** for a chain complex of free
integral modules: `0 → Ext¹(H_n(J), A) → H^{n+1}(J; A) → Hom(H_{n+1}(J), A) → 0` is exact (the
`Ext` term being the one of the resolution `0 → B_n → Z_n → H_n(J) → 0`). -/
theorem uct_ext_exact [∀ k, Module.Free ℤ (J.X k)] :
    Function.Injective (@extToCohomology A J n (outgoingImage_projective J n)) ∧
      (@extToCohomology A J n (outgoingImage_projective J n)).range =
        (cohomologyEvaluation A J n).hom.ker ∧
      Function.Surjective (cohomologyEvaluation A J n).hom :=
  ⟨@extToCohomology_injective A J n (outgoingImage_projective J n),
    @range_extToCohomology A J n (outgoingImage_projective J n),
    @cohomologyEvaluation_surjective_of_outgoing_projective J n A
      (outgoingImage_projective J (n + 1))⟩


/-! ## The torsion criterion -/

/-- Freeness over `ℤ` transported along the (unique) integral module structure. -/
theorem free_int_of_module_eq {M : Type*} [AddCommGroup M] (inst₁ inst₂ : Module ℤ M)
    (h : @Module.Free ℤ M _ _ inst₁) : @Module.Free ℤ M _ _ inst₂ := by
  cases Subsingleton.elim inst₁ inst₂
  exact h

/-- In a free abelian group `M` with a free abelian group `B` mapping to it by `ι : B → M`, if `x ∉ B` but `m • x = ι y₀` for some `y₀ ∈ B` and `m ≠ 0`, then some integral
functional on `B` takes at `y₀` a value not divisible by `m`: otherwise all coordinates of `y₀`
in a basis of `B` are divisible by `m`, so `y₀ = m • y` with `y ∈ B`, and `x = ι y ∈ B` since
`M` is torsion free. -/
theorem exists_addHom_not_dvd {M B : Type*} [AddCommGroup M] [AddCommGroup B]
    [Module.Free ℤ M] [Module.Free ℤ B] (ι : B →+ M)
    (x : M) (m : ℤ) (hm : m ≠ 0) (hx : x ∉ ι.range) (y₀ : B) (hy₀ : ι y₀ = m • x) :
    ∃ ψ₀ : B →+ ℤ, ¬ m ∣ ψ₀ y₀ := by
  by_contra hcontra
  push Not at hcontra
  let b := Module.Free.chooseBasis ℤ B
  let c := b.repr y₀
  have hdvd (i : Module.Free.ChooseBasisIndex ℤ B) : m ∣ c i := by
    have := hcontra (b.coord i).toAddMonoidHom
    rwa [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply] at this
  let c' : Module.Free.ChooseBasisIndex ℤ B →₀ ℤ :=
    Finsupp.mapRange (fun t => t / m) (Int.zero_ediv m) c
  have hc' : m • c' = c := by
    ext i
    change m • c' i = c i
    rw [Finsupp.mapRange_apply, Int.zsmul_eq_mul]
    exact Int.mul_ediv_cancel' (hdvd i)
  let y : B := b.repr.symm c'
  have hy : m • y = y₀ := by
    apply b.repr.injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply, hc']
  have hM : NoZeroSMulDivisors ℤ M :=
    Function.Injective.noZeroSMulDivisors (Module.Free.chooseBasis ℤ M).repr
      (Module.Free.chooseBasis ℤ M).repr.injective (map_zero _) (map_zsmul _)
  have hxy : m • ι y = m • x := by rw [← map_zsmul, hy, hy₀]
  have hyx : ι y = x := smul_right_injective M hm hxy
  exact hx ⟨y, hyx⟩

/-- **The torsion criterion for the `Ext` term**: if `H_n(J)` has a nonzero element killed by
`m ≠ 0`, and `A` has an element `a₀` with `k • a₀ ∈ m • A` only for `m ∣ k`, then
`Ext¹(H_n(J), A) ≠ 0`: a coordinate functional of a basis of `B_n` at which `m z` (`z` a cycle
representing the element) has a coefficient not divisible by `m`, scaled by `a₀`, does not
extend to the cycles. -/
theorem exists_extTermClass_ne_zero_of_torsion [Module.Free ℤ (J.X n)]
    (a₀ : A) (m : ℤ) (hm : m ≠ 0) (hA : ∀ k : ℤ, (∃ a : A, k • a₀ = m • a) → m ∣ k)
    (a : J.homology n) (ha : a ≠ 0) (hma : m • a = 0) :
    ∃ ψ₀ : IncomingImage J n →ₗ[ℤ] A, extTermClass A J n ψ₀ ≠ 0 := by
  obtain ⟨z, rfl⟩ := cycleClass_surjective J n a
  have hmz : m • z.1 ∈ IncomingImage J n := by
    rw [← map_zsmul, cycleClass_eq_zero_iff] at hma
    obtain ⟨b, hb⟩ := hma
    exact ⟨b, hb⟩
  let hM : @Module.Free ℤ (J.X n) _ _ (AddCommGroup.toIntModule _) :=
    free_int_of_module_eq _ _ ‹Module.Free ℤ (J.X n)›
  let hB : @Module.Free ℤ (IncomingImage J n) _ _ (AddCommGroup.toIntModule _) :=
    free_int_of_module_eq _ _ (Module.FreeIntSubmodule.submodule_free_int (IncomingImage J n))
  have hx : z.1 ∉ (IncomingImage J n).subtype.toAddMonoidHom.range := by
    rintro ⟨y, hy⟩
    apply ha
    rw [cycleClass_eq_zero_iff]
    obtain ⟨b, hb⟩ := y.2
    exact ⟨b, hb.trans hy⟩
  obtain ⟨ψ, hψ⟩ := exists_addHom_not_dvd (IncomingImage J n).subtype.toAddMonoidHom
    z.1 m hm hx ⟨m • z.1, hmz⟩ rfl
  let ψ₀' : IncomingImage J n →+ A :=
    { toFun := fun b => ψ b • a₀
      map_zero' := by simp
      map_add' := fun b₁ b₂ => by rw [map_add, add_zsmul] }
  refine ⟨addHomToIntLinear ψ₀', ?_⟩
  intro h0
  rw [extTermClass_eq_zero_iff] at h0
  obtain ⟨ψ', hψ'⟩ := h0
  apply hψ
  apply hA
  refine ⟨ψ' z, ?_⟩
  have h1 := hψ' ⟨m • z.1, hmz⟩
  change ψ' (boundaryInclusion J n ⟨m • z.1, hmz⟩) = ψ ⟨m • z.1, hmz⟩ • a₀ at h1
  rw [← h1]
  have hincl : boundaryInclusion J n ⟨m • z.1, hmz⟩ = m • z := Subtype.ext rfl
  rw [hincl, map_zsmul]

/-- **Torsion in `H_n` forces `H^{n+1} ≠ 0`** for a chain complex of free integral modules:
the `Ext` term is nonzero and injects into cohomology. -/
theorem nontrivial_cohomology_of_torsion [∀ k, Module.Free ℤ (J.X k)]
    (a₀ : A) (m : ℤ) (hm : m ≠ 0) (hA : ∀ k : ℤ, (∃ a : A, k • a₀ = m • a) → m ∣ k)
    (a : J.homology n) (ha : a ≠ 0) (hma : m • a = 0) :
    Nontrivial ((dualComplex A J).homology (n + 1)) := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_extTermClass_ne_zero_of_torsion A J n a₀ m hm hA a ha hma
  let _ := outgoingImage_projective J n
  refine ⟨⟨extToCohomology A J n (extTermClass A J n ψ₀), 0, fun h => hψ₀ ?_⟩⟩
  exact (injective_iff_map_eq_zero _).mp (extToCohomology_injective A J n) _ h

/-- The integers satisfy the divisibility hypothesis of the torsion criterion at `a₀ = 1`. -/
theorem int_dvd_of_zsmul_one_eq_zsmul (m k : ℤ) (h : ∃ a : ℤ, k • (1 : ℤ) = m • a) : m ∣ k := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by simpa using ha⟩

/-- The small coefficient group `ULift ℤ` satisfies the divisibility hypothesis of the torsion
criterion at `a₀ = ⟨1⟩`. -/
theorem ulift_int_dvd_of_zsmul_one_eq_zsmul (m k : ℤ)
    (h : ∃ a : (AddCommGrpCat.of (ULift.{0} ℤ) : Type), k • (⟨1⟩ : ULift.{0} ℤ) = m • a) :
    m ∣ k := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a.down, ?_⟩
  have := congrArg ULift.down ha
  simpa using this

/-- **Torsion in singular homology forces nonzero singular cohomology one degree up**, with
the integral coefficient group `ULift ℤ` of
`Lib/AlgebraicTopology/SingularCochains/Vanishing.lean`: if `H_n(X; ℤ)` has a nonzero element
killed by `m ≠ 0`, then `H^{n+1}(X; ULift ℤ) ≠ 0`. -/
theorem singular_nontrivial_cohomology_of_torsion (X : Type) [TopologicalSpace X] (n : ℕ)
    (m : ℤ) (hm : m ≠ 0) (a : (chains X).homology n) (ha : a ≠ 0) (hma : m • a = 0) :
    Nontrivial ((complex X (AddCommGrpCat.of (ULift.{0} ℤ))).homology (n + 1)) := by
  let _ : ∀ k, Module.Free ℤ ((chains X).X k) := fun k => singularChains_free X k
  exact nontrivial_cohomology_of_torsion (AddCommGrpCat.of (ULift.{0} ℤ)) (chains X) n ⟨1⟩ m hm
    (ulift_int_dvd_of_zsmul_one_eq_zsmul m) a ha hma

end AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT
