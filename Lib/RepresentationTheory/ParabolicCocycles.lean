/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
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

end AddEquiv.Parabolic
