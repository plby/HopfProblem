/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.TwoOpenParabolicData

/-!
# The finite algebra of a two-open cover with three overlap components

Let `F(a₁, a₂)` act on an abelian group `M` with `S₁ = ρ(a₁)`, `S₂ = ρ(a₂)`, `a₀ = (a₁ a₂)⁻¹`,
and let the transitions on the three overlap components be `T₀ = 1`, `T₁ = A = S₁`,
`T₂ = B = S₁ S₂`.  A cochain `c = (c₀, c₁, c₂) ∈ M³` determines the crossed cocycle `z` with
`z(a₁) = c₁ - c₀` and `z(a₂) = A⁻¹(c₂ - c₁)`; its peripheral values are
`z(a₀) = -B⁻¹(c₂ - c₀)`, `z(a₁) = c₁ - c₀`, `z(a₂) = A⁻¹(c₂ - c₁)`.  Adding the two-open coboundary
`(x - T_k y)_k` adds the principal cocycle of `-y`; conversely, if `z` is principal, then `c` is a
two-open coboundary.  Hence a parabolic `z` makes `c` a coboundary as soon as the parabolic
quotient vanishes (Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*,
§8.1; Brown, *Cohomology of Groups*, IV.2).

## Main results

* `TopCat.Sheaf.Parabolic.twoOpenCocycle_peripheral`: the three peripheral values.
* `TopCat.Sheaf.Parabolic.twoOpenCocycle_add_coboundary`: coboundaries change `z` by a principal
  cocycle.
* `TopCat.Sheaf.Parabolic.twoOpenCoboundary_of_parabolicQuotient`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap
open TopCat.Sheaf.OpenRestriction
universe u

namespace TopCat.Sheaf.Parabolic

/-- The two-open coboundary `(x - T_k y)_k` of a pair of fibre values. -/
def twoOpenCoboundary {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) (x y : M) : Fin 3 → M :=
  fun k => x - transition ρ k y

/-- The crossed cocycle of a cochain `c`, with values `c₁ - c₀` at `a₁` and `A⁻¹(c₂ - c₁)` at
`a₂`. -/
def twoOpenCocycle {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) (c : Fin 3 → M) : FreeGroup (Fin 2) → M :=
  AddEquiv.Parabolic.generatorCocycle ρ
    ![c 1 - c 0, ((ρ (AddEquiv.Parabolic.punctureLoop 1)).toAdd).symm (c 2 - c 1)]

/-- The cocycle of a cochain is a crossed homomorphism. -/
theorem twoOpenCocycle_crossed {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) (c : Fin 3 → M) (g h : FreeGroup (Fin 2)) :
    twoOpenCocycle ρ c (g * h) = twoOpenCocycle ρ c g + (ρ g).toAdd (twoOpenCocycle ρ c h) :=
  AddEquiv.Parabolic.generatorCocycle_mul ρ _ g h

/-- A crossed cocycle at an inverse: `z(g⁻¹) = -g⁻¹ · z(g)`. -/
private theorem cocycle_inv {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) (z : FreeGroup (Fin 2) → M)
    (hz : ∀ g h, z (g * h) = z g + (ρ g).toAdd (z h)) (g : FreeGroup (Fin 2)) :
    z g⁻¹ = -((ρ g).toAdd).symm (z g) := by
  have h := hz g g⁻¹
  rw [mul_inv_cancel, AddEquiv.Parabolic.cocycle_one ρ z hz] at h
  have h' : (ρ g).toAdd (z g⁻¹) = -z g := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h.symm
  apply (ρ g).toAdd.injective
  rw [h', map_neg, AddEquiv.apply_symm_apply]

/-- The three peripheral values of the cocycle of a cochain. -/
theorem twoOpenCocycle_peripheral {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) (c : Fin 3 → M) :
    (fun i => twoOpenCocycle ρ c (AddEquiv.Parabolic.punctureLoop i)) =
      ![-(transition ρ 2).symm (c 2 - c 0), c 1 - c 0, (transition ρ 1).symm (c 2 - c 1)] := by
  have h0 : twoOpenCocycle ρ c (FreeGroup.of 0) = c 1 - c 0 :=
    AddEquiv.Parabolic.generatorCocycle_of ρ _ 0
  have h1 : twoOpenCocycle ρ c (FreeGroup.of 1) =
      ((ρ (AddEquiv.Parabolic.punctureLoop 1)).toAdd).symm (c 2 - c 1) :=
    AddEquiv.Parabolic.generatorCocycle_of ρ _ 1
  funext i
  fin_cases i
  · change twoOpenCocycle ρ c (FreeGroup.of 0 * FreeGroup.of 1)⁻¹ = -(transition ρ 2).symm (c 2 - c 0)
    rw [cocycle_inv ρ _ (twoOpenCocycle_crossed ρ c), twoOpenCocycle_crossed, h0, h1]
    change -((ρ (FreeGroup.of 0 * FreeGroup.of 1)).toAdd).symm
        (c 1 - c 0 + (ρ (FreeGroup.of 0)).toAdd (((ρ (FreeGroup.of 0)).toAdd).symm (c 2 - c 1))) = _
    rw [AddEquiv.apply_symm_apply]
    congr 2
    abel
  · exact h0
  · exact h1

/-- Adding a two-open coboundary adds the principal cocycle of `-y`. -/
theorem twoOpenCocycle_add_coboundary {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) (c : Fin 3 → M) (x y : M)
    (g : FreeGroup (Fin 2)) :
    twoOpenCocycle ρ (c + twoOpenCoboundary ρ x y) g =
      twoOpenCocycle ρ c g + (ρ g).toAdd (-y) - (-y) := by
  revert g
  rw [← funext_iff]
  apply AddEquiv.Parabolic.cocycle_ext ρ
  · exact twoOpenCocycle_crossed ρ _
  · intro g h
    rw [twoOpenCocycle_crossed, map_sub, map_add, AddEquiv.Parabolic.action_mul]
    abel
  · rw [twoOpenCocycle, AddEquiv.Parabolic.generatorCocycle_of, twoOpenCocycle,
      AddEquiv.Parabolic.generatorCocycle_of]
    change (c 1 + (x - (ρ (FreeGroup.of 0)).toAdd y)) - (c 0 + (x - (1 : Multiplicative (M ≃+ M)).toAdd y)) =
      (c 1 - c 0) + (ρ (FreeGroup.of 0)).toAdd (-y) - -y
    rw [map_neg]
    change _ - (c 0 + (x - y)) = _
    abel
  · rw [twoOpenCocycle, AddEquiv.Parabolic.generatorCocycle_of, twoOpenCocycle,
      AddEquiv.Parabolic.generatorCocycle_of]
    change ((ρ (FreeGroup.of 0)).toAdd).symm
        ((c 2 + (x - (ρ (FreeGroup.of 0 * FreeGroup.of 1)).toAdd y)) -
          (c 1 + (x - (ρ (FreeGroup.of 0)).toAdd y))) =
      ((ρ (FreeGroup.of 0)).toAdd).symm (c 2 - c 1) + (ρ (FreeGroup.of 1)).toAdd (-y) - -y
    rw [AddEquiv.Parabolic.action_mul, show c 2 + (x - (ρ (FreeGroup.of 0)).toAdd
        ((ρ (FreeGroup.of 1)).toAdd y)) - (c 1 + (x - (ρ (FreeGroup.of 0)).toAdd y)) =
        (c 2 - c 1) + (ρ (FreeGroup.of 0)).toAdd (y - (ρ (FreeGroup.of 1)).toAdd y) by
          rw [map_sub]; abel,
      map_add, AddEquiv.symm_apply_apply, map_neg]
    abel

/-- If the parabolic quotient vanishes, a cochain with parabolic cocycle is a two-open
coboundary. -/
theorem twoOpenCoboundary_of_parabolicQuotient {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) (c : Fin 3 → M)
    (hc : twoOpenCocycle ρ c ∈ AddEquiv.Parabolic.parabolicCocycles ρ)
    (hQ : Subsingleton (AddEquiv.Parabolic.parabolicQuotient ρ)) :
    ∃ x y : M, c = twoOpenCoboundary ρ x y := by
  have hzero : (QuotientAddGroup.mk ⟨twoOpenCocycle ρ c, hc⟩ :
      AddEquiv.Parabolic.parabolicQuotient ρ) = 0 := Subsingleton.elim _ _
  rw [QuotientAddGroup.eq_zero_iff] at hzero
  obtain ⟨m, hm⟩ := hzero
  have hz : ∀ g, twoOpenCocycle ρ c g = (ρ g).toAdd m - m := fun g =>
    (congrFun (congrArg Subtype.val hm) g).symm
  have h0 := hz (FreeGroup.of 0)
  have h1 := hz (FreeGroup.of 1)
  rw [twoOpenCocycle, AddEquiv.Parabolic.generatorCocycle_of] at h0 h1
  change c 1 - c 0 = (ρ (FreeGroup.of 0)).toAdd m - m at h0
  change ((ρ (FreeGroup.of 0)).toAdd).symm (c 2 - c 1) = (ρ (FreeGroup.of 1)).toAdd m - m at h1
  refine ⟨c 0 - m, -m, ?_⟩
  funext k
  fin_cases k
  · change c 0 = c 0 - m - (1 : Multiplicative (M ≃+ M)).toAdd (-m)
    change c 0 = c 0 - m - -m
    abel
  · change c 1 = c 0 - m - (ρ (FreeGroup.of 0)).toAdd (-m)
    rw [map_neg, sub_eq_iff_eq_add.mp h0]
    abel
  · change c 2 = c 0 - m - (ρ (FreeGroup.of 0 * FreeGroup.of 1)).toAdd (-m)
    rw [AddEquiv.Parabolic.action_mul, map_neg, map_neg]
    have h2 : c 2 - c 1 = (ρ (FreeGroup.of 0)).toAdd ((ρ (FreeGroup.of 1)).toAdd m) -
        (ρ (FreeGroup.of 0)).toAdd m := by
      rw [← map_sub, ← h1, AddEquiv.apply_symm_apply]
    rw [sub_eq_iff_eq_add.mp h2, sub_eq_iff_eq_add.mp h0]
    abel

end TopCat.Sheaf.Parabolic
