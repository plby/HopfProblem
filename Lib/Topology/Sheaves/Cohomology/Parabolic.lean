/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.RepresentationTheory.ParabolicCocycles
public import Lib.Topology.Sheaves.Cohomology.TwoOpenParabolicData
public import Lib.Topology.Sheaves.Cohomology.IntegerExtensions
public import Lib.Topology.Sheaves.Cohomology.TwoOpenIntegerExtensions
public import Lib.Topology.Sheaves.Cohomology.ParabolicLocalSplitting
public import Lib.Topology.Sheaves.Cohomology.ParabolicFiniteAlgebra
public import Lib.Topology.Sheaves.Cohomology.ParabolicGluing
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic.Ext

/-!
# Parabolic cohomology of a three-punctured sphere: coefficient naturality

For a local system on a three-punctured sphere with stalk `M` and peripheral monodromies
`S₀ S₁ S₂ = 1`, the first cohomology of its direct image on the sphere is the parabolic quotient
`Z¹_par(Π, M) / B¹(Π, M)` of the free group `Π = F(a₁, a₂)`, and the normalization
`[z] ↦ [z(a₁) - (S₁ - 1) m]` identifies it with `A / D`,
`A = (S₁ - 1) M ∩ (S₀ - 1) M`, `D = (S₁ - 1) M^{S₂}` (Shimura, *Introduction to the Arithmetic
Theory of Automorphic Functions*, §8.1).

This file records the naturality of the parabolic quotient and of its normalization in
equivariant coefficient maps `f : M → N`, and the vanishing criterion: for a sheaf `L` on `U`
with two-open parabolic data, `H¹(X, j_*L) = 0` as soon as the parabolic quotient vanishes.
Represent a class by an extension `0 → j_*L → A → ℤ_X → 0`, restrict it to `U`, choose lifts of
`1` on the two contractible pieces, read the difference cochain on the three overlap components;
local lifts near the punctures make its cocycle parabolic, the vanishing quotient makes the
cochain a two-open coboundary, the corrected lifts glue, and the adjoint retraction splits the
original extension.

## Main results

* `AddEquiv.Parabolic.mapParabolicQuotient`, `AddEquiv.Parabolic.mapResidualQuotient`: the maps
  induced by an equivariant `f`.
* `AddEquiv.Parabolic.normalizationEquiv_natural`: the normalization commutes with them.
* `TopCat.Sheaf.Parabolic.cohomologyOne_subsingleton_of_parabolicQuotient`: the vanishing
  criterion.
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

universe u v w

namespace AddEquiv.Parabolic

section Naturality

variable {M N : Type u} [AddCommGroup M] [AddCommGroup N]

/-- An equivariant map carries differences to differences. -/
theorem map_difference (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (σ : FreeGroup (Fin 2) →* Multiplicative (N ≃+ N))
    (f : M →+ N) (hf : ∀ (g : FreeGroup (Fin 2)) (m : M), f ((ρ g).toAdd m) = (σ g).toAdd (f m))
    (g : FreeGroup (Fin 2)) (m : M) :
    f (difference ((ρ g).toAdd) m) = difference ((σ g).toAdd) (f m) := by
  change f ((ρ g).toAdd m - m) = (σ g).toAdd (f m) - f m
  rw [map_sub, hf]

/-- An equivariant coefficient map carries parabolic cocycles to parabolic cocycles. -/
def mapParabolicCocycles
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (σ : FreeGroup (Fin 2) →* Multiplicative (N ≃+ N))
    (f : M →+ N) (hf : ∀ (g : FreeGroup (Fin 2)) (m : M), f ((ρ g).toAdd m) = (σ g).toAdd (f m)) :
    parabolicCocycles ρ →+ parabolicCocycles σ :=
  { toFun := fun z => ⟨fun g => f (z.val g), by
      obtain ⟨hz, hpar⟩ := z.property
      refine ⟨fun g h => ?_, fun i => ?_⟩
      · change f (z.val (g * h)) = f (z.val g) + (σ g).toAdd (f (z.val h))
        rw [hz g h, map_add, hf]
      · obtain ⟨y, hy⟩ := hpar i
        exact ⟨f y, by rw [← map_difference ρ σ f hf, hy]⟩⟩
    map_zero' := by apply Subtype.ext; funext g; exact map_zero f
    map_add' := by intros; apply Subtype.ext; funext g; exact map_add f _ _ }

/-- The map of parabolic quotients induced by an equivariant coefficient map. -/
def mapParabolicQuotient
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (σ : FreeGroup (Fin 2) →* Multiplicative (N ≃+ N))
    (f : M →+ N) (hf : ∀ (g : FreeGroup (Fin 2)) (m : M), f ((ρ g).toAdd m) = (σ g).toAdd (f m)) :
    parabolicQuotient ρ →+ parabolicQuotient σ :=
  QuotientAddGroup.map (principalCocycle ρ).range (principalCocycle σ).range
    (mapParabolicCocycles ρ σ f hf) (by
      rintro _ ⟨m, rfl⟩
      refine ⟨f m, Subtype.ext ?_⟩
      funext g
      exact (map_difference ρ σ f hf g m).symm)

/-- The map of numerators induced by an equivariant coefficient map. -/
def mapResidualNumerator
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (σ : FreeGroup (Fin 2) →* Multiplicative (N ≃+ N))
    (f : M →+ N) (hf : ∀ (g : FreeGroup (Fin 2)) (m : M), f ((ρ g).toAdd m) = (σ g).toAdd (f m)) :
    numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd) →+
      numerator ((σ (punctureLoop 0)).toAdd) ((σ (punctureLoop 1)).toAdd) :=
  { toFun := fun x => ⟨f x.val, by
      obtain ⟨⟨y₁, hy₁⟩, ⟨y₀, hy₀⟩⟩ := x.property
      exact ⟨⟨f y₁, by rw [← map_difference ρ σ f hf, hy₁]⟩,
        ⟨f y₀, by rw [← map_difference ρ σ f hf, hy₀]⟩⟩⟩
    map_zero' := by apply Subtype.ext; exact map_zero f
    map_add' := by intros; apply Subtype.ext; exact map_add f _ _ }

/-- The map of normalized quotients `A / D` induced by an equivariant coefficient map. -/
def mapResidualQuotient
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (σ : FreeGroup (Fin 2) →* Multiplicative (N ≃+ N))
    (f : M →+ N) (hf : ∀ (g : FreeGroup (Fin 2)) (m : M), f ((ρ g).toAdd m) = (σ g).toAdd (f m)) :
    (numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd)) ⧸
        ((residual ((ρ (punctureLoop 1)).toAdd) ((ρ (punctureLoop 2)).toAdd)).addSubgroupOf
          (numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd))) →+
      (numerator ((σ (punctureLoop 0)).toAdd) ((σ (punctureLoop 1)).toAdd)) ⧸
        ((residual ((σ (punctureLoop 1)).toAdd) ((σ (punctureLoop 2)).toAdd)).addSubgroupOf
          (numerator ((σ (punctureLoop 0)).toAdd) ((σ (punctureLoop 1)).toAdd))) :=
  QuotientAddGroup.map
    ((residual ((ρ (punctureLoop 1)).toAdd) ((ρ (punctureLoop 2)).toAdd)).addSubgroupOf
      (numerator ((ρ (punctureLoop 0)).toAdd) ((ρ (punctureLoop 1)).toAdd)))
    ((residual ((σ (punctureLoop 1)).toAdd) ((σ (punctureLoop 2)).toAdd)).addSubgroupOf
      (numerator ((σ (punctureLoop 0)).toAdd) ((σ (punctureLoop 1)).toAdd)))
    (mapResidualNumerator ρ σ f hf) (by
      intro x hx
      rw [AddSubgroup.mem_addSubgroupOf] at hx
      obtain ⟨m, hm, hmx⟩ := hx
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
      refine ⟨f m, ?_, ?_⟩
      · change difference _ (f m) = 0
        rw [← map_difference ρ σ f hf]
        rw [show difference ((ρ (punctureLoop 2)).toAdd) m = 0 from hm, map_zero]
      · change difference _ (f m) = f x.val
        rw [← map_difference ρ σ f hf, hmx])

/-- **Coefficient naturality of the normalization** (textbook P019a). -/
theorem normalizationEquiv_natural
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (σ : FreeGroup (Fin 2) →* Multiplicative (N ≃+ N))
    (f : M →+ N) (hf : ∀ (g : FreeGroup (Fin 2)) (m : M), f ((ρ g).toAdd m) = (σ g).toAdd (f m))
    (z : parabolicQuotient ρ) :
    normalizationEquiv σ (mapParabolicQuotient ρ σ f hf z) =
    mapResidualQuotient ρ σ f hf (normalizationEquiv ρ z) := by
  induction z using QuotientAddGroup.induction_on with
  | H z =>
    have hm := peripheralPrimitive_spec ρ z
    have hm' : (mapParabolicCocycles ρ σ f hf z).val (punctureLoop 2) =
        difference ((σ (punctureLoop 2)).toAdd) (f (peripheralPrimitive ρ z)) := by
      change f (z.val (punctureLoop 2)) = _
      rw [hm, map_difference ρ σ f hf]
    change normalizationEquiv σ (QuotientAddGroup.mk (mapParabolicCocycles ρ σ f hf z)) =
      mapResidualQuotient ρ σ f hf (normalizationEquiv ρ (QuotientAddGroup.mk z))
    rw [normalizationEquiv_mk σ _ _ hm', normalizationEquiv_mk ρ z _ hm]
    change _ = QuotientAddGroup.mk (mapResidualNumerator ρ σ f hf _)
    congr 1
    apply Subtype.ext
    change f (z.val (punctureLoop 1)) - difference _ (f (peripheralPrimitive ρ z)) =
      f (z.val (punctureLoop 1) - difference _ (peripheralPrimitive ρ z))
    rw [map_sub, map_difference ρ σ f hf]

end Naturality

end AddEquiv.Parabolic

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap
open TopCat.Sheaf.OpenRestriction

namespace TopCat.Sheaf.Parabolic

/-- **The parabolic vanishing criterion** (textbook P019, P019a): for a sheaf `L` on the
three-punctured sphere `U ⊆ X` with two-open parabolic data, the vanishing of the parabolic
quotient forces `H¹(X, j_*L) = 0`. -/
theorem cohomologyOne_subsingleton_of_parabolicQuotient
    {X : TopCat.{0}} (U : Opens X)
    {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (D : TwoOpenParabolicData U L ρ)
    (hQ : Subsingleton (AddEquiv.Parabolic.parabolicQuotient ρ)) :
    Subsingleton (CategoryTheory.Sheaf.H.{0}
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (TopCat.Sheaf.OpenRestriction.inclusion U)).obj L) 1) := by
  suffices h : ∀ ξ : CategoryTheory.Sheaf.H.{0} (directImage U L) 1, ξ = 0 from
    ⟨fun a b => (h a).trans (h b).symm⟩
  intro ξ
  obtain ⟨E, rfl⟩ := IntegerExtension.exists_class _ ξ
  obtain ⟨R⟩ := integerExtension_restrict U L E
  obtain ⟨t⟩ := twoOpenLifts U ρ L D R.extension
  obtain ⟨d, -⟩ := integerExtensionTwoOpenDifference U ρ L D R.extension t
  obtain ⟨x, y, hxy⟩ := twoOpenCoboundary_of_parabolicQuotient ρ d.cochain
    (integerExtensionTwoOpenDifference_parabolic U ρ L D E R d) hQ
  exact integerExtension_class_eq_zero_of_twoOpenCoboundary U ρ L D E R d x y hxy

end TopCat.Sheaf.Parabolic
