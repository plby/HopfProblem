/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.RepresentationTheory.ParabolicCocycles
public import Lib.Topology.Sheaves.OpenRestriction
public import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.DeckTranslate
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Marked three-punctured spheres

A sphere `X` with three distinct points removed, `U = X \ {p₀, p₁, p₂}`, carries peripheral data:
pairwise disjoint chart discs `Dᵢ ∋ pᵢ`, the punctured discs `Dᵢ ∩ U`, paths from a base point of
`U` into them and a marking `π₁(U) ≅ F(a₁, a₂)` sending the peripheral loop of `Dᵢ ∩ U` to
`aᵢ`, where `a₀ = (a₁ a₂)⁻¹` (Hatcher, *Algebraic Topology*, §1.2; Shimura, *Introduction to
the Arithmetic Theory of Automorphic Functions*, §8.1).  For a principal cover with group
`F(a₁, a₂)` the deck monodromy of a loop moves the chosen fibre point by the inverse of its
monodromy (Hatcher, Prop. 1.39).

## Main definitions

* `TopCat.Sheaf.Parabolic.puncturedDiscOpen U D`: the open `D ∩ U` of `U`.
* `TopCat.Sheaf.Parabolic.ThreePunctureMarking`: the marked peripheral geometry.
* `TopCat.Sheaf.Parabolic.coverLoopMonodromy`: the deck monodromy at a chosen point of a cover.

## Main results

* `TopCat.Sheaf.Parabolic.coverLoopMonodromy_lift`: the endpoint of a lifted loop.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap
open TopCat.Sheaf.OpenRestriction
universe u

namespace TopCat.Sheaf.Parabolic

/-- The punctured disc `D ∩ U`, as an open of `U`. -/
def puncturedDiscOpen {X : TopCat.{0}} (U D : Opens X) : Opens U := preimageOpen U D

/-- The inclusion of the punctured disc `D ∩ U` into `U`. -/
def puncturedDiscInclusion {X : TopCat.{0}} (U D : Opens X) : C(puncturedDiscOpen U D, U) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A marking of the three-punctured sphere `U = X \ {p₀, p₁, p₂}` based at `x`: a homeomorphism
of `X` with the round sphere, the three punctures, pairwise disjoint chart discs around them,
paths from `x` into the punctured discs, generators of their fundamental groups, and an
isomorphism `π₁(U, x) ≅ F(a₁, a₂)` carrying the `i`-th peripheral loop to `aᵢ`. -/
structure ThreePunctureMarking {X : TopCat.{0}} (U : Opens X) (x : U) where
  sphere : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  points : Fin 3 → X
  points_injective : Function.Injective points
  complement : ∀ y : X, y ∉ U ↔ ∃ i : Fin 3, y = points i
  disc : Fin 3 → Opens X
  point_mem : ∀ i, points i ∈ disc i
  disjoint : Pairwise (fun i j : Fin 3 => Disjoint (disc i) (disc j))
  chart : ∀ i, disc i ≃ₜ (Fin 2 → ℝ)
  chart_point : ∀ i, chart i ⟨points i, point_mem i⟩ = 0
  annulusPoint : ∀ i, puncturedDiscOpen U (disc i)
  paths : ∀ i, Path x (annulusPoint i).val
  peripheralCoordinate : ∀ i,
    FundamentalGroup (puncturedDiscOpen U (disc i)) (annulusPoint i) ≃* Multiplicative ℤ
  fundamentalMarking : FundamentalGroup U x ≃* FreeGroup (Fin 2)
  peripheral_marking : ∀ i,
    fundamentalMarking ((FundamentalGroup.fundamentalGroupMulEquivOfPath (paths i)).symm
      (FundamentalGroup.map (puncturedDiscInclusion U (disc i)) (annulusPoint i)
        ((peripheralCoordinate i).symm (Multiplicative.ofAdd 1)))) =
      AddEquiv.Parabolic.punctureLoop i

/-- The deck monodromy `π₁(U, p e₀) → F(a₁, a₂)` of a principal `F(a₁, a₂)`-cover at the
chosen point `e₀`. -/
def coverLoopMonodromy {X : TopCat.{0}} (U : Opens X) {E : Type} [TopologicalSpace E]
    [MulAction (FreeGroup (Fin 2)) E] (p : E → U)
    (hp : IsQuotientCoveringMap p (FreeGroup (Fin 2))) (e₀ : E) :
    FundamentalGroup U (p e₀) →* FreeGroup (Fin 2) :=
  PrincipalCoverLocalSystem.deckMonodromyHom hp ⟨e₀, rfl⟩

/-- The lift of a loop at `p e₀` starting at `e₀` ends at the inverse of its deck monodromy
applied to `e₀` (Hatcher, Prop. 1.39). -/
theorem coverLoopMonodromy_lift {X : TopCat.{0}} (U : Opens X) {E : Type} [TopologicalSpace E]
    [MulAction (FreeGroup (Fin 2)) E] (p : E → U)
    (hp : IsQuotientCoveringMap p (FreeGroup (Fin 2))) (e₀ : E) (γ : Path (p e₀) (p e₀)) :
    hp.isCoveringMap.liftPath γ e₀ (by simp) 1 =
      (coverLoopMonodromy U p hp e₀ ⟦γ⟧)⁻¹ • e₀ := by
  have h := hp.unop_fundamentalGroupToMulOpposite_smul
    (e := (⟨e₀, rfl⟩ : p ⁻¹' {p e₀})) (γ := (⟦γ⟧ : FundamentalGroup U (p e₀)))
  have hinv : (coverLoopMonodromy U p hp e₀ ⟦γ⟧)⁻¹ =
      (hp.fundamentalGroupToMulOpposite (⟨e₀, rfl⟩ : p ⁻¹' {p e₀}) ⟦γ⟧).unop := by
    simp [coverLoopMonodromy, PrincipalCoverLocalSystem.deckMonodromyHom]
  rw [hinv, h]
  rfl

end TopCat.Sheaf.Parabolic
