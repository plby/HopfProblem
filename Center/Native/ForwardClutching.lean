/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricClosed
import Center.Native.ForwardPageGeometry
import Lib.AlgebraicTopology.SingularCochains.CapProduct.Cup
import Lib.AlgebraicTopology.SingularCochains.H1Character

/-!
# The two local lifts of `12γ` and their overlap equation

Over an open set `A` of the base whose piece is the open center, with fundamental group
identified with the deck group, and an open set `D` whose piece is the cusp neighbourhood, with
fundamental group identified with the cap lattice `Λ / ⟨e_w, e_δ⟩`, the characters
`χ : DeckGroup → ℤ` and `12γ̄ : Λ / ⟨e_w, e_δ⟩ → ℤ`, `l ↦ 12 l₀`, give degree-one classes
`α ∈ H¹(f⁻¹A; ℤ)` and `β ∈ H¹(f⁻¹D; ℤ)` (textbook P035, P035a), by the character-to-class map
`H¹(X; ℤ) ≅ Hom(π₁ X, ℤ)` of a path-connected space.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Center.Native
open scoped ContinuousMap
universe u v w

namespace Center.Native.ForwardPage

/-! ## The two local lifts -/

/-- The classes `(α, β) = (cl(χ φ_O), cl(χ_N)) ∈ H¹(f⁻¹A; ℤ) × H¹(f⁻¹D; ℤ)` of the deck character
read through `φ_O` and of a character `χ_N` of the fundamental group of `f⁻¹D`. -/
def markedCharacterClasses (ℓ : ℤ) (A D : Opens CompactBase)
    (xO : piece ℓ A) (xN : piece ℓ D)
    [PathConnectedSpace (piece ℓ A)] [PathConnectedSpace (piece ℓ D)]
    (φO : FundamentalGroup (piece ℓ A) xO ≃* DeckGroup)
    (χN : FundamentalGroup (piece ℓ D) xN →* Multiplicative ℤ) :
    AlgebraicTopology.SingularCochains.integralCohomology (piece ℓ A) 1 ×
    AlgebraicTopology.SingularCochains.integralCohomology (piece ℓ D) 1 :=
  (AlgebraicTopology.SingularCochains.h1ClassOfPi1 xO
      (deckCharacter.comp φO.toMonoidHom),
    AlgebraicTopology.SingularCochains.h1ClassOfPi1 xN χN)

/-- The character `12γ̄ : Λ / ⟨e_w, e_δ⟩ → ℤ`, `l ↦ 12 l₀`; it is well defined since `e_w` and
`e_δ` have vanishing first coordinate. -/
def capCharacterAdd : capLattice →+ ℤ :=
  QuotientAddGroup.lift capLatticeRelations
    { toFun := fun l : Λ => 12 * l 0
      map_zero' := by simp
      map_add' := by intros; simp only [Pi.add_apply]; ring }
    (by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ (rfl | rfl) <;> simp [ew, eδ])

/-- The character `12γ̄` of the cap lattice, written multiplicatively. -/
def capCharacter : Multiplicative capLattice →* Multiplicative ℤ :=
  capCharacterAdd.toMultiplicative

/-- On the image of `l ∈ Λ` the cap character is `12 l₀`. -/
theorem capCharacter_quotient (l : Λ) :
    capCharacter (capLatticeQuotient (Multiplicative.ofAdd l)) =
      Multiplicative.ofAdd (12 * l 0) :=
  rfl

/-- The cap character read on the fundamental group of `f⁻¹D` through `φ_N`. -/
def markedCapCharacter (ℓ : ℤ) (D : Opens CompactBase) (x : piece ℓ D)
    (φN : FundamentalGroup (piece ℓ D) x ≃* Multiplicative capLattice) :
    FundamentalGroup (piece ℓ D) x →* Multiplicative ℤ :=
  capCharacter.comp φN.toMonoidHom

/-- The two local lifts `(α, β) = (cl(χ φ_O), cl(12γ̄ φ_N))` of `12γ`. -/
def markedCharacterClassesFromCap (ℓ : ℤ) (A D : Opens CompactBase)
    (xO : piece ℓ A) (xN : piece ℓ D)
    [PathConnectedSpace (piece ℓ A)] [PathConnectedSpace (piece ℓ D)]
    (φO : FundamentalGroup (piece ℓ A) xO ≃* DeckGroup)
    (φN : FundamentalGroup (piece ℓ D) xN ≃* Multiplicative capLattice) :
    AlgebraicTopology.SingularCochains.integralCohomology (piece ℓ A) 1 ×
    AlgebraicTopology.SingularCochains.integralCohomology (piece ℓ D) 1 :=
  markedCharacterClasses ℓ A D xO xN φO (markedCapCharacter ℓ D xN φN)

end Center.Native.ForwardPage
