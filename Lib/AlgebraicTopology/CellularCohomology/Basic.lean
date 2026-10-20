/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Lib.AlgebraicTopology.SingularHomology.Relative.Excision
import Lib.AlgebraicTopology.SingularCochains.Relative

/-!
# Relative singular chains as a cokernel

For a space `X` and a subset `A ⊆ X`, the relative singular chain complex `C(X, A)` is the
cokernel of the chain map `C(A) → C(X)` of the subspace inclusion, and `H_n(X, A)` its homology
(Hatcher, *Algebraic Topology*, §2.1).  A map of pairs `f : (X, A) → (Y, B)` induces
`C(X, A) → C(Y, B)` compatibly with the projections from the absolute chains
(`relativeMap`, `relativeMap_projection`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open SingularIntegralCohomology
open AlgebraicTopology
open Topology
open scoped ContinuousMap
open CategoryTheory.Limits

namespace IntegralCellularCohomology

/-- A subset of a space as a space. -/
abbrev subspace (X : TopCat.{0}) (A : Set X) : TopCat.{0} :=
  TopCat.of A

/-- The inclusion of a subspace. -/
def inclusion (X : TopCat.{0}) (A : Set X) : subspace X A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The relative singular chain complex `C(X, A)`, the cokernel of `C(A) → C(X)`. -/
abbrev relativeChains (X : TopCat.{0}) (A : Set X) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  cokernel (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map
    (inclusion X A))

/-- The relative singular homology `H_n(X, A)` with integer coefficients. -/
abbrev relativeHomology (X : TopCat.{0}) (A : Set X) (n : ℕ) : Type :=
  (relativeChains X A).homology n

/-- The restriction of a map of pairs to the subspaces. -/
def restrict {X Y : TopCat.{0}} (A : Set X) (B : Set Y) (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    subspace X A ⟶ subspace Y B :=
  TopCat.ofHom ⟨fun a => ⟨f a, hf a.property⟩, (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem restrict_inclusion {X Y : TopCat.{0}} (A : Set X) (B : Set Y) (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) : restrict A B f hf ≫ inclusion Y B = inclusion X A ≫ f := by
  ext a
  rfl

/-- The chain map `C(X, A) → C(Y, B)` of a map of pairs. -/
def relativeMap {X Y : TopCat.{0}} (A : Set X) (B : Set Y) (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) : relativeChains X A ⟶ relativeChains Y B :=
  cokernel.map _ _
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map
      (restrict A B f hf))
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f)
    (by rw [← Functor.map_comp, ← Functor.map_comp, restrict_inclusion])

/-- The chain map of a map of pairs is compatible with the projections from absolute chains. -/
theorem relativeMap_projection {X Y : TopCat.{0}} (A : Set X) (B : Set Y) (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) :
    cokernel.π (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map
        (inclusion X A)) ≫ relativeMap A B f hf =
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f) ≫
      cokernel.π (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map
        (inclusion Y B)) :=
  cokernel.π_desc _ _ _

/-- A space has finite CW type if it is homotopy equivalent to a Hausdorff space carrying the
structure of a finite CW complex. -/
def FiniteCWType (M : TopCat.{0}) : Prop :=
  ∃ (X : TopCat.{0}) (_ : T2Space X) (_ : Topology.CWComplex (Set.univ : Set X)),
    Topology.CWComplex.Finite (Set.univ : Set X) ∧ Nonempty (ContinuousMap.HomotopyEquiv X M)

/-- The cellular Euler characteristic `Σⱼ (-1)ʲ |Eⱼ|` of a finite CW complex, `Eⱼ` the set of
`j`-cells. -/
def cellularEuler (X : TopCat.{0}) [T2Space X] [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex.Finite (Set.univ : Set X)] : ℤ :=
  ∑ᶠ n : ℕ, (-1 : ℤ)^n * Nat.card (Topology.CWComplex.cell (Set.univ : Set X) n)

end IntegralCellularCohomology

end
