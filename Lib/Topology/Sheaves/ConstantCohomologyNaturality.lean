/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CofinalCriterion
public import Lib.Topology.Sheaves.CofinalNeighborhoodEvaluation
public import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
public import Lib.AlgebraicTopology.SingularCochains.Generators
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Naturality of constant-sheaf cohomology under arbitrary continuous maps

For a continuous map `f : X → Y` and an abelian group `A`, inverse image of sheaves of abelian
groups is exact and carries the constant sheaf `A_Y` to `A_X`.  Applying the exact functor `f⁻¹`
to Ext classes therefore gives the contravariant map `f^* : Hʳ(Y; A) → Hʳ(X; A)` on
constant-sheaf cohomology, with no closedness, finiteness or separation hypothesis on `f`
(Bredon, *Sheaf Theory*, II.8; Iversen, *Cohomology of Sheaves*, II.5).
-/

@[expose] public section

set_option warningAsError true
set_option autoImplicit false

noncomputable section

universe u v w

open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open TopologicalSpace Opposite
open CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicTopology
open CategoryTheory.Sheaf.Leray
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open TopCat.Presheaf
open scoped ContinuousMap

namespace ConstantCohomologyNaturality

/-- Sheaf cohomology `Hʳ(X; A)` of the constant sheaf `A_X`, as an abelian group. -/
abbrev constantCohomology (X : TopCat.{u}) (A : AddCommGrpCat.{u}) (r : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (CategoryTheory.Sheaf.H.{u} (TopCat.ConstantSheaf.sheaf X A) r)

section InverseImage

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Inverse image `f⁻¹` of sheaves of abelian groups along a continuous map. -/
abbrev inverseImage : TopCat.Sheaf AddCommGrpCat.{u} Y ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} f

/-- The adjunction `f⁻¹ ⊣ f_*`. -/
abbrev inverseImageAdjunction :
    inverseImage f ⊣ TopCat.Sheaf.pushforward AddCommGrpCat.{u} f :=
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f

attribute [local instance] reflectsLimits_of_reflectsIsomorphisms in
/-- Inverse image is left exact: it is the sheafification of a left Kan extension along the
representably flat functor `Opens.map f`. -/
instance inverseImage_preservesFiniteLimits : PreservesFiniteLimits (inverseImage f) := by
  dsimp only [inverseImage, TopCat.Sheaf.pullback]
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

/-- Inverse image is right exact, being a left adjoint. -/
instance inverseImage_preservesFiniteColimits : PreservesFiniteColimits (inverseImage f) :=
  have := (inverseImageAdjunction f).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits.{u, u} (inverseImage f)

/-- Inverse image is additive, being a left adjoint between preadditive categories. -/
instance inverseImage_additive : (inverseImage f).Additive :=
  (inverseImageAdjunction f).left_adjoint_additive

end InverseImage

section ConstantComparison

/-- Global sections over the whole space. -/
abbrev globalSections (X : TopCat.{u}) : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op ⊤)

/-- The constant-sheaf functor `B ↦ B_X`. -/
abbrev constantFunctor (X : TopCat.{u}) : AddCommGrpCat.{u} ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- The constant sheaf functor is left adjoint to global sections. -/
abbrev constantAdjunction (X : TopCat.{u}) : constantFunctor X ⊣ globalSections X :=
  constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u} isTerminalTop

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The composite `B ↦ f⁻¹(B_Y)` is left adjoint to global sections on `X`, since global
sections of `f_*G` are the global sections of `G`. -/
def constantInverseImageAdjunction : constantFunctor Y ⋙ inverseImage f ⊣ globalSections X :=
  (constantAdjunction Y).comp (inverseImageAdjunction f)

/-- The canonical identification `B_X ≅ f⁻¹(B_Y)`, natural in the coefficient group: both
functors are left adjoint to global sections on `X`. -/
def constantInverseImageIso : constantFunctor X ≅ constantFunctor Y ⋙ inverseImage f :=
  (constantAdjunction X).leftAdjointUniq (constantInverseImageAdjunction f)

end ConstantComparison

/-- The contravariant map `f^* : Hʳ(Y; A) → Hʳ(X; A)` of constant-sheaf cohomology along an
arbitrary continuous map: apply the exact inverse-image functor to an Ext class and identify
`f⁻¹ℤ_Y ≅ ℤ_X` and `f⁻¹A_Y ≅ A_X`. -/
def pullback {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u}) (r : ℕ) :
    constantCohomology Y A r ⟶ constantCohomology X A r :=
  AddCommGrpCat.ofHom
    (((Ext.mk₀ ((constantInverseImageIso f).inv.app A)).postcomp
        ((constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ))) (add_zero r)).comp
      (Ext.ExactFunctorComparison.map (inverseImage f)
        ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ)))
        (TopCat.ConstantSheaf.sheaf Y A) r))

/-- The defining formula of `f^*` on an Ext class. -/
theorem pullback_apply {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u}) (r : ℕ)
    (e : constantCohomology Y A r) :
    pullback f A r e =
      (Ext.ExactFunctorComparison.map (inverseImage f)
        ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ)))
        (TopCat.ConstantSheaf.sheaf Y A) r e).comp
        (Ext.mk₀ ((constantInverseImageIso f).inv.app A)) (add_zero r) := rfl

end ConstantCohomologyNaturality

end
