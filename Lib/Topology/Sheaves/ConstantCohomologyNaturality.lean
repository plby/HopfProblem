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

section ExtComparison

variable {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
  {D : Type*} [Category D] [Abelian D] [HasExt.{w} D]
  {E : Type*} [Category E] [Abelian E] [HasExt.{w} E]

/-- Two successive endpoint comparisons along exact functors, each followed by a coefficient
morphism, form the endpoint comparison along an isomorphic composite functor. -/
theorem comparison_comp_comparison
    (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (S : D ⥤ E) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (Q : C ⥤ E) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (ρ : R ⋙ S ≅ Q) [EnoughInjectives C] {V F : C} {A G : D} {B H : E}
    (η : A ⟶ R.obj V) (ν : B ⟶ S.obj A) (μ : B ⟶ Q.obj V)
    (hμ : ν ≫ S.map η ≫ ρ.hom.app V = μ)
    (a : R.obj F ⟶ G) (b : S.obj G ⟶ H) (c : Q.obj F ⟶ H)
    (hc : ρ.hom.app F ≫ c = S.map a ≫ b) {n : ℕ} (α : Ext.{w} V F n) :
    (Ext.ExactFunctorComparison.map S ν G n
        ((Ext.ExactFunctorComparison.map R η F n α).comp (Ext.mk₀ a) (add_zero n))).comp
      (Ext.mk₀ b) (add_zero n) =
    (Ext.ExactFunctorComparison.map Q μ F n α).comp (Ext.mk₀ c) (add_zero n) := by
  rw [Ext.ExactFunctorComparison.map_naturality, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, ← hc, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    Ext.ExactFunctorComparison.comp_natTrans R S Q ρ.hom η ν μ hμ]

/-- An endpoint comparison along an exact functor isomorphic to the identity, with endpoint and
coefficient morphisms matching the isomorphism, is the identity. -/
theorem comparison_id (R : C ⥤ C) [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] (ρ : R ≅ 𝟭 C) [EnoughInjectives C] {V F : C}
    (η : V ⟶ R.obj V) (hη : η ≫ ρ.hom.app V = 𝟙 V) {n : ℕ} (α : Ext.{w} V F n) :
    (Ext.ExactFunctorComparison.map R η F n α).comp (Ext.mk₀ (ρ.hom.app F)) (add_zero n) = α :=
  Ext.ExactFunctorComparison.natTrans_id R ρ.hom η hη α

end ExtComparison

/-- Postcomposing an equation of two-fold composites. -/
theorem comp_comp_eq {C : Type*} [Category C] {P Q Q' R S : C} {a : P ⟶ Q} {b : Q ⟶ R}
    {a' : P ⟶ Q'} {b' : Q' ⟶ R} (h : a ≫ b = a' ≫ b') (k : R ⟶ S) :
    a ≫ b ≫ k = a' ≫ b' ≫ k := by
  rw [← Category.assoc, h, Category.assoc]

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

/-- Morphisms out of a constant sheaf are determined by their value on global sections. -/
theorem constant_hom_ext {X : TopCat.{u}} {B : AddCommGrpCat.{u}} {G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (φ ψ : (constantFunctor X).obj B ⟶ G)
    (h : (constantAdjunction X).unit.app B ≫ (globalSections X).map φ =
      (constantAdjunction X).unit.app B ≫ (globalSections X).map ψ) : φ = ψ := by
  apply ((constantAdjunction X).homEquiv B G).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h

/-- The defining property of `B_X ≅ f⁻¹(B_Y)` on global sections: it is the unit of `f⁻¹ ⊣ f_*`
on the constant sheaf `B_Y`. -/
theorem unit_constantInverseImageIso_hom (B : AddCommGrpCat.{u}) :
    (constantAdjunction X).unit.app B ≫
        (globalSections X).map ((constantInverseImageIso f).hom.app B) =
      (constantAdjunction Y).unit.app B ≫
        (globalSections Y).map ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj B)) := by
  rw [constantInverseImageIso, Adjunction.unit_leftAdjointUniq_hom_app]
  exact Adjunction.comp_unit_app _ _ B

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

section Composition

variable {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Inverse image along a composite is the composite of inverse images: both are left adjoint
to `(f ≫ g)_* = g_* ∘ f_*`. -/
def inverseImageCompIso : inverseImage g ⋙ inverseImage f ≅ inverseImage (f ≫ g) :=
  ((inverseImageAdjunction g).comp (inverseImageAdjunction f)).leftAdjointUniq
    (inverseImageAdjunction (f ≫ g) :
      inverseImage (f ≫ g) ⊣
        TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙ TopCat.Sheaf.pushforward AddCommGrpCat.{u} g)

/-- The composite identification of inverse images is compatible with the units. -/
theorem unit_inverseImageCompIso_hom (K : TopCat.Sheaf AddCommGrpCat.{u} Z) :
    (inverseImageAdjunction g).unit.app K ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).map
          ((inverseImageAdjunction f).unit.app ((inverseImage g).obj K)) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (f ≫ g)).map
          ((inverseImageCompIso f g).hom.app K) =
      (inverseImageAdjunction (f ≫ g)).unit.app K := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((inverseImageAdjunction g).comp (inverseImageAdjunction f))
    (inverseImageAdjunction (f ≫ g) :
      inverseImage (f ≫ g) ⊣
        TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙ TopCat.Sheaf.pushforward AddCommGrpCat.{u} g) K
  rw [Adjunction.comp_unit_app] at h
  refine Eq.trans ?_ h
  simp only [Category.assoc]
  rfl

/-- The constant-sheaf identifications are compatible with composition of maps. -/
@[reassoc]
theorem constantInverseImageIso_comp (B : AddCommGrpCat.{u}) :
    (constantInverseImageIso (f ≫ g)).hom.app B =
      (constantInverseImageIso f).hom.app B ≫
        (inverseImage f).map ((constantInverseImageIso g).hom.app B) ≫
          (inverseImageCompIso f g).hom.app ((constantFunctor Z).obj B) := by
  apply constant_hom_ext
  have h1 : (globalSections Y).map ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj B)) ≫
      (globalSections X).map ((inverseImage f).map ((constantInverseImageIso g).hom.app B)) =
      (globalSections Y).map ((constantInverseImageIso g).hom.app B) ≫
        (globalSections Y).map
          ((inverseImageAdjunction f).unit.app ((inverseImage g).obj ((constantFunctor Z).obj B))) := by
    change (globalSections Y).map _ ≫ (globalSections Y).map
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
          ((inverseImage f).map ((constantInverseImageIso g).hom.app B))) = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact ((inverseImageAdjunction f).unit.naturality _).symm
  calc ((constantAdjunction X).unit.app B ≫
        (globalSections X).map ((constantInverseImageIso (f ≫ g)).hom.app B) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B))))
      = ((constantAdjunction Z).unit.app B ≫ (globalSections Z).map
          ((inverseImageAdjunction (f ≫ g)).unit.app ((constantFunctor Z).obj B)) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B)))) :=
        unit_constantInverseImageIso_hom (f ≫ g) B
    _ = ((constantAdjunction Z).unit.app B ≫
          (globalSections Z).map ((inverseImageAdjunction g).unit.app ((constantFunctor Z).obj B)) ≫
          (globalSections Y).map ((inverseImageAdjunction f).unit.app
            ((inverseImage g).obj ((constantFunctor Z).obj B))) ≫
          (globalSections X).map ((inverseImageCompIso f g).hom.app ((constantFunctor Z).obj B)) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B)))) := by
        rw [← unit_inverseImageCompIso_hom f g]
        simp only [Functor.map_comp]
        rfl
    _ = ((constantAdjunction Y).unit.app B ≫
          (globalSections Y).map ((constantInverseImageIso g).hom.app B) ≫
          (globalSections Y).map ((inverseImageAdjunction f).unit.app
            ((inverseImage g).obj ((constantFunctor Z).obj B))) ≫
          (globalSections X).map ((inverseImageCompIso f g).hom.app ((constantFunctor Z).obj B)) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B)))) := by
        exact (comp_comp_eq (unit_constantInverseImageIso_hom g B) _).symm
    _ = ((constantAdjunction Y).unit.app B ≫
          (globalSections Y).map ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj B)) ≫
          (globalSections X).map ((inverseImage f).map ((constantInverseImageIso g).hom.app B)) ≫
          (globalSections X).map ((inverseImageCompIso f g).hom.app ((constantFunctor Z).obj B)) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B)))) := by
        exact congrArg (fun k => (constantAdjunction Y).unit.app B ≫ k) (comp_comp_eq h1 _).symm
    _ = ((constantAdjunction X).unit.app B ≫
          (globalSections X).map ((constantInverseImageIso f).hom.app B) ≫
          (globalSections X).map ((inverseImage f).map ((constantInverseImageIso g).hom.app B)) ≫
          (globalSections X).map ((inverseImageCompIso f g).hom.app ((constantFunctor Z).obj B)) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B)))) := by
        exact (comp_comp_eq (unit_constantInverseImageIso_hom f B) _).symm
    _ = _ := by simp only [Functor.map_comp]

end Composition

section Identity

variable (X : TopCat.{u})

/-- Inverse image along the identity is the identity functor. -/
def inverseImageIdIso : inverseImage (𝟙 X) ≅ 𝟭 _ :=
  (inverseImageAdjunction (𝟙 X)).leftAdjointUniq
    (Adjunction.id : 𝟭 (TopCat.Sheaf AddCommGrpCat.{u} X) ⊣
      TopCat.Sheaf.pushforward AddCommGrpCat.{u} (𝟙 X))

/-- The constant-sheaf identification along the identity is inverse to `inverseImageIdIso`. -/
theorem constantInverseImageIso_id (B : AddCommGrpCat.{u}) :
    (constantInverseImageIso (𝟙 X)).hom.app B ≫
        (inverseImageIdIso X).hom.app ((constantFunctor X).obj B) = 𝟙 _ := by
  apply constant_hom_ext
  have h := Adjunction.unit_leftAdjointUniq_hom_app (inverseImageAdjunction (𝟙 X))
    (Adjunction.id : 𝟭 (TopCat.Sheaf AddCommGrpCat.{u} X) ⊣
      TopCat.Sheaf.pushforward AddCommGrpCat.{u} (𝟙 X)) ((constantFunctor X).obj B)
  rw [Functor.map_comp, ← Category.assoc, unit_constantInverseImageIso_hom]
  refine (Category.assoc _ _ _).trans
    (congrArg (fun k => (constantAdjunction X).unit.app B ≫ k) ?_)
  refine (Functor.map_comp (globalSections X) _ _).symm.trans ?_
  exact congrArg (globalSections X).map h

end Identity

/-- Contravariant functoriality: `(f ≫ g)^* = g^* ≫ f^*`. -/
theorem pullback_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : AddCommGrpCat.{u}) (r : ℕ) : pullback (f ≫ g) A r = pullback g A r ≫ pullback f A r := by
  ext e
  change pullback (f ≫ g) A r e = pullback f A r (pullback g A r e)
  have hμ := (constantInverseImageIso_comp f g (AddCommGrpCat.of (ULift ℤ))).symm
  have hc : (inverseImageCompIso f g).hom.app ((constantFunctor Z).obj A) ≫
      (constantInverseImageIso (f ≫ g)).inv.app A =
      (inverseImage f).map ((constantInverseImageIso g).inv.app A) ≫
        (constantInverseImageIso f).inv.app A := by
    rw [← Iso.app_inv, Iso.comp_inv_eq, Iso.app_hom, constantInverseImageIso_comp]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  exact (comparison_comp_comparison (inverseImage g) (inverseImage f) (inverseImage (f ≫ g))
    (inverseImageCompIso f g) _ _ _ hμ _ _ _ hc e).symm

/-- The identity map induces the identity on cohomology. -/
theorem pullback_id (X : TopCat.{u}) (A : AddCommGrpCat.{u}) (r : ℕ) : pullback (𝟙 X) A r = 𝟙 _ := by
  ext e
  change pullback (𝟙 X) A r e = e
  have hinv : (constantInverseImageIso (𝟙 X)).inv.app A =
      (inverseImageIdIso X).hom.app ((constantFunctor X).obj A) := by
    rw [← Iso.app_inv]
    exact Iso.inv_ext (constantInverseImageIso_id X A)
  rw [pullback_apply, hinv]
  exact comparison_id (inverseImage (𝟙 X)) (inverseImageIdIso X) _
    (constantInverseImageIso_id X _) e

section Unit

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The unit of the constant-sheaf adjunction is the constant global section. -/
theorem constantAdjunction_unit_app (X : TopCat.{u}) (A : AddCommGrpCat.{u}) :
    (constantAdjunction X).unit.app A = (TopCat.ConstantSheaf.unit X A).app (op ⊤) := by
  simp [constantAdjunction, constantSheafAdj, Adjunction.comp_unit_app]
  rfl

/-- The adjoint transpose of `f⁻¹A_Y ≅ A_X` is the canonical map `A_Y ⟶ f_*A_X`. -/
theorem unit_pushforward_constantInverseImageIso_inv (A : AddCommGrpCat.{u}) :
    (inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map ((constantInverseImageIso f).inv.app A) =
      TopCat.ConstantSheaf.pushforwardHom A f := by
  apply constant_hom_ext
  have h1 : ((constantAdjunction Y).unit.app A ≫ (globalSections Y).map
      ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
          ((constantInverseImageIso f).inv.app A)) :
        A ⟶ (globalSections X).obj ((constantFunctor X).obj A)) =
      (constantAdjunction X).unit.app A := by
    calc ((constantAdjunction Y).unit.app A ≫ (globalSections Y).map
          ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A) ≫
            (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
              ((constantInverseImageIso f).inv.app A)) :
            A ⟶ (globalSections X).obj ((constantFunctor X).obj A))
        = (constantAdjunction Y).unit.app A ≫ (globalSections Y).map
            ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A)) ≫
            (globalSections X).map ((constantInverseImageIso f).inv.app A) := by
          rw [Functor.map_comp]
          rfl
      _ = (constantAdjunction X).unit.app A ≫
            (globalSections X).map ((constantInverseImageIso f).hom.app A) ≫
            (globalSections X).map ((constantInverseImageIso f).inv.app A) :=
          (comp_comp_eq (unit_constantInverseImageIso_hom f A) _).symm
      _ = (constantAdjunction X).unit.app A := by
          rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
          exact Category.comp_id _
  have h2 : (constantAdjunction Y).unit.app A ≫
      (globalSections Y).map (TopCat.ConstantSheaf.pushforwardHom A f) =
      (constantAdjunction X).unit.app A := by
    rw [constantAdjunction_unit_app, constantAdjunction_unit_app]
    ext a
    exact TopCat.ConstantSheaf.pushforwardHom_app_unit A f ⊤ a
  exact h1.trans h2.symm

end Unit

section DegreeZero

variable (X : TopCat.{u}) (A : AddCommGrpCat.{u})

/-- A global section of the constant sheaf `A_X` as a locally constant function. -/
def globalValue (s : (TopCat.ConstantSheaf.sheaf X A).obj.obj (op ⊤)) : LocallyConstant X A where
  toFun x := TopCat.ConstantSheaf.sectionValue ⊤ s ⟨x, trivial⟩
  isLocallyConstant := (TopCat.ConstantSheaf.sectionValue_isLocallyConstant ⊤ s).comp_continuous
    (continuous_id.subtype_mk _)

/-- The value of a global section at a point. -/
theorem globalValue_apply (s : (TopCat.ConstantSheaf.sheaf X A).obj.obj (op ⊤)) (x : X) :
    globalValue X A s x = TopCat.ConstantSheaf.sectionValue ⊤ s ⟨x, trivial⟩ := rfl

/-- Values of global sections are additive. -/
theorem globalValue_add (s t : (TopCat.ConstantSheaf.sheaf X A).obj.obj (op ⊤)) :
    globalValue X A (s + t) = globalValue X A s + globalValue X A t := by
  ext x
  simp [globalValue_apply, TopCat.ConstantSheaf.sectionValue, map_add]

/-- A global section of `A_X` is determined by its values. -/
theorem globalValue_injective : Function.Injective (globalValue X A) := by
  intro s t h
  apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf X A) ⊤ s t
  intro x hx
  exact (TopCat.ConstantSheaf.stalkEquiv X A x).injective (DFunLike.congr_fun h x)

private theorem germ_unit_eq {U : Opens X} {a b : A} (x : X) (hx : x ∈ U) (hab : a = b) :
    TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf X A).obj U x hx
        ((TopCat.ConstantSheaf.unit X A).app (op U) a) =
      TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf X A).obj U x hx
        ((TopCat.ConstantSheaf.unit X A).app (op U) b) := by
  rw [hab]

private theorem map_unit {U V : Opens X} (i : V ⟶ U) (a : A) :
    (TopCat.ConstantSheaf.sheaf X A).obj.map i.op ((TopCat.ConstantSheaf.unit X A).app (op U) a) =
      (TopCat.ConstantSheaf.unit X A).app (op V) a :=
  (ConcreteCategory.congr_hom ((TopCat.ConstantSheaf.unit X A).naturality i.op) a).symm

/-- Every locally constant function is the value function of a global section: the constant
sections on its fibres glue. -/
theorem globalValue_surjective : Function.Surjective (globalValue X A) := by
  intro c
  let U : X → Opens X := fun x => ⟨c ⁻¹' {c x}, c.isLocallyConstant.isOpen_fiber _⟩
  let sf : ∀ x : X, (TopCat.ConstantSheaf.sheaf X A).obj.obj (op (U x)) :=
    fun x => (TopCat.ConstantSheaf.unit X A).app (op (U x)) (c x)
  have hcompat : TopCat.Presheaf.IsCompatible (TopCat.ConstantSheaf.sheaf X A).obj U sf := by
    intro x y
    dsimp only [sf]
    rw [map_unit, map_unit]
    apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf X A)
    intro z hz
    apply germ_unit_eq
    exact hz.1.symm.trans hz.2
  obtain ⟨s, hs, -⟩ := (TopCat.ConstantSheaf.sheaf X A).existsUnique_gluing' U ⊤
    (fun x => homOfLE le_top) (fun x _ => Opens.mem_iSup.mpr ⟨x, rfl⟩) sf hcompat
  refine ⟨s, ?_⟩
  ext x
  rw [globalValue_apply]
  have h := TopCat.ConstantSheaf.sectionValue_restrict (homOfLE (le_top : U x ≤ ⊤)) s
    ⟨x, (rfl : c x = c x)⟩
  rw [hs x] at h
  exact h.symm.trans (TopCat.ConstantSheaf.sectionValue_unit _ _ _)

/-- Global sections of `A_X` are the locally constant functions `X → A`. -/
def globalSectionsEquiv :
    (TopCat.ConstantSheaf.sheaf X A).obj.obj (op ⊤) ≃+ LocallyConstant X A :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (globalValue X A) (globalValue_add X A))
    ⟨globalValue_injective X A, globalValue_surjective X A⟩

/-- `H⁰(X; A) ≅ LocallyConstant X A`: degree-zero cohomology of `A_X` is its group of global
sections, i.e. of locally constant functions. -/
def zeroSections : constantCohomology X A 0 ≃+ LocallyConstant X A :=
  (CategoryTheory.Sheaf.H.equiv₀ (TopCat.ConstantSheaf.sheaf X A)
    (show IsTerminal (⊤ : Opens X) from isTerminalTop)).trans (globalSectionsEquiv X A)

/-- Degree-zero cohomology classes are evaluated on the constant global section `1` of `ℤ_X`. -/
theorem equiv₀_mk₀ {F : TopCat.Sheaf AddCommGrpCat.{u} X}
    (ψ : (constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ F) :
    CategoryTheory.Sheaf.H.equiv₀ F (show IsTerminal (⊤ : Opens X) from isTerminalTop)
        (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} X) ψ) =
      ((constantAdjunction X).unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
        (globalSections X).map ψ) (ULift.up 1) := by
  have h : Ext.addEquiv₀ (C := TopCat.Sheaf AddCommGrpCat.{u} X) (Ext.mk₀ ψ : Ext.{u} _ _ 0) = ψ :=
    Ext.addEquiv₀.apply_symm_apply ψ
  exact congrArg (fun φ => ((constantAdjunction X).unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
    (globalSections X).map φ) (ULift.up 1)) h

/-- Every section of a constant sheaf is constant near each point of its domain. -/
theorem exists_unit_restriction {U : Opens X} (s : (TopCat.ConstantSheaf.sheaf X A).obj.obj (op U))
    (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (hVU : V ≤ U) (a : A), x ∈ V ∧
      (TopCat.ConstantSheaf.unit X A).app (op V) a =
        (TopCat.ConstantSheaf.sheaf X A).obj.map (homOfLE hVU).op s := by
  have hloc : TopCat.Presheaf.IsLocallySurjective (TopCat.ConstantSheaf.unit X A) := by
    change CategoryTheory.Presheaf.IsLocallySurjective
      (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (TopCat.ConstantSheaf.presheaf X A))
    infer_instance
  obtain ⟨V, hVU, ⟨a, ha⟩, hxV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff (TopCat.ConstantSheaf.unit X A)).mp hloc U s x hx
  exact ⟨V, hVU, a, hxV, ha⟩

end DegreeZero

/-- The canonical map `A_Y ⟶ f_*A_X` sends a section to its composite with `f`, pointwise. -/
theorem sectionValue_pushforwardHom {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u})
    (U : Opens Y) (s : (TopCat.ConstantSheaf.sheaf Y A).obj.obj (op U))
    (x : (Opens.map f).obj U) :
    TopCat.ConstantSheaf.sectionValue ((Opens.map f).obj U)
        ((TopCat.ConstantSheaf.pushforwardHom A f).hom.app (op U) s) x =
      TopCat.ConstantSheaf.sectionValue U s ⟨f x.1, x.2⟩ := by
  obtain ⟨V, hVU, a, hxV, ha⟩ := exists_unit_restriction Y A s (f x.1) x.2
  have hY : TopCat.ConstantSheaf.sectionValue U s ⟨f x.1, x.2⟩ = a := by
    rw [← TopCat.ConstantSheaf.sectionValue_unit V a ⟨f x.1, hxV⟩, ha,
      TopCat.ConstantSheaf.sectionValue_restrict]
  have hnat := ConcreteCategory.congr_hom
    ((TopCat.ConstantSheaf.pushforwardHom A f).hom.naturality (homOfLE hVU).op) s
  have hX : TopCat.ConstantSheaf.sectionValue ((Opens.map f).obj V)
      ((TopCat.ConstantSheaf.pushforwardHom A f).hom.app (op V)
        ((TopCat.ConstantSheaf.sheaf Y A).obj.map (homOfLE hVU).op s)) ⟨x.1, hxV⟩ = a := by
    rw [← ha, TopCat.ConstantSheaf.pushforwardHom_app_unit, TopCat.ConstantSheaf.sectionValue_unit]
  rw [hY, ← hX]
  change _ = TopCat.ConstantSheaf.sectionValue ((Opens.map f).obj V)
    ((CategoryTheory.ConcreteCategory.hom
      ((TopCat.ConstantSheaf.sheaf Y A).obj.map (homOfLE hVU).op ≫
        (TopCat.ConstantSheaf.pushforwardHom A f).hom.app (op V))) s) ⟨x.1, hxV⟩
  rw [hnat]
  exact (TopCat.ConstantSheaf.sectionValue_restrict ((Opens.map f).map (homOfLE hVU)) _
    ⟨x.1, hxV⟩).symm


/-- In degree zero, `f^*` is the image of a sheaf morphism under inverse image. -/
theorem pullback_mk₀ {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u})
    (φ : (constantFunctor Y).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ (constantFunctor Y).obj A) :
    pullback f A 0 (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} Y) φ) =
      Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} X)
        ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ)) ≫
          (inverseImage f).map φ ≫ (constantInverseImageIso f).inv.app A) := by
  have h1 := Ext.ExactFunctorComparison.map_mk₀ (inverseImage f)
    ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ))) φ
  have h2 := Ext.mk₀_comp_mk₀
    ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ)) ≫ (inverseImage f).map φ)
    ((constantInverseImageIso f).inv.app A)
  exact (congrArg (fun e => e.comp (Ext.mk₀ ((constantInverseImageIso f).inv.app A)) (add_zero 0))
    h1).trans (h2.trans (congrArg Ext.mk₀ (Category.assoc _ _ _)))

/-- On global sections, the inverse image of a morphism of constant sheaves is the morphism
followed by the canonical map `A_Y ⟶ f_*A_X`. -/
theorem globalSections_inverseImage_map {X Y : TopCat.{u}} (f : X ⟶ Y) (B A : AddCommGrpCat.{u})
    (φ : (constantFunctor Y).obj B ⟶ (constantFunctor Y).obj A) :
    ((constantAdjunction X).unit.app B ≫ (globalSections X).map
        ((constantInverseImageIso f).hom.app B ≫ (inverseImage f).map φ ≫
          (constantInverseImageIso f).inv.app A) :
        B ⟶ (globalSections X).obj ((constantFunctor X).obj A)) =
      (constantAdjunction Y).unit.app B ≫ (globalSections Y).map φ ≫
        (globalSections Y).map (TopCat.ConstantSheaf.pushforwardHom A f) := by
  have hnat : (globalSections Y).map
      ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj B)) ≫
      (globalSections X).map ((inverseImage f).map φ) =
      (globalSections Y).map φ ≫ (globalSections Y).map
        ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A)) := by
    change (globalSections Y).map _ ≫ (globalSections Y).map
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map ((inverseImage f).map φ)) = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact ((inverseImageAdjunction f).unit.naturality _).symm
  have hpf : (globalSections Y).map
      ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A)) ≫
      (globalSections X).map ((constantInverseImageIso f).inv.app A) =
      (globalSections Y).map (TopCat.ConstantSheaf.pushforwardHom A f) := by
    rw [← unit_pushforward_constantInverseImageIso_inv f A, Functor.map_comp]
    rfl
  calc ((constantAdjunction X).unit.app B ≫ (globalSections X).map
        ((constantInverseImageIso f).hom.app B ≫ (inverseImage f).map φ ≫
          (constantInverseImageIso f).inv.app A) :
        B ⟶ (globalSections X).obj ((constantFunctor X).obj A))
      = ((constantAdjunction X).unit.app B ≫
          (globalSections X).map ((constantInverseImageIso f).hom.app B) ≫
          (globalSections X).map ((inverseImage f).map φ) ≫
          (globalSections X).map ((constantInverseImageIso f).inv.app A) : (B ⟶ (globalSections X).obj ((constantFunctor X).obj A))) := by
        simp only [Functor.map_comp]
    _ = ((constantAdjunction Y).unit.app B ≫ (globalSections Y).map
          ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj B)) ≫
          (globalSections X).map ((inverseImage f).map φ) ≫
          (globalSections X).map ((constantInverseImageIso f).inv.app A) : (B ⟶ (globalSections X).obj ((constantFunctor X).obj A))) :=
        comp_comp_eq (unit_constantInverseImageIso_hom f B) _
    _ = ((constantAdjunction Y).unit.app B ≫ (globalSections Y).map φ ≫
          (globalSections Y).map
            ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A)) ≫
          (globalSections X).map ((constantInverseImageIso f).inv.app A) : (B ⟶ (globalSections X).obj ((constantFunctor X).obj A))) :=
        congrArg (fun k => (constantAdjunction Y).unit.app B ≫ k) (comp_comp_eq hnat _)
    _ = ((constantAdjunction Y).unit.app B ≫ (globalSections Y).map φ ≫
          (globalSections Y).map (TopCat.ConstantSheaf.pushforwardHom A f) : (B ⟶ (globalSections X).obj ((constantFunctor X).obj A))) := by
        rw [hpf]

/-- In degree zero, `f^*` is composition of locally constant functions with `f`. -/
theorem pullback_zero {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u})
    (s : constantCohomology Y A 0) :
    zeroSections X A (pullback f A 0 s) = LocallyConstant.comap f.hom (zeroSections Y A s) := by
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective (C := TopCat.Sheaf AddCommGrpCat.{u} Y) _ _).2 s
  ext x
  change globalValue X A (CategoryTheory.Sheaf.H.equiv₀ _ _
      (pullback f A 0 (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} Y) φ))) x =
    globalValue Y A (CategoryTheory.Sheaf.H.equiv₀ _ _
      (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} Y) φ)) (f x)
  rw [pullback_mk₀, equiv₀_mk₀, equiv₀_mk₀]
  refine (congrArg (fun k : AddCommGrpCat.of (ULift ℤ) ⟶
      (globalSections X).obj ((constantFunctor X).obj A) => globalValue X A (k (ULift.up 1)) x)
    (globalSections_inverseImage_map f _ A φ)).trans ?_
  exact sectionValue_pushforwardHom f A ⊤ _ ⟨x, trivial⟩

end ConstantCohomologyNaturality

end
