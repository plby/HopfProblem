/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.HigherDirectImageSheafification
public import Lib.Topology.Sheaves.Cohomology.Cech.Refinement
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Lib.Topology.Sheaves.SingularCochainSheaf.Sheaf
public import Lib.Topology.Sheaves.SingularCochainSheaf.AllOpenComparison
public import Lib.Topology.Sheaves.SingularCochainSheaf.InjectiveComparison
public import Lib.CategoryTheory.Sites.Leray.ResolutionTransgression
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Comparison of singular cochains with a fixed injective resolution over a base

Let `f : X → Y` be continuous, `X` locally contractible, and `I^•` an injective resolution of
`ℤ_X`.  For every base open `U` there are restriction-compatible maps

`C^•(f⁻¹U; ℤ) ⟶ Γ(f⁻¹U, 𝒮^•_X) ⟶ Γ(U, f_*I^•)`,

the first by sheafification of singular cochains, the second by the resolution comparison
`𝒮^•_X → I^•` extending the identity of `ℤ_X`.  When `X` is Hausdorff and all its open subspaces
are paracompact, both are quasi-isomorphisms on every open.  Applied on the intersections of a
base cover they give maps of full Čech double complexes, preserving Čech degree and commuting
with refinement.

## References

* [D. Sella, *Comparison of sheaf cohomology and singular cohomology*][sella16], Lemma 0.1 and
  Proposition 0.2.
* [C. A. Weibel, *An introduction to homological algebra*][weibel94], Theorem 2.3.7.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-- The constant sheaf on the group `ℤ` is the integral sheaf (the constant sheaf on `ULift ℤ`). -/
def integerCoefficientIso (X : TopCat.{0}) :
    TopCat.ConstantSheaf.sheaf X (AddCommGrpCat.of ℤ) ≅ TopCat.ConstantSheaf.integralSheaf X :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat).mapIso
    (AddEquiv.ulift.symm.toAddCommGrpIso)

/-- An injective resolution of the integral sheaf, read as a resolution of the constant sheaf `ℤ_X`. -/
def integerResolution (X : TopCat.{0})
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) :
    InjectiveResolution (TopCat.ConstantSheaf.sheaf X (AddCommGrpCat.of ℤ)) :=
  { cocomplex := I.cocomplex
    injective := I.injective
    ι := (CochainComplex.single₀ _).map (integerCoefficientIso X).hom ≫ I.ι
    quasiIso := by infer_instance }

/-- Pushforward of abelian presheaves is additive. -/
instance presheafPushforward_additive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Presheaf.pushforward AddCommGrpCat f).Additive :=
  { map_add := by intros; rfl }

/-- The pushforward `U ↦ C^•(f⁻¹U; ℤ)` of the singular-cochain presheaf complex along `f`. -/
abbrev singularPresheafComplex {X Y : TopCat.{0}} (f : X ⟶ Y) :
    CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ :=
  ((TopCat.Presheaf.pushforward AddCommGrpCat f).mapHomologicalComplex _).obj
    (_root_.TopCat.SingularCochainSheaf.complex X (AddCommGrpCat.of ℤ))

/-- The pushforward `U ↦ Γ(f⁻¹U, 𝒮^•_X)` of the sheafified singular cochains along `f`. -/
abbrev sheafifiedSingularPresheafComplex {X Y : TopCat.{0}} (f : X ⟶ Y) :
    CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ :=
  ((TopCat.Presheaf.pushforward AddCommGrpCat f).mapHomologicalComplex _).obj
    (_root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex (_root_.TopCat.SingularCochainSheaf.complexSheaf X (AddCommGrpCat.of ℤ)))

/-- The sheafification maps `C^•(f⁻¹U; ℤ) → Γ(f⁻¹U, 𝒮^•_X)`, natural in the base open `U`. -/
def presheafUnit {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularPresheafComplex f ⟶ sheafifiedSingularPresheafComplex f :=
  ((TopCat.Presheaf.pushforward AddCommGrpCat f).mapHomologicalComplex _).map
    (_root_.TopCat.SingularCochainSheaf.unitComplex X (AddCommGrpCat.of ℤ))

/-- The resolution comparison `Γ(f⁻¹U, 𝒮^•_X) → Γ(U, f_*I^•)` induced by the chain map `𝒮^•_X → I^•` extending the identity of `ℤ_X`. -/
def presheafResolutionMap {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) :
    sheafifiedSingularPresheafComplex f ⟶ _root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex (_root_.CategoryTheory.Sheaf.Leray.pushedResolution f I) :=
  ((TopCat.Presheaf.pushforward AddCommGrpCat f).mapHomologicalComplex _).map
    (((TopCat.Sheaf.forget AddCommGrpCat X).mapHomologicalComplex _).map
      (_root_.TopCat.SingularCochainSheaf.toInjectiveResolution X
        (AddCommGrpCat.of ℤ) hLC (integerResolution X I)))

/-- The composite comparison `C^•(f⁻¹U; ℤ) → Γ(U, f_*I^•)`. -/
def presheafComparison {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) :
    singularPresheafComplex f ⟶ _root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex (_root_.CategoryTheory.Sheaf.Leray.pushedResolution f I) :=
  presheafUnit f ≫ presheafResolutionMap f hLC I

/-- The sheafification comparison on full Čech cochains of a base cover, in Čech degree `a` and singular degree `b`. -/
def unitCechMap {X Y : TopCat.{0}} (f : X ⟶ Y)  {ι : Type} (U : ι → Opens Y) (a b : ℕ) :
    TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a →+
      TopologicalSpace.OpenCover.FullCech.cochains U ((sheafifiedSingularPresheafComplex f).X b) a :=
  _root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U ((presheafUnit f).f b) a

/-- The sheafification comparison on Čech cochains commutes with refinement. -/
theorem unitCechMap_refine {X Y : TopCat.{0}} (f : X ⟶ Y)
    {ι κ : Type} {U : ι → Opens Y} {V : κ → Opens Y}
    (r : TopologicalSpace.OpenCover.Refinement V U) (a b : ℕ) :
    (TopologicalSpace.OpenCover.FullCech.refine r ((sheafifiedSingularPresheafComplex f).X b) a).comp (unitCechMap f  U a b) =
      (unitCechMap f  V a b).comp (TopologicalSpace.OpenCover.FullCech.refine r ((singularPresheafComplex f).X b) a) :=
  by
    exact TopologicalSpace.OpenCover.FullCech.refine_coefficientMap r _ a _ ((presheafUnit f).f b)

/-- On every base open, the sheafification comparison is a quasi-isomorphism. -/
theorem unitSections_isIso {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] (U : Opens Y) (b : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((((CategoryTheory.evaluation (Opens Y)ᵒᵖ AddCommGrpCat).obj (op U)).mapHomologicalComplex _).map
        (presheafUnit f)) b) :=
  by
    exact TopCat.SingularCochainSheaf.comparisonOnOpen_homology_isIso X hLC (AddCommGrpCat.of ℤ)
      ((Opens.map f).obj U) b

/-- The resolution comparison on full Čech cochains of a base cover, in Čech degree `a` and degree `b`. -/
def resolutionCechMap {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) {ι : Type} (U : ι → Opens Y) (a b : ℕ) :
    TopologicalSpace.OpenCover.FullCech.cochains U ((sheafifiedSingularPresheafComplex f).X b) a →+
      TopologicalSpace.OpenCover.FullCech.cochains U ((_root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex (_root_.CategoryTheory.Sheaf.Leray.pushedResolution f I)).X b) a :=
  _root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U ((presheafResolutionMap f hLC I).f b) a

/-- The resolution comparison on Čech cochains commutes with refinement. -/
theorem resolutionCechMap_refine {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    {ι κ : Type} {U : ι → Opens Y} {V : κ → Opens Y}
    (r : TopologicalSpace.OpenCover.Refinement V U) (a b : ℕ) :
    (TopologicalSpace.OpenCover.FullCech.refine r ((_root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex (_root_.CategoryTheory.Sheaf.Leray.pushedResolution f I)).X b) a).comp (resolutionCechMap f hLC I U a b) =
      (resolutionCechMap f hLC I V a b).comp (TopologicalSpace.OpenCover.FullCech.refine r ((sheafifiedSingularPresheafComplex f).X b) a) :=
  by
    exact TopologicalSpace.OpenCover.FullCech.refine_coefficientMap r _ a _ ((presheafResolutionMap f hLC I).f b)

/-- On every base open, the resolution comparison is a quasi-isomorphism. -/
theorem resolutionSections_isIso {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] (U : Opens Y) (b : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((((CategoryTheory.evaluation (Opens Y)ᵒᵖ AddCommGrpCat).obj (op U)).mapHomologicalComplex _).map
        (presheafResolutionMap f hLC I)) b) :=
  by
    exact TopCat.SingularCochainSheaf.sectionsComparison_isIso X (AddCommGrpCat.of ℤ) hLC
      (integerResolution X I) ((Opens.map f).obj U) b

end CategoryTheory.Sheaf.Leray.SingularComparison
